-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------

-- Memory representations shared by typed IR queries, validation and code generation.
-- Products are flattened and ordered with scanned words first, then raw fields by
-- decreasing alignment. A sum has a tag followed by a union of its alternatives, all
-- of the same sort. In a scan sum, injection fills unused scanned words with null boxes.
-- An enumeration needs only its raw tag.
-- Sizes and alignment currently assume 64-bit words.
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
module Lidar.Layout( leaves, isEnum, sumTypes, CT(..), SumTag(..), EnumSize(..), enumBytes, layout, orderFields, shapeIsHeap, niche
                           , checkLayout, scanOf, sumScan, blockSize, sizeAlign, fieldOffsets
                           ) where

import Data.List( sortOn )
import qualified Data.Ord as Ord
import Lidar.Syntax
import Lidar.Types( Sort(..), sortOf, scanPart, rawPart, rawV, viewSum, widthBits )

-- The leaves of a type in source order, with all scan leaves before the raw leaves.
leaves :: VType -> [VType]
leaves t = map (`VType` RProd []) (scanLeaves (scanPart t)) ++ map rawV (rawLeaves (rawPart t))
  where
    scanLeaves s = case s of
      SProd fs -> concatMap (scanLeaves . snd) fs
      SExists _ b -> scanLeaves b
      SOrNull b -> scanLeaves b
      SContext _ a b -> [SPtr a, SPtr b]
      SWorld -> []
      SPtr _ -> [s]
      SSum _ -> [s]
      SReuse _ _ _ -> [s]
      SCell _ _ -> [s]
    rawLeaves r = case r of
      RProd fs -> concatMap (rawLeaves . snd) fs
      RSum _ -> [r]
      RRaw _ -> [r]

-- a raw sum of units
isEnum :: VType -> Bool
isEnum t
  = case t of
      VType (SProd []) (RSum ts) -> all ((== Unit) . sortOf . rawV . snd) ts
      _ -> False

-- Payload types in tag order. A mixed sum has two tags, each read separately.
sumTypes :: VType -> Either String [VType]
sumTypes t = maybe (Left ("expected a value sum, got " ++ show t)) (Right . map snd) (viewSum t)

data SumTag = BoxedTag | RawTag EnumSize
            deriving (Eq,Show)

data CT = CBox
        | CPrim Raw
        | CUnit
        | CEnum EnumSize              -- the width of the tag
        | CProd [(Int,CT)]            -- leaves in memory order, with their position in the product
        | CSum SumTag [Maybe CT]             -- the payload of each alternative (if not unit)
        | CReuse                      -- a reuse credit
        deriving (Eq,Show)

data EnumSize = Enum8 | Enum16 | Enum32
              deriving (Eq,Show)

enumBytes :: EnumSize -> Int
enumBytes size
  = case size of
      Enum8  -> 1
      Enum16 -> 2
      Enum32 -> 4

-- A uniform boxed shape can be distinguished by the pointer bit. Nothing means
-- either a mixture of heap blocks and immediates or an opaque representation.
shapeIsHeap :: AType -> Maybe Bool
shapeIsHeap AUnit = Just False
shapeIsHeap (ABox _) = Just True
shapeIsHeap (ASum ((_,t):ts))
  = do b <- shapeIsHeap t
       bs <- mapM (shapeIsHeap . snd) ts
       if all (== b) bs then Just b else Nothing
shapeIsHeap _ = Nothing

-- The layout of a type, with the leaves of a product in memory order.
layout :: VType -> CT
layout t
  = case t of
      VType (SExists _ b) (RProd []) -> layout (VType b (RProd []))
      VType (SOrNull b) (RProd []) -> layout (VType b (RProd []))
      VType (SSum ts) (RProd []) -> CSum BoxedTag (map (altLayout . (`VType` RProd []) . snd) ts)
      VType (SProd []) (RSum ts) | isEnum t -> CEnum (enumSize (length ts))
                                 | otherwise -> CSum (RawTag (enumSize (length ts))) (map (altLayout . rawV . snd) ts)
      VType (SProd []) (RRaw r) -> CPrim r
      VType (SReuse _ _ _) (RProd []) -> CReuse
      VType (SPtr _) (RProd []) -> CBox
      -- a cell is the pointer to its block
      VType (SCell _ _) (RProd []) -> CBox
      -- Products and pairs, units and the token, and Koka's `cctx`: `res` and the address of
      -- the hole, which is boxed as a value (`kk_field_addr_t`), so duplicating and dropping
      -- it does nothing
      _ -> case map layout (leaves t) of
             [] -> CUnit
             [ct] -> ct
             cts -> CProd (orderFields (zip [0..] cts))
  where
    altLayout s = case layout s of
                    CUnit -> Nothing
                    ct    -> Just ct

-- The niche of a layout: the leaf at a path of product positions that the dummy of a yield
-- (`CGen.yieldedValue`) sets to a pattern that no valid value has: `ctx->kk_box_any` for a
-- pointer, and all ones for the tag of an enum (`enumSize` keeps it free) or of a value sum
-- (never a small integer tag). Without a niche, the layout is full: the dummy is a valid value.
niche :: CT -> Maybe ([Int],CT)
niche ct
  = case ct of
      CBox -> Just ([],ct)
      CSum _ _ -> Just ([],ct)
      CEnum _ -> Just ([],ct)
      CProd fs -> case [(i:path,leaf) | (i,f) <- fs, Just (path,leaf) <- [niche f]] of
                    n:_ -> Just n
                    [] -> Nothing
      CPrim _ -> Nothing
      CUnit -> Nothing
      CReuse -> Nothing

-- the tags are 0 to n-1; all ones stays free for the dummy of a yield (`niche`)
enumSize :: Int -> EnumSize
enumSize n
  | n <= 255   = Enum8
  | n <= 65535 = Enum16
  | otherwise  = Enum32

-- scanned fields first, then raw fields by decreasing alignment
-- (so that small fields share a word, as in Koka); units take no space
orderFields :: [(Int,CT)] -> [(Int,CT)]
orderFields fs
  = [f | f@(_,ct) <- fs, scanOf ct > 0] ++
    sortOn (Ord.Down . snd . sizeAlign . snd) [f | f@(_,ct) <- fs, scanOf ct == 0, notUnit ct]
  where
    notUnit CUnit = False
    notUnit _ = True

scanOf :: CT -> Int
scanOf ct
  = case ct of
      CBox -> 1
      CProd fs -> sum (map (scanOf . snd) fs)
      CSum (RawTag _) _ -> 0
      CSum BoxedTag alts -> 1 + sumScan alts
      CPrim _ -> 0
      CUnit -> 0
      CEnum _ -> 0
      CReuse -> 0

-- The scanned words of a sum's payload, excluding its tag.
sumScan :: [Maybe CT] -> Int
sumScan alts = maximum (0 : [scanOf a | Just a <- alts])

-- The size in bytes of the block of a box (checked by the C compiler where it is reused).
blockSize :: CT -> Int
blockSize CUnit = 8
blockSize ct = fst (structSize [(8,4), sizeAlign ct])

sizeAlign :: CT -> (Int,Int)
sizeAlign ct
  = case ct of
      CBox -> (8,8)
      CReuse -> (8,8)
      CUnit -> (4,4)
      CEnum size -> let n = enumBytes size in (n,n)
      CPrim p -> let n = primSize p in (n,n)
      CProd fs -> structSize (map (sizeAlign . snd) fs)
      CSum tag alts ->
        let members = [sizeAlign a | Just a <- alts]
            union xs = let align = maximum (map snd xs)
                       in (alignUp (maximum (map fst xs)) align, align)
        in case tag of
             RawTag s -> structSize [sizeAlign (CEnum s), union members]
             BoxedTag -> let scan = sumScan alts
                             fields = if scan > 0 then (8*scan,8) else (4,4)
                         in structSize [(8,8), union (fields : members)]

structSize :: [(Int,Int)] -> (Int,Int)
structSize fields
  = let align = maximum (1 : map snd fields)
        end   = foldl' (\off (size,al) -> alignUp off al + size) 0 fields
    in (alignUp end align, align)

fieldOffsets :: [(Int,Int)] -> [Int]
fieldOffsets = go 0
  where
    go _ [] = []
    go off ((size,al):fields) = let start = alignUp off al in start : go (start + size) fields

alignUp :: Int -> Int -> Int
alignUp n a = ((n + a - 1) `div` a) * a

primSize :: Raw -> Int
primSize r
  = case r of
      RInt t   -> widthBits (intWidth t) `div` 8
      RChar    -> 4
      RFloat32 -> 4
      RFloat64 -> 8

-- Every advertised scanned word must be a boxed word, at the start of the
-- object. Counts alone are insufficient for products of mixed aggregates.
checkLayout :: CT -> [String]
checkLayout ct = prefix ++ nested
  where
    prefix = ["invalid scanned prefix in " ++ show ct
             | scanned ct /= [0,8 .. 8 * scanOf ct - 1]
               || any (\(off,n) -> off < 8 * scanOf ct && off+n > 0) (rawRanges ct)]
    nested = case ct of
      CProd fs -> concatMap (checkLayout . snd) fs
      CSum _ as -> concatMap checkLayout [a | Just a <- as]
      _ -> []
    fields fs = zip (fieldOffsets (map (sizeAlign . snd) fs)) (map snd fs)
    scanned c = case c of
      CBox -> [0]
      CProd fs -> [off+i | (off,f) <- fields fs, i <- scanned f]
      CSum{} -> [0,8 .. 8 * scanOf c - 1]
      _ -> []
    rawRanges c = case c of
      CProd fs -> [(off+i,n) | (off,f) <- fields fs, (i,n) <- rawRanges f]
      CSum BoxedTag as -> [(8+i,n) | Just a <- as, (i,n) <- rawRanges a]
      CBox -> []
      CUnit -> []
      _ -> [(0,fst (sizeAlign c))]
