-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- Reuse-slot analysis for described credits in typed C code generation.
module Backend.Typed.CGen.ReuseSlots( keptLeaves ) where

import Lidar.Syntax
import Lidar.Traversal( varPath, tupleValues, child, fieldsAt, valAt )
import Lidar.Types( collapse, viewProd )
import Lidar.Layout( layout, leaves, scanOf )
import Backend.Typed.CGen.Layout( leafSlots )

-- The tag and the scan size that the description of a credit records for its block, and for
-- each leaf of the new payload whether its C slot already holds its bits: the old payload has
-- a leaf at the same offset, with the same layout and the same value (`InlineValues` makes equal
-- values syntactically equal, so the payload names the variables of the description).
-- Payloads of different types can thus share slots. If the description forgot the contents,
-- no slot holds the bits of a leaf. A dup preserves a field's bits, but its
-- reference-count effect must still run.
keptLeaves :: Ty -> VType -> VVal -> Maybe (Maybe Int, Int, [Bool])
keptLeaves rt t v
  = case rt of
      S (SReuse _ _ (Just (Contents k old ot)))
        -> let slots s w = zip (leafSlots (layout s)) (leafValues s w)
               kept = maybe [] (slots ot) old
           in Just (k, scanOf (layout ot), [leaf `elem` kept | leaf <- slots t v])
      _ -> Nothing

-- The value of each leaf of a value of type `t`, as a value in normal form (`collapse`) and
-- the index of a leaf in it: equal descriptions have equal bits. A variable of a product or
-- existential type is expanded into its children. Sums stay whole fields, so
-- their inactive slots are kept safe.
leafValues :: VType -> VVal -> [(VVal,Int)]
leafValues t v
  = case (t,v) of
      _ | Just ws <- tupleValues v, Just fs <- viewProd t -> concat (zipWith leafValues (map snd fs) ws)
      _ | Just x <- varPath v, Just _ <- viewProd t -> concat [leafValues s (valAt s y) | (y,_,s) <- fieldsAt x t]
      (VType (SExists _ s) (RProd []), VVal (Pack _ _ w) RUnit) -> leafValues (VType s (RProd [])) (VVal w RUnit)
      (VType (SExists _ s) (RProd []), _) | Just x <- varPath v -> leafValues (VType s (RProd [])) (VVal (SVar (child x SPack)) RUnit)
      _ -> [(collapse v,i) | i <- [0 .. length (leaves t) - 1]]
