-- Data.Set (weight-balanced trees, split/link set operations); string keys are Data.Text.
import qualified Data.Set as S
import qualified Data.Text as T
import Data.List (foldl')
import Data.Word (Word64)
import GHC.Clock (getMonotonicTimeNSec)
import Control.Exception (evaluate)
import System.Environment (getArgs)
import Text.Printf
import Control.Monad (when)
import Data.IORef
import System.Mem (performMajorGC)
import System.CPUTime (getCPUTime)
import System.IO.Unsafe (unsafePerformIO)
hash :: Int -> Int
hash i = (i * 7919) `mod` 10000019

-- Depends on the repetition, so GHC cannot share one result across repetitions.
{-# NOINLINE pick #-}
pick :: Int -> a -> a
pick _ x = x

-- A case runs in batches of `reps` repetitions until 200 ms have been timed, so that its time is far above the clock's resolution.
-- A batch returns its checksum and the nanoseconds it timed; the checksum printed is the first batch's.
report :: String -> String -> Int -> Int -> Int -> IO (Int, Word64) -> IO ()
report kt op n1 n2 reps batch = writeIORef gcs 0 >> writeIORef cpu 0 >> go 0 0 Nothing
  where
    go :: Word64 -> Int -> Maybe Int -> IO ()
    go total n acc0
      | total >= 200000000 = do
          g <- readIORef gcs
          c <- readIORef cpu
          let per x = fromIntegral x / fromIntegral n :: Double
          printf "haskell %s %s %d %d %.0f (%d) cpu=%.0f%s\n" kt op n1 n2 (per total) (maybe 0 id acc0) (per c) (if g > 0 then printf " gc=%.0f" (per g) :: String else "")
      | otherwise = do (acc, ns) <- batch; go (total + ns) (n + reps) (maybe (Just acc) Just acc0)

-- The nanoseconds the current case spent in forced collections, which the consumed mode reports as gc=.
{-# NOINLINE gcs #-}
gcs :: IORef Word64
gcs = unsafePerformIO (newIORef 0)

-- The process's CPU time over the same regions as the wall clock, summed over the current case: it counts every thread.
{-# NOINLINE cpu #-}
cpu :: IORef Word64
cpu = unsafePerformIO (newIORef 0)

cpuNow :: IO Word64
cpuNow = (\ps -> fromIntegral (ps `div` 1000)) <$> getCPUTime

timed :: IO Int -> IO (Int, Word64)
timed act = do
  c0 <- cpuNow
  t0 <- getMonotonicTimeNSec
  acc <- act
  t1 <- getMonotonicTimeNSec
  c1 <- cpuNow
  modifyIORef' cpu (+ (c1 - c0))
  return (acc, t1 - t0)

-- The consumed mode times one full, stop-the-world collection after its loop, so that its time includes reclaiming what the loop dropped.
-- Another full collection, before the clock starts, reclaims the garbage left by building the inputs.
timedCollected :: IO Int -> IO (Int, Word64)
timedCollected act = do
  performMajorGC
  c0 <- cpuNow
  t0 <- getMonotonicTimeNSec
  acc <- act
  t1 <- getMonotonicTimeNSec
  performMajorGC
  t2 <- getMonotonicTimeNSec
  c2 <- cpuNow
  modifyIORef' gcs (+ (t2 - t1))
  modifyIORef' cpu (+ (c2 - c0))
  return (acc, t2 - t0)

bench :: Ord k => String -> Bool -> (Int -> k) -> (k -> Int) -> IO ()
bench kt consume mk num = do
  cases <- filter (not . null) . lines <$> readFile "cases.txt"
  let build lo n = foldl' (flip S.insert) S.empty (map mk [lo .. lo + n - 1])
      run op t1 t2 n1 = case op of
        "remove" -> S.size (foldl' (\s i -> S.delete (mk (i * 3 `mod` n1 + 1)) s) t1 [1 .. n1])
        "fold" -> S.foldl' (\s x -> s + num x) 0 t1 `mod` 2
        "build" -> S.size (build 1 n1)
        "lookup" -> length (filter (\i -> S.member (mk (i * 3)) t1) [1 .. n1])
        "union" -> S.size (S.union t1 t2)
        "inter" -> S.size (S.intersection t1 t2)
        "diff" -> S.size (S.difference t1 t2)
        _ -> if S.isSubsetOf t1 t2 then 1 else 0
      sumIO f xs = go xs 0 where go [] acc = return acc
                                 go (x : rest) acc = do r <- evaluate (f x); go rest (acc + r)
      -- Fresh inputs for every repetition; the sets are persistent, so they only become garbage inside the timed loop, and are collected at its end.
      runConsume op n1 _ _ reps | op `elem` ["fold", "lookup", "remove"] =
        report kt ("c-" ++ op) n1 0 reps $ do
          ins <- mapM (\_ -> evaluate (build 1 n1)) [1 .. reps]
          timedCollected (sumIO (\x -> run op x x n1) ins)
      runConsume op n1 n2 s2 reps = when (op `elem` ["union", "inter", "diff"]) $
        report kt ("c-" ++ op) n1 n2 reps $ do
          ins <- mapM (\_ -> do x <- evaluate (build 1 n1); y <- evaluate (build s2 n2); return (x, y)) [1 .. reps]
          timedCollected (sumIO (\(x, y) -> S.size (case op of "union" -> S.union x y; "inter" -> S.intersection x y; _ -> S.difference x y)) ins)
  mapM_ (\line -> do
    let [op, a, b, c] = words line
        (n1, n2, s2) = (read a, read b, read c) :: (Int, Int, Int)
        reps = max 3 (2000000 `div` (n1 + n2))
    if consume then runConsume op n1 n2 s2 reps else do
      t1 <- evaluate (build 1 n1)
      t2 <- evaluate (build s2 n2)
      report kt op n1 n2 reps $ timed (sumIO (\r -> run op (pick r t1) (pick r t2) (pick r n1)) [0 .. reps - 1])) cases

main :: IO ()
main = do
  args <- getArgs
  let kt = head args
      consume = drop 1 args == ["consume"]
  case kt of
    "int" -> bench "int" consume hash id
    "str" -> bench "str" consume (\i -> T.pack ("key" ++ show (hash i))) T.length
    _ -> bench "pair" consume (\i -> let h = hash i in (h `mod` 1000, h `div` 1000)) fst
