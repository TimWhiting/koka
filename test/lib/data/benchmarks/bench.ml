(* Stdlib Set (AVL trees, split/join set operations). *)
let hash i = (i * 7919) mod 10000019
(* A case runs in batches of [reps] repetitions until 200 ms have been timed, so that its time is far above the clock's resolution.
   [batch acc] adds to the checksum [acc] and returns the nanoseconds it timed; the checksum printed is the first batch's. *)
(* The nanoseconds of the current case spent in forced collections, which the consumed mode reports as gc=. *)
let gc_ns = ref 0.0
(* The process's CPU time over the same regions as the wall clock, summed over the current case: it counts every domain. *)
let cpu_ns = ref 0.0
let start () = (Unix.gettimeofday (), Sys.time ())
let stop (w, c) = cpu_ns := !cpu_ns +. (Sys.time () -. c) *. 1e9; (Unix.gettimeofday () -. w) *. 1e9
let report kt op n1 n2 reps batch =
  let total = ref 0.0 and n = ref 0 and acc0 = ref 0 in
  gc_ns := 0.0; cpu_ns := 0.0;
  while !total < 2e8 do
    let acc = ref 0 in
    total := !total +. batch acc;
    if !n = 0 then acc0 := !acc;
    n := !n + reps
  done;
  Printf.printf "ocaml %s %s %d %d %.0f (%d) cpu=%.0f%s\n%!" kt op n1 n2 (!total /. float !n) !acc0 (!cpu_ns /. float !n)
    (if !gc_ns > 0.0 then Printf.sprintf " gc=%.0f" (!gc_ns /. float !n) else "")
let since t0 = (Unix.gettimeofday () -. t0) *. 1e9
(* The consumed mode times one full, stop-the-world collection after its loop, so that its time includes reclaiming what the loop dropped.
   Another full collection, before the clock starts, reclaims the garbage left by building the inputs. *)
let collect () = let g0 = Unix.gettimeofday () in Gc.full_major (); gc_ns := !gc_ns +. since g0
module Bench (K : sig type t val compare : t -> t -> int val name : string val mk : int -> t val num : t -> int end) = struct
  module S = Set.Make (K)
  let build lo n = let s = ref S.empty in for i = lo to lo + n - 1 do s := S.add (K.mk i) !s done; !s
  let run consume =
    let ic = open_in "cases.txt" in
    (try while true do
      let line = input_line ic in
      if line <> "" then Scanf.sscanf line "%s %d %d %d" (fun op n1 n2 s2 ->
        let reps = max 3 (2000000 / (n1 + n2)) in
        if consume then begin
          (* Fresh inputs for every repetition; the sets are persistent, so they only become garbage inside the timed loop, and are collected at its end.
             S.cardinal walks the whole set, so the checksums only test for emptiness. *)
          if op = "fold" || op = "lookup" || op = "remove" then
            report K.name ("c-" ^ op) n1 n2 reps (fun acc ->
              let ins = Array.init reps (fun _ -> build 1 n1) in
              Gc.full_major ();
              let t0 = start () in
              for r = 0 to reps - 1 do
                let a = ins.(r) in
                ins.(r) <- S.empty;
                acc := !acc + (match op with
                  | "fold" -> (S.fold (fun x s -> s + K.num x) a 0) land 1
                  | "lookup" -> let c = ref 0 in for i = 1 to n1 do if S.mem (K.mk (i * 3)) a then incr c done; !c
                  | _ -> let s = ref a in for i = 1 to n1 do s := S.remove (K.mk (i * 3 mod n1 + 1)) !s done; if S.is_empty !s then 0 else 1)
              done;
              collect ();
              stop t0)
          else if op = "union" || op = "inter" || op = "diff" then
            report K.name ("c-" ^ op) n1 n2 reps (fun acc ->
              let ins = Array.init reps (fun _ -> (build 1 n1, build s2 n2)) in
              Gc.full_major ();
              let t0 = start () in
              for r = 0 to reps - 1 do
                let (a, b) = ins.(r) in
                ins.(r) <- (S.empty, S.empty);
                let o = match op with "union" -> S.union a b | "inter" -> S.inter a b | _ -> S.diff a b in
                acc := !acc + (if S.is_empty o then 0 else 1)
              done;
              collect ();
              stop t0)
        end else
        let t1 = build 1 n1 and t2 = build s2 n2 in
        report K.name op n1 n2 reps (fun acc ->
          let t0 = start () in
          for _ = 1 to reps do
            let t1 = Sys.opaque_identity t1 and t2 = Sys.opaque_identity t2 in
            acc := !acc + (match op with
              | "remove" -> let s = ref t1 in for i = 1 to n1 do s := S.remove (K.mk (i * 3 mod n1 + 1)) !s done; if S.is_empty !s then 0 else 1
              | "fold" -> (S.fold (fun x s -> s + K.num x) t1 0) land 1
              | "build" -> if S.is_empty (build 1 n1) then 0 else 1
              | "lookup" -> let c = ref 0 in for i = 1 to n1 do if S.mem (K.mk (i * 3)) t1 then incr c done; !c
              | "union" -> if S.is_empty (S.union t1 t2) then 0 else 1
              | "inter" -> if S.is_empty (S.inter t1 t2) then 0 else 1
              | "diff" -> if S.is_empty (S.diff t1 t2) then 0 else 1
              | _ -> if S.subset t1 t2 then 1 else 0)
          done;
          stop t0))
    done with End_of_file -> ())
end
module IntB = Bench (struct type t = int let compare = Int.compare let name = "int" let mk = hash let num x = x end)
module StrB = Bench (struct type t = string let compare = String.compare let name = "str" let mk i = "key" ^ string_of_int (hash i) let num s = let n = ref 0 in for i = 0 to String.length s - 1 do if Char.code (String.unsafe_get s i) land 0xC0 <> 0x80 then incr n done; !n end)
module PairB = Bench (struct type t = int * int let compare (a, b) (c, d) = let x = Int.compare a c in if x <> 0 then x else Int.compare b d let name = "pair" let mk i = let h = hash i in (h mod 1000, h / 1000) let num = fst end)
let () = let consume = Array.length Sys.argv > 2 && Sys.argv.(2) = "consume" in match Sys.argv.(1) with "int" -> IntB.run consume | "str" -> StrB.run consume | _ -> PairB.run consume
