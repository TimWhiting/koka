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
  let run mode =
    let shapes = Hashtbl.create 8 in
    let ic = open_in "cases.txt" in
    (try while true do
      let line = input_line ic in
      if line <> "" then Scanf.sscanf line "%s %d %d %d" (fun op n1 n2 s2 ->
        let reps = max 3 (2000000 / (n1 + n2)) in
        (* The consuming operations; the sets are persistent, so the inputs become garbage once the operation returns.
           S.cardinal walks the whole set, so the checksums only test for emptiness.
           Each is chosen once per case, before any clock, so that no timed loop compares strings. *)
        let one = match op with
          | "fold" -> (fun a -> (S.fold (fun x s -> s + K.num x) a 0) land 1)
          | "lookup" -> (fun a -> let c = ref 0 in for i = 1 to n1 do if S.mem (K.mk (i * 3)) a then incr c done; !c)
          | _ -> (fun a -> let s = ref a in for i = 1 to n1 do s := S.remove (K.mk (i * 3 mod n1 + 1)) !s done; if S.is_empty !s then 0 else 1) in
        let two = match op with
          | "subset" -> (fun a b -> if S.subset a b then 1 else 0)
          | "union" -> (fun a b -> if S.is_empty (S.union a b) then 0 else 1)
          | "inter" -> (fun a b -> if S.is_empty (S.inter a b) then 0 else 1)
          | _ -> (fun a b -> if S.is_empty (S.diff a b) then 0 else 1) in
        let single = op = "fold" || op = "lookup" || op = "remove" in
        let pair = op = "union" || op = "inter" || op = "diff" || op = "subset" in
        if mode = "consume" then begin
          (* Fresh inputs for every repetition, built before the clock starts; they only become garbage inside the timed loop, and are collected at its end. *)
          if single then
            report K.name ("c-" ^ op) n1 n2 reps (fun acc ->
              let ins = Array.init reps (fun _ -> build 1 n1) in
              Gc.full_major ();
              let t0 = start () in
              for r = 0 to reps - 1 do
                let a = ins.(r) in
                ins.(r) <- S.empty;
                acc := !acc + one a
              done;
              collect ();
              stop t0)
          else if pair then
            report K.name ("c-" ^ op) n1 n2 reps (fun acc ->
              let ins = Array.init reps (fun _ -> (build 1 n1, build s2 n2)) in
              Gc.full_major ();
              let t0 = start () in
              for r = 0 to reps - 1 do
                let (a, b) = ins.(r) in
                ins.(r) <- (S.empty, S.empty);
                acc := !acc + two a b
              done;
              collect ();
              stop t0)
        end else if mode = "life" then begin
          (* Each repetition builds its inputs and consumes them, all inside the clock, with the collector on its own schedule; [l-inputs] builds the same inputs alone, once per pair of sizes. *)
          let m2 = if single then 0 else n2 in
          if (single || pair) && not (Hashtbl.mem shapes (n1, m2)) then begin
            Hashtbl.add shapes (n1, m2) ();
            report K.name "l-inputs" n1 m2 reps (fun acc ->
              let t0 = start () in
              for _ = 1 to reps do
                let a = build 1 n1 in acc := !acc + (if S.is_empty a then 0 else 1);
                if m2 > 0 then (let b = build s2 n2 in acc := !acc + (if S.is_empty b then 0 else 1))
              done;
              stop t0)
          end;
          if single then report K.name ("l-" ^ op) n1 n2 reps (fun acc -> let t0 = start () in for _ = 1 to reps do acc := !acc + one (build 1 n1) done; stop t0)
          else if pair then report K.name ("l-" ^ op) n1 n2 reps (fun acc -> let t0 = start () in for _ = 1 to reps do acc := !acc + two (build 1 n1) (build s2 n2) done; stop t0)
        end else
        let t1 = build 1 n1 and t2 = build s2 n2 in
        (* The operation is chosen once per case, before the clock. *)
        let f = match op with
          | "remove" -> (fun t1 _ -> let s = ref t1 in for i = 1 to n1 do s := S.remove (K.mk (i * 3 mod n1 + 1)) !s done; if S.is_empty !s then 0 else 1)
          | "fold" -> (fun t1 _ -> (S.fold (fun x s -> s + K.num x) t1 0) land 1)
          | "build" -> (fun _ _ -> if S.is_empty (build 1 n1) then 0 else 1)
          | "lookup" -> (fun t1 _ -> let c = ref 0 in for i = 1 to n1 do if S.mem (K.mk (i * 3)) t1 then incr c done; !c)
          | "union" -> (fun t1 t2 -> if S.is_empty (S.union t1 t2) then 0 else 1)
          | "inter" -> (fun t1 t2 -> if S.is_empty (S.inter t1 t2) then 0 else 1)
          | "diff" -> (fun t1 t2 -> if S.is_empty (S.diff t1 t2) then 0 else 1)
          | _ -> (fun t1 t2 -> if S.subset t1 t2 then 1 else 0) in
        report K.name op n1 n2 reps (fun acc ->
          let t0 = start () in
          for _ = 1 to reps do
            acc := !acc + f (Sys.opaque_identity t1) (Sys.opaque_identity t2)
          done;
          stop t0))
    done with End_of_file -> ())
end
module IntB = Bench (struct type t = int let compare = Int.compare let name = "int" let mk = hash let num x = x end)
module StrB = Bench (struct type t = string let compare = String.compare let name = "str" let mk i = "key" ^ string_of_int (hash i) let num s = let n = ref 0 in for i = 0 to String.length s - 1 do if Char.code (String.unsafe_get s i) land 0xC0 <> 0x80 then incr n done; !n end)
module PairB = Bench (struct type t = int * int let compare (a, b) (c, d) = let x = Int.compare a c in if x <> 0 then x else Int.compare b d let name = "pair" let mk i = let h = hash i in (h mod 1000, h / 1000) let num = fst end)
(* The mode is the second argument: none (shared inputs), [consume] or [life]. *)
let () = let mode = if Array.length Sys.argv > 2 then Sys.argv.(2) else "" in match Sys.argv.(1) with "int" -> IntB.run mode | "str" -> StrB.run mode | _ -> PairB.run mode
