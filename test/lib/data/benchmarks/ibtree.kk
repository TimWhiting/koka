// A persistent B-tree set whose nodes hold their keys and children inline: a node is one block with an inline array of 16 keys and, in an inner node, one of 17 children.
// A node holds at most 15 keys; the 16th slot holds the extra key between an insert and the split that follows it.
// Nodes of 15 keys beat 11 (Rust's size) on walks and folds, 0.83-0.96x, and within 5% elsewhere; at 23 or 31 keys walks gain more, but string lookups and the small-set paths take up to 1.5x (typed backend, 2026-12-23).
// It needs no C helpers: an inline array's view (`t.keys`, or `ks` from `Node(kids = ks)`) updates the node in place when it is unique and copies it otherwise.
// An inner node with `n` keys has `n + 1` children.
// Positions in a node, and its key and child counts, are `int32`, as the arrays' lengths and indices are; only whole-tree sizes and heights are `int`.
module ibtree

import std/num/int32

pub type btree<k>
  Leaf(keys : k[16])
  Node(keys : k[16], kids : btree<k>[17])

type grown<k>
  One(t : btree<k>)
  Two(l : btree<k>, m : k, r : btree<k>)

// Reads go through these total helpers: inlined into an effect-polymorphic function, a direct accessor call keeps an evidence-vector swap pair around each read (Core/OpenResolve.isHandlerFree does not see through its `match`).
fun nkeys(^t : btree<k>) : int32
  t.keys.len

// The caller has checked `i < t.nkeys`.
fun key-at(^t : btree<k>, ^i : int32) : k
  t.keys.at-unsafe(i)

// The caller has checked `i <= t.nkeys` in an inner node.
fun kid-at(^t : btree<k>, ^i : int32) : btree<k>
  match t
    Node(kids = ks) -> ks.at-unsafe(i)
    _ -> t  // not reached

// Drops the node's reference to child `i` when the node is unique, so the child read out before can be unique.
fun clear-kid(t : btree<k>, ^i : int32) : btree<k>
  match t
    Node(kids = ks) -> ks.clear(i)
    _ -> t

fun set-key(t : btree<k>, ^i : int32, x : k) : btree<k>
  t.keys.set(i, x)

fun set-kid(t : btree<k>, ^i : int32, c : btree<k>) : btree<k>
  match t
    Node(kids = ks) -> ks.set(i, c)
    _ -> t

// Inserts key `x` at `ki` in a leaf.
fun ins-key(t : btree<k>, ^ki : int32, x : k) : btree<k>
  t.keys.insert(ki, x)

// Inserts key `x` at `ki` and child `c` at `ci` in an inner node.
fun ins-at(t : btree<k>, ^ki : int32, x : k, ^ci : int32, c : btree<k>) : btree<k>
  ins-kid(t.keys.insert(ki, x), ci, c)

fun ins-kid(t : btree<k>, ^ci : int32, c : btree<k>) : btree<k>
  match t
    Node(kids = ks) -> ks.insert(ci, c)
    _ -> t

fun push-kid(t : btree<k>, c : btree<k>) : btree<k>
  match t
    Node(kids = ks) -> ks.push(c)
    _ -> t

// Removes key `ki` and, in an inner node, child `ci`.
fun rem-at(t : btree<k>, ^ki : int32, ^ci : int32) : btree<k>
  match t.keys.remove(ki)
    Node(kids = ks) -> ks.remove(ci)
    t1 -> t1

// Keeps keys `lo` to `hi - 1` and, in an inner node, children `lo` to `hi`.
fun slice(t : btree<k>, ^lo : int32, ^hi : int32) : btree<k>
  match t.keys.slice(lo, hi)
    Node(kids = ks) -> ks.slice(lo, hi + 1.int32)
    t1 -> t1

// `l`, key `m` and `r` as one node; the keys must fit.
fun concat(l : btree<k>, m : k, r : btree<k>) : div btree<k>
  val t = push-keys(l.keys.push(m), r, 0.int32, r.nkeys)
  if t.is-leaf then t else push-kids(t, r, 0.int32, r.nkeys + 1.int32)

fun push-keys(t : btree<k>, ^r : btree<k>, i : int32, n : int32) : div btree<k>
  if i >= n then t else push-keys(t.keys.push(r.key-at(i)), r, i + 1.int32, n)

fun push-kids(t : btree<k>, ^r : btree<k>, i : int32, n : int32) : div btree<k>
  if i >= n then t else push-kids(t.push-kid(r.kid-at(i)), r, i + 1.int32, n)

val max-keys = 15.int32
val min-keys = 7.int32

fun leaf0() : btree<k>
  Leaf()

fun node0() : btree<k>
  Node()

pub fun bt-empty() : btree<k>
  leaf0()

// The index of `key` in `t` as `i >= 0`, or the child to descend into as `-(i+1)`.
fun search(^t : btree<k>, ^key : k, i : int32, n : int32, ^?cmp : (k,k) -> <div|e> order) : <div|e> int32
  if i >= n then -1.int32 - i
  else match cmp(key, t.keys.at-unsafe(i))
    Lt -> -1.int32 - i
    Eq -> i
    Gt -> search(t, key, i + 1.int32, n)

fun find(^t : btree<k>, ^key : k, ^?cmp : (k,k) -> <div|e> order) : <div|e> int32
  search(t, key, 0.int32, t.nkeys)

// Descends by matching the child array directly, so the child is read borrowed and the descent is a loop (through `kid-at`, the read is owned and dropped after the call).
pub fun member(^t : btree<k>, ^key : k, ^?cmp : (k,k) -> <div|e> order) : <div|e> bool
  val i = search(t, key, 0.int32, t.nkeys)
  if i >= 0.int32 then True
  else match t
    Node(kids = ks) -> member(ks.at-unsafe(-1.int32 - i), key)
    _ -> False

fun split(t : btree<k>) : div grown<k>
  val n = t.nkeys
  val m = n / 2.int32
  val mid = t.key-at(m)
  Two(t.slice(0.int32, m), mid, t.slice(m + 1.int32, n))

fun ins(t : btree<k>, key : k, ^?cmp : (k,k) -> <div|e> order) : <div|e> grown<k>
  val i = find(t, key)
  if i >= 0.int32 then One(t)
  elif t.is-leaf then
    val t1 = t.ins-key(-1.int32 - i, key)
    if t1.nkeys <= max-keys then One(t1) else split(t1)
  else
    val j = -1.int32 - i
    val c = t.kid-at(j)
    val t0 = t.clear-kid(j)
    match ins(c, key)
      One(c1) -> One(t0.set-kid(j, c1))
      Two(l, m, r) ->
        val t1 = t0.set-kid(j, l).ins-at(j, m, j + 1.int32, r)
        if t1.nkeys <= max-keys then One(t1) else split(t1)

pub fun insert(t : btree<k>, key : k, ^?cmp : (k,k) -> <div|e> order) : <div|e> btree<k>
  match ins(t, key)
    One(t1) -> t1
    Two(l, m, r) -> node0().keys.push(m).push-kid(l).push-kid(r)

// Moves the last key of child `i - 1` up and the separator down into child `i`.
fun rotate-right(t : btree<k>, i : int32) : div btree<k>
  val l = t.kid-at(i - 1.int32)
  val c = t.kid-at(i)
  val t0 = t.clear-kid(i - 1.int32).clear-kid(i)
  val ln = l.nkeys
  val lk = l.key-at(ln - 1.int32)
  val sep = t0.key-at(i - 1.int32)
  val c1 = if l.is-leaf then c.ins-key(0.int32, sep) else c.ins-at(0.int32, sep, 0.int32, l.kid-at(ln))
  val l1 = l.rem-at(ln - 1.int32, ln)
  t0.set-key(i - 1.int32, lk).set-kid(i - 1.int32, l1).set-kid(i, c1)

// Moves the first key of child `i + 1` up and the separator down into child `i`.
fun rotate-left(t : btree<k>, i : int32) : div btree<k>
  val c = t.kid-at(i)
  val r = t.kid-at(i + 1.int32)
  val t0 = t.clear-kid(i).clear-kid(i + 1.int32)
  val rk = r.key-at(0.int32)
  val sep = t0.key-at(i)
  val c1 = if r.is-leaf then c.keys.push(sep) else c.keys.push(sep).push-kid(r.kid-at(0.int32))
  val r1 = r.rem-at(0.int32, 0.int32)
  t0.set-key(i, rk).set-kid(i, c1).set-kid(i + 1.int32, r1)

// Restores the minimum fill of child `i` by merging it with its left sibling (its right one for the first child) when the two fit in one node, or else borrowing a key from that sibling.
// Merging first leaves the merged node well above the minimum, where borrowing leaves child `i` at the minimum to underflow again on the next removal from it.
fun fix(t : btree<k>, i : int32) : div btree<k>
  if t.kid-at(i).nkeys >= min-keys then t
  else
    val s = if i > 0.int32 then i - 1.int32 else i
    if t.kid-at(s).nkeys + 1.int32 + t.kid-at(s + 1.int32).nkeys > max-keys then
      (if i > 0.int32 then rotate-right(t, i) else rotate-left(t, i))
    else
      val l = t.kid-at(s)
      val r = t.kid-at(s + 1.int32)
      val sep = t.key-at(s)
      val t0 = t.clear-kid(s).clear-kid(s + 1.int32)
      val m = concat(l, sep, r)
      t0.rem-at(s, s + 1.int32).set-kid(s, m)

// Puts child `c` back at `i`, restoring its minimum fill only when a removal left it short, which few removals do.
fun refill(t : btree<k>, i : int32, c : btree<k>) : div btree<k>
  if c.nkeys >= min-keys then t.set-kid(i, c) else fix(t.set-kid(i, c), i)

fun del-max(t : btree<k>) : div (btree<k>, k)
  val n = t.nkeys
  if t.is-leaf then
    val x = t.key-at(n - 1.int32)
    (t.rem-at(n - 1.int32, 0.int32), x)
  else
    val c = t.kid-at(n)
    val t0 = t.clear-kid(n)
    val (c1, m) = del-max(c)
    (refill(t0, n, c1), m)

fun del(t : btree<k>, ^key : k, ^?cmp : (k,k) -> <div|e> order) : <div|e> btree<k>
  val i = find(t, key)
  if t.is-leaf then (if i >= 0.int32 then t.rem-at(i, 0.int32) else t)
  elif i >= 0.int32 then
    val c = t.kid-at(i)
    val t0 = t.clear-kid(i)
    val (c1, pred) = del-max(c)
    refill(t0.set-key(i, pred), i, c1)
  else
    val j = -1.int32 - i
    val c = t.kid-at(j)
    val t0 = t.clear-kid(j)
    refill(t0, j, del(c, key))

pub fun remove(t : btree<k>, ^key : k, ^?cmp : (k,k) -> <div|e> order) : <div|e> btree<k>
  match del(t, key)
    Node([], [c]) -> c
    t1 -> t1

pub fun is-empty(^t : btree<k>) : bool
  t.nkeys == 0.int32

pub fun size(^t : btree<k>) : div int
  val n = t.nkeys
  if t.is-leaf then n.int else size-kids(t, 0.int32, n, n.int)

fun size-kids(^t : btree<k>, i : int32, n : int32, acc : int) : div int
  if i > n then acc else size-kids(t, i + 1.int32, n, acc + t.kid-at(i).size)

// In-order fold that borrows the tree.
pub fun bfold(^t : btree<k>, acc : a, ^f : (a, k) -> <div|e> a) : <div|e> a
  bfold-go(t, 0.int32, acc, f)

// Keys `i` to the last of `t`, and in an inner node the children from `i` on.
// A leaf's keys are one loop (`fold-keys`) that tests neither the constructor nor the length again.
fun bfold-go(^t : btree<k>, i : int32, acc : a, ^f : (a, k) -> <div|e> a) : <div|e> a
  val n = t.nkeys
  if t.is-leaf then fold-keys(t, i, n, acc, f) else
    val acc1 = bfold-go(t.kid-at(i), 0.int32, acc, f)
    if i >= n then acc1 else bfold-go(t, i + 1.int32, f(acc1, t.key-at(i)), f)

fun fold-keys(^t : btree<k>, i : int32, n : int32, acc : a, ^f : (a, k) -> <div|e> a) : <div|e> a
  if i >= n then acc else fold-keys(t, i + 1.int32, n, f(acc, t.key-at(i)), f)

// In-order fold that owns the tree: a unique child is taken out of its node, so it is freed as soon as it is folded.
pub fun ofold(t : btree<k>, acc : a, f : (a, k) -> <div|e> a) : <div|e> a
  // The count is bound first: Parc drops an owned `t` before a borrowing call that also takes `t.nkeys` (koka-lang/koka#1034).
  val n = t.nkeys
  if t.is-leaf then fold-keys(t, 0.int32, n, acc, f) else ofold-node(t, 0.int32, n, acc, f)

fun ofold-node(t : btree<k>, i : int32, n : int32, acc : a, f : (a, k) -> <div|e> a) : <div|e> a
  val c = t.kid-at(i)
  val t0 = t.clear-kid(i)
  val acc1 = c.ofold(acc, f)
  if i >= n then acc1 else ofold-node(t0, i + 1.int32, n, f(acc1, t0.key-at(i)), f)

pub fun key-list(^t : btree<k>) : div list<k>
  keys-acc(t, [])

fun keys-acc(^t : btree<k>, acc : list<k>) : div list<k>
  val n = t.nkeys
  if t.is-leaf then keys-from(t, n - 1.int32, acc) else keys-node(t, n, acc)

fun keys-from(^t : btree<k>, i : int32, acc : list<k>) : div list<k>
  if i < 0.int32 then acc else keys-from(t, i - 1.int32, Cons(t.key-at(i), acc))

fun keys-node(^t : btree<k>, i : int32, acc : list<k>) : div list<k>
  val acc1 = t.kid-at(i).keys-acc(acc)
  if i == 0.int32 then acc1 else keys-node(t, i - 1.int32, Cons(t.key-at(i - 1.int32), acc1))

// The most keys a tree of height `h` holds.
fun cap(h : int) : div int
  if h <= 0 then max-keys.int else (max-keys.int + 1) * (cap((h - 1)) + 1) - 1

fun height-for(n : int, h : int) : div int
  if cap(h) >= n then h else height-for(n, (h + 1))

// A tree of the first `n` keys of the ascending list `xs`, with all leaves at the same depth and the keys spread evenly.
pub fun from-sorted(xs : list<k>, n : int) : div btree<k>
  if n <= 0 then bt-empty() else build(height-for(n, 0), n, xs).fst

fun build(h : int, n : int, xs : list<k>) : div (btree<k>, list<k>)
  if h == 0 then take-keys(leaf0(), n, xs)
  else
    val sub = cap(h - 1) + 1
    val c = max(2, (n + sub) / sub)
    val m = n - (c - 1)
    build-kids((h - 1), c, m / c, m % c, 0, node0(), xs)

fun take-keys(t : btree<k>, n : int, xs : list<k>) : div (btree<k>, list<k>)
  if n <= 0 then (t, xs)
  else match xs
    Cons(x, rest) -> take-keys(t.keys.push(x), (n - 1), rest)
    Nil -> (t, Nil)

fun build-kids(h : int, c : int, base : int, extra : int, j : int, t : btree<k>, xs : list<k>) : div (btree<k>, list<k>)
  val (kid, rest) = build(h, base + (if j < extra then 1 else 0), xs)
  val t1 = t.push-kid(kid)
  if j >= c - 1 then (t1, rest)
  else match rest
    Cons(x, rest1) -> build-kids(h, c, base, extra, (j + 1), t1.keys.push(x), rest1)
    Nil -> (t1, Nil)
fun merge-union(xs : list<k>, ys : list<k>, ^?cmp : (k,k) -> <div|e> order) : <div|e> list<k>
  match xs
    Nil -> ys
    Cons(x, xx) -> match ys
      Nil -> xs
      Cons(y, yy) -> match cmp(x, y)
        Lt -> Cons(x, merge-union(xx, ys))
        Gt -> Cons(y, merge-union(xs, yy))
        Eq -> Cons(x, merge-union(xx, yy))

fun merge-inter(xs : list<k>, ys : list<k>, ^?cmp : (k,k) -> <div|e> order) : <div|e> list<k>
  match xs
    Nil -> Nil
    Cons(x, xx) -> match ys
      Nil -> Nil
      Cons(y, yy) -> match cmp(x, y)
        Lt -> merge-inter(xx, ys)
        Gt -> merge-inter(xs, yy)
        Eq -> Cons(x, merge-inter(xx, yy))

fun merge-diff(xs : list<k>, ys : list<k>, ^?cmp : (k,k) -> <div|e> order) : <div|e> list<k>
  match xs
    Nil -> Nil
    Cons(x, xx) -> match ys
      Nil -> xs
      Cons(y, yy) -> match cmp(x, y)
        Lt -> Cons(x, merge-diff(xx, ys))
        Gt -> merge-diff(xs, yy)
        Eq -> merge-diff(xx, yy)

// ----------------------------------------------------------------------------
// Set operations
//
// Sets of similar size are merged key by key, walking both trees in order, straight into a tree built along its right edge (as Rust's BTreeSet does).
// When one tree has about 32 times fewer keys (`much-smaller`), the operation instead visits only the small tree's keys:
// union inserts each into the large tree, and a difference from the large tree removes each, which costs `O(m log n)` instead of `O(n + m)`.
// Intersection, and a difference from the small tree, look each key up starting from the smallest node of the large tree that covers the key range of the key's node (`filter-go`),
// so the keys of one node share the path down to it.
// The height is a stand-in for the size, which the tree does not store; it only chooses between two correct methods.
// ----------------------------------------------------------------------------

fun height(^t : btree<k>) : div int
  match t
    Node(kids = [c, ..]) -> c.height + 1
    _ -> 0

// The product of the fan-outs on the leftmost path: the tree's size within a factor of the nodes' fill, in one step per level.
fun spine-size(^t : btree<k>) : div int
  match t
    Node(kids = [c, ..]) -> (t.nkeys.int + 1) * c.spine-size
    _ -> t.nkeys.int

// Does `a` have about 32 times fewer keys than `b`?
fun much-smaller(^a : btree<k>, ^b : btree<k>) : div bool
  a.spine-size * 32 <= b.spine-size

// The smallest subtree of `t` that holds every key of `t` above `lo` (if `has-lo`) and below `hi` (if `has-hi`); keys `0` to `j - 1` of `t` are not above `lo`.
fun narrow(^t : btree<k>, ^lo : k, ^hi : k, has-lo : bool, has-hi : bool, j : int32, ^?cmp : (k,k) -> <div|e> order) : <div|e> btree<k>
  if t.is-leaf then t
  else
    val n = t.nkeys
    if has-lo && j < n && cmp(t.keys.at-unsafe(j), lo) != Gt then narrow(t, lo, hi, has-lo, has-hi, j + 1.int32)
    elif j < n && (!has-hi || cmp(t.keys.at-unsafe(j), hi) == Lt) then t
    else narrow(t.kid-at(j), lo, hi, has-lo, has-hi, 0.int32)

// The keys of `s` for which membership in `t` equals `want`, ascending, in front of `acc`, where every key of `s` is above `lo` (if `has-lo`) and below `hi` (if `has-hi`).
// With `i < 0`, `t` is first narrowed to the bounds; otherwise it is narrowed already, and children `0` to `i` of `s` and the keys between them are still to be visited, last first.
// One self-recursive function, so that a specialization on `?cmp` covers it.
fun filter-go(^s : btree<k>, ^t : btree<k>, ^lo : k, ^hi : k, has-lo : bool, has-hi : bool, i : int32, want : bool, acc : list<k>, ^?cmp : (k,k) -> <div|e> order) : <div|e> list<k>
  if i < 0.int32 then
    val t1 = narrow(t, lo, hi, has-lo, has-hi, 0.int32)
    val m = s.nkeys
    if s.is-leaf then filter-keys(s, m - 1.int32, t1, want, acc) else filter-go(s, t1, lo, hi, has-lo, has-hi, m, want, acc)
  else
    val m = s.nkeys
    val l = if i > 0.int32 then s.key-at(i - 1.int32) else lo
    val h = if i < m then s.key-at(i) else hi
    val acc1 = filter-go(s.kid-at(i), t, l, h, i > 0.int32 || has-lo, i < m || has-hi, -1.int32, want, acc)
    if i == 0.int32 then acc1
    else filter-go(s, t, lo, hi, has-lo, has-hi, i - 1.int32, want, if t.member(l) == want then Cons(l, acc1) else acc1)

fun filter-keys(^t : btree<k>, i : int32, ^t2 : btree<k>, want : bool, acc : list<k>, ^?cmp : (k,k) -> <div|e> order) : <div|e> list<k>
  if i < 0.int32 then acc
  else
    val x = t.key-at(i)
    filter-keys(t, i - 1.int32, t2, want, if t2.member(x) == want then Cons(x, acc) else acc)

// The keys of `s` whose membership in `t` equals `want`, ascending.
fun filter-small(^s : btree<k>, ^t : btree<k>, want : bool, ^?cmp : (k,k) -> <div|e> order) : <div|e> list<k>
  val m = s.min-key
  filter-go(s, t, m, m, False, False, -1.int32, want, [])

fun from-list(xs : list<k>) : div btree<k>
  from-sorted(xs, xs.length)

// `acc` with keys `i` to the last of `t` inserted (`add`) or removed, and in an inner node the children from `i` on.
// One self-recursive function, so that a specialization on `?cmp` covers it.
fun update-go(^t : btree<k>, i : int32, acc : btree<k>, add : bool, ^?cmp : (k,k) -> <div|e> order) : <div|e> btree<k>
  val n = t.nkeys
  val acc1 = if t.is-leaf then acc else update-go(t.kid-at(i), 0.int32, acc, add)
  if i >= n then acc1
  else
    val x = t.key-at(i)
    update-go(t, i + 1.int32, if add then acc1.insert(x) else acc1.remove(x), add)

fun update-all(^t : btree<k>, acc : btree<k>, add : bool, ^?cmp : (k,k) -> <div|e> order) : <div|e> btree<k>
  update-go(t, 0.int32, acc, add)

pub fun union(t1 : btree<k>, t2 : btree<k>, ^?cmp : (k,k) -> <div|e> order) : <div|e> btree<k>
  if much-smaller(t1, t2) then update-all(t1, t2, True)
  elif much-smaller(t2, t1) then update-all(t2, t1, True)
  else match first(t1, Done)
    At(u1, i1, n1, v1) -> match first(t2, Done)
      At(u2, i2, n2, v2) -> finish(union-walk(u1, i1, n1, v1, u2, i2, n2, v2, spine0()))
      _ -> finish(emit-rest(At(u1, i1, n1, v1), spine0()))
    _ -> t2

pub fun intersection(t1 : btree<k>, t2 : btree<k>, ^?cmp : (k,k) -> <div|e> order) : <div|e> btree<k>
  if much-smaller(t1, t2) then from-list(filter-small(t1, t2, True))
  elif much-smaller(t2, t1) then from-list(filter-small(t2, t1, True))
  else match first(t1, Done)
    At(u1, i1, n1, v1) -> match first(t2, Done)
      At(u2, i2, n2, v2) -> finish(inter-walk(u1, i1, n1, v1, u2, i2, n2, v2, spine0()))
      _ -> leaf0()
    _ -> leaf0()

pub fun difference(t1 : btree<k>, t2 : btree<k>, ^?cmp : (k,k) -> <div|e> order) : <div|e> btree<k>
  if much-smaller(t1, t2) then from-list(filter-small(t1, t2, False))
  elif much-smaller(t2, t1) then update-all(t2, t1, False)
  else match first(t1, Done)
    At(u1, i1, n1, v1) -> match first(t2, Done)
      At(u2, i2, n2, v2) -> finish(diff-walk(u1, i1, n1, v1, u2, i2, n2, v2, spine0()))
      _ -> finish(emit-rest(At(u1, i1, n1, v1), spine0()))
    _ -> leaf0()

// ----------------------------------------------------------------------------
// Subset
//
// The smallest and largest keys come first, as in Rust: each is a few steps down a B-tree, and either settles most sets that are not subsets.
// When `t1` is much smaller, each node of `t1` is checked against the smallest node of `t2` that holds every key of `t2` in the node's key range (`narrow`),
// and each of its keys is looked up from there, so the keys of one node share the path down to it and nothing is allocated.
// Plain lookups from the narrowed node beat merging a node's keys into `t2` in one walk: the merge makes 26% fewer comparisons but costs twice the time per comparison
// (measured on 1000 keys against 100000, typed backend: 31.4 us merged, 15.1 us looked up).
// Otherwise both trees are walked in order with a cursor each, one key at a time, as the next key of `t2` is usually close.
// ----------------------------------------------------------------------------

fun min-key(^t : btree<k>) : div k
  match t
    Node(kids = [c, ..]) -> c.min-key
    _ -> t.key-at(0.int32)

fun max-key(^t : btree<k>) : div k
  val n = t.nkeys
  if t.is-leaf then t.key-at(n - 1.int32) else t.kid-at(n).max-key

// Is every key of `s` in `t`, where every key of `s` is above `lo` (if `has-lo`) and below `hi` (if `has-hi`)?
// With `i < 0`, `t` is first narrowed to the bounds; otherwise it is narrowed already, and children `i` to the last of `s` and the keys between them are still to be checked.
// One self-recursive function, so that a specialization on `?cmp` covers it.
fun narrow-subset(^s : btree<k>, ^t : btree<k>, ^lo : k, ^hi : k, has-lo : bool, has-hi : bool, i : int32, ^?cmp : (k,k) -> <div|e> order) : <div|e> bool
  if i < 0.int32 then
    val t1 = narrow(t, lo, hi, has-lo, has-hi, 0.int32)
    if s.is-leaf then keys-member(s, 0.int32, t1) else narrow-subset(s, t1, lo, hi, has-lo, has-hi, 0.int32)
  else
    val m = s.nkeys
    val l = if i > 0.int32 then s.key-at(i - 1.int32) else lo
    val h = if i < m then s.key-at(i) else hi
    narrow-subset(s.kid-at(i), t, l, h, i > 0.int32 || has-lo, i < m || has-hi, -1.int32) &&
      (i >= m || (t.member(h) && narrow-subset(s, t, lo, hi, has-lo, has-hi, i + 1.int32)))

// Are keys `i` to the last of `s` in `t`?
fun keys-member(^s : btree<k>, i : int32, ^t : btree<k>, ^?cmp : (k,k) -> <div|e> order) : <div|e> bool
  i >= s.nkeys || (t.member(s.key-at(i)) && keys-member(s, i + 1.int32, t))

// An in-order position: key `i` of node `t` is next, and `up` continues after it.
// In an inner node, the children before key `i` have been visited.
type cursor<k>
  Done
  At(t : btree<k>, i : int32, n : int32, up : cursor<k>)

// The position of the smallest key of `t`, continuing with `up`.
fun first(t : btree<k>, up : cursor<k>) : div cursor<k>
  val n = t.nkeys
  if n == 0.int32 then up
  elif t.is-leaf then At(t, 0.int32, n, up)
  else first(t.kid-at(0.int32), At(t, 0.int32, n, up))

// Out of line: inlined into `subset-walk`, its read of a child and the move of `t` into a cursor fail the typed backend's linearity check, which rejects a duplicated slot read passed to a join point that consumes the slot's owner.
noinline fun next(c : cursor<k>) : div cursor<k>
  match c
    At(t, i, n, up) ->
      if t.is-leaf then (if i + 1.int32 < n then At(t, i + 1.int32, n, up) else up)
      else first(t.kid-at(i + 1.int32), if i + 1.int32 < n then At(t, i + 1.int32, n, up) else up)
    _ -> Done

// ----------------------------------------------------------------------------
// Building a tree from an ascending stream of keys
//
// The tree under construction is its right edge, one partly filled node per level, leaf first.
// A key goes into the leaf; a full leaf goes up as the next child of the level above, with the key as its separator, and a fresh leaf takes its place.
// A node above the leaves has as many children as keys: its last child is the node one level down.
// Every node off the right edge is therefore full, and at the end a right-edge node below the minimum takes keys from its full left sibling.
// ----------------------------------------------------------------------------

type spine<k>
  Top
  Lvl(t : btree<k>, up : spine<k>)

fun spine0() : spine<k>
  Lvl(leaf0(), Top)

fun emit(sp : spine<k>, x : k) : div spine<k>
  match sp
    Lvl(t, up) -> if t.nkeys < max-keys then Lvl(t.keys.push(x), up) else Lvl(leaf0(), push-up(up, t, x))
    Top -> Top  // not reached: a spine has a leaf level

// Adds the finished child `c` and then the separator `x` to the level `sp`.
fun push-up(sp : spine<k>, c : btree<k>, x : k) : div spine<k>
  match sp
    Lvl(t, up) -> if t.nkeys < max-keys then Lvl(t.push-kid(c).keys.push(x), up) else Lvl(node0(), push-up(up, t.push-kid(c), x))
    Top -> Lvl(node0().push-kid(c).keys.push(x), Top)

fun finish(sp : spine<k>) : div btree<k>
  match sp
    Lvl(t, up) -> fix-right(collapse(close(up, t)))
    Top -> leaf0()

fun close(sp : spine<k>, c : btree<k>) : div btree<k>
  match sp
    Lvl(t, up) -> close(up, t.push-kid(c))
    Top -> c

// A root without keys is replaced by its only child.
fun collapse(t : btree<k>) : div btree<k>
  if !t.is-leaf && t.nkeys == 0.int32 then collapse(t.kid-at(0.int32)) else t

// Fills the right edge up to the minimum, from the root down, so that a node's left sibling is full when it is fixed.
fun fix-right(t : btree<k>) : div btree<k>
  if t.is-leaf then t
  else
    val n = t.nkeys
    val t1 = steal(t, n, min-keys - t.kid-at(n).nkeys)
    val c = t1.kid-at(n)
    t1.clear-kid(n).set-kid(n, fix-right(c))

fun steal(t : btree<k>, n : int32, cnt : int32) : div btree<k>
  if cnt <= 0.int32 then t else steal(rotate-right(t, n), n, cnt - 1.int32)

// The keys of a cursor and those after it, emitted in order.
fun emit-rest(c : cursor<k>, sp : spine<k>) : div spine<k>
  match c
    At(t, i, _, _) -> emit-rest(c.next, sp.emit(t.key-at(i)))
    _ -> sp

// The merge walks of `union`, `intersection` and `difference`, with each tree's position unpacked as in `subset-walk`.
// Stepping a cursor cell for every key took 41% of an intersection; unpacked, the intersection of two 100000-key int sets went from 847 to 698 us (typed backend, shared inputs).
fun union-walk(t1 : btree<k>, i1 : int32, n1 : int32, up1 : cursor<k>, t2 : btree<k>, i2 : int32, n2 : int32, up2 : cursor<k>, sp : spine<k>, ^?cmp : (k,k) -> <div|e> order) : <div|e> spine<k>
  val x = t1.key-at(i1)
  val y = t2.key-at(i2)
  match cmp(x, y)
    Lt ->
      val sp1 = sp.emit(x)
      if t1.is-leaf && i1 + 1.int32 < n1 then union-walk(t1, i1 + 1.int32, n1, up1, t2, i2, n2, up2, sp1)
      else match next(At(t1, i1, n1, up1))
        At(u1, j1, m1, v1) -> union-walk(u1, j1, m1, v1, t2, i2, n2, up2, sp1)
        _ -> emit-rest(At(t2, i2, n2, up2), sp1)
    Gt ->
      val sp1 = sp.emit(y)
      if t2.is-leaf && i2 + 1.int32 < n2 then union-walk(t1, i1, n1, up1, t2, i2 + 1.int32, n2, up2, sp1)
      else match next(At(t2, i2, n2, up2))
        At(u2, j2, m2, v2) -> union-walk(t1, i1, n1, up1, u2, j2, m2, v2, sp1)
        _ -> emit-rest(At(t1, i1, n1, up1), sp1)
    Eq ->
      val sp1 = sp.emit(x)
      if t1.is-leaf && i1 + 1.int32 < n1 && t2.is-leaf && i2 + 1.int32 < n2 then union-walk(t1, i1 + 1.int32, n1, up1, t2, i2 + 1.int32, n2, up2, sp1)
      else match next(At(t1, i1, n1, up1))
        At(u1, j1, m1, v1) -> match next(At(t2, i2, n2, up2))
          At(u2, j2, m2, v2) -> union-walk(u1, j1, m1, v1, u2, j2, m2, v2, sp1)
          _ -> emit-rest(At(u1, j1, m1, v1), sp1)
        _ -> emit-rest(next(At(t2, i2, n2, up2)), sp1)

fun inter-walk(t1 : btree<k>, i1 : int32, n1 : int32, up1 : cursor<k>, t2 : btree<k>, i2 : int32, n2 : int32, up2 : cursor<k>, sp : spine<k>, ^?cmp : (k,k) -> <div|e> order) : <div|e> spine<k>
  val x = t1.key-at(i1)
  match cmp(x, t2.key-at(i2))
    Lt ->
      if t1.is-leaf && i1 + 1.int32 < n1 then inter-walk(t1, i1 + 1.int32, n1, up1, t2, i2, n2, up2, sp)
      else match next(At(t1, i1, n1, up1))
        At(u1, j1, m1, v1) -> inter-walk(u1, j1, m1, v1, t2, i2, n2, up2, sp)
        _ -> sp
    Gt ->
      if t2.is-leaf && i2 + 1.int32 < n2 then inter-walk(t1, i1, n1, up1, t2, i2 + 1.int32, n2, up2, sp)
      else match next(At(t2, i2, n2, up2))
        At(u2, j2, m2, v2) -> inter-walk(t1, i1, n1, up1, u2, j2, m2, v2, sp)
        _ -> sp
    Eq ->
      val sp1 = sp.emit(x)
      if t1.is-leaf && i1 + 1.int32 < n1 && t2.is-leaf && i2 + 1.int32 < n2 then inter-walk(t1, i1 + 1.int32, n1, up1, t2, i2 + 1.int32, n2, up2, sp1)
      else match next(At(t1, i1, n1, up1))
        At(u1, j1, m1, v1) -> match next(At(t2, i2, n2, up2))
          At(u2, j2, m2, v2) -> inter-walk(u1, j1, m1, v1, u2, j2, m2, v2, sp1)
          _ -> sp1
        _ -> sp1

fun diff-walk(t1 : btree<k>, i1 : int32, n1 : int32, up1 : cursor<k>, t2 : btree<k>, i2 : int32, n2 : int32, up2 : cursor<k>, sp : spine<k>, ^?cmp : (k,k) -> <div|e> order) : <div|e> spine<k>
  val x = t1.key-at(i1)
  match cmp(x, t2.key-at(i2))
    Lt ->
      val sp1 = sp.emit(x)
      if t1.is-leaf && i1 + 1.int32 < n1 then diff-walk(t1, i1 + 1.int32, n1, up1, t2, i2, n2, up2, sp1)
      else match next(At(t1, i1, n1, up1))
        At(u1, j1, m1, v1) -> diff-walk(u1, j1, m1, v1, t2, i2, n2, up2, sp1)
        _ -> sp1
    Gt ->
      if t2.is-leaf && i2 + 1.int32 < n2 then diff-walk(t1, i1, n1, up1, t2, i2 + 1.int32, n2, up2, sp)
      else match next(At(t2, i2, n2, up2))
        At(u2, j2, m2, v2) -> diff-walk(t1, i1, n1, up1, u2, j2, m2, v2, sp)
        _ -> emit-rest(At(t1, i1, n1, up1), sp)
    Eq ->
      if t1.is-leaf && i1 + 1.int32 < n1 && t2.is-leaf && i2 + 1.int32 < n2 then diff-walk(t1, i1 + 1.int32, n1, up1, t2, i2 + 1.int32, n2, up2, sp)
      else match next(At(t1, i1, n1, up1))
        At(u1, j1, m1, v1) -> match next(At(t2, i2, n2, up2))
          At(u2, j2, m2, v2) -> diff-walk(u1, j1, m1, v1, u2, j2, m2, v2, sp)
          _ -> emit-rest(At(u1, j1, m1, v1), sp)
        _ -> sp

// The merge walk of `is-subset-of`, with each tree's position unpacked as key `i` of the `n` keys of node `t` below the positions `up`.
// Within a leaf a step is an index increment; a cursor is built only to leave the leaf.
fun subset-walk(t1 : btree<k>, i1 : int32, n1 : int32, up1 : cursor<k>, t2 : btree<k>, i2 : int32, n2 : int32, up2 : cursor<k>, ^?cmp : (k,k) -> <div|e> order) : <div|e> bool
  match cmp(t1.key-at(i1), t2.key-at(i2))
    Lt -> False
    Gt ->
      if t2.is-leaf && i2 + 1.int32 < n2 then subset-walk(t1, i1, n1, up1, t2, i2 + 1.int32, n2, up2)
      else match next(At(t2, i2, n2, up2))
        At(u2, j2, m2, v2) -> subset-walk(t1, i1, n1, up1, u2, j2, m2, v2)
        _ -> False
    Eq ->
      if t1.is-leaf && i1 + 1.int32 < n1 && t2.is-leaf && i2 + 1.int32 < n2 then subset-walk(t1, i1 + 1.int32, n1, up1, t2, i2 + 1.int32, n2, up2)
      else match next(At(t1, i1, n1, up1))
        At(u1, j1, m1, v1) -> match next(At(t2, i2, n2, up2))
          At(u2, j2, m2, v2) -> subset-walk(u1, j1, m1, v1, u2, j2, m2, v2)
          _ -> False
        _ -> True

pub fun is-subset-of(^t1 : btree<k>, ^t2 : btree<k>, ^?cmp : (k,k) -> <div|e> order) : <div|e> bool
  if t1.is-empty then True
  elif t2.is-empty then False
  else
    val m1 = t1.min-key
    if cmp(m1, t2.min-key) == Lt then False
    elif cmp(t1.max-key, t2.max-key) == Gt then False
    elif !t2.member(m1) then False
    elif much-smaller(t1, t2) then narrow-subset(t1, t2, m1, m1, False, False, -1.int32)
    else match first(t1, Done)
      At(u1, i1, n1, v1) -> match first(t2, Done)
        At(u2, i2, n2, v2) -> subset-walk(u1, i1, n1, v1, u2, i2, n2, v2)
        _ -> False
      _ -> True

// The tree's B-tree invariants: ascending keys, all leaves at one depth, and node sizes within bounds below the root.
pub fun is-valid(^t : btree<k>, ^?cmp : (k,k) -> <div|e> order) : <div|e> bool
  val ks = t.key-list
  ascending(ks) && depth-ok(t, True).is-just

fun ascending(xs : list<k>, ^?cmp : (k,k) -> <div|e> order) : <div|e> bool
  match xs
    Cons(x, rest as Cons(y, _)) -> cmp(x, y) == Lt && ascending(rest)
    _ -> True

fun depth-ok(^t : btree<k>, root : bool) : div maybe<int>
  val n = t.nkeys
  if t.is-leaf then (if n <= max-keys && (root || n >= min-keys) then Just(0) else Nothing)
  elif n > max-keys || n < (if root then 1.int32 else min-keys) then Nothing
  else match depths(t, 0.int32, n, Nothing)
    Just(d) -> Just(d + 1)
    Nothing -> Nothing

fun depths(^t : btree<k>, i : int32, n : int32, d : maybe<int>) : div maybe<int>
  if i > n then d
  else match t.kid-at(i).depth-ok(False)
    Nothing -> Nothing
    Just(e) -> match d
      Just(d0) | d0 != e -> Nothing
      _ -> depths(t, i + 1.int32, n, Just(e))
