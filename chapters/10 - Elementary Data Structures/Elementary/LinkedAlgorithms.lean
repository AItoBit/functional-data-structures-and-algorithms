import Elementary.LinkedLists
import Init.Data.BitVec.Lemmas

namespace CLRS.Elementary.Linked

/-- Sentinel search performs one equality test per visited address. The
    sentinel's key is temporarily set to the target key at the call site. -/
def searchSentinel {α : Type*} [DecidableEq α] (K : Addr → α) (N : Links)
    (tail : Addr) (k : α) : Nat → Addr → Addr × Nat
  | 0, _ => (tail, 0)
  | fuel + 1, p =>
    if K p = k then (p, 1)
    else let r := searchSentinel K N tail k fuel (N p); (r.1, r.2 + 1)

theorem sentinel_correct {α : Type*} [DecidableEq α] (K : Addr → α) (N : Links)
    (tail : Addr) (k : α) (xs : List Addr) (hc : Chain N tail xs)
    (fresh : tail ∉ xs) :
    searchSentinel (write K tail k) N tail k (xs.length + 1) (first tail xs) =
      let r := firstMatch K tail k xs
      (r.1, r.2 + if r.1 = tail then 1 else 0) := by
  induction xs with
  | nil => simp [searchSentinel, firstMatch, first]
  | cons x xs ih =>
    have hne : x ≠ tail := by
      intro hx
      apply fresh
      simp [hx]
    have ht : tail ∉ xs := fun h => fresh (by simp [h])
    simp only [Chain] at hc
    change searchSentinel (write K tail k) N tail k (xs.length + 1 + 1) x = _
    rw [searchSentinel, write_other _ _ _ _ hne]
    simp only [firstMatch]
    by_cases h : K x = k
    · simp [h, hne]
    · rw [if_neg h, if_neg h, hc.1, ih hc.2 ht]
      simp only [Prod.mk.injEq, true_and]
      omega

/-- Reverse a path by rewiring a next field and advancing the three
    registers. The call is a tail call. The extra live state is the previous,
    current, and saved next address, plus the totality counter. -/
def reverseLoop : Nat → Links → Addr → Addr → Links × Addr
  | 0, N, _, p => (N, p)
  | steps + 1, N, x, p =>
    let q := N x
    reverseLoop steps (write N x p) q x

theorem reverse_loop (N : Links) (xs acc : List Addr)
    (hxs : Chain N 0 xs) (ha : Chain N 0 acc) (hd : (xs ++ acc).Nodup) :
    let r := reverseLoop xs.length N (first 0 xs) (first 0 acc)
    r.2 = first 0 (xs.reverse ++ acc) ∧ Chain r.1 0 (xs.reverse ++ acc) := by
  induction xs generalizing N acc with
  | nil => simpa [reverseLoop] using ha
  | cons x xs ih =>
    have hnd : (x :: (xs ++ acc)).Nodup := by simpa using hd
    have hx : x ∉ xs ++ acc := (List.nodup_cons.mp hnd).1
    have hx1 : x ∉ xs := fun hm => hx (List.mem_append_left _ hm)
    have hx2 : x ∉ acc := fun hm => hx (List.mem_append_right _ hm)
    have hs : Chain (write N x (first 0 acc)) 0 xs :=
      (chain_congr (fun i hi => (write_other N x i (first 0 acc)
        (fun e => hx1 (e ▸ hi))).symm)).mp hxs.2
    have hc : Chain (write N x (first 0 acc)) 0 (x :: acc) := push_chain N 0 x acc ha hx2
    have hnd' : (xs ++ x :: acc).Nodup :=
      (List.perm_cons_append_cons x (List.Perm.refl (xs ++ acc))).nodup_iff.mp hnd
    simpa [reverseLoop, first, hxs.1, List.reverse_cons, List.append_assoc] using
      ih (write N x (first 0 acc)) (x :: acc) hs hc hnd'

theorem reverse_correct (N : Links) (xs : List Addr)
    (hc : Chain N 0 xs) (hn : xs.Nodup) :
    let r := reverseLoop xs.length N (first 0 xs) 0
    r.2 = first 0 xs.reverse ∧ Chain r.1 0 xs.reverse := by
  simpa [first] using reverse_loop N xs [] hc (by trivial) (by simpa using hn)

/-- Metered tail loop. Each iteration performs one pointer write. -/
def reverseMeter : Nat → Links → Addr → Addr → Nat → (Links × Addr) × Nat
  | 0, N, _, p, count => ((N, p), count)
  | n + 1, N, x, p, count => reverseMeter n (write N x p) (N x) x (count + 1)

theorem reverse_meter (n : Nat) (N : Links) (x p count : Nat) :
    reverseMeter n N x p count = (reverseLoop n N x p, count + n) := by
  induction n generalizing N x p count with
  | zero => rfl
  | succ n ih =>
    simp only [reverseMeter, reverseLoop, ih]
    congr 1
    omega

/-- An XOR node occupies one pointer field. Traversal carries the address
    from which it entered the current node. -/
abbrev XorHeap (w : Nat) := BitVec w → BitVec w

def other {w : Nat} (M : XorHeap w) (prior x : BitVec w) : BitVec w :=
  M x ^^^ prior

theorem other_of_pair {w : Nat} (M : XorHeap w) (p x q : BitVec w)
    (h : M x = p ^^^ q) : other M p x = q := by
  rw [other, h, BitVec.xor_comm p q, BitVec.xor_assoc]
  simp

/-- Replace one of the two encoded edges at a node. -/
def replaceNeighbor {w : Nat} (M : XorHeap w) (x old new : BitVec w) : XorHeap w :=
  fun i => if i = x then M x ^^^ old ^^^ new else M i

theorem replace_neighbor {w : Nat} (M : XorHeap w) (p x q r : BitVec w)
    (h : M x = p ^^^ q) : replaceNeighbor M x q r x = p ^^^ r := by
  have hc : (p ^^^ q) ^^^ q = p := by simp [BitVec.xor_assoc]
  simp [replaceNeighbor, h, hc]

def xorInsert {w : Nat} (M : XorHeap w) (p x q : BitVec w) : XorHeap w :=
  let M' := if p = 0 then M else replaceNeighbor M p q x
  let M'' := if q = 0 then M' else replaceNeighbor M' q p x
  fun i => if i = x then p ^^^ q else M'' i

def xorDelete {w : Nat} (M : XorHeap w) (p x : BitVec w) : XorHeap w :=
  let q := other M p x
  let M' := if p = 0 then M else replaceNeighbor M p x q
  if q = 0 then M' else replaceNeighbor M' q x p

def xorWalk {w : Nat} (M : XorHeap w) : Nat → BitVec w → BitVec w → List (BitVec w)
  | 0, _, _ => []
  | n + 1, p, x =>
    if x = 0 then [] else x :: xorWalk M n x (other M p x)

def XorChain {w : Nat} (M : XorHeap w) (p q : BitVec w) : List (BitVec w) → Prop
  | [] => True
  | x :: xs => M x = p ^^^ xs.headD q ∧ XorChain M x q xs

theorem xorWalk_correct {w : Nat} (M : XorHeap w) (p : BitVec w) (xs : List (BitVec w))
    (valid : XorChain M p 0 xs) (nonzero : 0 ∉ xs) :
    xorWalk M xs.length p (xs.headD 0) = xs := by
  induction xs generalizing p with
  | nil => simp [xorWalk]
  | cons x xs ih =>
    have hx : x ≠ 0 := by
      intro h
      apply nonzero
      simp [h]
    have ht : 0 ∉ xs := fun h => nonzero (List.mem_cons_of_mem _ h)
    simp only [XorChain] at valid
    simp only [List.length_cons, List.headD_cons, xorWalk, hx, if_false,
      other_of_pair M p x (xs.headD 0) valid.1, ih x valid.2 ht]

/-- Swapping the two endpoint registers reverses the traversal direction. -/
def xorReverse {w : Nat} (ends : BitVec w × BitVec w) : BitVec w × BitVec w :=
  ends.swap

end CLRS.Elementary.Linked
