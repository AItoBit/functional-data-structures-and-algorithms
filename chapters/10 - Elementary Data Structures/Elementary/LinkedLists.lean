import Mathlib.Data.List.Basic

/-! # Pointer algorithms for linked lists
The heap is modeled extensionally. Costs count reads and writes of individual
fields and assume unit-cost access to an address. Zero is the null pointer. -/

namespace CLRS.Elementary.Linked

abbrev Addr := Nat
abbrev Links := Addr → Addr

def write {α : Type*} (M : Addr → α) (p : Addr) (v : α) : Addr → α :=
  fun i => if i = p then v else M i

@[simp] theorem write_self {α : Type*} (M : Addr → α) (p : Addr) (v : α) :
    write M p v p = v := by simp [write]

@[simp] theorem write_other {α : Type*} (M : Addr → α) (p i : Addr) (v : α)
    (h : i ≠ p) : write M p v i = M i := by simp [write, h]

def first (tail : Addr) (xs : List Addr) : Addr := xs.headD tail

/-- A trace names every address on a path, excluding its final endpoint. -/
def Chain (N : Links) (tail : Addr) : List Addr → Prop
  | [] => True
  | x :: xs => N x = first tail xs ∧ Chain N tail xs

theorem chain_congr {N M : Links} {tail : Addr} {xs : List Addr}
    (h : ∀ i ∈ xs, N i = M i) : Chain N tail xs ↔ Chain M tail xs := by
  induction xs with
  | nil => simp [Chain]
  | cons x xs ih =>
    simp only [Chain, h x (by simp)]
    rw [ih (fun i hi => h i (by simp [hi]))]

theorem chain_append (N : Links) (tail : Addr) (xs ys : List Addr) :
    Chain N tail (xs ++ ys) ↔ Chain N (first tail ys) xs ∧ Chain N tail ys := by
  induction xs with
  | nil => simp [Chain]
  | cons x xs ih =>
    cases xs with
    | nil => simp [Chain, first]
    | cons u us =>
      change (N x = u ∧ Chain N tail ((u :: us) ++ ys)) ↔
        (N x = u ∧ Chain N (first tail ys) (u :: us)) ∧ Chain N tail ys
      rw [ih, and_assoc]

/-- Search from the head, stopping at an endpoint or on the first equal key.
Fuel is a totality bound and the counter measures key comparisons. -/
def search {α : Type*} [DecidableEq α] (K : Addr → α) (N : Links)
    (tail : Addr) (k : α) : Nat → Addr → Addr × Nat
  | 0, _ => (tail, 0)
  | fuel + 1, p =>
    if p = tail then (tail, 0)
    else if K p = k then (p, 1)
    else
      let r := search K N tail k fuel (N p)
      (r.1, r.2 + 1)

def firstMatch {α : Type*} [DecidableEq α] (K : Addr → α) (tail : Addr) (k : α) :
    List Addr → Addr × Nat
  | [] => (tail, 0)
  | x :: xs =>
    if K x = k then (x, 1)
    else let r := firstMatch K tail k xs; (r.1, r.2 + 1)

theorem search_correct {α : Type*} [DecidableEq α] (K : Addr → α) (k : α)
    (N : Links) (tail : Addr) (xs : List Addr) (h : Chain N tail xs)
    (endNotMem : tail ∉ xs) (fuel : Nat) (enough : xs.length ≤ fuel) :
    search K N tail k fuel (first tail xs) = firstMatch K tail k xs := by
  induction xs generalizing fuel with
  | nil => cases fuel <;> simp [first, search, firstMatch]
  | cons x xs ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have hx : x ≠ tail := by
        intro he
        apply endNotMem
        simp [he]
      have ht : tail ∉ xs := fun hm => endNotMem (by simp [hm])
      simp only [Chain] at h
      simp only [first, List.headD_cons, search, hx, if_false, firstMatch]
      rw [h.1, ih h.2 ht fuel (by simpa using enough)]

theorem firstMatch_bound {α : Type*} [DecidableEq α] (K : Addr → α) (tail : Addr)
    (k : α) (xs : List Addr) : (firstMatch K tail k xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [firstMatch]
  | cons x xs ih =>
    simp only [firstMatch, List.length_cons]
    split <;> simp_all

theorem firstMatch_miss {α : Type*} [DecidableEq α] (K : Addr → α) (tail : Addr)
    (k : α) (xs : List Addr) (absent : ∀ p ∈ xs, K p ≠ k) :
    firstMatch K tail k xs = (tail, xs.length) := by
  induction xs with
  | nil => simp [firstMatch]
  | cons x xs ih =>
    simp [firstMatch, absent x (by simp), ih (fun p hp => absent p (by simp [hp]))]

structure Doubly where
  head : Addr
  next : Links
  prev : Links

def Doubly.insert (L : Doubly) (x : Addr) : Doubly :=
  { head := x
    next := write L.next x L.head
    prev := write (if L.head = 0 then L.prev else write L.prev L.head x) x 0 }

def Doubly.delete (L : Doubly) (x : Addr) : Doubly :=
  let p := L.prev x
  let q := L.next x
  { head := if p = 0 then q else L.head
    next := if p = 0 then L.next else write L.next p q
    prev := if q = 0 then L.prev else write L.prev q p }

def spliceInsert (N P : Links) (p x : Addr) : Links × Links :=
  let q := N p
  (write (write N p x) x q, write (write P q x) x p)

def spliceDelete (N P : Links) (x : Addr) : Links × Links :=
  (write N (P x) (N x), write P (N x) (P x))

theorem splice_insert (N P : Links) (p x : Addr) (hp : p ≠ x) (hq : N p ≠ x) :
    let (N', P') := spliceInsert N P p x
    N' p = x ∧ N' x = N p ∧ P' x = p ∧ P' (N p) = x := by
  simp [spliceInsert, hp, hq]

theorem splice_delete (N P : Links) (x : Addr) :
    let (N', P') := spliceDelete N P x
    N' (P x) = N x ∧ P' (N x) = P x := by
  simp [spliceDelete]

/-- Prepending to a singly linked list changes a single next field. -/
def push (N : Links) (head x : Addr) : Links × Addr := (write N x head, x)

def pop (N : Links) (head : Addr) : Option (Addr × Addr) :=
  if head = 0 then none else some (head, N head)

theorem push_chain (N : Links) (tail x : Addr) (xs : List Addr)
    (h : Chain N tail xs) (fresh : x ∉ xs) :
    Chain (push N (first tail xs) x).1 tail (x :: xs) := by
  refine ⟨by simp [push], ?_⟩
  apply (chain_congr (N := N) (M := write N x (first tail xs)) ?_).mp h
  intro i hi
  have hn : i ≠ x := fun he => fresh (he ▸ hi)
  simp [hn]

theorem pop_chain (N : Links) (x : Addr) (xs : List Addr) (hx : x ≠ 0)
    (valid : Chain N 0 (x :: xs)) :
    pop N x = some (x, first 0 xs) ∧ Chain N 0 xs := by
  exact ⟨by simp [pop, hx, valid.1], valid.2⟩

/-- Tail metadata permits enqueue without a scan. The empty representation
has head and last address zero. -/
structure Ends where
  head : Addr
  last : Addr
  next : Links

def Ends.enqueue (L : Ends) (x : Addr) : Ends :=
  { head := if L.head = 0 then x else L.head
    last := x
    next := write (if L.head = 0 then L.next else write L.next L.last x) x 0 }

def Ends.dequeue (L : Ends) : Option (Addr × Ends) := do
  let (x, q) ← pop L.next L.head
  return (x, { L with head := q, last := if q = 0 then 0 else L.last })

/-- Splice at a known predecessor. It needs two next-field reads and one write. -/
def unlinkAfter (N : Links) (p : Addr) : Links :=
  write N p (N (N p))

theorem unlink_after (N : Links) (p : Addr) :
    unlinkAfter N p p = N (N p) := by simp [unlinkAfter]

/-- Circular single-link insertion immediately after the tail/header. -/
def circularInsert (N : Links) (p x : Addr) : Links :=
  write (write N p x) x (N p)

theorem circular_insert (N : Links) (p x : Addr) (h : p ≠ x) :
    circularInsert N p x p = x ∧ circularInsert N p x x = N p := by
  simp [circularInsert, h]

/-- For disjoint circular lists with known tails, exchange their successor
fields. Their old heads can be read before either write. -/
def unionCircular (N : Links) (a b : Addr) : Links :=
  write (write N a (N b)) b (N a)

theorem union_circular (N : Links) (a b : Addr) (h : a ≠ b) :
    unionCircular N a b a = N b ∧ unionCircular N a b b = N a := by
  simp [unionCircular, h]

end CLRS.Elementary.Linked
