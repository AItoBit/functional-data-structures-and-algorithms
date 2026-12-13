import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Linear.RadixCounting
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold

namespace CLRS.Linear.Radix

def wordKey (w : String) : ℕ := w.toList.foldl (fun u c => 128*u+c.toNat) 0

def exerciseWords : List String :=
  ["COW","DOG","SEA","RUG","ROW","MOB","BOX","TAB","BAR","EAR","TAR","DIG","BIG","TEA","NOW","FOX"]

/-- Exercise 8.3-1. States after each of the three stable passes. -/
theorem word_passes :
    counted (by decide : 0 < 128) wordKey 1 exerciseWords =
      ["SEA","TEA","MOB","TAB","DOG","RUG","DIG","BIG","BAR","EAR","TAR","COW","ROW","NOW","BOX","FOX"] ∧
    counted (by decide : 0 < 128) wordKey 2 exerciseWords =
      ["TAB","BAR","EAR","TAR","SEA","TEA","DIG","BIG","MOB","DOG","COW","ROW","NOW","BOX","FOX","RUG"] ∧
    counted (by decide : 0 < 128) wordKey 3 exerciseWords =
      ["BAR","BIG","BOX","COW","DIG","DOG","EAR","FOX","MOB","NOW","ROW","RUG","SEA","TAB","TAR","TEA"] := by
  decide +kernel

theorem figure_passes :
    let xs := [329,457,657,839,436,720,355]
    counted (by decide : 0 < 10) id 1 xs = [720,355,436,457,657,329,839] ∧
    counted (by decide : 0 < 10) id 2 xs = [720,329,436,839,355,457,657] ∧
    counted (by decide : 0 < 10) id 3 xs = [329,355,436,457,657,720,839] := by
  decide +kernel

variable {α β : Type*} [LinearOrder β]

def PairStable (key : α → β) (xs ys : List α) : Prop :=
  ∀ a c, key a = key c → [a,c].Sublist xs → [a,c].Sublist ys

theorem insertion_stable (key : α → β) (xs : List α) :
    PairStable key xs (xs.insertionSort fun a c => key a ≤ key c) := by
  let R (a c : α) := key a ≤ key c
  haveI : IsTotal α R := ⟨fun a c => le_total (key a) (key c)⟩
  haveI : IsTrans α R := ⟨fun _ _ _ a c => le_trans a c⟩
  letI : DecidableRel R := fun a c => LinearOrder.toDecidableLE (key a) (key c)
  intro a c h sub
  exact List.sublist_insertionSort (r:=R) (List.pairwise_pair.mpr (le_of_eq h)) sub

theorem merge_stable (key : α → β) (xs : List α) :
    PairStable key xs (xs.mergeSort fun a c => decide (key a ≤ key c)) := by
  intro a c h sub
  apply List.sublist_mergeSort _ _ _ sub
  · intro a b c a' b'
    exact decide_eq_true (le_trans (of_decide_eq_true a') (of_decide_eq_true b'))
  · intro a b
    simpa using le_total (key a) (key b)
  · exact List.pairwise_pair.mpr (decide_eq_true (le_of_eq h))

/-- Original indices break ties without inspecting any other payload. -/
def TaggedLE (key : α → β) (a c : α × ℕ) :=
  key a.1 < key c.1 ∨ (key a.1 = key c.1 ∧ a.2 ≤ c.2)

def tagFrom (i : ℕ) : List α → List (α × ℕ)
  | [] => []
  | x :: xs => (x,i) :: tagFrom (i+1) xs

@[simp] theorem erase_tags (i : ℕ) (xs : List α) : (tagFrom i xs).map Prod.fst = xs := by
  induction xs generalizing i <;> simp [tagFrom, *]

theorem tag_length (i : ℕ) (xs : List α) : (tagFrom i xs).length = xs.length := by
  induction xs generalizing i <;> simp [tagFrom, *]

/-- Every permutation sorted using the augmented comparator projects to
sorted keys, and every pair of equal keys is ordered by original index. -/
theorem tag_wrapper (key : α → β) (xs : List α) (ys : List (α × ℕ))
    (p : ys.Perm (tagFrom 0 xs)) (s : ys.Pairwise (TaggedLE key)) :
    (ys.map Prod.fst).Perm xs ∧
      (ys.map Prod.fst).Pairwise (fun a c => key a ≤ key c) ∧
      ys.Pairwise (fun a c => key a.1 = key c.1 → a.2 ≤ c.2) := by
  refine ⟨by simpa using p.map Prod.fst, List.pairwise_map.mpr (s.imp ?_), s.imp ?_⟩
  · intro a c h
    exact h.elim le_of_lt (fun q => q.1.le)
  · intro a c h eq
    exact h.elim (fun q => False.elim (q.ne eq)) And.right

/-- Heap repair for two records, followed by extracting the root. -/
def heapTwo (x y : ℕ × ℕ) : List (ℕ × ℕ) :=
  let (a,b) := if x.1 < y.1 then (y,x) else (x,y)
  [b,a]

/-- Lomuto's array scan, returning the final pivot index and array. -/
def lomutoScan (p : ℕ) : ℕ → ℕ → ℕ → Array (ℕ × ℕ) → ℕ × Array (ℕ × ℕ)
  | 0, _, i, a => (i,a)
  | n+1, j, i, a =>
    if a[j]!.1 ≤ p then lomutoScan p n (j+1) (i+1) (a.swapIfInBounds i j)
    else lomutoScan p n (j+1) i a

def lomuto (xs : Array (ℕ × ℕ)) : ℕ × Array (ℕ × ℕ) :=
  let r := xs.size-1
  let p := xs[r]!.1
  let (i,a) := lomutoScan p r 0 0 xs
  (i,a.swapIfInBounds i r)

theorem unstable_witnesses :
    heapTwo (2,0) (2,1) = [(2,1),(2,0)] ∧
    (lomuto #[(2,0),(2,1),(1,2)]).1 = 0 ∧
    (lomuto #[(2,0),(2,1),(1,2)]).2 = #[(1,2),(2,1),(2,0)] ∧
    (lomuto #[(2,1),(2,0)]).2 = #[(2,1),(2,0)] := by
  decide +kernel

/-- Exercise 8.3-3. Both digit passes order their keys, yet reversing
all ties destroys the less significant order on the final pass. -/
theorem unstable_digit_counterexample :
    let bad : Pass ℕ 10 := fun f xs => Count.sort f xs.reverse
    run (by decide : 0 < 10) id bad 1 [11,10] = [10,11] ∧
      run (by decide : 0 < 10) id bad 2 [11,10] = [11,10] := by decide +kernel

namespace Cards
open Finset

/-- An empty or singleton pile can terminate early. Otherwise spend one
pass at this node and recurse into its ten digit piles. -/
inductive Tree : ℕ → Type where
  | done {d} : Tree d
  | pass {d} : (Fin 10 → Tree d) → Tree (d+1)

def passes {d : ℕ} : Tree d → ℕ
  | .done => 0
  | .pass child => 1 + ∑ i, passes (child i)

def full : (d : ℕ) → Tree d
  | 0 => .done
  | d+1 => .pass (fun _ => full d)

theorem worst_passes {d : ℕ} (T : Tree d) : passes T ≤ passes (full d) := by
  induction T with
  | done => simp [passes]
  | pass child ih =>
    simp only [passes,full]
    exact Nat.add_le_add_left (sum_le_sum (fun i _ => ih i)) 1

theorem passes_formula (d : ℕ) : 9 * passes (full d) + 1 = 10^d := by
  induction d with
  | zero => simp [full,passes]
  | succ d ih =>
    simp only [full,passes,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.pow_succ]
    omega

/-- Simultaneous piles on a depth-first traversal. Pending sibling piles
use at most nine slots at each level, with one active pile. -/
def piles {d : ℕ} : Tree d → ℕ
  | .done => 1
  | .pass child => 9 + univ.sup (fun i => piles (child i))

theorem piles_bound {d : ℕ} (T : Tree d) : piles T ≤ 9*d+1 := by
  induction T with
  | done => simp [piles]
  | @pass d child ih =>
    have H : univ.sup (fun i => piles (child i)) ≤ 9*d+1 := Finset.sup_le fun i _ => ih i
    simp only [piles]
    omega

theorem piles_full (d : ℕ) : piles (full d) = 9*d+1 := by
  induction d with
  | zero => simp [full,passes,piles]
  | succ d ih =>
    simp only [piles,full,ih]
    have H : Finset.univ.sup (fun _ : Fin 10 => 9*d+1) = 9*d+1 := by
      exact le_antisymm (Finset.sup_le fun _ _ => le_rfl) (Finset.le_sup (f:=fun _ : Fin 10 => 9*d+1) (mem_univ 0))
    rw [H]
    omega

def leaves {d : ℕ} : Tree d → ℕ
  | .done => 1
  | .pass child => ∑ i, leaves (child i)

theorem leaves_full (d : ℕ) : leaves (full d) = 10^d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [leaves,full,ih,Nat.pow_succ,Nat.mul_comm]

theorem leaves_bound {d : ℕ} (T : Tree d) : leaves T ≤ 10^d := by
  induction T with
  | done => exact Nat.one_le_pow _ _ (by decide)
  | @pass d child ih =>
    calc
      _ ≤ ∑ _i : Fin 10, 10^d := sum_le_sum (fun i _ => ih i)
      _ = _ := by simp [Nat.pow_succ,Nat.mul_comm]

end Cards
end CLRS.Linear.Radix
