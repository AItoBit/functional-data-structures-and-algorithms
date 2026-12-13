import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Nat.Log

namespace CLRS.Greedy.Knapsack

structure Item where
  weight : ℕ
  value : ℕ
  deriving Repr, DecidableEq

def load (items : List Item) := (items.map Item.weight).sum

def score (items : List Item) := (items.map Item.value).sum

structure Cell where
  items : List Item
  profit : ℕ
  deriving Repr

def zero : Cell := ⟨[],0⟩

def takeItem (a : Item) (c : Cell) : Cell := ⟨a :: c.items, a.value + c.profit⟩

def better (a b : Cell) : Cell := if a.profit ≤ b.profit then b else a

def read (r : Array Cell) (w : ℕ) := r[w]?.getD zero

/-- All capacities in a row use the preceding row. Witness extension shares
the previous list and allocates one cons cell. -/
def next (a : Item) (r : Array Cell) (w : ℕ) : Cell :=
  if a.weight ≤ w then better (read r w) (takeItem a (read r (w-a.weight))) else read r w

def row (bound : ℕ) : List Item → Array Cell
  | [] => Array.replicate (bound+1) zero
  | a :: xs =>
    let r := row bound xs
    Array.ofFn (fun w : Fin (bound+1) => next a r w)

def solve (bound : ℕ) (as : List Item) := read (row bound as) bound

theorem better_mem (a b : Cell) : better a b = a ∨ better a b = b := by
  unfold better
  split <;> simp

theorem better_left (a b : Cell) : a.profit ≤ (better a b).profit := by
  unfold better
  split <;> simp_all

theorem better_right (a b : Cell) : b.profit ≤ (better a b).profit := by
  unfold better
  split
  · exact Nat.le_refl _
  · omega

def Optimal (as : List Item) (w : ℕ) (r : Cell) :=
  r.items.Sublist as ∧ load r.items ≤ w ∧ r.profit = score r.items ∧
    ∀ bs, bs.Sublist as → load bs ≤ w → score bs ≤ r.profit

theorem read_row_nil (b w : ℕ) (h : w ≤ b) : read (row b []) w = zero := by
  simp [row, read, show w < b+1 by omega]

theorem read_row_cons (b w : ℕ) (h : w ≤ b) (a : Item) (xs : List Item) :
    read (row b (a::xs)) w = next a (row b xs) w := by
  simp [row, read, show w < b+1 by omega]

theorem optimal_row (b : ℕ) (as : List Item) (w : ℕ) (h : w ≤ b) :
    Optimal as w (read (row b as) w) := by
  induction as generalizing w with
  | nil =>
    rw [read_row_nil b w h]
    refine ⟨.slnil, by simp [zero, load], rfl, ?_⟩
    intro bs hb _
    have e : bs = [] := List.sublist_nil.mp hb
    simp [e, zero, score]
  | cons a xs ih =>
    rw [read_row_cons b w h]
    have skip := ih w h
    have skipFeasible : (read (row b xs) w).items.Sublist (a::xs) := .cons a skip.1
    unfold next
    split
    · rename_i fits
      have use := ih (w-a.weight) (by omega)
      have takeFeasible : (takeItem a (read (row b xs) (w-a.weight))).items.Sublist (a::xs) := .cons₂ a use.1
      have cap : load (takeItem a (read (row b xs) (w-a.weight))).items ≤ w := by
        have := use.2.1
        simp [takeItem, load] at *
        omega
      have val : (takeItem a (read (row b xs) (w-a.weight))).profit =
          score (takeItem a (read (row b xs) (w-a.weight))).items := by
        simp [takeItem, score, use.2.2.1]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rcases better_mem (read (row b xs) w) (takeItem a (read (row b xs) (w-a.weight))) with e | e
        · rw [e]; exact skipFeasible
        · rw [e]; exact takeFeasible
      · rcases better_mem (read (row b xs) w) (takeItem a (read (row b xs) (w-a.weight))) with e | e
        · rw [e]; exact skip.2.1
        · rw [e]; exact cap
      · rcases better_mem (read (row b xs) w) (takeItem a (read (row b xs) (w-a.weight))) with e | e
        · rw [e]; exact skip.2.2.1
        · rw [e]; exact val
      · intro bs sub feasible
        cases sub with
        | cons a sub => exact (skip.2.2.2 _ sub feasible).trans (better_left _ _)
        | @cons₂ bs _ a sub =>
          have enough : load bs ≤ w-a.weight := by simp [load] at *; omega
          exact (Nat.add_le_add_left (use.2.2.2 _ sub enough) _).trans (better_right (read (row b xs) w) (takeItem a (read (row b xs) (w-a.weight))))
    · rename_i no
      refine ⟨skipFeasible, skip.2.1, skip.2.2.1, ?_⟩
      intro bs sub feasible
      cases sub with
      | cons a sub => exact skip.2.2.2 _ sub feasible
      | cons₂ a sub => simp [load] at feasible; omega

theorem solve_spec (bound : ℕ) (as : List Item) : Optimal as bound (solve bound as) :=
  optimal_row bound as bound (Nat.le_refl _)

/-- Charge one cell update per item/capacity pair and one initialization
per initial cell. A cell performs a bounded number of array accesses,
tests, arithmetic steps, and witness constructions. -/
def cellUpdates (bound : ℕ) : List Item → ℕ
  | [] => bound+1
  | _::as => cellUpdates bound as + (bound+1)

theorem cellUpdates_exact (bound : ℕ) (as : List Item) :
    cellUpdates bound as = (as.length+1)*(bound+1) := by
  induction as with
  | nil => simp [cellUpdates]
  | cons a as ih => simp [cellUpdates, ih, Nat.add_mul, Nat.add_assoc]; omega

/-- At each prefix position the sorted item is simultaneously no heavier
and no less valuable than every item that follows it. -/
def Dominates (a b : Item) := a.weight ≤ b.weight ∧ b.value ≤ a.value

theorem prefix_dominates (as bs : List Item) (h : as.Pairwise Dominates) (sub : bs.Sublist as) :
    load (as.take bs.length) ≤ load bs ∧ score bs ≤ score (as.take bs.length) := by
  induction sub with
  | slnil => simp [load, score]
  | @cons bs as a sub ih =>
    cases bs with
    | nil => simp [load, score]
    | cons b bs =>
      have sz : bs.length+1 ≤ as.length := sub.length_le
      have tr : (as.take (bs.length+1)).length = bs.length+1 := by simp [Nat.min_eq_left sz]
      have hdom := (List.pairwise_cons.mp h).1
      have hh := ih h.tail
      have pop : ∃ t, as.take (bs.length+1) = as.take bs.length ++ [t] ∧ t ∈ as := by
        have pos : bs.length < as.length := by omega
        refine ⟨as[bs.length], ?_, List.getElem_mem _⟩
        exact List.take_succ_eq_append_getElem pos
      obtain ⟨k, hk, km⟩ := pop
      have top := hdom k km
      change a.weight ≤ k.weight ∧ k.value ≤ a.value at top
      simp only [List.length_cons, List.take_succ_cons] at *
      simp [load, score, hk] at hh ⊢
      omega
  | @cons₂ bs as a sub ih =>
    have hh := ih h.tail
    simp [load,score] at *
    omega

/-- Choose the longest fitting prefix in the joint weight/value order. -/
def orderedGreedy : ℕ → List Item → List Item
  | _, [] => []
  | b, a::xs => if a.weight ≤ b then a :: orderedGreedy (b-a.weight) xs else []

theorem orderedGreedy_prefix (b : ℕ) (as : List Item) :
    (orderedGreedy b as).IsPrefix as ∧ load (orderedGreedy b as) ≤ b ∧
      ∀ k, k ≤ as.length → load (as.take k) ≤ b → k ≤ (orderedGreedy b as).length := by
  induction as generalizing b with
  | nil => simp [orderedGreedy, load]
  | cons a xs ih =>
    rw [orderedGreedy]
    by_cases h : a.weight ≤ b
    · rw [if_pos h]
      obtain ⟨pref, cap, longest⟩ := ih (b-a.weight)
      refine ⟨?_, by simp [load] at *; omega, ?_⟩
      · obtain ⟨tail, e⟩ := pref
        exact ⟨tail, congrArg (a :: ·) e⟩
      intro k hk hc
      cases k
      · simp
      · simp [load] at hc
        exact Nat.succ_le_succ (longest _ (by simp at hk; omega) (by simp [load]; omega))
    · rw [if_neg h]
      refine ⟨List.nil_prefix, by simp [load], ?_⟩
      intro k hk hc
      cases k
      · simp
      · simp [load] at hc; omega

theorem orderedGreedy_optimal (b : ℕ) (as : List Item) (ord : as.Pairwise Dominates) :
    Optimal as b ⟨orderedGreedy b as, score (orderedGreedy b as)⟩ := by
  obtain ⟨pref, cap, longest⟩ := orderedGreedy_prefix b as
  refine ⟨pref.sublist, cap, rfl, ?_⟩
  intro bs sub feasible
  obtain ⟨h₁,h₂⟩ := prefix_dominates as bs ord sub
  have hc := longest _ sub.length_le (h₁.trans feasible)
  have he : as.take (orderedGreedy b as).length = orderedGreedy b as := (List.prefix_iff_eq_take.mp pref).symm
  have hs : (as.take bs.length).Sublist (orderedGreedy b as) := by
    rw [← he]
    exact List.take_sublist_take_left hc
  have mono {xs ys : List ℕ} (h : xs.Sublist ys) : xs.sum ≤ ys.sum := by
    induction h with
    | slnil => simp
    | cons a _ ih => simp; omega
    | cons₂ a _ ih => simp; omega
  exact h₂.trans (mono (hs.map Item.value))

end CLRS.Greedy.Knapsack
