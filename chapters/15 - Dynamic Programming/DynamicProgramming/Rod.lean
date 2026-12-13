import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith

namespace CLRS.DynamicProgramming.Rod

/-- A cutting is an ordered composition into positive lengths. -/
def Feasible (n : ℕ) (xs : List ℕ) := xs.sum = n ∧ ∀ x ∈ xs, 0 < x

def value (p : ℕ → ℤ) (xs : List ℕ) := (xs.map p).sum

structure Row where
  cuts : List ℕ
  revenue : ℤ
  deriving Repr, DecidableEq

def zero : Row := ⟨[],0⟩

def Optimal (p : ℕ → ℤ) (n : ℕ) (r : Row) : Prop :=
  Feasible n r.cuts ∧ r.revenue = value p r.cuts ∧
  ∀ xs, Feasible n xs → value p xs ≤ r.revenue

def better (a b : Row) := if a.revenue ≤ b.revenue then b else a

def best (first : Row) (more : List Row) : Row := more.foldl better first

theorem better_mem (a b : Row) : better a b = a ∨ better a b = b := by
  unfold better
  split <;> simp

theorem better_left (a b : Row) : a.revenue ≤ (better a b).revenue := by
  unfold better
  split <;> simp_all [le_of_lt]

theorem better_right (a b : Row) : b.revenue ≤ (better a b).revenue := by
  unfold better
  split <;> simp_all [le_of_lt]

theorem best_mem (a : Row) (xs : List Row) : best a xs ∈ a :: xs := by
  induction xs generalizing a with
  | nil => simp [best]
  | cons b bs ih =>
    rcases List.mem_cons.mp (ih (better a b)) with eq | hm
    · change best (better a b) bs ∈ a :: b :: bs
      rw [eq]
      rcases better_mem a b with h | h <;> simp [h]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)

theorem best_first (a : Row) (xs : List Row) : a.revenue ≤ (best a xs).revenue := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih => exact (better_left a b).trans (ih _)

theorem best_all (a : Row) (xs : List Row) (r : Row) (h : r ∈ a :: xs) :
    r.revenue ≤ (best a xs).revenue := by
  induction xs generalizing a with
  | nil => simp [best, (List.mem_singleton.mp h)]
  | cons b bs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact best_first _ _
    · rcases List.mem_cons.mp h with rfl | h
      · exact (better_right a r).trans (best_first _ _)
      · exact ih _ (List.mem_cons_of_mem _ h)

def get (a : Array Row) (j : ℕ) := a[j]?.getD zero

def candidate (p : ℕ → ℤ) (n : ℕ) (a : Array Row) (j : ℕ) : Row :=
  ⟨(n-j) :: (get a j).cuts, p (n-j) + (get a j).revenue⟩

/-- Each cell stores the optimal revenue and a persistent linked witness.
A candidate prepends one piece to a shorter cell's witness. -/
def choose (p : ℕ → ℤ) (n : ℕ) (a : Array Row) : Row :=
  best (candidate p (n+1) a n)
    ((List.range n).map (candidate p (n+1) a))

def table (p : ℕ → ℤ) : ℕ → Array Row
  | 0 => #[zero]
  | n+1 => let a := table p n; a.push (choose p n a)

def solve (p : ℕ → ℤ) (n : ℕ) := get (table p n) n

theorem table_size (p : ℕ → ℤ) (n : ℕ) : (table p n).size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table, ih]

theorem optimal_zero (p : ℕ → ℤ) : Optimal p 0 zero := by
  refine ⟨by simp [Feasible, zero], rfl, ?_⟩
  intro xs h
  cases xs with
  | nil => simp [zero, value]
  | cons x xs =>
    have hp := h.2 x (by simp)
    have hs := h.1
    simp at hs
    omega

theorem choose_spec (p : ℕ → ℤ) (n : ℕ) (a : Array Row)
    (ih : ∀ j ≤ n, Optimal p j (get a j)) : Optimal p (n+1) (choose p n a) := by
  have candidate_sem (j : ℕ) (hj : j ≤ n) :
      Feasible (n+1) (candidate p (n+1) a j).cuts ∧
      (candidate p (n+1) a j).revenue = value p (candidate p (n+1) a j).cuts := by
    obtain ⟨⟨hs,hp⟩,hr,_⟩ := ih j hj
    unfold candidate
    refine ⟨⟨by simp [hs]; omega, ?_⟩, by simp [value, hr]⟩
    intro x h
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · exact hp x h
  have hm := best_mem (candidate p (n+1) a n) ((List.range n).map (candidate p (n+1) a))
  have hs : ∃ j ≤ n, choose p n a = candidate p (n+1) a j := by
    rcases List.mem_cons.mp hm with e | e
    · exact ⟨n, le_rfl, e⟩
    · obtain ⟨j,hj,e⟩ := List.mem_map.mp e
      exact ⟨j,(List.mem_range.mp hj).le,e.symm⟩
  obtain ⟨j,hj,e⟩ := hs
  obtain ⟨hs,hrev⟩ := candidate_sem j hj
  refine ⟨e ▸ hs, e ▸ hrev, ?_⟩
  intro xs hx
  cases xs with
  | nil => simp [Feasible] at hx
  | cons x xs =>
    have xpos := hx.2 x (by simp)
    have hxsum := hx.1
    simp only [List.sum_cons] at hxsum
    let j' := xs.sum
    have hj' : j' ≤ n := by dsimp [j']; omega
    have ex : n+1-j'=x := by dsimp [j']; omega
    have tails : Feasible j' xs := ⟨rfl, fun k h => hx.2 k (List.mem_cons_of_mem _ h)⟩
    have htail := (ih j' hj').2.2 xs tails
    have member : candidate p (n+1) a j' ∈
        candidate p (n+1) a n :: (List.range n).map (candidate p (n+1) a) := by
      by_cases en : j'=n
      · simp [en]
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨j',List.mem_range.mpr (by omega),rfl⟩)
    calc
      value p (x :: xs) ≤ (candidate p (n+1) a j').revenue := by
        simpa [value, candidate, ex] using add_le_add_left htail (p x)
      _ ≤ _ := best_all _ _ _ member

theorem table_correct (p : ℕ → ℤ) (n j : ℕ) (hj : j ≤ n) :
    Optimal p j (get (table p n) j) := by
  induction n generalizing j with
  | zero =>
    have e : j = 0 := by omega
    subst j
    exact optimal_zero p
  | succ n ih =>
    by_cases h : j ≤ n
    · have hlt : j < (table p n).size := by rw [table_size]; omega
      simpa [table, get, Array.getElem?_push, hlt, Nat.ne_of_lt hlt] using ih j h
    · have e : j=n+1 := by omega
      subst j
      change Optimal p (n+1) (get ((table p n).push (choose p n (table p n))) (n+1))
      simpa only [get, Array.getElem?_push, table_size, if_pos rfl, Option.getD_some] using choose_spec p n (table p n) ih

theorem solve_spec (p : ℕ → ℤ) (n : ℕ) : Optimal p n (solve p n) :=
  table_correct p n n le_rfl

/-- Unit work for each candidate read/compare. -/
def scans : ℕ → ℕ
  | 0 => 0
  | n+1 => scans n + (n+1)

theorem scans_exact (n : ℕ) : 2 * scans n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [scans]
    nlinarith

theorem naive_calls (T : ℕ → ℕ)
    (recurrence : ∀ n, T n = 1 + ∑ j ∈ Finset.range n, T j) :
    ∀ n, T n = 2^n := by
  intro n
  induction n with
  | zero => simpa using recurrence 0
  | succ n ih =>
    have h := recurrence (n+1)
    rw [Finset.sum_range_succ, ← Nat.add_assoc, ← recurrence n, ih] at h
    rw [pow_succ]
    omega

def samplePrice (n : ℕ) : ℤ := [0,1,5,8,9,10,17,17,20,24,30][n]?.getD 0

theorem samples : (List.range 11).map (fun n => (solve samplePrice n).revenue) =
    [0,1,5,8,10,13,17,18,22,25,30] := by decide

end CLRS.DynamicProgramming.Rod
