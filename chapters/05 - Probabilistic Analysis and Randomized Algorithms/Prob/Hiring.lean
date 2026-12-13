import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # §§5.1–5.3. Hiring by successive records

Indices in the formalization start at zero. The dummy assistant has code
zero and a real applicant of rank r has code r+1. A strictly larger rank
always wins. Every prefix is itself a legal input to the scan. -/

namespace CLRS.Prob.Hiring
open Finset

/-- Exercise 5.1-1. An asymmetric preference that always has a best
candidate, even just on lists of three (repetitions allowed), is a
strict total order. Pairwise decisions alone could form a cycle. -/
theorem preference_order {α : Type*} (beats : α → α → Prop)
    (asym : ∀ a b, beats a b → ¬ beats b a)
    (winner : ∀ a b c, ∃ w, (w = a ∨ w = b ∨ w = c) ∧
      (w = a ∨ beats w a) ∧ (w = b ∨ beats w b) ∧ (w = c ∨ beats w c)) :
    IsStrictTotalOrder α beats where
  irrefl a h := asym a a h h
  trichotomous a b := by
    obtain ⟨w, hw, wa, wb, _⟩ := winner a b b
    rcases hw with rfl | rfl | rfl <;> aesop
  trans a b c ab bc := by
    obtain ⟨w, hw, wa, wb, wc⟩ := winner a b c
    have ne : a ≠ c := by rintro rfl; exact asym _ _ ab bc
    have nab : a ≠ b := by rintro rfl; exact asym _ _ ab ab
    have nbc : b ≠ c := by rintro rfl; exact asym _ _ bc bc
    rcases hw with rfl | rfl | rfl
    · exact wc.resolve_left ne
    · exact False.elim (asym _ _ ab (wa.resolve_left nab.symm))
    · exact False.elim (asym _ _ bc (wb.resolve_left nbc.symm))

/-- The state consists of the best encoded rank and the number of hires. -/
def interview (s : ℕ × ℕ) (r : ℕ) : ℕ × ℕ :=
  if s.1 ≤ r then (r+1, s.2+1) else s

def run : (n : ℕ) → (Fin n → ℕ) → ℕ × ℕ
  | 0, _ => (0,0)
  | n+1, r => interview (run n (fun i => r i.castSucc)) (r (Fin.last n))

/-- The comparison in the next iteration detects precisely a new record. -/
theorem best_iff (n : ℕ) (r : Fin n → ℕ) (x : ℕ) :
    (run n r).1 ≤ x ↔ ∀ i, r i < x := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [run, show (∀ i, r i < x) ↔
      (∀ i : Fin n, r i.castSucc < x) ∧ r (Fin.last n) < x from
        ⟨fun h => ⟨fun i => h _, h _⟩, fun h i => Fin.lastCases h.2 h.1 i⟩]
    rw [← ih (fun i => r i.castSucc)]
    unfold interview
    split <;> omega

theorem best_mem (n : ℕ) (r : Fin n → ℕ) (h : 0 < n) :
    ∃ i, (run n r).1 = r i + 1 ∧ ∀ j, r j ≤ r i := by
  have pos : 0 < (run n r).1 := by
    by_contra! hz
    exact (Nat.not_lt_zero _) ((best_iff n r 0).mp hz ⟨0,h⟩)
  have ex : ¬ ∀ i, r i < (run n r).1 - 1 :=
    fun hu => by have := (best_iff n r _).mpr hu; omega
  push_neg at ex
  obtain ⟨i,hi⟩ := ex
  have up := (best_iff n r _).mp le_rfl
  refine ⟨i, by have := up i; omega, fun j => ?_⟩
  have := up j
  omega

variable {n : ℕ}

abbrev Record (r : Fin n → ℕ) (i : Fin n) : Prop := ∀ j, j < i → r j < r i

theorem record_cast (r : Fin (n+1) → ℕ) (i : Fin n) :
    Record r i.castSucc ↔ Record (fun j => r j.castSucc) i := by
  refine ⟨fun h j hj => h _ (Fin.castSucc_lt_castSucc_iff.mpr hj), ?_⟩
  intro h j
  induction j using Fin.lastCases with
  | last => intro hj; exact False.elim (not_lt.mpr (Fin.castSucc_lt_last i).le hj)
  | cast j => exact fun hj => h j (Fin.castSucc_lt_castSucc_iff.mp hj)

theorem record_last (r : Fin (n+1) → ℕ) :
    Record r (Fin.last n) ↔ ∀ i : Fin n, r i.castSucc < r (Fin.last n) := by
  refine ⟨fun h i => h _ (Fin.castSucc_lt_last i), ?_⟩
  intro h j
  induction j using Fin.lastCases with
  | last => simp
  | cast j => exact fun _ => h j

/-- Equation (5.2). The number of hires is the sum of the record indicators. -/
theorem hires_eq (n : ℕ) (r : Fin n → ℕ) :
    (run n r).2 = ∑ i, if Record r i then 1 else 0 := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [run, Fin.sum_univ_castSucc]
    simp_rw [record_cast, record_last]
    rw [← ih (fun i => r i.castSucc)]
    simp only [← best_iff n (fun i => r i.castSucc)]
    unfold interview
    split <;> simp_all only [↓reduceIte, Nat.add_zero]

theorem hire_bounds (r : Fin n → ℕ) (hn : 0 < n) :
    1 ≤ (run n r).2 ∧ (run n r).2 ≤ n := by
  rw [hires_eq]
  have first : Record r ⟨0,hn⟩ := by intro i h; exact False.elim (Nat.not_lt_zero i.val h)
  constructor
  · have lo := single_le_sum (f := fun i => if Record r i then 1 else (0:ℕ))
      (fun _ _ => Nat.zero_le _) (mem_univ (⟨0,hn⟩ : Fin n))
    simpa only [if_pos first] using lo
  · apply le_trans (b := ∑ _i : Fin n, (1:ℕ))
    · exact sum_le_sum (fun i _ => by split <;> simp)
    · simp

theorem increasing (r : Fin n → ℕ) (h : StrictMono r) : (run n r).2 = n := by
  have all (i) : Record r i := fun _ e => h e
  rw [hires_eq]
  have ii (i) : (if Record r i then (1:ℕ) else 0) = 1 := if_pos (all i)
  simp_rw [ii]
  simp

theorem decreasing (r : Fin (n+1) → ℕ) (h : StrictAnti r) : (run (n+1) r).2 = 1 := by
  have iff0 (i) : Record r i ↔ i = 0 := by
    constructor
    · intro hi
      by_contra hn
      have hh : 0 < i := Fin.pos_of_ne_zero hn
      exact lt_asymm (hi 0 hh) (h hh)
    · rintro rfl j hj
      exact False.elim (Fin.not_lt_zero _ hj)
  rw [hires_eq]
  simp_rw [iff0]
  simp

/-- The three illustrated rank lists on p. 123. -/
theorem examples :
    run 10 ![1,2,3,4,5,6,7,8,9,10] = (11,10) ∧
    run 10 ![10,9,8,7,6,5,4,3,2,1] = (11,1) ∧
    run 10 ![5,2,1,8,4,7,10,9,3,6] = (11,3) := by decide

abbrev Ranks (n : ℕ) := Equiv.Perm (Fin n)
def rank (σ : Ranks n) (i : Fin n) := (σ i).val
def hires (σ : Ranks n) := (run n (rank σ)).2
def cost (ci ch : ℝ) (σ : Ranks n) := ci * n + ch * hires σ

theorem worst_case (ci ch : ℝ) (hc : 0 ≤ ch) (σ : Ranks n) :
    cost ci ch σ ≤ ci * n + ch * n ∧ cost ci ch (1 : Ranks n) = ci * n + ch * n := by
  have mx : hires (1 : Ranks n) = n := increasing _ (fun _ _ h => h)
  have bound : hires σ ≤ n := by
    by_cases hn : 0 < n
    · exact (hire_bounds _ hn).2
    · obtain rfl : n = 0 := by omega
      simp [hires,run]
  unfold cost
  rw [mx]
  exact ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast bound) hc),rfl⟩

end CLRS.Prob.Hiring
