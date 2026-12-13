import Prob.Hiring

/-! # Exact hiring probabilities under a uniform permutation

Strip off the final rank. Relabel the preceding ranks in increasing order
to obtain a smaller permutation. The split is a bijection, so the final
rank is independently uniform even after the prefix order is known. -/

namespace CLRS.Prob.Hiring
open Finset
noncomputable section
variable {n : ℕ}

private def insertFn (σ : Ranks n) (x : Fin (n+1)) : Fin (n+1) → Fin (n+1) :=
  Fin.snoc (α := fun _ => Fin (n+1)) (fun i => x.succAbove (σ i)) x

private theorem insert_injective (σ : Ranks n) (x : Fin (n+1)) :
    Function.Injective (insertFn σ x) := by
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [insertFn, Fin.succAbove_ne, Ne.symm (Fin.succAbove_ne x _),
      Fin.succAbove_right_injective.eq_iff]

def insertRank (σ : Ranks n) (x : Fin (n+1)) : Ranks (n+1) :=
  Equiv.ofBijective (insertFn σ x)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨insert_injective σ x, rfl⟩)

@[simp] theorem insert_last (σ : Ranks n) (x : Fin (n+1)) :
    insertRank σ x (Fin.last n) = x := by simp [insertRank, insertFn]

@[simp] theorem insert_prev (σ : Ranks n) (x : Fin (n+1)) (i : Fin n) :
    insertRank σ x i.castSucc = x.succAbove (σ i) := by simp [insertRank, insertFn]

/-- Bijection between n!·(n+1) insertion choices and all (n+1)! orders. -/
def insertEquiv (n : ℕ) : Ranks n × Fin (n+1) ≃ Ranks (n+1) :=
  Equiv.ofBijective (fun p => insertRank p.1 p.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr (by
      constructor
      · rintro ⟨σ,x⟩ ⟨τ,y⟩ (h : insertRank σ x = insertRank τ y)
        have ex := DFunLike.congr_fun h (Fin.last n)
        simp only [insert_last] at ex
        subst y
        have es : σ = τ := by
          ext i : 1
          have := DFunLike.congr_fun h i.castSucc
          rw [insert_prev, insert_prev] at this
          exact Fin.succAbove_right_injective this
        rw [es]
      · simp [Ranks, Fintype.card_perm, Nat.factorial_succ, Nat.mul_comm]))

theorem record_previous (σ : Ranks n) (x : Fin (n+1)) (i : Fin n) :
    Record (rank (insertRank σ x)) i.castSucc ↔ Record (rank σ) i := by
  rw [record_cast]
  unfold Record rank
  simp only [insert_prev, ← Fin.lt_def, Fin.succAbove_lt_succAbove_iff]

theorem record_final (σ : Ranks (n+1)) :
    Record (rank σ) (Fin.last n) ↔ σ (Fin.last n) = Fin.last n := by
  constructor
  · intro h
    let i := σ.symm (Fin.last n)
    have hi : σ i = Fin.last n := σ.apply_symm_apply _
    rcases (Fin.le_last i).eq_or_lt with hi'|hi'
    · rwa [hi'] at hi
    have hh : σ i < σ (Fin.last n) := h i hi'
    rw [hi] at hh
    exact False.elim (not_lt.mpr (Fin.le_last _) hh)
  · intro he i hi
    change σ i < σ (Fin.last n)
    rw [he]
    exact lt_of_le_of_ne (Fin.le_last _) (fun h => hi.ne (σ.injective (h.trans he.symm)))

theorem hires_insert (σ : Ranks n) (x : Fin (n+1)) :
    hires (insertRank σ x) = hires σ + if x = Fin.last n then 1 else 0 := by
  unfold hires
  rw [hires_eq, hires_eq, Fin.sum_univ_castSucc]
  simp_rw [record_previous, record_final, insert_last]

def average (f : Ranks n → ℝ) : ℝ := (∑ σ, f σ) / (n.factorial:ℝ)

theorem average_const (c : ℝ) :
    average (fun _ : Ranks n => c) = c := by
  simp only [average, Finset.sum_const, card_univ, Ranks, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  have h : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  field_simp

theorem average_step (f : Ranks (n+1) → ℝ) (g h : Ranks n → ℝ)
    (step : ∀ σ x, f (insertRank σ x) = if x = Fin.last n then g σ else h σ) :
    average f = (average g + n * average h) / (n+1) := by
  unfold average
  rw [← (insertEquiv n).sum_comp f, Fintype.sum_prod_type]
  change ((∑ σ, ∑ x, f (insertRank σ x)) / _) = _
  have split (σ : Ranks n) : (∑ x, f (insertRank σ x)) = g σ + n * h σ := by
    rw [Fin.sum_univ_castSucc]
    simp only [step, (Fin.castSucc_lt_last _).ne, ↓reduceIte, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, add_comm]
  simp_rw [split]
  rw [sum_add_distrib, ← mul_sum, Nat.factorial_succ]
  push_cast
  rw [← div_div]
  ring

def hired (σ : Ranks n) (i : Fin n) : ℝ := if Record (rank σ) i then 1 else 0

/-- Equation (5.3), for every position rather than only the last. -/
theorem chance (i : Fin n) :
    average (fun σ : Ranks n => hired σ i) = 1 / ((i.val:ℝ)+1) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.lastCases with
    | last =>
      rw [average_step _ (fun _ : Ranks n => 1) (fun _ => 0)
        (by intros; simp only [hired,record_final,insert_last])]
      simp [average_const]
    | cast j =>
      let g := fun σ : Ranks n => hired σ j
      rw [average_step _ g g (by intros; simp only [g,hired,record_previous,ite_self])]
      unfold g
      rw [ih, Fin.coe_castSucc]
      field_simp
      ring

def H (n : ℕ) : ℝ := ∑ i : Fin n, 1 / ((i.val:ℝ)+1)
@[simp] theorem H_zero : H 0 = 0 := by simp [H]
theorem H_succ (n : ℕ) : H (n+1) = H n + 1 / ((n:ℝ)+1) := by
  unfold H
  rw [Fin.sum_univ_castSucc]
  simp

/-- Equation (5.4) by linearity of the finite expectation. -/
theorem expected_hires (n : ℕ) :
    average (fun σ : Ranks n => (hires σ:ℝ)) = H n := by
  have eq (σ : Ranks n) : (hires σ:ℝ) = ∑ i, hired σ i := by
    unfold hires
    rw [hires_eq]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hired]
  unfold H
  simp_rw [← chance, average, eq]
  rw [sum_comm, div_eq_mul_inv, sum_mul]
  simp_rw [div_eq_mul_inv]

end
end CLRS.Prob.Hiring
