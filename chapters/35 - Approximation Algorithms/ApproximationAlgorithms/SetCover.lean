import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace CLRS.ApproximationAlgorithms.SetCover

variable {U : Type} [DecidableEq U]

def gain (R S : Finset U) : ℕ := (R ∩ S).card

def best (R : Finset U) : List (Finset U) → Finset U
  | [] => ∅
  | S::ss =>
    let q := best R ss
    if gain R q ≤ gain R S then S else q

theorem best_is_member (R : Finset U) (family : List (Finset U)) :
    best R family = ∅ ∨ best R family ∈ family := by
  induction family with
  | nil => exact Or.inl rfl
  | cons S ss ih =>
    rw [best]
    split
    · exact Or.inr (List.mem_cons_self)
    · exact ih.imp_right (List.mem_cons_of_mem _)

theorem best_gain (R : Finset U) (family : List (Finset U)) {A : Finset U} (h : A ∈ family) :
    gain R A ≤ gain R (best R family) := by
  induction family with
  | nil => simp at h
  | cons S ss ih =>
    rw [best]
    rcases List.mem_cons.mp h with rfl | ha
    · split
      · rfl
      · exact le_of_not_ge (by assumption)
    · split
      · exact (ih ha).trans (by assumption)
      · exact ih ha

/-- A trace records the sets actually chosen by the greedy procedure.
Each productive step strictly decreases the uncovered cardinality. -/
def greedy (family : List (Finset U)) (R : Finset U) : List (Finset U) :=
  let S := best R family
  if h : 0 < gain R S then S::greedy family (R \ S) else []
termination_by R.card
decreasing_by
  have pos : (R ∩ S).Nonempty := Finset.card_pos.mp h
  apply Finset.card_lt_card
  obtain ⟨x,hx⟩ := pos
  exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,fun eq => by
    have e : x ∈ R \ S := eq.symm ▸ (Finset.mem_inter.mp hx).1
    exact (Finset.mem_sdiff.mp e).2 (Finset.mem_inter.mp hx).2⟩

theorem greedy_covers (family : List (Finset U)) (R : Finset U)
    (existsCover : ∀ x ∈ R, ∃ S ∈ family, x ∈ S) :
    ∀ x ∈ R, ∃ S ∈ greedy family R, S ∈ family ∧ x ∈ S := by
  intro x hx
  rw [greedy]
  let S := best R family
  obtain ⟨A,ha,hxA⟩ := existsCover x hx
  have p : 0 < gain R A := Finset.card_pos.mpr ⟨x,Finset.mem_inter.mpr ⟨hx,hxA⟩⟩
  have h : 0 < gain R S := p.trans_le (best_gain R family ha)
  simp [S,h]
  have hs : S ∈ family := by
    rcases best_is_member R family with z | m
    · have hp := h
      simp [S,z,gain] at hp
    · exact m
  by_cases hxS : x ∈ S
  · exact Or.inl ⟨hs,hxS⟩
  · have lower : (R \ S).card < R.card := by
      obtain ⟨y,hy⟩ := Finset.card_pos.mp h
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,fun eq =>
        (Finset.mem_sdiff.mp (eq.symm ▸ (Finset.mem_inter.mp hy).1)).2 (Finset.mem_inter.mp hy).2⟩)
    obtain ⟨B,hB,fB,xb⟩ := greedy_covers family (R \ S)
      (fun z hz => existsCover z (Finset.mem_sdiff.mp hz).1) x (Finset.mem_sdiff.mpr ⟨hx,hxS⟩)
    exact Or.inr ⟨B,hB,fB,xb⟩
termination_by R.card
decreasing_by exact lower

def harmonic : ℕ → ℚ
  | 0 => 0
  | r+1 => harmonic r + 1/(r+1 : ℕ)

theorem harmonic_gap {r k : ℕ} (h : k ≤ r) :
    ((k : ℚ) / r) ≤ harmonic r - harmonic (r-k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have rr : 0 < r := by omega
    have lo : 0 < r-k := by omega
    have e : r-k = r-(k+1)+1 := by omega
    have b := ih (by omega)
    rw [e,harmonic] at b
    have cast : ((r-(k+1)+1 : ℕ) : ℚ) ≤ r := by exact_mod_cast (show r-(k+1)+1 ≤ r by omega)
    have hpos : (0 : ℚ) < (r-(k+1)+1 : ℕ) := by positivity
    have inv := one_div_le_one_div_of_le hpos cast
    rw [Nat.cast_succ,add_div]
    linarith

/-- Upper bound on the share charged to the elements of a comparison set. -/
def idealCharge (R A : Finset U) : List (Finset U) → ℚ
  | [] => 0
  | S::ss =>
      ((gain (R ∩ A) S : ℕ) : ℚ) / gain R S + idealCharge (R \ S) A ss

theorem intersection_card_drop (R A S : Finset U) :
    gain (R \ S) A + gain (R ∩ A) S = gain R A := by
  have e : (R \ S) ∩ A = (R ∩ A) \ ((R ∩ A) ∩ S) := by
    ext x; simp; tauto
  unfold gain
  rw [e]
  exact Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left

theorem greedy_charge (family : List (Finset U)) (R A : Finset U) (hA : A ∈ family) :
    idealCharge R A (greedy family R) ≤ harmonic (gain R A) := by
  rw [greedy]
  let S := best R family
  by_cases hp : 0 < gain R S
  · simp only [S] at hp
    simp only [dif_pos hp,idealCharge]
    have pos : (R ∩ S).Nonempty := Finset.card_pos.mp hp
    have lower : (R \ S).card < R.card := by
      obtain ⟨x,hx⟩ := pos
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,fun eq =>
        (Finset.mem_sdiff.mp (eq.symm ▸ (Finset.mem_inter.mp hx).1)).2 (Finset.mem_inter.mp hx).2⟩)
    have tail := greedy_charge family (R \ S) A hA
    have sizes := intersection_card_drop R A S
    have ge := best_gain R family hA
    have bound := harmonic_gap (r:=gain R A) (k:=gain (R ∩ A) S) (by omega)
    have eq : gain R A-gain (R ∩ A) S = gain (R \ S) A := by omega
    rw [eq] at bound
    by_cases zero : gain R A = 0
    · have removed : gain (R ∩ A) S = 0 := by omega
      change ((gain (R ∩ A) S : ℕ) : ℚ)/gain R S + _ ≤ _
      simp [removed]
      rwa [show gain (R \ S) A = gain R A by omega] at tail
    · have up : ((gain (R ∩ A) S : ℕ) : ℚ)/gain R S ≤
          ((gain (R ∩ A) S : ℕ) : ℚ)/gain R A :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast Nat.pos_of_ne_zero zero)
          (by exact_mod_cast ge)
      change ((gain (R ∩ A) S : ℕ) : ℚ)/gain R S + _ ≤ _
      linarith
  · have hNonnegative (n : ℕ) : 0 ≤ harmonic n := by
      induction n with
      | zero => simp [harmonic]
      | succ n ih => exact add_nonneg ih (div_nonneg zero_le_one (Nat.cast_nonneg _))
    simpa [S,hp,idealCharge] using hNonnegative (gain R A)
termination_by R.card
decreasing_by exact lower

theorem comparison_cover_lower (family : List (Finset U)) (R : Finset U)
    (comparison : Finset (Finset U))
    (cover : ∀ x ∈ R, ∃ A ∈ comparison, x ∈ A) :
    ((greedy family R).length : ℚ) ≤
      ∑ A ∈ comparison, idealCharge R A (greedy family R) := by
  let S := best R family
  by_cases hp : 0 < gain R S
  · have eq : greedy family R = S::greedy family (R \ S) := by
      rw [greedy]
      simp [S,hp]
    rw [eq]
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
    have lower : (R \ S).card < R.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,fun e =>
        (Finset.mem_sdiff.mp (e.symm ▸ (Finset.mem_inter.mp hx).1)).2 (Finset.mem_inter.mp hx).2⟩)
    have tail := comparison_cover_lower family (R \ S) comparison
      (fun z hz => cover z (Finset.mem_sdiff.mp hz).1)
    have sub : R ∩ S ⊆ comparison.biUnion (fun A => (R ∩ A) ∩ S) := by
      intro y hy
      obtain ⟨hR,hS⟩ := Finset.mem_inter.mp hy
      obtain ⟨A,hA,h⟩ := cover y hR
      exact Finset.mem_biUnion.mpr ⟨A,hA,Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hR,h⟩,hS⟩⟩
    have b : gain R S ≤ ∑ A ∈ comparison, gain (R ∩ A) S :=
      (Finset.card_le_card sub).trans Finset.card_biUnion_le
    have pos : (0 : ℚ) < gain R S := by exact_mod_cast hp
    have shares : (1 : ℚ) ≤ ∑ A ∈ comparison, ((gain (R ∩ A) S : ℕ) : ℚ)/gain R S := by
      rw [← Finset.sum_div,le_div_iff₀ pos,one_mul]
      exact_mod_cast b
    simp only [List.length_cons,Nat.cast_succ,idealCharge,Finset.sum_add_distrib]
    linarith
  · have eq : greedy family R = [] := by rw [greedy]; simp [S,hp]
    simp [eq,idealCharge]
termination_by R.card
decreasing_by exact lower

theorem greedy_harmonic (family : List (Finset U)) (R : Finset U)
    (comparison : Finset (Finset U)) (k : ℕ)
    (members : ∀ A ∈ comparison, A ∈ family)
    (sizes : ∀ A ∈ comparison, gain R A ≤ k)
    (cover : ∀ x ∈ R, ∃ A ∈ comparison, x ∈ A) :
    ((greedy family R).length : ℚ) ≤ comparison.card * harmonic k := by
  have monotone : Monotone harmonic := monotone_nat_of_le_succ (fun i =>
    le_add_of_nonneg_right (div_nonneg zero_le_one (Nat.cast_nonneg _)))
  calc
    _ ≤ ∑ A ∈ comparison, idealCharge R A (greedy family R) :=
      comparison_cover_lower family R comparison cover
    _ ≤ ∑ _A ∈ comparison, harmonic k := Finset.sum_le_sum (fun A hA =>
      (greedy_charge family R A (members A hA)).trans (monotone (sizes A hA)))
    _ = _ := by simp [nsmul_eq_mul]

end CLRS.ApproximationAlgorithms.SetCover
