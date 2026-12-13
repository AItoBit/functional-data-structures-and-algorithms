import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace CLRS.ApproximationAlgorithms.RandomSAT

variable {V : Type} [Fintype V] [DecidableEq V]

structure Clause (V : Type) where
  vars : Fin 3 ↪ V
  satisfying : Fin 3 → Bool

def score (c : Clause V) (a : V → Bool) : ℕ :=
  if ∃ i : Fin 3, a (c.vars i) = c.satisfying i then 1 else 0

private def outside (c : Clause V) := {v : V // ∀ i, c.vars i ≠ v}

noncomputable def splitVars (c : Clause V) : Fin 3 ⊕ outside c ≃ V := by
  classical
  refine Equiv.ofBijective (Sum.elim c.vars Subtype.val) ⟨?_,?_⟩
  · intro a b eq
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (c.vars.injective eq)
      | inr j => exact (j.2 i eq).elim
    | inr i =>
      cases b with
      | inl j => exact (i.2 j eq.symm).elim
      | inr j => exact congrArg Sum.inr (Subtype.ext eq)
  · intro v
    by_cases h : ∃ i, c.vars i = v
    · obtain ⟨i,hi⟩ := h
      exact ⟨Sum.inl i,hi⟩
    · exact ⟨Sum.inr ⟨v,fun i e => h ⟨i,e⟩⟩,rfl⟩

private def localScore (s b : Fin 3 → Bool) : ℕ :=
  if ∃ i, b i = s i then 1 else 0

private theorem local_sum (s : Fin 3 → Bool) : ∑ b : Fin 3 → Bool, localScore s b = 7 := by
  classical
  let bad (i : Fin 3) := !(s i)
  have no (b : Fin 3 → Bool) : (¬ ∃ i, b i = s i) ↔ b = bad := by
    constructor
    · intro h
      funext i
      have e : b i ≠ s i := fun e => h ⟨i,e⟩
      cases hb : b i <;> cases hs : s i <;> simp_all [bad]
    · rintro rfl ⟨i,e⟩
      cases hs : s i <;> simp_all [bad]
  have e (b : Fin 3 → Bool) : localScore s b = if b ≠ bad then 1 else 0 := by
    unfold localScore
    split <;> rename_i h
    · have nb : b ≠ bad := fun z => (no b).mpr z h
      simp [nb]
    · simp [(no b).mp h]
  simp_rw [e]
  rw [← Finset.sum_filter]
  simp [Finset.filter_ne',Fintype.card_fun]

theorem clause_expected (c : Clause V) :
    8*(∑ a : V → Bool, score c a) = 7*Fintype.card (V → Bool) := by
  classical
  letI : Fintype (outside c) := by unfold outside; infer_instance
  let e := (Equiv.arrowCongr (splitVars c) (Equiv.refl Bool)).symm.trans
    (Equiv.sumArrowEquivProdArrow (Fin 3) (outside c) Bool)
  have v (x : (Fin 3 → Bool) × (outside c → Bool)) :
      score c (e.symm x) = localScore c.satisfying x.1 := by
    unfold score localScore
    have term (i : Fin 3) : e.symm x (c.vars i) = x.1 i := by
      have app : splitVars c (Sum.inl i) = c.vars i := rfl
      rw [← app]
      change Sum.elim x.1 x.2 ((splitVars c).symm (splitVars c (Sum.inl i))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    simp only [term]
  rw [← e.symm.sum_comp (score c),Fintype.card_congr e,Fintype.card_prod]
  simp_rw [v]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← Finset.mul_sum,local_sum]
  simp [Fintype.card_fun]
  ring

def satisfied {C : Type} [Fintype C] (f : C → Clause V) (a : V → Bool) : ℕ :=
  ∑ c, score (f c) a

theorem total_expected {C : Type} [Fintype C] (f : C → Clause V) :
    8*(∑ a : V → Bool, satisfied f a) = 7*Fintype.card C*Fintype.card (V → Bool) := by
  unfold satisfied
  rw [Finset.sum_comm,Finset.mul_sum]
  simp_rw [clause_expected]
  simp [nsmul_eq_mul,mul_assoc,mul_comm,mul_left_comm]

theorem exists_seven_eighths {C : Type} [Fintype C] (f : C → Clause V) :
    ∃ a : V → Bool, 7*Fintype.card C ≤ 8*satisfied f a := by
  classical
  by_contra! h
  have p := total_expected f
  have bound : (∑ a : V → Bool, 8*satisfied f a) < ∑ _a : V → Bool, 7*Fintype.card C :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun a _ => h a)
  rw [← Finset.mul_sum,p] at bound
  simp [nsmul_eq_mul,mul_comm,mul_left_comm,mul_assoc] at bound

end CLRS.ApproximationAlgorithms.RandomSAT
