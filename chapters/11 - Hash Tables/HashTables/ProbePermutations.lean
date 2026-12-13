import HashTables.ProbeLongest
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Perm

open Finset
open scoped BigOperators

namespace CLRS.HashTables.Probes

def restrictProbe (h : k ≤ m) (p : Equiv.Perm (Fin m)) : Fin k ↪ Fin m :=
  (Fin.castLEEmb h).trans p.toEmbedding

private theorem extend_as_perm (a b : Fin k ↪ Fin m) :
    ∃ p : Equiv.Perm (Fin m), ∀ i, p (a i) = b i := by
  classical
  let ea := Equiv.ofInjective a a.injective
  let eb := Equiv.ofInjective b b.injective
  let e := ea.symm.trans eb
  refine ⟨e.extendSubtype, fun i => ?_⟩
  rw [e.extendSubtype_apply_of_mem _ (show a i ∈ Set.range a from ⟨i,rfl⟩)]
  change b (ea.symm ⟨a i, _⟩) = b i
  rw [show (⟨a i, _⟩ : Set.range a) = ea i by rfl, Equiv.symm_apply_apply]

private noncomputable def fiberEquiv (h : k ≤ m) (a b : Fin k ↪ Fin m) :
    {p : Equiv.Perm (Fin m) // restrictProbe h p = a} ≃
      {p : Equiv.Perm (Fin m) // restrictProbe h p = b} := by
  classical
  let σ := Classical.choose (extend_as_perm a b)
  have he : ∀ i, σ (a i) = b i := Classical.choose_spec (extend_as_perm a b)
  refine
    { toFun := fun ⟨p,hp⟩ => ⟨p.trans σ, ?_⟩
      invFun := fun ⟨p,hp⟩ => ⟨p.trans σ.symm, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · apply Function.Embedding.ext
    intro i
    have hh := DFunLike.congr_fun hp i
    change p (Fin.castLE h i) = a i at hh
    change σ (p (Fin.castLE h i)) = b i
    exact (congrArg σ hh).trans (he i)
  · apply Function.Embedding.ext
    intro i
    have hh := DFunLike.congr_fun hp i
    change p (Fin.castLE h i) = b i at hh
    change σ.symm (p (Fin.castLE h i)) = a i
    rw [hh, ← he, Equiv.symm_apply_apply]
  · intro p
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact σ.symm_apply_apply _
  · intro p
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact σ.apply_symm_apply _

private theorem card_of_prefix_pred (h : k ≤ m) (P : (Fin k ↪ Fin m) → Prop)
    [DecidablePred P] :
    Fintype.card {p : Equiv.Perm (Fin m) // P (restrictProbe h p)} =
      Fintype.card {q : Fin k ↪ Fin m // P q} *
        Fintype.card {p : Equiv.Perm (Fin m) // restrictProbe h p = Fin.castLEEmb h} := by
  classical
  let p' : {p : Equiv.Perm (Fin m) // P (restrictProbe h p)} →
      {q : Fin k ↪ Fin m // P q} :=
    fun p => ⟨restrictProbe h p.val, p.property⟩
  let equiv (q : {q : Fin k ↪ Fin m // P q}) :
      {p // p' p = q} ≃ {p : Equiv.Perm (Fin m) // restrictProbe h p = q.val} :=
  {
    toFun p := ⟨p.val.val, congrArg Subtype.val p.property⟩
    invFun p := ⟨⟨p.val, p.property.symm ▸ q.property⟩, Subtype.ext p.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv p'), Fintype.card_sigma]
  trans (∑ _q : {q : Fin k ↪ Fin m // P q},
    Fintype.card {p : Equiv.Perm (Fin m) // restrictProbe h p = Fin.castLEEmb h})
  · apply sum_congr rfl
    intro q _
    exact Fintype.card_congr ((equiv q).trans (fiberEquiv h q.val (Fin.castLEEmb h)))
  · rw [sum_const, card_univ, smul_eq_mul]

private theorem card_full (h : k ≤ m) :
    Fintype.card (Equiv.Perm (Fin m)) =
      Fintype.card (Fin k ↪ Fin m) *
        Fintype.card {p : Equiv.Perm (Fin m) // restrictProbe h p = Fin.castLEEmb h} := by
  classical
  simpa only [Fintype.card_subtype_true] using card_of_prefix_pred h (fun _ => True)

/-- A uniformly random full probe permutation has the same occupied-prefix
law as uniform sampling without replacement up to the desired prefix length. -/
theorem full_permutation_tail (slots : Fin n ↪ Fin m) (h : k ≤ m) :
    (Fintype.card {p : Equiv.Perm (Fin m) // ∀ j : Fin k, p (Fin.castLE h j) ∈ Set.range slots} : ℝ) /
        (Fintype.card (Equiv.Perm (Fin m)) : ℝ) =
      occupiedPrefix m n k := by
  classical
  let P (p : Fin k ↪ Fin m) := ∀ j, p j ∈ Set.range slots
  change (Fintype.card {p : Equiv.Perm (Fin m) // P (restrictProbe h p)} : ℝ) / _ = _
  rw [card_of_prefix_pred h P, card_full h, occupiedPrefix_card slots k, Nat.cast_mul, Nat.cast_mul]
  have hc : (Fintype.card {p : Equiv.Perm (Fin m) // restrictProbe h p = Fin.castLEEmb h} : ℝ) ≠ 0 := by
    have inst : Nonempty {p : Equiv.Perm (Fin m) // restrictProbe h p = Fin.castLEEmb h} :=
      ⟨⟨Equiv.refl _, rfl⟩⟩
    exact_mod_cast Fintype.card_ne_zero
  rw [mul_div_mul_right _ _ hc]


/-- The scan counts each examined slot and terminates on the first empty
entry, or after the table is exhausted. -/
noncomputable def queryProbes (slots : Fin n ↪ Fin m) (p : Equiv.Perm (Fin m)) : ℕ :=
  min m ((List.ofFn p).findIdx (fun i => decide (i ∉ Set.range slots)) + 1)

theorem queryProbes_le (slots : Fin n ↪ Fin m) (p : Equiv.Perm (Fin m)) :
    queryProbes slots p ≤ m := min_le_left ..

theorem queryProbes_gt_iff (slots : Fin n ↪ Fin m) (p : Equiv.Perm (Fin m)) (hk : k < m) :
    k < queryProbes slots p ↔ ∀ j : Fin k, p (Fin.castLE hk.le j) ∈ Set.range slots := by
  classical
  unfold queryProbes
  rw [lt_min_iff]
  simp only [hk, true_and, Nat.lt_succ_iff]
  let xs := List.ofFn p
  let free (i : Fin m) := decide (i ∉ Set.range slots)
  change k ≤ xs.findIdx free ↔ _
  constructor
  · intro h j
    have hj : j.val < xs.findIdx free := j.isLt.trans_le h
    have key := List.not_of_lt_findIdx (xs := xs) (p := free) hj
    simpa [xs, free] using key
  · intro h
    apply List.le_findIdx_of_not (by simpa [xs] using hk)
    intro j hj
    simpa [xs, free] using h ⟨j,hj⟩

noncomputable def uniformWeight (Ω : Type*) [Fintype Ω] (_ : Ω) : ℝ :=
  1 / Fintype.card Ω

theorem uniformWeight_nonneg (Ω : Type*) [Fintype Ω] (ω : Ω) :
    0 ≤ uniformWeight Ω ω := by unfold uniformWeight; positivity

theorem uniformWeight_total (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    ∑ ω, uniformWeight Ω ω = 1 := by
  simp [uniformWeight, div_eq_mul_inv, Fintype.card_ne_zero]

theorem uniformWeight_indicator (Ω : Type*) [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    (∑ ω, if P ω then uniformWeight Ω ω else 0) =
      (Fintype.card {ω : Ω // P ω} : ℝ) / Fintype.card Ω := by
  classical
  rw [← sum_filter]
  simp [uniformWeight, Fintype.card_subtype, div_eq_mul_inv]

theorem queryProbes_tail (slots : Fin n ↪ Fin m) (hn : n < m) (k : ℕ) :
    above (uniformWeight (Equiv.Perm (Fin m))) (queryProbes slots) k =
      occupiedPrefix m n k := by
  classical
  by_cases hk : k < m
  · simp only [above, queryProbes_gt_iff slots _ hk]
    rw [uniformWeight_indicator, full_permutation_tail slots hk.le]
  · have hb (p : Equiv.Perm (Fin m)) : ¬ k < queryProbes slots p :=
      not_lt_of_ge ((queryProbes_le slots p).trans (Nat.le_of_not_gt hk))
    simp [above, hb, occupiedPrefix_too_long (show n < k by omega)]

/-- The theoretical tail-sum quantity is the expectation of the concrete
scan on a uniformly sampled full permutation. -/
theorem queryProbes_expectation (slots : Fin n ↪ Fin m) (h : n < m) :
    expectation (uniformWeight (Equiv.Perm (Fin m))) (queryProbes slots) =
      meanUnsuccessful m n := by
  rw [expectation_eq_sum_above _ _ m (queryProbes_le slots)]
  apply sum_congr rfl
  intro k _
  exact queryProbes_tail slots h k


theorem uniformWeight_prod (Ω Γ : Type*) [Fintype Ω] [Fintype Γ] (ω : Ω) (γ : Γ) :
    uniformWeight (Ω × Γ) (ω,γ) = uniformWeight Ω ω * uniformWeight Γ γ := by
  simp [uniformWeight, Fintype.card_prod, div_eq_mul_inv, mul_inv_rev, mul_comm]

/-- Conditioning on the previous history can change the occupied slots
arbitrarily. An independent, fresh uniform permutation still has the same
probe-count law when the occupied count is fixed. -/
theorem adaptive_probe_tail (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (slots : Ω → Fin n ↪ Fin m) (h : n < m) (k : ℕ) :
    above (uniformWeight (Ω × Equiv.Perm (Fin m))) (fun w => queryProbes (slots w.1) w.2) k =
      occupiedPrefix m n k := by
  unfold above
  rw [Fintype.sum_prod_type]
  simp only [uniformWeight_prod]
  have term (ω : Ω) (p : Equiv.Perm (Fin m)) :
      (if k < queryProbes (slots ω) p then
        uniformWeight Ω ω * uniformWeight (Equiv.Perm (Fin m)) p else 0) =
      uniformWeight Ω ω * (if k < queryProbes (slots ω) p then
        uniformWeight (Equiv.Perm (Fin m)) p else 0) := by
    split <;> simp
  simp only [term, ← mul_sum]
  change (∑ ω, uniformWeight Ω ω *
    above (uniformWeight (Equiv.Perm (Fin m))) (queryProbes (slots ω)) k) = _
  simp only [queryProbes_tail _ h, ← sum_mul, uniformWeight_total, one_mul]


private def omitCoordinate (i : Fin n) (α : Type*) :
    (Fin n → α) ≃ (({j : Fin n // j ≠ i} → α) × α) where
  toFun js := (fun j => js j.val, js i)
  invFun p j := if h : j = i then p.2 else p.1 ⟨j,h⟩
  left_inv js := by
    funext j
    by_cases h : j = i <;> simp [h]
  right_inv p := by
    apply Prod.ext
    · funext j
      simp [j.property]
    · simp

private theorem above_uniform_equiv {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (e : Ω ≃ Γ) (cost : Γ → ℕ) (k : ℕ) :
    above (uniformWeight Ω) (fun w => cost (e w)) k =
      above (uniformWeight Γ) cost k := by
  classical
  unfold above uniformWeight
  rw [Fintype.card_congr e]
  exact Fintype.sum_equiv e _ _ (by intro; rfl)

abbrev Tape (m n : ℕ) := Fin n → Equiv.Perm (Fin m)

/-- The occupied state before the ith insertion can depend on all preceding
tapes. Its set of addresses is specified by an embedding of the i live keys.
Using the larger type of tapes with the ith coordinate omitted also allows
noncausal choices without changing the probability estimate. -/
abbrev OccupiedHistory (m n : ℕ) :=
  (i : Fin n) → ({j : Fin n // j ≠ i} → Equiv.Perm (Fin m)) → (Fin i ↪ Fin m)

noncomputable def insertionCosts (slots : OccupiedHistory m n) (i : Fin n) (t : Tape m n) : ℕ :=
  queryProbes (slots i (fun j => t j.val)) (t i)

theorem insertionCosts_tail (slots : OccupiedHistory m n) (i : Fin n) (hi : i.val < m) (k : ℕ) :
    above (uniformWeight (Tape m n)) (insertionCosts slots i) k =
      occupiedPrefix m i k := by
  let e := omitCoordinate i (Equiv.Perm (Fin m))
  let cost := fun w : ({j : Fin n // j ≠ i} → Equiv.Perm (Fin m)) × Equiv.Perm (Fin m) =>
    queryProbes (slots i w.1) w.2
  change above (uniformWeight (Tape m n)) (fun w => cost (e w)) k = _
  rw [above_uniform_equiv e cost]
  exact adaptive_probe_tail _ (slots i) hi k

theorem independent_longest (slots : OccupiedHistory m n) (hn : 0 < n) (h : 2*n ≤ m) :
    above (uniformWeight (Tape m n)) (longest (insertionCosts slots)) (2*Nat.clog 2 n)
      ≤ 1/(n:ℝ) ∧
    expectation (uniformWeight (Tape m n)) (longest (insertionCosts slots))
      ≤ 2*(Nat.clog 2 n : ℝ) + 2/(n:ℝ) := by
  exact half_full_longest (uniformWeight_nonneg _) (uniformWeight_total _)
    (insertionCosts slots) hn h (fun _ _ => queryProbes_le ..)
    (fun i k => insertionCosts_tail slots i (by have := i.isLt; omega) k)

end CLRS.HashTables.Probes
