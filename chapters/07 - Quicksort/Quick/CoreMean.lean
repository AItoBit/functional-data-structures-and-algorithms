import Quick.CoreCost
import Quick.HybridCost
import Quick.ExpectRecurrence
import Mathlib.Algebra.BigOperators.Fin

/-! The finite expectation of the actual randomized Lomuto partition tree,
with a cutoff. Each node averages independently over its next legal pivot. -/
namespace CLRS.Quick.Core
open Finset
variable {α : Type*} [LinearOrder α]

def DistinctOn (p r : ℕ) (A : Arr α) : Prop := Set.InjOn A (Set.Icc p r)

omit [LinearOrder α] in
theorem Permutes.distinct {p r : ℕ} {A B : Arr α} (perm : Permutes p r A B)
    (h : DistinctOn p r A) : DistinctOn p r B := by
  obtain ⟨σ,s,f⟩ := perm
  have inside (i : ℕ) (hi : i ∈ Set.Icc p r) : σ i ∈ Set.Icc p r := by
    obtain ⟨a,b⟩ := hi
    by_contra! e
    have e' : σ i < p ∨ r < σ i := by
      change ¬ (p ≤ σ i ∧ σ i ≤ r) at e
      omega
    have := σ.injective (f _ e')
    omega
  intro i hi j hj e
  apply σ.injective
  apply h (inside i hi) (inside j hj)
  simpa only [s] using e

def smaller (p r : ℕ) (A : Arr α) (x : α) : ℕ :=
  ((Icc p r).filter fun i => A i < x).card

theorem smaller_perm {p r : ℕ} {A B : Arr α} (h : Permutes p r A B) (x : α) :
    smaller p r B x = smaller p r A x := by
  obtain ⟨σ,s,f⟩ := h
  apply card_equiv σ
  intro i
  have inside : (p ≤ i ∧ i ≤ r) ↔ (p ≤ σ i ∧ σ i ≤ r) := by
    constructor
    · intro ⟨a,b⟩
      by_contra! e
      have eo : σ i < p ∨ r < σ i := by omega
      have := σ.injective (f (σ i) eo)
      omega
    · intro ⟨a,b⟩
      by_contra! e
      have eo : i < p ∨ r < i := by omega
      have := f i eo
      omega
  simp only [mem_filter,mem_Icc,s]
  rw [inside]

theorem smaller_strict {p r : ℕ} {A : Arr α} {i j : ℕ} (a : p ≤ i) (b : i ≤ r)
    (h : A i < A j) : smaller p r A (A i) < smaller p r A (A j) := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro l hl
    obtain ⟨x,y⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨x,y.trans h⟩
  · intro e
    have e' : i ∈ (Icc p r).filter (fun l => A l < A i) :=
      e.symm ▸ mem_filter.mpr ⟨mem_Icc.mpr ⟨a,b⟩,h⟩
    exact (lt_irrefl _) (mem_filter.mp e').2

theorem rank_of_partition {p q r : ℕ} {A : Arr α} (h : Parted p q r A)
    (d : DistinctOn p r A) : smaller p r A (A q) = q-p := by
  obtain ⟨pq,qr,lo,hi⟩ := h
  have e : (Icc p r).filter (fun i => A i < A q) = Ico p q := by
    ext i
    simp only [mem_filter,mem_Icc,mem_Ico]
    constructor
    · rintro ⟨⟨a,b⟩,c⟩
      refine ⟨a,?_⟩
      apply lt_of_not_ge
      intro t
      rcases t.eq_or_lt with e|e
      · exact (lt_irrefl _) (e ▸ c)
      · exact lt_asymm (hi i e b) c
    · rintro ⟨a,b⟩
      exact ⟨⟨a,by omega⟩,(lo i a b).lt_of_ne (by
        intro e
        have := d (show i ∈ Set.Icc p r from ⟨a,by omega⟩)
          (show q ∈ Set.Icc p r from ⟨pq,qr⟩) e
        omega)⟩
  rw [smaller,e,Nat.card_Ico]

def rankSelection (p r : ℕ) (A : Arr α) (h : p ≤ r) (i : Fin (r+1-p)) :
    Fin (r+1-p) :=
  ⟨(randomPartition p r A i).1-p,by have := (randomPartition_spec p r A h i).1.2.1; omega⟩

theorem rankSelection_eq {p r : ℕ} {A : Arr α} (h : p ≤ r) (d : DistinctOn p r A)
    (i : Fin (r+1-p)) : (rankSelection p r A h i).val = smaller p r A (A (p+i.val)) := by
  let z := randomPartition p r A i
  obtain ⟨s,e,f⟩ := randomPartition_spec p r A h i
  change z.1-p = _
  rw [← e,← smaller_perm f,rank_of_partition s (f.distinct d)]

theorem rankSelection_injective {p r : ℕ} {A : Arr α} (h : p ≤ r) (d : DistinctOn p r A) :
    Function.Injective (rankSelection p r A h) := by
  intro i j e
  have e' := congrArg Fin.val e
  rw [rankSelection_eq h d,rankSelection_eq h d] at e'
  have ix := i.isLt
  have jx := j.isLt
  rcases lt_trichotomy (A (p+i.val)) (A (p+j.val)) with ab|ab|ab
  · exact False.elim ((smaller_strict (p:=p) (r:=r) (by omega) (by omega) ab).ne e')
  · have g := d (show p+i.val ∈ Set.Icc p r from ⟨by omega,by omega⟩)
      (show p+j.val ∈ Set.Icc p r from ⟨by omega,by omega⟩) ab
    exact Fin.ext (by omega)
  · exact False.elim ((smaller_strict (p:=p) (r:=r) (by omega) (by omega) ab).ne' e')

noncomputable def rankEquiv {p r : ℕ} {A : Arr α} (h : p ≤ r) (d : DistinctOn p r A) :
    Fin (r+1-p) ≃ Fin (r+1-p) :=
  Equiv.ofBijective _ ⟨rankSelection_injective h d,Finite.surjective_of_injective (rankSelection_injective h d)⟩

/-- 7.3. Conditional on the input block, each rank occurs exactly once
among the equally likely pivot options. -/
theorem rank_fiber {p r : ℕ} {A : Arr α} (h : p ≤ r) (d : DistinctOn p r A)
    (q : Fin (r+1-p)) : ∃! i, rankSelection p r A h i = q :=
  ⟨(rankEquiv h d).symm q,(rankEquiv h d).apply_symm_apply q,
    fun _ hi => (rankEquiv h d).injective (hi.trans ((rankEquiv h d).apply_symm_apply q).symm)⟩

/-- The expected charged comparisons. Independence permits summing
the two child expectations, even though the deterministic execution
sorts the left before the right. The frame property keeps the right
input intact during the left call. -/
noncomputable def meanActual (k p r : ℕ) (A : Arr α) : ℝ :=
  if h : 0 < p ∧ p < r ∧ k ≤ r+1-p then
    (r-p:ℕ) + (∑ i : Fin (r+1-p),
      let z := randomPartition p r A i
      have _bound := (randomPartition_spec p r A h.2.1.le i).1
      meanActual k p (z.1-1) z.2 + meanActual k (z.1+1) r z.2) / ((r+1-p:ℕ):ℝ)
  else 0
termination_by r+1-p
decreasing_by all_goals have := _bound.1; have := _bound.2.1; omega

theorem meanActual_eq (k p r : ℕ) (A : Arr α) (hk : 2 ≤ k) (hp : 0 < p)
    (d : DistinctOn p r A) : meanActual k p r A = Hybrid.mean k (r+1-p) := by
  by_cases hn : k ≤ r+1-p
  · have pr : p < r := by omega
    let n := r+1-p
    let e := rankEquiv pr.le d
    let F (i : Fin n) : ℝ := Hybrid.mean k i.val + Hybrid.mean k (n-1-i.val)
    have summand (i : Fin n) :
        (let z := randomPartition p r A i
         meanActual k p (z.1-1) z.2 + meanActual k (z.1+1) r z.2) = F (e i) := by
      let z := randomPartition p r A i
      obtain ⟨H,_,P⟩ := randomPartition_spec p r A pr.le i
      have lo : p ≤ z.1 := H.1
      have hi : z.1 ≤ r := H.2.1
      have d' := P.distinct d
      have dl : DistinctOn p (z.1-1) z.2 := by
        intro a ha b hb h
        exact d' ⟨ha.1,by have := ha.2; omega⟩ ⟨hb.1,by have := hb.2; omega⟩ h
      have dr : DistinctOn (z.1+1) r z.2 := by
        intro a ha b hb h
        exact d' ⟨by have := ha.1; omega,ha.2⟩ ⟨by have := hb.1; omega,hb.2⟩ h
      change meanActual k p (z.1-1) z.2 + meanActual k (z.1+1) r z.2 = F (e i)
      rw [meanActual_eq k p (z.1-1) z.2 hk hp dl,
        meanActual_eq k (z.1+1) r z.2 hk (by omega) dr]
      change Hybrid.mean k (z.1-1+1-p) + Hybrid.mean k (r+1-(z.1+1)) =
        Hybrid.mean k (z.1-p) + Hybrid.mean k (r+1-p-1-(z.1-p))
      congr 2 <;> omega
    have charge : (∑ i : Fin n, F (e i)) = 2 * ∑ i ∈ range n, Hybrid.mean k i := by
      rw [e.sum_comp]
      change (∑ i : Fin n, (Hybrid.mean k i.val + Hybrid.mean k (n-1-i.val))) = _
      rw [sum_add_distrib,Fin.sum_univ_eq_sum_range (Hybrid.mean k), Fin.sum_univ_eq_sum_range (fun j => Hybrid.mean k (n-1-j)),sum_range_reflect]
      ring
    rw [meanActual,dif_pos ⟨hp,pr,hn⟩,Hybrid.mean_step hk hn]
    dsimp only
    have s : (∑ i : Fin n,
      let z := randomPartition p r A i
      meanActual k p (z.1-1) z.2 + meanActual k (z.1+1) r z.2) =
      (∑ i : Fin n, F (e i)) := sum_congr rfl fun i _ => summand i
    change (r-p:ℕ) + _ / (n:ℝ) = (n:ℝ)-1 + _
    rw [s,charge]
    have hn' : n = r-p+1 := by unfold n; omega
    have toll : ((r-p:ℕ):ℝ) = (n:ℝ)-1 := by rw [hn',Nat.cast_add]; norm_num
    rw [toll]
    ring
  · rw [meanActual,dif_neg (by omega),Hybrid.mean_base (by omega)]
termination_by r+1-p
decreasing_by all_goals dsimp [z] at *; omega

theorem hybrid_two_eq (n : ℕ) : Hybrid.mean 2 n = Expect.cost n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : 2 ≤ n
    · rw [Hybrid.mean_step (by decide : 2 ≤ 2) h, Expect.recurrence (by omega)]
      have e : (∑ i ∈ range n, Hybrid.mean 2 i) = ∑ i ∈ range n, Expect.cost i :=
        sum_congr rfl fun i hi => ih i (mem_range.mp hi)
      rw [e]
      ring
    · have h' : n = 0 ∨ n = 1 := by omega
      rw [Hybrid.mean_base (by omega : n < 2)]
      rcases h' with rfl|rfl <;> simp [Expect.cost_zero,Expect.cost_one]

/-- Expected comparisons in an actual distinct-key Lomuto block. -/
theorem meanActual_uncut {p r : ℕ} (A : Arr α) (hp : 0 < p) (d : DistinctOn p r A) :
    meanActual 2 p r A = Expect.cost (r+1-p) :=
  (meanActual_eq 2 p r A (by decide) hp d).trans (hybrid_two_eq _)

end CLRS.Quick.Core
