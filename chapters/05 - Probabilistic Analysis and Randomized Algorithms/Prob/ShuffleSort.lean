import Prob.Shuffle
import Mathlib.Data.Fin.Tuple.Sort

/-! # Priority sorting

Orders are counted in the finite sample space of all priority assignments.
Relabeling positions gives a bijection of fibers. The same argument applies
after augmenting each key with an independent random permutation rank. -/

namespace CLRS.Prob.Shuffle
open Finset Equiv
variable {n : ℕ}

/-- An explicit conditional probability under the uniform finite law. -/
noncomputable def given {Ω : Type*} (s : Finset Ω) (f : Ω → Order n) (σ : Order n) : ℝ :=
  (#{x ∈ s | f x = σ} : ℝ) / s.card

theorem exchangeable {Ω : Type*} (s : Finset Ω) (hs : s.Nonempty)
    (f : Ω → Order n) (act : Order n → Perm Ω)
    (stable : ∀ g x, act g x ∈ s ↔ x ∈ s)
    (cov : ∀ g x, x ∈ s → f (act g x) = g * f x)
    (σ : Order n) : given s f σ = 1 / (n.factorial:ℝ) := by
  have same (τ : Order n) : #{x ∈ s | f x = τ} = #{x ∈ s | f x = σ} := by
    let g := σ * τ⁻¹
    apply Finset.card_equiv (act g)
    intro x
    simp only [mem_filter, stable]
    by_cases h : x ∈ s
    · simp [h, cov g x h, g, mul_assoc, inv_mul_eq_one, eq_comm]
    · simp [h]
  have count : #s = n.factorial * #{x ∈ s | f x = σ} := by
    have hm : Set.MapsTo f (s : Set Ω) (univ : Finset (Order n)) := fun x _ => mem_univ (f x)
    calc
      #s = ∑ τ : Order n, #{x ∈ s | f x = τ} := card_eq_sum_card_fiberwise hm
      _ = ∑ _τ : Order n, #{x ∈ s | f x = σ} := sum_congr rfl fun τ _ => same τ
      _ = _ := by rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,smul_eq_mul]
  unfold given
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne')
    (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'), one_mul, mul_comm]
  exact_mod_cast count.symm

/-- Slot j receives the input item whose index is sortBy P j. -/
def sortBy {α : Type*} [LinearOrder α] (P : Fin n → α) := Tuple.sort P

theorem sorted {α : Type*} [LinearOrder α] (P : Fin n → α) : Monotone (P ∘ sortBy P) :=
  Tuple.monotone_sort _

theorem relabel_sort {α : Type*} [LinearOrder α] (P : Fin n → α)
    (h : Function.Injective P) (g : Order n) :
    sortBy (P ∘ g.symm) = g * sortBy P := by
  ext1 i
  apply g.symm.injective
  apply h
  rw [Perm.mul_apply, Equiv.symm_apply_apply]
  exact congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort (f:=P) (σ:=g.symm)) i

def relabel {α : Type*} (g : Order n) : Perm (Fin n → α) :=
  Equiv.arrowCongr g (Equiv.refl _)

theorem relabel_inj {α : Type*} (g : Order n) (P : Fin n → α) :
    Function.Injective (relabel g P) ↔ Function.Injective P := by
  constructor
  · intro h i j he
    apply g.injective
    apply h
    simpa [relabel] using he
  · exact fun h => h.comp g.symm.injective

open scoped Classical in
noncomputable def distinct (n d : ℕ) : Finset (Fin n → Fin d) :=
  univ.filter Function.Injective

/-- Lemma 5.4. The key alphabet can be any cardinality at least n. -/
theorem priority_uniform {d : ℕ} (h : n ≤ d) (σ : Order n) :
    given (distinct n d) sortBy σ = 1 / (n.factorial:ℝ) := by
  classical
  apply exchangeable _ _ _ relabel _ _ σ
  · refine ⟨Fin.castLE h, ?_⟩
    simp only [distinct,mem_filter,mem_univ,true_and]
    exact (Fin.castLEEmb h).injective
  · intro g P
    simp [distinct,relabel_inj]
  · intro g P hP
    exact relabel_sort P (mem_filter.mp hP).2 g

theorem cubic_uniform (σ : Order n) :
    given (distinct n (n^3)) sortBy σ = 1 / (n.factorial:ℝ) :=
  priority_uniform (Nat.le_self_pow (by decide) _) σ

/-- Exercise 5.3-6. Use a fresh Fisher–Yates trace to break ties. -/
def tieKey {α : Type*} (P : Fin n → α) (t : Trace n) (i : Fin n) : α ×ₗ Fin n :=
  toLex (P i, fisher n t i)

def tieSort {α : Type*} [LinearOrder α] (P : Fin n → α) (t : Trace n) : Order n :=
  sortBy (tieKey P t)

theorem tie_respects_priorities {α : Type*} [LinearOrder α] (P : Fin n → α) (t : Trace n) :
    Monotone (P ∘ tieSort P t) := by
  intro i j h
  rcases Prod.Lex.toLex_le_toLex.mp (sorted (tieKey P t) h) with e | e
  · exact e.le
  · exact e.1.le

private noncomputable def renameTrace (g : Order n) : Perm (Trace n) :=
  ((fisherEquiv n).trans (Equiv.mulRight g⁻¹)).trans (fisherEquiv n).symm

theorem tie_cov {α : Type*} [LinearOrder α] (P : Fin n → α) (t : Trace n) (g : Order n) :
    tieSort (relabel g P) (renameTrace g t) = g * tieSort P t := by
  have hi : Function.Injective (tieKey P t) := by
    intro i j e
    exact (fisher n t).injective (congrArg (fun x => (ofLex x).2) e)
  have he : tieKey (relabel g P) (renameTrace g t) = tieKey P t ∘ g.symm := by
    have hu : fisher n (renameTrace g t) = fisher n t * g⁻¹ :=
      (fisherEquiv n).apply_symm_apply ((fisherEquiv n) t * g⁻¹)
    funext i
    unfold tieKey
    rw [hu]
    rfl
  unfold tieSort
  rw [he, relabel_sort _ hi]

/-- Tie handling stays uniform under any nonempty, label-invariant
conditioning event, in particular on assignments with duplicates. -/
theorem tie_conditioned {d : ℕ} (s : Finset (Fin n → Fin d)) (h : s.Nonempty)
    (hr : ∀ (g : Order n) (P : Fin n → Fin d), relabel g P ∈ s ↔ P ∈ s)
    (σ : Order n) :
    given (s ×ˢ (univ : Finset (Trace n))) (fun x => tieSort x.1 x.2) σ =
      1 / (n.factorial:ℝ) := by
  refine exchangeable _ ?_ _ (fun g => Equiv.prodCongr (relabel g) (renameTrace g)) ?_ ?_ σ
  · exact h.product ⟨(fisherEquiv n).symm 1, mem_univ _⟩
  · intro g x; simp [hr]
  · exact fun g x _ => tie_cov x.1 x.2 g

theorem tie_uniform (σ : Order n) :
    chance (fun x : (Fin n → Fin (n^3)) × Trace n => tieSort x.1 x.2 = σ) =
      1 / (n.factorial:ℝ) := by
  have h : (univ : Finset (Fin n → Fin (n^3))).Nonempty :=
    ⟨Fin.castLE (Nat.le_self_pow (by decide) _), mem_univ _⟩
  simpa only [univ_product_univ,given,card_univ,chance] using
    tie_conditioned _ h (by simp) σ

open scoped Classical in
/-- Condition even on the occurrence of some tie. This event is nonempty
for at least two positions and any nonempty finite key alphabet. -/
theorem duplicate_uniform {d : ℕ} [NeZero d] (hn : 2 ≤ n) (σ : Order n) :
    given ((univ.filter (fun P : Fin n → Fin d => ¬Function.Injective P)) ×ˢ
      (univ : Finset (Trace n))) (fun x => tieSort x.1 x.2) σ = 1 / (n.factorial:ℝ) := by
  apply tie_conditioned
  · refine ⟨fun _ => 0, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro hi
    have e := hi (a₁:=⟨0,by omega⟩) (a₂:=⟨1,by omega⟩) rfl
    simp at e
  · intro g P
    simp [relabel_inj]

/-- The example on p. 124, converted back to one-based item labels. -/
theorem sort_example :
    (fun i => (sortBy (![36,3,62,19] : Fin 4 → ℕ) i).val+1) = ![2,4,1,3] := by
  let σ : Order 4 := Equiv.mk ![1,3,0,2] ![2,0,3,1]
    (by intro i; revert i; decide) (by intro i; revert i; decide)
  have e : σ = sortBy (![36,3,62,19] : Fin 4 → ℕ) := by
    apply Tuple.eq_sort_iff.mpr
    constructor
    · change ∀ i j : Fin 4, i ≤ j →
        (![36,3,62,19] : Fin 4 → ℕ) (σ i) ≤ (![36,3,62,19] : Fin 4 → ℕ) (σ j)
      decide +revert
    · decide +revert
  rw [← e]
  clear e
  funext i
  revert i
  decide +revert

end CLRS.Prob.Shuffle
