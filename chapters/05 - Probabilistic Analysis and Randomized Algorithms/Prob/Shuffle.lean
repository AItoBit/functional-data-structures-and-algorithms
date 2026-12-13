import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp

/-! # §5.3 · Randomize in place

An array permutation maps each output position to the original position read.
A trace records independent uniform choices in successive suffixes. The
product of finite uniform laws gives every complete trace the same mass.
The proof counts traces, including those for the unfinished suffix. -/

namespace CLRS.Prob.Shuffle
open Finset Equiv

abbrev Order (n : ℕ) := Perm (Fin n)

open scoped Classical in
noncomputable def chance {Ω : Type*} [Fintype Ω] (event : Ω → Prop) [DecidablePred event] : ℝ :=
  (#{x | event x} : ℝ) / Fintype.card Ω

/-- At each step draw the relative index of the selected position in the suffix. -/
def Trace : ℕ → Type
  | 0 => Unit
  | n+1 => Fin (n+1) × Trace n

instance traces : (n : ℕ) → Fintype (Trace n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeProd _ _ (Fin.fintype (n+1)) (traces n)

/-- Swap the first position with j, then use τ on the remaining positions. -/
def swapThen {n : ℕ} (j : Fin (n+1)) (τ : Order n) : Order (n+1) :=
  Perm.decomposeFin.symm (j,τ)

@[simp] theorem swapThen_first {n : ℕ} (j : Fin (n+1)) (τ : Order n) :
    swapThen j τ 0 = j := Perm.decomposeFin_symm_apply_zero j τ

@[simp] theorem swapThen_tail {n : ℕ} (j : Fin (n+1)) (τ : Order n) (i : Fin n) :
    swapThen j τ i.succ = Equiv.swap 0 j (τ i).succ :=
  Perm.decomposeFin_symm_apply_succ τ j i

/-- Execute up to k swaps. An input array A is read as A ∘ run n k t. -/
def run : (n : ℕ) → ℕ → Trace n → Order n
  | 0, _, _ => 1
  | _+1, 0, _ => 1
  | n+1, k+1, (j,t) => swapThen j (run n k t)

def fisher (n : ℕ) := run n n

theorem frozen_prefix (n k : ℕ) (t : Trace n) (i : Fin n) (hi : i.val < k) :
    run n k t i = fisher n t i := by
  induction n generalizing k with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rcases t with ⟨j,t⟩
      cases i using Fin.cases with
      | zero => simp [fisher,run]
      | succ i =>
        have hx := ih k t i (by simpa using hi)
        simp only [fisher,run,swapThen_tail]
        rw [hx]; rfl

theorem fisher_bijective (n : ℕ) : Function.Bijective (fisher n) := by
  induction n with
  | zero =>
    exact ⟨fun x y _ => by cases x; cases y; rfl,
      fun y => ⟨(), Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    let e := Equiv.prodCongr (Equiv.refl (Fin (n+1))) (Equiv.ofBijective _ ih)
    exact (e.trans Perm.decomposeFin.symm).bijective

noncomputable def fisherEquiv (n : ℕ) : Trace n ≃ Order n := Equiv.ofBijective _ (fisher_bijective n)

theorem tracenum (n : ℕ) : Fintype.card (Trace n) = n.factorial := by
  rw [Fintype.card_congr (fisherEquiv n), Fintype.card_perm, Fintype.card_fin]

theorem uniform_equiv {n : ℕ} {Ω : Type*} [Fintype Ω] (e : Ω ≃ Order n) (σ : Order n) :
    chance (fun t => e t = σ) = 1 / (n.factorial:ℝ) := by
  classical
  unfold chance
  have he : univ.filter (fun t => e t = σ) = {e.symm σ} := by
    ext x; simp [Equiv.apply_eq_iff_eq_symm_apply]
  rw [he,card_singleton,Nat.cast_one,Fintype.card_congr e,Fintype.card_perm,Fintype.card_fin]

/-- Lemma 5.5. Every specified result has exactly one generating trace. -/
theorem fisher_uniform {n : ℕ} (σ : Order n) :
    chance (fun t => fisher n t = σ) = 1 / (n.factorial:ℝ) :=
  uniform_equiv (fisherEquiv n) σ

private theorem tail_card (n k : ℕ) :
    #{x : Fin n | k ≤ x.val} = n-k := by
  by_cases hk : k < n
  · have eq : ({x : Fin n | k ≤ x.val} : Finset (Fin n)) = Ici ⟨k,hk⟩ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_Ici]
      rfl
    rw [eq, Fin.card_Ici]
  · have eq : ({x : Fin n | k ≤ x.val} : Finset (Fin n)) = ∅ := by
      ext i
      simp
      omega
    rw [eq,card_empty]; omega

/-- Count completions of any prescribed initial block. The map takes the
relative permutation of a completed output and the prescribed order. -/
theorem prefix_count {n : ℕ} (k : ℕ) (σ : Order n) :
    #{t : Trace n | ∀ i : Fin n, i.val < k → run n k t i = σ i} = (n-k).factorial := by
  rw [← tail_card n k, ← card_perms_of_finset]
  let e := (fisherEquiv n).trans (Equiv.mulLeft σ⁻¹)
  have he (t : Trace n) (i : Fin n) : e t i = i ↔ fisher n t i = σ i :=
    (Equiv.symm_apply_eq σ).trans Iff.rfl
  apply Finset.card_equiv e
  intro t
  simp only [mem_filter, mem_univ, true_and, mem_perms_of_finset_iff]
  constructor
  · intro h i hi
    by_contra! hlt
    exact hi ((he t i).mpr ((frozen_prefix n k t i hlt).symm.trans (h i hlt)))
  · intro h i hi
    rw [frozen_prefix n k t i hi, ← he]
    by_contra hn
    exact not_le.mpr hi (h hn)

/-- The probability in the loop invariant, including the empty prefix. -/
theorem prefix_probability {n : ℕ} (k : ℕ) (σ : Order n) :
    chance (fun t => ∀ i : Fin n, i.val < k → run n k t i = σ i) =
      ((n-k).factorial:ℝ) / n.factorial := by
  unfold chance
  rw [prefix_count,tracenum]

theorem extend_order {n k : ℕ} (h : k ≤ n) (u : Fin k ↪ Fin n) :
    ∃ σ : Order n, ∀ i : Fin k, σ (Fin.castLE h i) = u i := by
  classical
  let a := Equiv.ofInjective (Fin.castLE h) (Fin.castLEEmb h).injective
  let b := Equiv.ofInjective u u.injective
  let e := a.symm.trans b
  refine ⟨e.extendSubtype, fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e _ (Set.mem_range_self i)]
  change (e (a i)).val = _
  rw [show e (a i) = b i from by simp [e]]
  rfl

/-- Every k-permutation, expressed as an arbitrary injection, has this law. -/
theorem invariant {n k : ℕ} (h : k ≤ n) (u : Fin k ↪ Fin n) :
    chance (fun t => ∀ i : Fin k, run n k t (Fin.castLE h i) = u i) =
      ((n-k).factorial:ℝ) / n.factorial := by
  obtain ⟨σ,hσ⟩ := extend_order h u
  rw [← prefix_probability k σ]
  unfold chance
  congr 3
  ext t
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro e i hi
    exact (e ⟨i.val,hi⟩).trans (hσ _).symm
  · intro e i
    exact (e (Fin.castLE h i) i.isLt).trans (hσ i)

/-- Exercise 5.3-1. Do the initial swap outside the remaining k iterations. -/
def initialized (n k : ℕ) (t : Trace (n+1)) : Order (n+1) :=
  swapThen t.1 (run n k t.2)

theorem initial_swap (n : ℕ) (t : Trace (n+1)) :
    initialized n 0 t = Equiv.swap 0 t.1 := by
  cases n <;> simp [initialized,run,swapThen]

theorem initialized_invariant {n k : ℕ} (h : k ≤ n) (u : Fin (k+1) ↪ Fin (n+1)) :
    chance (fun t => ∀ i : Fin (k+1),
      initialized n k t (Fin.castLE (Nat.succ_le_succ h) i) = u i) =
      ((n-k).factorial:ℝ) / (n+1).factorial := by
  simpa only [Nat.succ_sub_succ_eq_sub] using invariant (Nat.succ_le_succ h) u

theorem initialized_uniform {n : ℕ} (σ : Order (n+1)) :
    chance (fun t => initialized n n t = σ) = 1 / ((n+1).factorial:ℝ) :=
  fisher_uniform σ

/-- Product counting justifies the interpretation of a trace as fresh
uniform draws, even when conditioning on an arbitrary suffix event. -/
theorem first_independent {n : ℕ} (j : Fin (n+1)) (ev : Trace n → Prop) [DecidablePred ev] :
    chance (fun t : Trace (n+1) => t.1 = j ∧ ev t.2) =
      (1 / ((n:ℝ)+1)) * chance ev := by
  unfold chance
  change (#{t : Fin (n+1) × Trace n | t.1 = j ∧ ev t.2} : ℝ) /
    Fintype.card (Fin (n+1) × Trace n) = _
  rw [← univ_product_univ,filter_product (· = j) ev,card_product,
    Fintype.card_prod,Fintype.card_fin]
  have e : univ.filter (· = j) = {j} := by ext i; simp
  simp [e, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- Count a unit for each draw and its swap, including a possible self-swap. -/
def measured : (n : ℕ) → ℕ → Trace n → Order n × ℕ
  | 0, _, _ => (1,0)
  | _+1, 0, _ => (1,0)
  | n+1, k+1, (j,t) =>
    let tail := measured n k t
    (swapThen j tail.1, tail.2+1)

theorem measured_spec (n k : ℕ) (t : Trace n) :
    measured n k t = (run n k t, min n k) := by
  induction n generalizing k with
  | zero => simp [measured,run]
  | succ n ih =>
    cases k with
    | zero => simp [measured,run]
    | succ k =>
      rcases t with ⟨j,t⟩
      simp only [measured,run,ih,Nat.succ_min_succ]

theorem linear_work (n : ℕ) (t : Trace n) :
    measured n n t = (fisher n t, n) := by simp [measured_spec,fisher]

end CLRS.Prob.Shuffle
