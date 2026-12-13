import Prob.Bins

/-! # Random search with replacement and the coupon collector

The executable procedure reads a tape of independent uniform indices.
An empty remaining set signals termination. A nonempty one means another
tape segment is needed. The proofs use expectations of truncated probe
counts and prove convergence and vanishing timeout probability. -/

open Finset Filter Topology
namespace CLRS.Prob.Search
open Bins

variable {n : ℕ}

structure Report (n : ℕ) where
  left : Finset (Fin n)
  probes : ℕ
  answer : Option (Fin n)

def advance (hit : Fin n → Bool) (s : Finset (Fin n)) (i : Fin n) :=
  if hit i then ∅ else s.erase i

/-- Problem 5-2(a). The test can be supplied as an array comparison.
A repeated miss leaves the search state unchanged, at the price of one probe. -/
def run (hit : Fin n → Bool) (s : Finset (Fin n)) : List (Fin n) → Report n
  | [] => ⟨s,0,none⟩
  | i::w =>
    if s = ∅ then ⟨∅,0,none⟩
    else
      let r := run hit (advance hit s i) w
      ⟨r.left, r.probes+1, if hit i then some i else r.answer⟩

def randomSearch {α : Type*} [DecidableEq α] (A : Fin n → α) (x : α) (w : List (Fin n)) :=
  run (fun i => decide (A i = x)) univ w

variable (hit : Fin n → Bool) (s : Finset (Fin n))

def targets : Finset (Fin n) := univ.filter (fun i => hit i)

@[simp] theorem target_iff (i : Fin n) : i ∈ targets hit ↔ hit i = true := by
  simp [targets]

@[simp] theorem run_empty (w : List (Fin n)) :
    run hit ∅ w = ⟨∅,0,none⟩ := by cases w <;> simp [run]

theorem answer_spec (w : List (Fin n)) (hs : targets hit ⊆ s) :
    (run hit s w).answer = w.find? hit := by
  induction w generalizing s with
  | nil => rfl
  | cons i w ih =>
    by_cases h : s = ∅
    · rw [h, run_empty]
      exact (List.find?_eq_none.mpr fun j _ hj =>
        (not_mem_empty j) (h ▸ hs ((target_iff _ _).mpr hj))).symm
    rw [run, if_neg h, List.find?_cons]
    cases hi : hit i
    · simpa [advance, hi] using (ih (s.erase i) (subset_erase.mpr ⟨hs, by simp [hi]⟩))
    · simp [hi]

/-- Every input has been checked or a hit has been seen precisely when
the procedure finishes. This equivalence also holds on tapes with duplicates. -/
theorem done_iff (w : List (Fin n)) :
    (run hit s w).left = ∅ ↔ (∃ i ∈ w, hit i = true) ∨ ∀ i ∈ s, i ∈ w := by
  induction w generalizing s with
  | nil =>
    simp [run, Finset.eq_empty_iff_forall_not_mem]
  | cons i w ih =>
    by_cases h : s = ∅
    · simp [h]
    rw [run, if_neg h]
    cases hi : hit i
    · simp only [advance, hi, Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons,
        Finset.mem_erase]
      constructor
      · rintro (⟨j,hj,hk⟩|hs)
        · exact Or.inl ⟨j,Or.inr hj,hk⟩
        · exact Or.inr fun j hj => or_iff_not_imp_left.mpr fun hne => hs j ⟨hne,hj⟩
      · rintro (⟨j,hj|hj,hk⟩|hs)
        · subst j; simp [hi] at hk
        · exact Or.inl ⟨j,hj,hk⟩
        · exact Or.inr fun j hj => (hs j hj.2).resolve_left hj.1
    · simp [advance, hi]

theorem randomSearch_correct {α : Type*} [DecidableEq α] (A : Fin n → α) (x : α)
    (w : List (Fin n)) :
    (randomSearch A x w).answer = w.find? (fun i => decide (A i = x)) ∧
    ((randomSearch A x w).left = ∅ ↔ (∃ i ∈ w, A i = x) ∨ ∀ i : Fin n, i ∈ w) := by
  exact ⟨answer_spec _ _ _ (subset_univ _), by simp [randomSearch,done_iff]⟩

theorem pending_probes (w : List (Fin n)) (h : (run hit s w).left ≠ ∅) :
    (run hit s w).probes = w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons i w ih =>
    by_cases hs : s = ∅
    · simp [hs] at h
    simp only [run, if_neg hs, List.length_cons] at h ⊢
    rw [ih _ h]

noncomputable section

/-- A potential for each live state. Without any match we must collect
all remaining indices. Otherwise we stop on the first successful toss. -/
def V (s : Finset (Fin n)) : ℝ :=
  if targets hit = ∅ then n * H s.card
  else if s = ∅ then 0 else (n:ℝ) / (targets hit).card

@[simp] theorem V_empty : V hit ∅ = 0 := by simp [V]
theorem V_nonneg : 0 ≤ V hit s := by
  unfold V
  split
  · exact mul_nonneg (by positivity) (H_nonneg _)
  · split <;> positivity

private theorem next_contains (hs : targets hit ⊆ s) {i : Fin n} (hi : hit i = false) :
    targets hit ⊆ s.erase i := subset_erase.mpr ⟨hs, by simp [hi]⟩

/-- The expected potential decreases by exactly one on every live step. -/
theorem bellman (hn : 0 < n) (hs : targets hit ⊆ s) (h : s ≠ ∅) :
    1 + (n:ℝ)⁻¹ * ∑ i, V hit (advance hit s i) = V hit s := by
  by_cases ht : targets hit = ∅
  · have step (i : Fin n) : V hit (advance hit s i) =
        if i ∈ s then (n:ℝ) * H (s.card-1) else n * H s.card := by
      have hi : hit i = false := by
        have hni : i ∉ targets hit := by simp [ht]
        simpa using hni
      by_cases hm : i ∈ s
      · simp [V, ht, advance, hi, hm, card_erase_of_mem hm]
      · simp [V, ht, advance, hi, hm, erase_eq_of_not_mem hm]
    simp_rw [step]
    rw [sum_hit, V, if_pos ht]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h))
    rw [hk, Nat.succ_eq_add_one, Nat.add_sub_cancel, H_succ, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  · have step (i : Fin n) : V hit (advance hit s i) =
        if i ∈ targets hit then 0 else (n:ℝ) / (targets hit).card := by
      cases hi : hit i
      · have hv : s.erase i ≠ ∅ := ((nonempty_iff_ne_empty.mpr ht).mono
          (next_contains hit s hs hi)).ne_empty
        simp [V, advance, hi, ht, hv]
      · simp [advance, hi]
    simp_rw [step]
    rw [sum_hit, V, if_neg ht, if_neg h]
    have hp : (targets hit).card ≠ 0 := card_ne_zero.mpr (nonempty_iff_ne_empty.mpr ht)
    field_simp

def probes (w : List (Fin n)) : ℝ := (run hit s w).probes
def residual (w : List (Fin n)) : ℝ := V hit (run hit s w).left
def pending (w : List (Fin n)) : ℝ := if (run hit s w).left = ∅ then 0 else 1

/-- Finite-horizon conservation of expected cost, including unfinished tapes. -/
theorem accounting (hn : 0 < n) (t : ℕ) (hs : s = ∅ ∨ targets hit ⊆ s) :
    mean t (probes hit s) + mean t (residual hit s) = V hit s := by
  rw [← mean_add]
  induction t generalizing s with
  | zero => simp [probes, residual, run]
  | succ t ih =>
    by_cases h : s = ∅
    · simp [h, probes, residual, mean_const hn]
    have hu := hs.resolve_left h
    have step (i : Fin n) :
        mean t (fun w => probes hit s (i::w) + residual hit s (i::w)) =
        V hit (advance hit s i) + 1 := by
      have hv : advance hit s i = ∅ ∨ targets hit ⊆ advance hit s i := by
        cases hi : hit i
        · exact Or.inr (by simpa [advance,hi] using next_contains hit s hu hi)
        · exact Or.inl (by simp [advance,hi])
      rw [← ih _ hv, ← mean_const hn t 1, ← mean_add]
      congr 1
      funext w
      simp only [probes,residual,run,if_neg h,Nat.cast_succ]
      ring
    rw [mean_succ]
    simp_rw [step]
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, mul_add, inv_mul_cancel₀ (by positivity : (n:ℝ) ≠ 0), add_comm]
    exact bellman hit s hn hu h

/-- Uniform Markov bound on failure to finish, including the no-hit case. -/
theorem timeout_bound (hn : 0 < n) (hs : s = ∅ ∨ targets hit ⊆ s) (t : ℕ) :
    (t:ℝ) * mean t (pending hit s) ≤ V hit s := by
  rw [← accounting hit s hn t hs, ← mean_smul]
  apply le_add_of_le_of_nonneg _ (mean_nonneg _ fun _ => V_nonneg _ _)
  apply mean_mono
  intro w hw
  unfold pending probes
  split
  · simp
  · next h => rw [pending_probes _ _ _ h, hw, mul_one]

theorem terminates (hn : 0 < n) (hs : s = ∅ ∨ targets hit ⊆ s) :
    Tendsto (fun t => mean t (pending hit s)) atTop (𝓝 0) := by
  have limit : Tendsto (fun t : ℕ => V hit s / t) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds limit
    (.of_forall fun _ => mean_nonneg _ (fun w => by unfold pending; split <;> norm_num)) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (le_div_iff₀' (by positivity : 0 < (t:ℝ))).mpr (timeout_bound hit s hn hs t)

/-- The expected stopping time is the limit of expected probe counts
through t draws. Remaining expected work vanishes with the timeout event. -/
theorem expected_probes (hn : 0 < n) (hs : s = ∅ ∨ targets hit ⊆ s) :
    Tendsto (fun t => mean t (probes hit s)) atTop (𝓝 (V hit s)) := by
  obtain ⟨S,_,hS⟩ := univ.exists_max_image (V hit) univ_nonempty
  have l : Tendsto (fun t => V hit S * mean t (pending hit s)) atTop (𝓝 0) := by
    simpa using (terminates hit s hn hs).const_mul (V hit S)
  have rem : Tendsto (fun t => mean t (residual hit s)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
      (.of_forall fun _ => mean_nonneg _ fun _ => V_nonneg _ _) (.of_forall fun t => ?_)
    rw [← mean_smul]
    apply mean_mono
    intro w _
    unfold residual pending
    split
    · next h => rw [h,V_empty,mul_zero]
    · rw [mul_one]; exact hS _ (mem_univ _)
  have h (t : ℕ) : mean t (probes hit s) = V hit s - mean t (residual hit s) :=
    eq_sub_of_add_eq (accounting hit s hn t hs)
  simp_rw [h]
  simpa using tendsto_const_nhds (x := V hit s) |>.sub rem

/-- Exact geometric survival function, conditional on any starting set
that still contains every match. -/
theorem geometric (ht : (targets hit).Nonempty) (hs : targets hit ⊆ s) (t : ℕ) :
    mean t (pending hit s) = (1 - (targets hit).card / (n:ℝ))^t := by
  have hn : 0 < n := ht.choose.pos
  induction t generalizing s with
  | zero => simp [pending, run, (ht.mono hs).ne_empty]
  | succ t ih =>
    have step (i : Fin n) : mean t (fun w => pending hit s (i::w)) =
        if i ∈ targets hit then 0 else (1 - (targets hit).card / (n:ℝ))^t := by
      cases hi : hit i
      · simpa only [pending, run, if_neg (ht.mono hs).ne_empty, advance, hi, target_iff,
          Bool.false_eq_true, ↓reduceIte] using ih _ (next_contains hit s hs hi)
      · simp [pending,run,(ht.mono hs).ne_empty,advance,hi,mean_const hn]
    rw [mean_succ]
    simp_rw [step]
    rw [sum_hit, pow_succ']
    field_simp

/-- 5-2(c). With k positive matches, the expectation is n/k. -/
theorem random_hits (ht : (targets hit).Nonempty) :
    Tendsto (fun t => mean t (probes hit univ)) atTop (𝓝 ((n:ℝ) / (targets hit).card)) := by
  have hn := ht.choose.pos
  simpa [V,ht.ne_empty,(ht.mono (subset_univ _)).ne_empty] using
    expected_probes hit univ hn (Or.inr (subset_univ _))

/-- 5-2(b). A single copy takes n probes on average. -/
theorem random_one (ht : (targets hit).card = 1) :
    Tendsto (fun t => mean t (probes hit univ)) atTop (𝓝 (n:ℝ)) := by
  simpa [ht] using random_hits hit (card_pos.mp (by omega))

/-- 5-2(d). When absent, the work is precisely a coupon collection. -/
theorem random_absent (hn : 0 < n) (ht : targets hit = ∅) :
    Tendsto (fun t => mean t (probes hit univ)) atTop (𝓝 (n * H n)) := by
  simpa [V,ht] using expected_probes hit univ hn (Or.inr (subset_univ _))

end
end CLRS.Prob.Search

namespace CLRS.Prob.Bins
open Search
noncomputable section
variable {n : ℕ}

@[simp] theorem target_set (S : Finset (Fin n)) :
    targets (fun i => decide (i ∈ S)) = S := by ext; simp

/-- The probability of still waiting after t tosses in a coupon
collector stage with S as the set of empty bins. -/
theorem stage_tail (S : Finset (Fin n)) (hs : S.Nonempty) (t : ℕ) :
    mean t (pending (fun i => decide (i ∈ S)) univ) = (1 - S.card / (n:ℝ))^t := by
  simpa using geometric (fun i => decide (i ∈ S)) univ (by simpa) (subset_univ _) t

theorem stage_mean (S : Finset (Fin n)) (hs : S.Nonempty) :
    Tendsto (fun t => mean t (probes (fun i => decide (i ∈ S)) univ)) atTop
      (𝓝 ((n:ℝ) / S.card)) := by
  simpa using random_hits (fun i => decide (i ∈ S)) (by simpa)

theorem given_bin (i : Fin n) :
    Tendsto (fun t => mean t (probes (fun j => decide (j = i)) univ)) atTop (𝓝 (n:ℝ)) := by
  simpa using stage_mean {i} (singleton_nonempty i)

/-- The same process with no stopping target continues until every bin
has appeared. The expectation of its truncated counts tends to n H_n. -/
theorem collector (hn : 0 < n) :
    Tendsto (fun t => mean t (probes (fun _ : Fin n => false) univ)) atTop (𝓝 (n * H n)) :=
  random_absent _ hn (by ext; simp)

theorem stage_sum (n : ℕ) :
    (∑ j ∈ range n, (n:ℝ) / (j+1 : ℝ)) = n * H n := by
  simp [H, mul_sum, div_eq_mul_inv]

theorem collector_bounds (n : ℕ) :
    (n:ℝ) * Real.log (n+1) ≤ n * H n ∧ n * H n ≤ n * (1 + Real.log n) :=
  ⟨mul_le_mul_of_nonneg_left (H_bounds _).1 (by positivity),
    mul_le_mul_of_nonneg_left (H_bounds _).2 (by positivity)⟩

end
end CLRS.Prob.Bins
