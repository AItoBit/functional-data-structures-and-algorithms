import Prob.Search
import Prob.Shuffle
import Mathlib.Data.Fin.Tuple.Sort

/-! # Problem 5-2(e–i). Ordered search and scrambling

A permutation assigns each distinct position in the original array a
rank in the inspection order. This treats repeated values as separate
positions. Uniform averaging over ranks models both a uniformly permuted
input and an independent uniform shuffle of a fixed input. -/

open Finset
namespace CLRS.Prob.Search

abbrev Order (n : ℕ) := Equiv.Perm (Fin n)
variable {n : ℕ} (hit : Fin n → Bool) (π : Order n)

/-- Indices in order of inspection. The identity gives the usual linear scan. -/
def tape := List.ofFn π.symm

def ordered : Option (Fin n) × ℕ :=
  let w := tape π
  let i := w.findIdx hit
  (w[i]?, min (i+1) n)

def deterministic {α : Type*} [DecidableEq α] (A : Fin n → α) (x : α) :=
  ordered (fun i => decide (A i = x)) (Equiv.refl _)

/-- Scrambling has a separate linear setup charge of n draw-and-swap steps. -/
def scramble : Option (Fin n) × ℕ :=
  let answer := ordered hit π
  (answer.1,n + answer.2)

/-- The least-ranked matching index is returned immediately after its probe. -/
theorem first_probe {j : Fin n} (hj : j ∈ targets hit)
    (hmin : ∀ i ∈ targets hit, π j ≤ π i) :
    ordered hit π = (some j, (π j).val + 1) := by
  have he : (π j).val < (tape π).length := by simp [tape]
  have hidx : (tape π).findIdx hit = (π j).val := by
    refine (List.findIdx_eq he).mpr ⟨?_, ?_⟩
    · simpa [tape, List.getElem_ofFn] using (target_iff _ _).mp hj
    intro k hk
    let l : Fin n := ⟨k, lt_trans hk (π j).isLt⟩
    have hh : π.symm l ∉ targets hit := by
      intro h
      have := hmin _ h
      rw [π.apply_symm_apply] at this
      exact (not_le_of_gt (show l < π j from hk)) this
    simpa [tape,List.getElem_ofFn,l] using hh
  simp only [ordered,hidx,List.getElem?_eq_getElem he,min_eq_left (show (π j).val + 1 ≤ n from (π j).isLt)]
  simp [tape,List.getElem_ofFn]

theorem absent (h : targets hit = ∅) : ordered hit π = (none,n) := by
  have he : (tape π).findIdx hit = (tape π).length := by
    refine List.findIdx_eq_length.mpr fun i _ => ?_
    have hi : i ∉ targets hit := by simp [h]
    simpa using hi
  simp only [ordered,he]
  simp [tape]

theorem ordered_spec :
    ((ordered hit π).1 = none ↔ targets hit = ∅) ∧
    (∀ i, (ordered hit π).1 = some i →
      hit i = true ∧ (∀ j ∈ targets hit, π i ≤ π j)) ∧
    (ordered hit π).2 ≤ n := by
  rcases (targets hit).eq_empty_or_nonempty with h|h
  · simp [absent hit π h,h]
  obtain ⟨i,hi,hu⟩ := (targets hit).exists_min_image π h
  rw [first_probe hit π hi hu]
  simp [h.ne_empty,(target_iff _ _).mp hi,show (π i).val+1 ≤ n from (π i).isLt]
  exact fun j hj => hu _ ((target_iff _ _).mpr hj)

noncomputable section

/-- Indicator that i has smallest rank in a given set containing i. -/
def first (S : Finset (Fin n)) (π : Order n) (i : Fin n) : ℝ :=
  if ∀ j ∈ S, π i ≤ π j then 1 else 0

def average (f : Order n → ℝ) : ℝ := ((n.factorial:ℝ)⁻¹) * ∑ σ, f σ

theorem average_const (c : ℝ) : average (fun _ : Order n => c) = c := by
  have h : (n.factorial:ℝ) ≠ 0 := by positivity
  simp [average, Order, Fintype.card_perm, ← mul_assoc, h]

theorem average_add (f g : Order n → ℝ) :
    average (fun σ => f σ + g σ) = average f + average g := by
  simp only [average, sum_add_distrib, mul_add]

private theorem first_sum (S : Finset (Fin n)) (h : S.Nonempty) :
    ∑ i ∈ S, first S π i = 1 := by
  obtain ⟨i,hi,hu⟩ := S.exists_min_image π h
  rw [sum_eq_single_of_mem i hi]
  · exact if_pos hu
  · intro j hj hji
    exact if_neg fun hk => hji (π.injective (le_antisymm (hk i hi) (hu j hj)))

private theorem first_symmetry {S : Finset (Fin n)} {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) :
    average (fun σ => first S σ i) = average (fun σ => first S σ j) := by
  let τ := Equiv.swap i j
  have mem (k : Fin n) (hk : k ∈ S) : τ k ∈ S := by
    by_cases h : k = i
    · simpa [h,τ] using hj
    by_cases h' : k = j
    · simpa [h',τ] using hi
    rwa [show τ k = k from Equiv.swap_apply_of_ne_of_ne h h']
  unfold average
  rw [← Equiv.sum_comp (Equiv.mulRight τ) (fun σ => first S σ i)]
  congr 1
  apply sum_congr rfl
  intro σ _
  change first S (σ*τ) i = first S σ j
  have he : (∀ k ∈ S, σ (τ i) ≤ σ (τ k)) ↔ ∀ k ∈ S, σ j ≤ σ k := by
    rw [show τ i = j from Equiv.swap_apply_left i j]
    constructor
    · intro h k hk
      simpa [τ] using h _ (mem k hk)
    · exact fun h k hk => h _ (mem k hk)
  simp only [first, Equiv.Perm.mul_apply,he]

/-- Every member of a fixed nonempty set is equally likely to come first. -/
theorem first_probability {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    average (fun σ => first S σ i) = 1 / S.card := by
  have h : S.Nonempty := ⟨i,hi⟩
  have hp := card_pos.mpr h
  apply (eq_div_iff (by positivity : (S.card:ℝ) ≠ 0)).mpr
  calc
    _ = ∑ _ ∈ S, average (fun σ => first S σ i) := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ = ∑ j ∈ S, average (fun σ => first S σ j) :=
      sum_congr rfl fun _ hj => first_symmetry hi hj
    _ = average (fun _ : Order n => 1) := by
      unfold average
      rw [← mul_sum, sum_comm]
      congr 1
      exact sum_congr rfl fun σ _ => first_sum σ S h
    _ = 1 := average_const _

/-- A non-match costs one probe precisely when it precedes every match. -/
theorem decomposition (ht : (targets hit).Nonempty) :
    ((ordered hit π).2 : ℝ) = 1 + ∑ i ∈ (targets hit)ᶜ, first (insert i (targets hit)) π i := by
  obtain ⟨j,hj,hmin⟩ := (targets hit).exists_min_image π ht
  have e (i : Fin n) (hi : i ∈ (targets hit)ᶜ) :
      first (insert i (targets hit)) π i = if π i < π j then 1 else 0 := by
    have hne : π i ≠ π j := π.injective.ne fun h => (mem_compl.mp hi) (h.symm ▸ hj)
    have h : (∀ k ∈ insert i (targets hit), π i ≤ π k) ↔ π i < π j := by
      constructor
      · intro h; exact lt_of_le_of_ne (h _ (mem_insert_of_mem hj)) hne
      · intro h k hk
        rcases mem_insert.mp hk with rfl|hk
        · exact le_rfl
        · exact h.le.trans (hmin k hk)
    simp only [first,h]
  rw [first_probe hit π hj hmin, sum_congr rfl e, sum_boole]
  have hc : ((targets hit)ᶜ.filter fun i => π i < π j).card = (Iio (π j)).card := by
    refine card_bij (fun i _ => π i) (fun i h => mem_Iio.mpr (mem_filter.mp h).2)
      (fun _ _ _ _ he => π.injective he) ?_
    intro k hk
    have hk' : π (π.symm k) < π j := by simpa using hk
    exact ⟨π.symm k, mem_filter.mpr ⟨mem_compl.mpr (fun hm => not_le_of_gt hk' (hmin _ hm)), hk'⟩,
      π.apply_symm_apply k⟩
  rw [hc,Fin.card_Iio]
  simp [add_comm]

/-- 5-2(f). Expected probes averaged over all n! permutations. -/
theorem ordered_average (ht : (targets hit).Nonempty) :
    average (fun σ => ((ordered hit σ).2 : ℝ)) = ((n:ℝ)+1) / ((targets hit).card+1) := by
  let S := targets hit
  have hc : S.card ≤ n := by simpa using card_le_univ S
  have hd : (S.card:ℝ)+1 ≠ 0 := by positivity
  calc
    _ = 1 + ∑ i ∈ Sᶜ, average (fun σ => first (insert i S) σ i) := by
      simp_rw [decomposition hit _ ht]
      rw [average_add,average_const]
      unfold average
      rw [← mul_sum, sum_comm]
    _ = 1 + ∑ _ ∈ Sᶜ, 1 / ((S.card:ℝ)+1) := by
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [first_probability (mem_insert_self _ _),card_insert_of_not_mem (mem_compl.mp hi)]
      push_cast
      rfl
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin,Nat.cast_sub hc]
      change _ = _ / ((S.card:ℝ)+1)
      field_simp
      ring

/-- The worst-case probe bound is attained by placing non-matches first. -/
theorem ordered_worst (ht : (targets hit).Nonempty) :
    IsGreatest (Set.range fun σ => (ordered hit σ).2) (n - (targets hit).card + 1) := by
  let S := targets hit
  have hc : Sᶜ.card = n - S.card := by rw [card_compl,Fintype.card_fin]
  constructor
  · let f : Fin n → ℕ := fun i => if i ∈ S then 1 else 0
    let σ := (Tuple.sort f).symm
    refine ⟨σ, ?_⟩
    have e (i : Fin n) (hi : i ∈ Sᶜ) : first (insert i S) σ i = 1 := by
      apply if_pos
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact le_rfl
      apply le_of_not_gt
      intro h
      have hh := Tuple.monotone_sort f h.le
      change f ((Tuple.sort f) (σ j)) ≤ f ((Tuple.sort f) (σ i)) at hh
      simp only [σ,Equiv.apply_symm_apply] at hh
      simp [f, hj, mem_compl.mp hi] at hh
    have hr := decomposition hit σ ht
    change _ = 1 + ∑ i ∈ Sᶜ, first (insert i S) σ i at hr
    rw [sum_congr rfl e, sum_const, hc, nsmul_eq_mul, mul_one, add_comm] at hr
    exact_mod_cast hr
  · rintro _ ⟨σ,rfl⟩
    have hr := decomposition hit σ ht
    have he : ((ordered hit σ).2 : ℝ) ≤ ((n-S.card:ℕ):ℝ)+1 := by
      rw [hr, add_comm, ← hc]
      refine add_le_add ?_ le_rfl
      have he : (∑ i ∈ Sᶜ, first (insert i S) σ i) ≤ ∑ _ ∈ Sᶜ, (1:ℝ) :=
        sum_le_sum fun _ _ => by unfold first; split <;> norm_num
      simpa using he
    exact_mod_cast he

/-- 5-2(e). One target has a uniform rank. -/
theorem ordered_one (ht : (targets hit).card = 1) :
    average (fun σ => ((ordered hit σ).2 : ℝ)) = ((n:ℝ)+1) / 2 ∧
    IsGreatest (Set.range fun σ => (ordered hit σ).2) n := by
  have hp := card_pos.mp (by omega : 0 < (targets hit).card)
  have hn := hp.choose.pos
  exact ⟨by rw [ordered_average hit hp,ht]; norm_num,
    by simpa [ht, Nat.sub_add_cancel hn] using ordered_worst hit hp⟩

/-- 5-2(g). No permutation changes the cost of a failed search. -/
theorem ordered_absent (h : targets hit = ∅) :
    average (fun σ => ((ordered hit σ).2 : ℝ)) = n ∧
    IsGreatest (Set.range fun σ => (ordered hit σ).2) n := by
  simp_rw [absent hit _ h]
  exact ⟨average_const _, ⟨Equiv.refl _,rfl⟩, by rintro _ ⟨σ,rfl⟩; exact le_rfl⟩

theorem scramble_average :
    average (fun σ => ((scramble hit σ).2 : ℝ)) =
      (n:ℝ) + average (fun σ => ((ordered hit σ).2 : ℝ)) := by
  simp only [scramble,Nat.cast_add,average_add,average_const]

theorem scramble_worst {m : ℕ} (h : IsGreatest (Set.range fun σ => (ordered hit σ).2) m) :
    IsGreatest (Set.range fun σ => (scramble hit σ).2) (n+m) := by
  obtain ⟨σ,he⟩ := h.1
  refine ⟨⟨σ, congrArg (n+·) he⟩, ?_⟩
  rintro _ ⟨τ,rfl⟩
  exact Nat.add_le_add_left (h.2 ⟨τ,rfl⟩) _

/-- 5-2(h). Setup plus the scan, for any positive number of targets. -/
theorem scramble_hits (ht : (targets hit).Nonempty) :
    average (fun σ => ((scramble hit σ).2 : ℝ)) = (n:ℝ) + ((n:ℝ)+1)/((targets hit).card+1) ∧
    IsGreatest (Set.range fun σ => (scramble hit σ).2) (n + (n-(targets hit).card+1)) :=
  ⟨by rw [scramble_average,ordered_average hit ht],scramble_worst hit (ordered_worst hit ht)⟩

theorem scramble_one (ht : (targets hit).card = 1) :
    average (fun σ => ((scramble hit σ).2 : ℝ)) = (n:ℝ) + ((n:ℝ)+1)/2 ∧
    IsGreatest (Set.range fun σ => (scramble hit σ).2) (n+n) :=
  ⟨by rw [scramble_average,(ordered_one hit ht).1],scramble_worst hit (ordered_one hit ht).2⟩

theorem scramble_absent (ht : targets hit = ∅) :
    average (fun σ => ((scramble hit σ).2 : ℝ)) = (n:ℝ)+n ∧
    IsGreatest (Set.range fun σ => (scramble hit σ).2) (n+n) :=
  ⟨by rw [scramble_average,(ordered_absent hit ht).1],scramble_worst hit (ordered_absent hit ht).2⟩

private theorem harmonic_ge_one (m : ℕ) (hm : 1 ≤ m) : 1 ≤ Bins.H m := by
  induction m, hm using Nat.le_induction with
  | base => simp [Bins.H]
  | succ k _ ih =>
    rw [Bins.H_succ]
    exact le_add_of_le_of_nonneg ih (by positivity)

/-- 5-2(i). With uniformly permuted input, scanning minimizes expected
work among these strategies, with an unconditional n-probe cap. -/
theorem choose_scan (hn : 0 < n) :
    average (fun σ => ((ordered hit σ).2 : ℝ)) ≤ V hit univ ∧
    average (fun σ => ((ordered hit σ).2 : ℝ)) <
      average (fun σ => ((scramble hit σ).2 : ℝ)) ∧
    ∀ σ, (ordered hit σ).2 ≤ n := by
  have hp : (0:ℝ) < n := by positivity
  refine ⟨?_, by rw [scramble_average]; linarith, fun σ => (ordered_spec hit σ).2.2⟩
  rcases (targets hit).eq_empty_or_nonempty with h|h
  · rw [(ordered_absent hit h).1,V,if_pos h,card_univ,Fintype.card_fin]
    exact le_mul_of_one_le_right hp.le (harmonic_ge_one n hn)
  · have hc : ((targets hit).card:ℝ) ≤ n := by
      exact_mod_cast (show (targets hit).card ≤ n by simpa using card_le_univ (targets hit))
    have hu := card_pos.mpr h
    rw [ordered_average hit h,V,if_neg h.ne_empty,if_neg (h.mono (subset_univ _)).ne_empty]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith

/-- A repeatedly sampled miss can delay completion arbitrarily. This
is consistent with almost-sure termination under independent draws. -/
theorem arbitrary_delay {i j : Fin n} (hi : hit i = false) (hne : j ≠ i) (t : ℕ) :
    ∃ w, (run hit univ w).left ≠ ∅ ∧ (run hit univ w).probes = t := by
  have he : (run hit univ (List.replicate t i)).left ≠ ∅ := by
    rw [Ne,done_iff]
    rintro (⟨k,hk,h⟩|all)
    · have hki := (List.mem_replicate.mp hk).2
      subst k
      simp [hi] at h
    · exact hne (List.mem_replicate.mp (all j (mem_univ _))).2
  exact ⟨_,he,by rw [pending_probes _ _ _ he,List.length_replicate]⟩

end

/-- An executable left-to-right scan that inspects the array once per step. -/
def scan : List (Fin n) → Option (Fin n) × ℕ
  | [] => (none,0)
  | i::w =>
    if hit i then (some i,1)
    else let r := scan w; (r.1,r.2+1)

theorem scan_spec (w : List (Fin n)) :
    scan hit w = (w[w.findIdx hit]?, min (w.findIdx hit+1) w.length) := by
  induction w with
  | nil => simp [scan]
  | cons i w ih =>
    cases hi : hit i
    · simp [scan, hi, ih, List.findIdx_cons, Nat.succ_min_succ]
    · simp [scan, hi, List.findIdx_cons]

theorem scan_order : scan hit (tape π) = ordered hit π := by
  rw [scan_spec]
  simp [ordered,tape]

/-- Realize the scramble with exactly the draw-and-swap implementation
from §5.3. Its output order is the inverse of the position-to-rank map. -/
def shuffleScan (t : Shuffle.Trace n) : Option (Fin n) × ℕ :=
  let p := Shuffle.measured n n t
  let r := scan hit (List.ofFn p.1)
  (r.1,p.2+r.2)

theorem shuffleScan_spec (t : Shuffle.Trace n) :
    shuffleScan hit t = scramble hit (Shuffle.fisher n t).symm := by
  have he := scan_order hit (Shuffle.fisher n t).symm
  simp only [tape,Equiv.symm_symm] at he
  simp only [shuffleScan,Shuffle.linear_work,he,scramble]

/-- All conclusions for scramble apply to uniform independent suffix draws. -/
theorem shuffleScan_average (f : Option (Fin n) × ℕ → ℝ) :
    (∑ t : Shuffle.Trace n, f (shuffleScan hit t)) / Fintype.card (Shuffle.Trace n) =
      average (fun σ => f (scramble hit σ)) := by
  simp_rw [shuffleScan_spec]
  rw [Shuffle.tracenum,div_eq_inv_mul,average]
  let e := (Shuffle.fisherEquiv n).trans (Equiv.inv (Order n))
  congr 1
  exact e.sum_comp (fun σ => f (scramble hit σ))

end CLRS.Prob.Search
