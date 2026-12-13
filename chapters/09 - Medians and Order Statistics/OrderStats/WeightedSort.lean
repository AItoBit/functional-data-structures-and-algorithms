import OrderStats.Weighted
import GettingStarted.Merge

/-! # Weighted selection after sorting -/
namespace CLRS.OrderStats.Weighted
open CLRS.GettingStarted
variable {α β : Type*} [LinearOrder β]

theorem crosses_perm (key : α → β) (w : α → ℝ) {xs ys : List α}
    (h : xs.Perm ys) (t : ℝ) (x : β) :
    Crosses key w xs t x ↔ Crosses key w ys t x := by
  unfold Crosses low upto
  rw [part_perm w _ h,part_perm w _ h]

/-- Scan until the accumulated prefix weight first reaches the threshold.
The residual threshold is passed to the tail. -/
noncomputable def scan (w : α → ℝ) : List α → ℝ → Option α
  | [],_ => none
  | a::xs,t => if t ≤ w a then some a else scan w xs (t-w a)

theorem scan_spec (key : α → β) (w : α → ℝ) (xs : List α) (t : ℝ)
    (sorted : xs.Pairwise (fun a b => key a ≤ key b))
    (hw : ∀ a ∈ xs, 0 ≤ w a) (ht : 0 < t) (hm : t ≤ mass w xs) :
    ∃ a ∈ xs, scan w xs t = some a ∧ Crosses key w xs t (key a) := by
  induction xs generalizing t with
  | nil => simp at hm; linarith
  | cons a xs ih =>
    obtain ⟨le_tail,sorted⟩ := List.pairwise_cons.mp sorted
    by_cases h : t ≤ w a
    · refine ⟨a,by simp,by simp [scan,h],?_⟩
      have z : low key w xs (key a) = 0 := part_zero w (fun z hz => by
        simpa using not_lt_of_ge (le_tail z hz))
      have u : 0 ≤ upto key w xs (key a) := by
        apply mass_nonneg
        intro z hz
        exact hw z (List.mem_cons_of_mem _ (List.mem_filter.mp hz).1)
      unfold Crosses low upto at *
      rw [part_cons,part_cons]
      simp only [lt_irrefl,le_refl,decide_false,decide_true,Bool.false_eq_true,if_false,if_true,z,zero_add]
      exact ⟨ht,by linarith⟩
    · have hp : 0 < t-w a := by linarith
      have hl : t-w a ≤ mass w xs := by simpa [sub_le_iff_le_add,add_comm] using hm
      obtain ⟨b,hb,hbscan,he,hf⟩ := ih (t-w a) sorted
        (fun z hz => hw z (List.mem_cons_of_mem _ hz)) hp hl
      refine ⟨b,List.mem_cons_of_mem _ hb,by simp [scan,h,hbscan],?_⟩
      unfold Crosses low upto at *
      rw [part_cons,part_cons]
      have hkey : key a ≤ key b := le_tail b hb
      simp only [hkey,decide_true,if_true]
      constructor
      · by_cases e : key a < key b
        · simp only [e,decide_true,if_true]
          linarith
        · simp only [e,decide_false,Bool.false_eq_true,if_false,zero_add]
          linarith [hw a (by simp)]
      · linarith

noncomputable def sortedMedian (key : α → β) (w : α → ℝ) (xs : List α) : Option α :=
  scan w (msortBy key xs) (mass w xs / 2)

/-- Part (b). Sorting preserves mass and the threshold scan finds the
first coordinate with at least half the total prefix weight. -/
theorem sorted_median_correct (key : α → β) (w : α → ℝ) (xs : List α)
    (hw : ∀ a ∈ xs, 0 ≤ w a) (hp : 0 < mass w xs) :
    ∃ a ∈ xs, sortedMedian key w xs = some a ∧ LowerMedian key w xs (key a) := by
  have P := msortBy_perm key xs
  have Q : ∀ a ∈ msortBy key xs, 0 ≤ w a := fun a ha => hw a (P.mem_iff.mp ha)
  have he := mass_perm w P
  obtain ⟨a,ha,hs,h⟩ := scan_spec key w (msortBy key xs) (mass w xs/2)
    (msortBy_sorted key xs) Q (by linarith) (by linarith)
  exact ⟨a,P.mem_iff.mp ha,hs,(crosses_perm key w P _ _).mp h⟩

/-- Count actual key comparisons used by the same top-down merge-sort
schedule, with one comparison charged at each merge step. -/
def keyComps (key : α → β) (xs : List α) : ℕ :=
  if _h : xs.length ≤ 1 then 0
  else
    let l := xs.take ((xs.length+1)/2)
    let r := xs.drop ((xs.length+1)/2)
    keyComps key l + keyComps key r + comparisonsMerge key (msortBy key l) (msortBy key r)
termination_by xs.length
decreasing_by all_goals simp; omega

theorem key_comps_pow (key : α → β) (xs : List α) (k : ℕ) (h : xs.length ≤ 2^k) :
    keyComps key xs ≤ xs.length*k := by
  induction k generalizing xs with
  | zero => rw [keyComps]; simp_all
  | succ k ih =>
    by_cases H : xs.length ≤ 1
    · simp [keyComps,H]
    let l := xs.take ((xs.length+1)/2)
    let r := xs.drop ((xs.length+1)/2)
    have hlen : l.length+r.length = xs.length := by
      simpa only [List.length_append] using congrArg List.length (List.take_append_drop ((xs.length + 1) / 2) xs)
    rw [Nat.pow_succ] at h
    have hl : l.length ≤ 2^k := by simp [l]; omega
    have hr : r.length ≤ 2^k := by simp [r]; omega
    have ml := (msortBy_perm key l).length_eq
    have mr := (msortBy_perm key r).length_eq
    have hc := comparisonsMerge_le key (msortBy key l) (msortBy key r)
    rw [ml,mr] at hc
    rw [keyComps, dif_neg H]
    change keyComps key l + keyComps key r + comparisonsMerge key (msortBy key l) (msortBy key r) ≤ _
    have a := ih l hl
    have b := ih r hr
    rw [← hlen,Nat.mul_succ,Nat.add_mul]
    omega

noncomputable def scanVisits (w : α → ℝ) : List α → ℝ → ℕ
  | [],_ => 0
  | a::xs,t => if t ≤ w a then 1 else 1 + scanVisits w xs (t-w a)

theorem scan_visits (w : α → ℝ) (xs : List α) (t : ℝ) :
    scanVisits w xs t ≤ xs.length := by
  induction xs generalizing t with
  | nil => exact le_rfl
  | cons a xs ih =>
    have p := ih (t-w a)
    unfold scanVisits
    split <;> simp only [List.length_cons] <;> omega

/-- Comparator/weight-processing budget. A full input scan computes the
total, then a prefix scan of the sorted list resolves the crossing. -/
noncomputable def sortedWork (key : α → β) (w : α → ℝ) (xs : List α) :=
  xs.length + keyComps key xs + scanVisits w (msortBy key xs) (mass w xs/2)

theorem sorted_work (key : α → β) (w : α → ℝ) (xs : List α) :
    sortedWork key w xs ≤ xs.length * (Nat.clog 2 xs.length + 2) := by
  have A := key_comps_pow key xs _ (Nat.le_pow_clog (by decide : 1 < 2) xs.length)
  have B := scan_visits w (msortBy key xs) (mass w xs/2)
  rw [(msortBy_perm key xs).length_eq] at B
  unfold sortedWork
  rw [Nat.mul_add,Nat.mul_two]
  omega

end CLRS.OrderStats.Weighted
