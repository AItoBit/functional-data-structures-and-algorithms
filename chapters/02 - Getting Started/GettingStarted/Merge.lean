import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-! §2.3. Verified merge, top-down merge sort, and pairwise merging of runs. -/

namespace CLRS.GettingStarted

universe u v
variable {α : Type u} {κ : Type v}

section Merge
variable [LinearOrder κ] (key : α → κ)

/-- Merge two lists, taking the left element on a tie. -/
def mergeBy (xs ys : List α) : List α := xs.merge ys (fun x y => decide (key x ≤ key y))

theorem mergeBy_perm (xs ys : List α) : (mergeBy key xs ys).Perm (xs ++ ys) :=
  List.merge_perm_append (fun x y => decide (key x ≤ key y))

@[simp] theorem mergeBy_length (xs ys : List α) :
    (mergeBy key xs ys).length = xs.length + ys.length := by
  simpa only [List.length_append] using (mergeBy_perm key xs ys).length_eq

theorem mergeBy_sorted {xs ys : List α} (hx : xs.Pairwise (fun a b => key a ≤ key b))
    (hy : ys.Pairwise (fun a b => key a ≤ key b)) :
    (mergeBy key xs ys).Pairwise (fun a b => key a ≤ key b) := by
  simpa only [decide_eq_true_eq] using
    (List.sorted_merge (le := fun (x y : α) => decide (key x ≤ key y))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun x y => le_total (key x) (key y))
      xs ys (by simpa only [decide_eq_true_eq]) (by simpa only [decide_eq_true_eq]))

/-- Compare only when both inputs are nonempty. -/
def comparisonsMerge : List α → List α → Nat
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys =>
    1 + if key x ≤ key y then comparisonsMerge xs (y :: ys)
        else comparisonsMerge (x :: xs) ys
termination_by xs ys => xs.length + ys.length

theorem comparisonsMerge_le (xs ys : List α) :
    comparisonsMerge key xs ys ≤ xs.length + ys.length := by
  fun_induction comparisonsMerge key xs ys <;> simp [comparisonsMerge, *]
  split <;> simp_all <;> omega

/-- Merging sorted lists preserves the left-to-right sequence of each key. -/
theorem mergeBy_filter (k : κ) {xs ys : List α}
    (hx : xs.Pairwise (fun a b => key a ≤ key b)) (hy : ys.Pairwise (fun a b => key a ≤ key b)) :
    (mergeBy key xs ys).filter (fun a => decide (key a = k)) =
      xs.filter (fun a => decide (key a = k)) ++ ys.filter (fun a => decide (key a = k)) := by
  induction xs generalizing ys with
  | nil => simp [mergeBy]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [mergeBy]
    | cons y ys ihy =>
      change (List.merge (x :: xs) (y :: ys) (fun a b => decide (key a ≤ key b))).filter _ = _
      rw [List.cons_merge_cons]
      by_cases hxy : key x ≤ key y
      · simp only [hxy, decide_true, if_true]
        change (x :: mergeBy key xs (y :: ys)).filter _ = _
        rw [← List.filter_append]
        change (x :: mergeBy key xs (y :: ys)).filter _ =
          (x :: (xs ++ y :: ys)).filter _
        simp [List.filter_cons, ihx hx.tail hy, List.filter_append]
      · simp only [hxy, decide_false, Bool.false_eq_true, if_false]
        change (y :: mergeBy key (x :: xs) ys).filter _ = _
        by_cases hyk : key y = k
        · have hempty : ((x :: xs).filter (fun a => decide (key a = k))) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro a ha
            simp only [decide_eq_true_eq]
            intro hak
            have hxa : key x ≤ key a := by
              rcases List.mem_cons.mp ha with rfl | ha
              · exact le_rfl
              · exact List.rel_of_pairwise_cons hx ha
            apply hxy
            rwa [hak, ← hyk] at hxa
          simp only [List.filter_cons_of_pos (p := fun a => decide (key a = k)) (a := y) (by simp [hyk]),
            ihy hy.tail, hempty, List.nil_append]
        · simp only [List.filter_cons_of_neg (p := fun a => decide (key a = k)) (a := y) (by simp [hyk]),
            ihy hy.tail]

/-- Top-down merge sort, with the first half of length ⌈n/2⌉. -/
def msortBy (xs : List α) : List α :=
  if _h : xs.length ≤ 1 then xs
  else mergeBy key (msortBy (xs.take ((xs.length + 1) / 2))) (msortBy (xs.drop ((xs.length + 1) / 2)))
termination_by xs.length
decreasing_by all_goals simp; omega

theorem msortBy_perm (xs : List α) : (msortBy key xs).Perm xs := by
  fun_induction msortBy key xs with
  | case1 _ h => simp [msortBy, h]
  | case2 xs h ih₁ ih₂ =>
    rw [msortBy, dif_neg h]
    exact (mergeBy_perm key _ _).trans ((ih₁.append ih₂).trans (by rw [List.take_append_drop]))

theorem msortBy_sorted (xs : List α) :
    (msortBy key xs).Pairwise (fun a b => key a ≤ key b) := by
  fun_induction msortBy key xs with
  | case1 xs h =>
    rw [msortBy, dif_pos h]
    cases xs with
    | nil => simp
    | cons x xs => cases xs with
      | nil => simp
      | cons y ys => simp at h
  | case2 _ h ih₁ ih₂ =>
    rw [msortBy, dif_neg h]
    exact mergeBy_sorted key ih₁ ih₂

theorem msortBy_stable (k : κ) (xs : List α) :
    (msortBy key xs).filter (fun a => decide (key a = k)) =
      xs.filter (fun a => decide (key a = k)) := by
  fun_induction msortBy key xs with
  | case1 _ h => simp [msortBy, h]
  | case2 xs h ih₁ ih₂ =>
    rw [msortBy, dif_neg h,
      mergeBy_filter key k (msortBy_sorted key _) (msortBy_sorted key _), ih₁, ih₂,
      ← List.filter_append, List.take_append_drop]

end Merge

section Linear
variable [LinearOrder α]

abbrev merge (xs ys : List α) := mergeBy id xs ys
abbrev Cmerge (xs ys : List α) := comparisonsMerge id xs ys

theorem merge_perm (xs ys : List α) : (merge xs ys).Perm (xs ++ ys) := mergeBy_perm id xs ys

theorem merge_sorted {xs ys : List α} (hx : xs.Pairwise (· ≤ ·))
    (hy : ys.Pairwise (· ≤ ·)) : (merge xs ys).Pairwise (· ≤ ·) :=
  mergeBy_sorted id hx hy

theorem merge_mem {x : α} {xs ys : List α} : x ∈ merge xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  rw [(merge_perm xs ys).mem_iff, List.mem_append]

theorem merge_sorted_iff (xs ys : List α) :
    (merge xs ys).Pairwise (· ≤ ·) ↔ xs.Pairwise (· ≤ ·) ∧ ys.Pairwise (· ≤ ·) := by
  refine ⟨?_, fun h => merge_sorted h.1 h.2⟩
  intro h
  induction xs generalizing ys with
  | nil => simpa [mergeBy] using h
  | cons x xs ihx =>
    induction ys with
    | nil => simpa [mergeBy] using h
    | cons y ys ihy =>
      change (List.merge (x :: xs) (y :: ys) (fun x y => decide (x ≤ y))).Pairwise (· ≤ ·) at h
      rw [List.cons_merge_cons] at h
      by_cases hxy : x ≤ y
      · simp only [hxy, decide_true, if_true, List.pairwise_cons] at h
        have ih := ihx (y :: ys) h.2
        refine ⟨List.pairwise_cons.mpr ⟨?_, ih.1⟩, ih.2⟩
        intro a ha
        exact h.1 a (merge_mem.mpr (Or.inl ha))
      · simp only [hxy, decide_false, Bool.false_eq_true, if_false, List.pairwise_cons] at h
        have ih := ihy h.2
        refine ⟨ih.1, List.pairwise_cons.mpr ⟨?_, ih.2⟩⟩
        intro a ha
        exact h.1 a (merge_mem.mpr (Or.inr ha))

abbrev msort (xs : List α) := msortBy id xs

theorem msort_perm (xs : List α) : (msort xs).Perm xs := msortBy_perm id xs

@[simp] theorem msort_length (xs : List α) : (msort xs).length = xs.length :=
  (msort_perm xs).length_eq

theorem msort_sorted (xs : List α) : (msort xs).Pairwise (· ≤ ·) := msortBy_sorted id xs

def Cmsort (xs : List α) : Nat :=
  if _h : xs.length ≤ 1 then 0
  else
    let ys := xs.take ((xs.length + 1) / 2)
    let zs := xs.drop ((xs.length + 1) / 2)
    Cmsort ys + Cmsort zs + Cmerge (msort ys) (msort zs)
termination_by xs.length
decreasing_by all_goals simp; omega

theorem Cmsort_pow_two (xs : List α) (k : Nat) (h : xs.length = 2 ^ k) :
    Cmsort xs ≤ k * 2 ^ k := by
  induction k generalizing xs with
  | zero =>
    rw [Cmsort]
    simp_all
  | succ k ih =>
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    rw [Nat.pow_succ] at h
    have hlong : ¬ xs.length ≤ 1 := by omega
    let ys := xs.take ((xs.length + 1) / 2)
    let zs := xs.drop ((xs.length + 1) / 2)
    have hys : ys.length = 2 ^ k := by simp [ys]; omega
    have hzs : zs.length = 2 ^ k := by simp [zs]; omega
    have hm : Cmerge (msort ys) (msort zs) ≤ (msort ys).length + (msort zs).length :=
      comparisonsMerge_le id (msort ys) (msort zs)
    have hy := ih ys hys
    have hz := ih zs hzs
    rw [Cmsort, dif_neg hlong]
    change Cmsort ys + Cmsort zs + Cmerge (msort ys) (msort zs) ≤ _
    simp only [msort_length, hys, hzs] at hm
    simp only [Nat.pow_succ, Nat.succ_mul, Nat.mul_assoc, Nat.mul_two, Nat.mul_add]
    omega

/-- Merge one pass of disjoint consecutive pairs, keeping any singleton run. -/
def mergeAdj : List (List α) → List (List α)
  | [] => []
  | [xs] => [xs]
  | xs :: ys :: rest => merge xs ys :: mergeAdj rest

theorem mergeAdj_length (xss : List (List α)) : (mergeAdj xss).length = (xss.length + 1) / 2 := by
  fun_induction mergeAdj xss <;> simp [mergeAdj, *]
  omega

theorem mergeAdj_perm (xss : List (List α)) : (mergeAdj xss).flatten.Perm xss.flatten := by
  fun_induction mergeAdj xss with
  | case1 => exact List.Perm.nil
  | case2 => exact List.Perm.refl _
  | case3 xs ys rest ih =>
    simpa only [List.flatten_cons, List.append_assoc] using (merge_perm xs ys).append ih

theorem mergeAdj_sorted (xss : List (List α))
    (h : ∀ xs ∈ xss, xs.Pairwise (· ≤ ·)) : ∀ xs ∈ mergeAdj xss, xs.Pairwise (· ≤ ·) := by
  fun_induction mergeAdj xss with
  | case1 => simp [mergeAdj]
  | case2 => exact h
  | case3 xs ys rest ih =>
    intro zs hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact merge_sorted (h xs (by simp)) (h ys (by simp))
    · exact ih (fun ws hw => h ws (by simp [hw])) zs hz

def mergeAll : List (List α) → List α
  | [] => []
  | [xs] => xs
  | xs :: ys :: rest => mergeAll (mergeAdj (xs :: ys :: rest))
termination_by xss => xss.length
decreasing_by rw [mergeAdj_length]; simp; omega

theorem mergeAll_perm (xss : List (List α)) : (mergeAll xss).Perm xss.flatten := by
  fun_induction mergeAll xss with
  | case1 => simp [mergeAll]
  | case2 => simp [mergeAll]
  | case3 _ _ _ ih =>
    rw [mergeAll]
    exact ih.trans (mergeAdj_perm _)

theorem mergeAll_sorted (xss : List (List α))
    (h : ∀ xs ∈ xss, xs.Pairwise (· ≤ ·)) : (mergeAll xss).Pairwise (· ≤ ·) := by
  fun_induction mergeAll xss with
  | case1 => simp [mergeAll]
  | case2 xs => simpa [mergeAll] using h xs (by simp)
  | case3 _ _ _ ih =>
    rw [mergeAll]
    exact ih (mergeAdj_sorted _ h)

def CmergeAdj : List (List α) → Nat
  | [] => 0
  | [_] => 0
  | xs :: ys :: rest => Cmerge xs ys + CmergeAdj rest

theorem CmergeAdj_le (xss : List (List α)) : CmergeAdj xss ≤ xss.flatten.length := by
  fun_induction CmergeAdj xss with
  | case1 => simp [CmergeAdj]
  | case2 => simp [CmergeAdj]
  | case3 xs ys rest ih =>
    have hm : Cmerge xs ys ≤ xs.length + ys.length := comparisonsMerge_le id xs ys
    rw [CmergeAdj]
    simp only [List.flatten_cons, List.length_append]
    omega

def CmergeAll : List (List α) → Nat
  | [] => 0
  | [_] => 0
  | xs :: ys :: rest => CmergeAdj (xs :: ys :: rest) + CmergeAll (mergeAdj (xs :: ys :: rest))
termination_by xss => xss.length
decreasing_by rw [mergeAdj_length]; simp; omega

omit [LinearOrder α] in
theorem flatten_length_of_uniform (xss : List (List α)) (m : Nat)
    (h : ∀ xs ∈ xss, xs.length = m) : xss.flatten.length = m * xss.length := by
  induction xss with
  | nil => simp
  | cons xs rest ih =>
    rw [List.flatten_cons, List.length_append, h xs (by simp)]
    rw [ih (fun ys hy => h ys (by simp [hy])), List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem mergeAdj_uniform (xss : List (List α)) (m : Nat)
    (he : xss.length % 2 = 0) (h : ∀ xs ∈ xss, xs.length = m) :
    ∀ xs ∈ mergeAdj xss, xs.length = 2 * m := by
  fun_induction mergeAdj xss with
  | case1 => simp [mergeAdj]
  | case2 => simp at he
  | case3 xs ys rest ih =>
    intro zs hz
    rcases List.mem_cons.mp hz with rfl | hz
    · simp [h xs (by simp), h ys (by simp), Nat.two_mul]
    · apply ih
      · simp only [List.length_cons] at he
        omega
      · exact fun ws hw => h ws (by simp [hw])
      · exact hz

theorem CmergeAdj_uniform (xss : List (List α)) (m : Nat)
    (h : ∀ xs ∈ xss, xs.length = m) : CmergeAdj xss ≤ m * xss.length := by
  simpa only [flatten_length_of_uniform xss m h] using CmergeAdj_le xss

theorem CmergeAll_le_pow (xss : List (List α)) (k : Nat) (h : xss.length ≤ 2 ^ k) :
    CmergeAll xss ≤ xss.flatten.length * k := by
  induction k generalizing xss with
  | zero =>
    cases xss with
    | nil => simp [CmergeAll]
    | cons xs rest => cases rest with
      | nil => simp [CmergeAll]
      | cons ys rest => simp at h
  | succ k ih =>
    cases xss with
    | nil => simp [CmergeAll]
    | cons xs rest => cases rest with
      | nil => simp [CmergeAll]
      | cons ys rest =>
        let xss := xs :: ys :: rest
        change CmergeAll xss ≤ xss.flatten.length * (k + 1)
        have hsmall : (mergeAdj xss).length ≤ 2 ^ k := by
          rw [mergeAdj_length]
          rw [Nat.pow_succ] at h
          change xss.length ≤ _ at h
          omega
        have hlen := (mergeAdj_perm xss).length_eq
        have hind := ih (mergeAdj xss) hsmall
        have hadj := CmergeAdj_le xss
        change CmergeAll (xs :: ys :: rest) ≤ xss.flatten.length * (k + 1)
        rw [CmergeAll, Nat.mul_succ]
        rw [hlen] at hind
        exact Nat.add_le_add hadj hind |>.trans_eq (Nat.add_comm _ _)

end Linear

/-- Ceiling binary logarithm, with value zero at zero. -/
abbrev ceilLog2 := Nat.clog 2

theorem ceilLog2_mono {n m : Nat} (h : n ≤ m) : ceilLog2 n ≤ ceilLog2 m :=
  Nat.clog_mono_right 2 h

theorem ceilLog2_half {n : Nat} (h : 2 ≤ n) :
    ceilLog2 n = ceilLog2 ((n + 1) / 2) + 1 := by
  change Nat.clog 2 n = Nat.clog 2 ((n + 1) / 2) + 1
  rw [Nat.clog_of_two_le (by decide : 1 < 2) h]
  congr 2

section Linear
variable [LinearOrder α]

theorem CmergeAll_le (xss : List (List α)) :
    CmergeAll xss ≤ xss.flatten.length * ceilLog2 xss.length :=
  CmergeAll_le_pow xss _ (Nat.le_pow_clog (by decide) _)

theorem CmergeAll_uniform_pow (xss : List (List α)) (m k : Nat)
    (h : ∀ xs ∈ xss, xs.length = m) (hlen : xss.length = 2 ^ k) :
    CmergeAll xss ≤ m * k * 2 ^ k := by
  have hb := CmergeAll_le_pow xss k hlen.le
  rwa [flatten_length_of_uniform xss m h, hlen, Nat.mul_right_comm] at hb

/-- Execute the fixed-length sentinel loop, interpreting none as positive infinity.
The impossible branches for two exhausted inputs or malformed lists return the empty list. -/
def mergeSentinelLoop : Nat → List (Option α) → List (Option α) → List α
  | 0, _, _ => []
  | k + 1, some x :: xs, some y :: ys =>
    if x ≤ y then x :: mergeSentinelLoop k xs (some y :: ys)
    else y :: mergeSentinelLoop k (some x :: xs) ys
  | k + 1, [none], some y :: ys => y :: mergeSentinelLoop k [none] ys
  | k + 1, some x :: xs, [none] => x :: mergeSentinelLoop k xs [none]
  | _, _, _ => []

omit [LinearOrder α] in
private def padSentinel (xs : List α) : List (Option α) := xs.map some ++ [none]

omit [LinearOrder α] in
@[simp] private theorem padSentinel_nil : padSentinel ([] : List α) = [none] := rfl

omit [LinearOrder α] in
@[simp] private theorem padSentinel_cons (x : α) (xs : List α) :
    padSentinel (x :: xs) = some x :: padSentinel xs := rfl

private theorem sentinel_left_nil (ys : List α) :
    mergeSentinelLoop ys.length [none] (padSentinel ys) = ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp only [List.length_cons, padSentinel_cons, mergeSentinelLoop, ih]

private theorem sentinel_right_nil (xs : List α) :
    mergeSentinelLoop xs.length (padSentinel xs) [none] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.length_cons, padSentinel_cons, mergeSentinelLoop, ih]

/-- The sentinel version in the chapter copies exactly the original number of items. -/
def mergeWithSentinels (xs ys : List α) : List α :=
  mergeSentinelLoop (xs.length + ys.length) (padSentinel xs) (padSentinel ys)

theorem mergeWithSentinels_eq (xs ys : List α) : mergeWithSentinels xs ys = merge xs ys := by
  unfold mergeWithSentinels
  induction xs generalizing ys with
  | nil => simpa [mergeBy] using sentinel_left_nil ys
  | cons x xs ihx =>
    induction ys with
    | nil => simpa [mergeBy] using sentinel_right_nil (x :: xs)
    | cons y ys ihy =>
      change mergeSentinelLoop _ _ _ = List.merge (x :: xs) (y :: ys) (fun a b => decide (a ≤ b))
      rw [List.cons_merge_cons]
      rw [show (x :: xs).length + (y :: ys).length = (xs.length + ys.length + 1) + 1 by
        simp only [List.length_cons]; omega]
      simp only [padSentinel_cons, mergeSentinelLoop]
      by_cases h : x ≤ y
      · simp only [h, if_true, decide_true]
        exact congrArg (List.cons x) (ihx (y :: ys))
      · simp only [h, if_false, decide_false, Bool.false_eq_true]
        have hr : xs.length + ys.length + 1 = (x :: xs).length + ys.length := by
          simp only [List.length_cons]
          omega
        rw [hr]
        exact congrArg (List.cons y) ihy

theorem mergeWithSentinels_perm (xs ys : List α) :
    (mergeWithSentinels xs ys).Perm (xs ++ ys) := by
  rw [mergeWithSentinels_eq]
  exact merge_perm xs ys

theorem mergeWithSentinels_sorted {xs ys : List α}
    (hx : xs.Pairwise (· ≤ ·)) (hy : ys.Pairwise (· ≤ ·)) :
    (mergeWithSentinels xs ys).Pairwise (· ≤ ·) := by
  rw [mergeWithSentinels_eq]
  exact merge_sorted hx hy

/-- An upper bound for unequal as well as equal recursive halves. -/
theorem Cmsort_le_pow (xs : List α) (k : Nat) (h : xs.length ≤ 2 ^ k) :
    Cmsort xs ≤ xs.length * k := by
  induction k generalizing xs with
  | zero =>
    rw [Cmsort]
    simp_all
  | succ k ih =>
    by_cases hsmall : xs.length ≤ 1
    · simp [Cmsort, hsmall]
    let ys := xs.take ((xs.length + 1) / 2)
    let zs := xs.drop ((xs.length + 1) / 2)
    have hlen : ys.length + zs.length = xs.length := by
      rw [← List.length_append]
      exact congrArg List.length (List.take_append_drop ((xs.length + 1) / 2) xs)
    rw [Nat.pow_succ] at h
    have hys : ys.length ≤ 2 ^ k := by simp [ys]; omega
    have hzs : zs.length ≤ 2 ^ k := by simp [zs]; omega
    have hm : Cmerge (msort ys) (msort zs) ≤ ys.length + zs.length := by
      simpa only [msort_length] using comparisonsMerge_le id (msort ys) (msort zs)
    have hy := ih ys hys
    have hz := ih zs hzs
    rw [Cmsort, dif_neg hsmall]
    change Cmsort ys + Cmsort zs + Cmerge (msort ys) (msort zs) ≤ _
    rw [← hlen, Nat.mul_succ, Nat.add_mul]
    omega

theorem Cmsort_le_clog (xs : List α) : Cmsort xs ≤ xs.length * Nat.clog 2 xs.length :=
  Cmsort_le_pow xs _ (Nat.le_pow_clog (by decide) _)

theorem comparisonsMerge_ge_min (xs ys : List α) :
    min xs.length ys.length ≤ Cmerge xs ys := by
  fun_induction comparisonsMerge id xs ys <;> simp [comparisonsMerge, *]
  split <;> simp_all [Cmerge] <;> omega

/-- All input orders require logarithmically many levels of merging. Together
with the ceiling-logarithm upper bound this gives the comparison growth. -/
theorem Cmsort_ge_log (xs : List α) :
    xs.length * Nat.log 2 xs.length ≤ 3 * Cmsort xs := by
  fun_induction Cmsort xs with
  | case1 xs h =>
    rw [Cmsort, dif_pos h, Nat.log_of_lt (by omega : xs.length < 2)]
    simp
  | case2 xs h ys zs ihy ihz =>
    have hz : zs.length = xs.length / 2 := by simp [zs]; omega
    have hy : ys.length = (xs.length + 1) / 2 := by simp [ys]; omega
    have hlen : ys.length + zs.length = xs.length := by omega
    have hle : zs.length ≤ ys.length := by omega
    have hpos : 0 < Nat.log 2 xs.length := Nat.log_pos (by decide) (by omega)
    have hlog : Nat.log 2 zs.length + 1 = Nat.log 2 xs.length := by
      rw [hz, Nat.log_div_base]
      omega
    have hy' : ys.length * Nat.log 2 zs.length ≤ 3 * Cmsort ys :=
      (Nat.mul_le_mul_left _ (Nat.log_mono_right hle)).trans ihy
    have hm : zs.length ≤ Cmerge (msort ys) (msort zs) := by
      simpa only [msort_length, min_eq_right hle] using
        comparisonsMerge_ge_min (msort ys) (msort zs)
    have hn' : xs.length ≤ 3 * Cmerge (msort ys) (msort zs) := by omega
    rw [Cmsort, dif_neg h]
    change xs.length * Nat.log 2 xs.length ≤
      3 * (Cmsort ys + Cmsort zs + Cmerge (msort ys) (msort zs))
    rw [← hlog, Nat.mul_succ, ← hlen, Nat.add_mul]
    omega

end Linear

/-- Exercise 2.3-3. The recurrence indexed by k where n = 2^k. -/
def mergeTimePowers : Nat → Nat
  | 0 => 0
  | k + 1 => 2 * mergeTimePowers k + 2 ^ (k + 1)

theorem mergeTimePowers_exact (k : Nat) : mergeTimePowers k = 2 ^ k * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [mergeTimePowers, ih, Nat.pow_succ, Nat.mul_succ]
    ring

/-- The recursion-tree model charges c times the total length at each level,
including the leaf level. -/
def mergeTreeTime (c : Nat) : Nat → Nat
  | 0 => c
  | k + 1 => 2 * mergeTreeTime c k + c * 2 ^ (k + 1)

theorem mergeTreeTime_exact (c k : Nat) : mergeTreeTime c k = c * 2 ^ k * (k + 1) := by
  induction k with
  | zero => simp [mergeTreeTime]
  | succ k ih =>
    rw [mergeTreeTime, ih, Nat.pow_succ, Nat.mul_succ]
    ring

/-- Exercise 2.3-1. From bottom to top, the merge rounds for the given array. -/
def mergeExerciseRounds : List (List (List Nat)) :=
  let runs := [[3], [41], [52], [26], [38], [57], [9], [49]]
  let first := mergeAdj runs
  let second := mergeAdj first
  [runs, first, second, mergeAdj second]

theorem mergeExerciseRounds_exact :
    mergeExerciseRounds =
      [[[3], [41], [52], [26], [38], [57], [9], [49]],
       [[3, 41], [26, 52], [38, 57], [9, 49]],
       [[3, 26, 41, 52], [9, 38, 49, 57]],
       [[3, 9, 26, 38, 41, 49, 52, 57]]] := by
  simp [mergeExerciseRounds, mergeAdj, mergeBy, List.merge]

end CLRS.GettingStarted
