import Linear.BucketMeasure
import Mathlib.Data.Nat.Log

/-! # Insertion and merge comparison budgets for buckets -/
namespace CLRS.Linear.Bucket
open Finset
variable {α β : Type*} [LinearOrder β]

def insertComparisons (key : α → β) (x : α) : List α → ℕ
  | [] => 0
  | y :: ys => if key x ≤ key y then 1 else 1 + insertComparisons key x ys

theorem insert_le (key : α → β) (x : α) (ys : List α) :
    insertComparisons key x ys ≤ ys.length := by
  induction ys with
  | nil => simp [insertComparisons]
  | cons y ys ih => by_cases h : key x ≤ key y <;> (simp [insertComparisons,h]; try omega)

theorem insert_all (key : α → β) (x : α) (ys : List α)
    (h : ∀ y ∈ ys, key y < key x) : insertComparisons key x ys = ys.length := by
  induction ys with
  | nil => simp [insertComparisons]
  | cons y ys ih =>
    rw [insertComparisons, if_neg (not_le_of_gt (h y (by simp))),
      ih (fun z hz => h z (by simp [hz]))]
    simp [Nat.add_comm]

def insCost (key : α → β) : List α → ℕ
  | [] => 0
  | x :: xs => insCost key xs +
    insertComparisons key x (xs.insertionSort fun a b => key a ≤ key b)

theorem insCost_le (key : α → β) (xs : List α) :
    2 * insCost key xs ≤ xs.length * (xs.length-1) := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    have h := insert_le key x (xs.insertionSort fun a b => key a ≤ key b)
    rw [(List.perm_insertionSort _ _).length_eq] at h
    cases e : xs.length with
    | zero => simp [insCost,e] at *; omega
    | succ k =>
      simp only [insCost,List.length_cons,e,Nat.add_sub_cancel,Nat.add_mul,Nat.mul_add,
        Nat.mul_one,Nat.one_mul,Nat.succ_sub_one] at *
      omega

theorem insCost_rev (key : α → β) (xs : List α)
    (h : xs.Pairwise (fun a b => key b < key a)) :
    2 * insCost key xs = xs.length * (xs.length-1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp h
    rw [insCost, insert_all key x _ (fun y hy => h₁ y ((List.perm_insertionSort _ _).mem_iff.mp hy)),
      (List.perm_insertionSort _ _).length_eq,Nat.mul_add,ih h₂,List.length_cons]
    cases e : xs.length with
    | zero => simp
    | succ k => simp [Nat.add_mul,Nat.mul_add,Nat.succ_eq_add_one]; omega

def bucketLengths {m : ℕ} (idx : α → Fin m) (xs : List α) (i : Fin m) : ℕ :=
  (distribute idx xs i).length

theorem lengths_sum {m : ℕ} (idx : α → Fin m) (xs : List α) :
    ∑ i, bucketLengths idx xs i = xs.length := by
  have P := (distribute_perm idx xs).length_eq
  simpa only [List.length_flatten,List.map_ofFn,List.sum_ofFn,bucketLengths] using P

theorem length_occupancy {m : ℕ} (idx : α → Fin m) (xs : List α) (i : Fin m) :
    bucketLengths idx xs i = occupancy i (xs.map idx) := by
  rw [bucketLengths, distribute_eq]
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : idx x = i <;> simp [h,occupancy,List.count_cons] at * <;> omega

def insWork {m : ℕ} (key : α → β) (idx : α → Fin m) (xs : List α) :=
  xs.length + ∑ i, insCost key (distribute idx xs i)

theorem charged_lo {m : ℕ} (key : α → β) (idx : α → Fin m) (xs : List α) :
    xs.length ≤ insWork key idx xs := Nat.le_add_right _ _

theorem charged_budget {m : ℕ} (key : α → β) (idx : α → Fin m) (xs : List α) :
    (insWork key idx xs : ℝ) ≤ budget (xs.map idx) := by
  simp only [insWork,budget,List.length_map,Nat.cast_add,Nat.cast_sum]
  apply add_le_add_left
  apply sum_le_sum
  intro i _
  rw [← length_occupancy]
  have e := insCost_le key (distribute idx xs i)
  have f : insCost key (distribute idx xs i) ≤ (bucketLengths idx xs i)^2 := by
    unfold bucketLengths
    rw [pow_two]
    exact (by omega : _ ≤ 2 * insCost key (distribute idx xs i)).trans
      (e.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  exact_mod_cast f

/-- Charge each comparison of ordinary two-way merge. -/
def mergeComparisons (key : α → β) : List α → List α → ℕ
  | [], _ => 0
  | _, [] => 0
  | x::xs, y::ys => 1 + if key x ≤ key y then mergeComparisons key xs (y::ys)
                         else mergeComparisons key (x::xs) ys
termination_by xs ys => xs.length + ys.length

theorem mergeComparisons_le (key : α → β) (xs ys : List α) :
    mergeComparisons key xs ys ≤ xs.length + ys.length := by
  fun_induction mergeComparisons key xs ys <;> simp [mergeComparisons, *]
  split <;> simp_all <;> omega

def msort (key : α → β) (xs : List α) : List α :=
  if _h : xs.length ≤ 1 then xs
  else (msort key (xs.take ((xs.length+1)/2))).merge
    (msort key (xs.drop ((xs.length+1)/2))) (fun a b => decide (key a ≤ key b))
termination_by xs.length
decreasing_by all_goals simp; omega

theorem msort_perm (key : α → β) (xs : List α) : (msort key xs).Perm xs := by
  fun_induction msort key xs with
  | case1 _ h => simp [msort,h]
  | case2 xs h ih₁ ih₂ =>
    rw [msort,dif_neg h]
    exact (List.merge_perm_append _).trans ((ih₁.append ih₂).trans (by rw [List.take_append_drop]))

theorem msort_sorted (key : α → β) (xs : List α) :
    (msort key xs).Pairwise (fun a b => key a ≤ key b) := by
  fun_induction msort key xs with
  | case1 xs h =>
    rw [msort,dif_pos h]
    cases xs with
    | nil => simp
    | cons x xs => cases xs with
      | nil => simp
      | cons y ys => simp at h
  | case2 xs h ih₁ ih₂ =>
    rw [msort,dif_neg h]
    simpa only [decide_eq_true_eq] using
      (List.sorted_merge (le := fun (x y : α) => decide (key x ≤ key y))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun x y => le_total (key x) (key y))
      _ _ (by simpa only [decide_eq_true_eq] using ih₁) (by simpa only [decide_eq_true_eq] using ih₂))

def mergeCost (key : α → β) (xs : List α) : ℕ :=
  if _h : xs.length ≤ 1 then 0
  else
    let ys := xs.take ((xs.length + 1) / 2)
    let zs := xs.drop ((xs.length + 1) / 2)
    mergeCost key ys + mergeCost key zs + mergeComparisons key (msort key ys) (msort key zs)
termination_by xs.length
decreasing_by all_goals simp; omega

theorem mergeCost_le_pow (key : α → β) (xs : List α) (k : ℕ) (h : xs.length ≤ 2^k) :
    mergeCost key xs ≤ xs.length*k := by
  induction k generalizing xs with
  | zero => rw [mergeCost]; simp_all
  | succ k ih =>
    by_cases hsmall : xs.length ≤ 1
    · simp [mergeCost,hsmall]
    let ys := xs.take ((xs.length+1)/2)
    let zs := xs.drop ((xs.length+1)/2)
    have hlen : ys.length + zs.length = xs.length := by
      rw [← List.length_append]
      exact congrArg List.length (List.take_append_drop _ _)
    rw [Nat.pow_succ] at h
    have hys : ys.length ≤ 2^k := by simp [ys]; omega
    have hzs : zs.length ≤ 2^k := by simp [zs]; omega
    have hm := mergeComparisons_le key (msort key ys) (msort key zs)
    rw [(msort_perm key ys).length_eq,(msort_perm key zs).length_eq] at hm
    have hy := ih ys hys
    have hz := ih zs hzs
    rw [mergeCost,dif_neg hsmall]
    change mergeCost key ys + mergeCost key zs + mergeComparisons key (msort key ys) (msort key zs) ≤ _
    rw [← hlen,Nat.mul_succ,Nat.add_mul]
    omega

theorem mergeCost_le (key : α → β) (xs : List α) :
    mergeCost key xs ≤ xs.length * Nat.clog 2 xs.length :=
  mergeCost_le_pow key xs _ (Nat.le_pow_clog (by decide) _)

def mergeBuckets {m : ℕ} (key : α → β) (idx : α → Fin m) (xs : List α) : List α :=
  (List.ofFn fun i => msort key (distribute idx xs i)).flatten

theorem mergeBuckets_spec {m : ℕ} (key : α → β) (idx : α → Fin m) (xs : List α)
    (h : ∀ a ∈ xs, ∀ b ∈ xs, idx a < idx b → key a ≤ key b) :
    (mergeBuckets key idx xs).Perm xs ∧ (mergeBuckets key idx xs).Pairwise (fun a b => key a ≤ key b) := by
  have P (i) := msort_perm key (distribute idx xs i)
  refine ⟨(flatten_perm _ _ P).trans (distribute_perm _ _),?_⟩
  apply flatten_sorted
  · intro j; exact msort_sorted _ _
  · intro i j hij x hx y hy
    have X := (P i).mem_iff.mp hx
    have Y := (P j).mem_iff.mp hy
    rw [distribute_eq] at X Y
    obtain ⟨hx,ex⟩ := List.mem_filter.mp X
    obtain ⟨hy,ey⟩ := List.mem_filter.mp Y
    exact h x hx y hy (by rw [of_decide_eq_true ex,of_decide_eq_true ey]; exact hij)

def mergeWork {m : ℕ} (key : α → β) (idx : α → Fin m) (xs : List α) :=
  xs.length + ∑ i, mergeCost key (distribute idx xs i)

theorem merge_work_bound {m : ℕ} (key : α → β) (idx : α → Fin m) (xs : List α) :
    mergeWork key idx xs ≤ xs.length * (1+Nat.clog 2 xs.length) := by
  unfold mergeWork
  have he (i : Fin m) : bucketLengths idx xs i ≤ xs.length := by
    rw [bucketLengths,distribute_eq]
    exact List.length_filter_le _ _
  calc
    _ ≤ xs.length + ∑ i, bucketLengths idx xs i * Nat.clog 2 xs.length :=
      Nat.add_le_add_left (sum_le_sum fun i _ =>
        (mergeCost_le _ _).trans (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (he i)))) _
    _ = _ := by rw [← sum_mul,lengths_sum,Nat.mul_add,Nat.mul_one]

theorem merge_budget {m : ℕ} (key : α → β) (idx : α → Fin m) (xs : List α) :
    (mergeWork key idx xs : ℝ) ≤ budget (xs.map idx) := by
  simp only [mergeWork,budget,List.length_map,Nat.cast_add,Nat.cast_sum]
  apply add_le_add_left
  apply sum_le_sum
  intro i _
  rw [← length_occupancy]
  rw [← Nat.cast_pow]
  apply Nat.cast_le.mpr
  rw [bucketLengths,pow_two]
  exact (mergeCost_le _ _).trans (Nat.mul_le_mul_left _
    ((Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp Nat.lt_two_pow_self.le))

end CLRS.Linear.Bucket
