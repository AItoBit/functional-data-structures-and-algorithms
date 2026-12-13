import Quick.HybridCost
import Mathlib.Data.List.Sort

/-! # Cutoff quicksort followed by one insertion sort -/

namespace CLRS.Quick.Hybrid
variable {α : Type*} [LinearOrder α]

def small (x : α) (xs : List α) := (xs.filter fun y => decide (y < x)).length

def inversions : List α → ℕ
  | [] => 0
  | x :: xs => small x xs + inversions xs

def insertCost (x : α) : List α → ℕ
  | [] => 0
  | y :: ys => if x ≤ y then 1 else 1 + insertCost x ys

def insertSort : List α → List α × ℕ
  | [] => ([],0)
  | x :: xs =>
    let r := insertSort xs
    (List.orderedInsert (· ≤ ·) x r.1, r.2 + insertCost x r.1)

theorem insert_cost_bound (x : α) (xs : List α) :
    insertCost x xs ≤ 1 + small x xs := by
  induction xs with
  | nil => simp [insertCost,small]
  | cons y ys ih =>
    by_cases h : x ≤ y
    · simp [insertCost,h]
    · have h' := lt_of_not_ge h
      simp only [insertCost,h,if_false,small,List.filter_cons,decide_eq_true h',
        if_true,List.length_cons] at *
      omega

theorem insertion (xs : List α) :
    (insertSort xs).1 = List.insertionSort (· ≤ ·) xs ∧
      (insertSort xs).1.Perm xs ∧ (insertSort xs).2 ≤ xs.length + inversions xs := by
  induction xs with
  | nil => exact ⟨rfl,.nil,le_rfl⟩
  | cons x xs ih =>
    obtain ⟨eq,p,c⟩ := ih
    refine ⟨by simp [insertSort,List.insertionSort,eq],
      (List.perm_orderedInsert _ _ _).trans (p.cons x),?_⟩
    have e : small x (insertSort xs).1 = small x xs := (p.filter _).length_eq
    have h := insert_cost_bound x (insertSort xs).1
    rw [e] at h
    simp only [insertSort,List.length_cons,inversions]
    omega

theorem inversions_upper (xs : List α) : inversions xs ≤ xs.length * xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    have h : small x xs ≤ xs.length := List.length_filter_le _ _
    simp only [inversions,List.length_cons,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega

theorem inv_append (xs ys : List α)
    (cross : ∀ a ∈ xs, ∀ b ∈ ys, a ≤ b) :
    inversions (xs ++ ys) = inversions xs + inversions ys := by
  induction xs with
  | nil => simp [inversions]
  | cons x xs ih =>
    have e : ys.filter (fun y => decide (y < x)) = [] :=
      List.filter_eq_nil_iff.mpr (fun b hb q => (not_lt.mpr (cross x (by simp) b hb)) (of_decide_eq_true q))
    simp only [List.cons_append,inversions]
    rw [show small x (xs ++ ys) = small x xs by simp [small,List.filter_append,e]]
    rw [ih (fun a ha => cross a (List.mem_cons_of_mem _ ha))]
    omega

def separated (blocks : List (List α)) :=
  blocks.Pairwise (fun a b => ∀ x ∈ a, ∀ y ∈ b, x ≤ y)

theorem inv_blocks (blocks : List (List α)) (k : ℕ)
    (h : separated blocks) (size : ∀ b ∈ blocks, b.length ≤ k) :
    inversions blocks.flatten ≤ k * blocks.flatten.length := by
  induction blocks with
  | nil => simp [inversions]
  | cons x xs ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp h
    have S := ih h₂ (fun b hb => size b (List.mem_cons_of_mem _ hb))
    have R := (inversions_upper x).trans (Nat.mul_le_mul_right x.length (size x (by simp)))
    change inversions (x ++ xs.flatten) ≤ _
    rw [inv_append x xs.flatten (fun a ha b hb => by
      obtain ⟨ys,hy,hb⟩ := List.mem_flatten.mp hb
      exact h₁ ys hy a ha b hb)]
    simpa [Nat.mul_add] using Nat.add_le_add R S

end CLRS.Quick.Hybrid

namespace CLRS.Quick.Hybrid
variable {α : Type*} [LinearOrder α]

def low (x : α) (xs : List α) := xs.filter fun y => decide (y ≤ x)
def high (x : α) (xs : List α) := xs.filter fun y => decide (x < y)

theorem split_perm (x : α) (xs : List α) :
    (low x xs ++ high x xs).Perm xs := by
  induction xs with
  | nil => exact .nil
  | cons y ys ih =>
    by_cases h : y ≤ x
    · simpa [low,high,h, not_lt.mpr h] using ih.cons y
    · simpa [low,high,h, lt_of_not_ge h] using List.perm_middle.trans (ih.cons y)

/-- One pivot per nonleaf. The tape may reorder each encountered subarray
by a permutation before its head is selected. -/
def cutoff (reorder : List α → List α) (preserves : ∀ xs, (reorder xs).Perm xs)
    (k : ℕ) (xs : List α) : List (List α) :=
  if xs.length < k ∨ xs.length ≤ 1 then [xs]
  else
    match h : reorder xs with
    | [] => [xs]
    | p :: ys =>
      have _hlen : ys.length+1 = xs.length := by simpa [h] using (preserves xs).length_eq
      cutoff reorder preserves k (low p ys) ++ [[p]] ++ cutoff reorder preserves k (high p ys)
termination_by xs.length
decreasing_by
  all_goals have h₁ := List.length_filter_le (fun y => decide (y ≤ p)) ys
            have h₂ := List.length_filter_le (fun y => decide (p < y)) ys
            simp only [low,high]
            omega

theorem cutoff_spec (reorder : List α → List α) (preserves : ∀ xs, (reorder xs).Perm xs)
    {k : ℕ} (hk : 1 ≤ k) (xs : List α) :
    let b := cutoff reorder preserves k xs
    b.flatten.Perm xs ∧ separated b ∧ ∀ l ∈ b, l.length ≤ k := by
  rw [cutoff]
  split
  · rename_i h
    exact ⟨by simp, by simp [separated], by simp; omega⟩
  · rename_i h
    split
    · rename_i e
      have q := (preserves xs).length_eq
      simp [e] at q
      omega
    · rename_i p ys e
      have hlen : ys.length+1 = xs.length := by simpa [e] using (preserves xs).length_eq
      let l := cutoff reorder preserves k (low p ys)
      let r := cutoff reorder preserves k (high p ys)
      obtain ⟨lp,ls,lc⟩ := cutoff_spec reorder preserves hk (low p ys)
      obtain ⟨rp,rs,rc⟩ := cutoff_spec reorder preserves hk (high p ys)
      change (l ++ [[p]] ++ r).flatten.Perm xs ∧ separated (l ++ [[p]] ++ r) ∧ _
      have L (b : List α) (hb : b ∈ l) (y : α) (hy : y ∈ b) : y ≤ p := by
        exact of_decide_eq_true (List.mem_filter.mp (lp.mem_iff.mp
          (List.mem_flatten.mpr ⟨b,hb,hy⟩))).2
      have R (b : List α) (hb : b ∈ r) (y : α) (hy : y ∈ b) : p ≤ y := by
        exact (show p < y from of_decide_eq_true (List.mem_filter.mp (rp.mem_iff.mp
          (List.mem_flatten.mpr ⟨b,hb,hy⟩))).2).le
      refine ⟨?_,?_,?_⟩
      · simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
          List.append_assoc,List.singleton_append]
        exact ((lp.append_cons p rp).trans
          (List.perm_middle.trans ((split_perm p ys).cons p))).trans (e ▸ preserves xs)
      · unfold separated at *
        rw [List.pairwise_append,List.pairwise_append]
        refine ⟨⟨ls,List.pairwise_singleton _ _,?_⟩,rs,?_⟩
        · intro a ha b hb x hx y hy
          simp only [List.mem_singleton] at hb
          subst b
          simp only [List.mem_singleton] at hy
          subst y
          exact L a ha x hx
        · intro a ha b hb x hx y hy
          rcases List.mem_append.mp ha with h|h
          · exact (L a h x hx).trans (R b hb y hy)
          · simp only [List.mem_singleton] at h
            subst a
            simp only [List.mem_singleton] at hx
            subst x
            exact R b hb y hy
      · intro b hb
        simp only [List.mem_append,List.mem_singleton] at hb
        rcases hb with (ha|rfl)|hb
        · exact lc b ha
        · exact hk
        · exact rc b hb
termination_by xs.length
decreasing_by
  all_goals
    exact (List.length_filter_le _ _).trans_lt (by omega)

def run (reorder : List α → List α) (h : ∀ xs, (reorder xs).Perm xs) (k : ℕ) (xs : List α) :=
  insertSort (cutoff reorder h k xs).flatten

theorem run_spec (reorder : List α → List α) (h : ∀ xs, (reorder xs).Perm xs)
    {k : ℕ} (hk : 1 ≤ k) (xs : List α) :
    (run reorder h k xs).1.Perm xs ∧ (run reorder h k xs).1.Pairwise (· ≤ ·) ∧
      (run reorder h k xs).2 ≤ xs.length + k * xs.length := by
  obtain ⟨p,s,c⟩ := cutoff_spec reorder h hk xs
  obtain ⟨eq,hp,hc⟩ := insertion (cutoff reorder h k xs).flatten
  refine ⟨hp.trans p,?_ ,?_⟩
  · unfold run
    rw [eq]
    exact List.sorted_insertionSort _ _
  · unfold run
    have H := inv_blocks _ k s c
    rw [p.length_eq] at H hc
    exact hc.trans (Nat.add_le_add_left H _)

end CLRS.Quick.Hybrid
