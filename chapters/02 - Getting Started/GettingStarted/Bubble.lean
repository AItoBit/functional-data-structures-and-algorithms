import Mathlib.Algebra.Order.Ring.Nat

/-! CLRS Chapter 2, Problem 2-2: correctness of bubblesort. -/

namespace CLRS.GettingStarted

variable {α : Type*} [LinearOrder α]

/-- One right-to-left pass of adjacent exchanges. Its result exposes the
leftmost element and the rest of the pass output. -/
def bubblePass (x : α) : List α → α × List α
  | [] => (x, [])
  | y :: ys =>
    let (z, zs) := bubblePass y ys
    if z < x then (z, x :: zs) else (x, z :: zs)

/-- Inner-loop invariant: the leftmost element of the processed suffix is
its minimum, and every adjacent exchange preserves the elements. -/
theorem bubblePass_invariant (x : α) (xs : List α) :
    let (m, rest) := bubblePass x xs
    (m :: rest).Perm (x :: xs) ∧ ∀ z ∈ x :: xs, m ≤ z := by
  induction xs generalizing x with
  | nil => simp [bubblePass]
  | cons y ys ih =>
    cases h : bubblePass y ys with
    | mk m rest =>
      have hinv := ih y
      rw [h] at hinv
      rcases hinv with ⟨hp, hmin⟩
      simp only [bubblePass, h]
      by_cases hlt : m < x
      · rw [if_pos hlt]
        refine ⟨(List.Perm.swap x m rest).trans (hp.cons x), ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hlt.le
        · exact hmin z hz
      · rw [if_neg hlt]
        refine ⟨hp.cons x, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact le_rfl
        · exact (le_of_not_gt hlt).trans (hmin z hz)

theorem bubblePass_perm (x : α) (xs : List α) :
    ((bubblePass x xs).1 :: (bubblePass x xs).2).Perm (x :: xs) := by
  cases h : bubblePass x xs with
  | mk m rest =>
    have hinv := bubblePass_invariant x xs
    rw [h] at hinv
    exact hinv.1

theorem bubblePass_tail_length (x : α) (xs : List α) :
    (bubblePass x xs).2.length = xs.length := by
  have hp := (bubblePass_perm x xs).length_eq
  simpa only [List.length_cons, Nat.add_right_cancel_iff] using hp

/-- Iterate passes, each time fixing the first element and operating on the
suffix. A list of length n needs at most n−1 passes. -/
def bubbleLoop : Nat → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | passes + 1, x :: xs =>
    let (m, rest) := bubblePass x xs
    m :: bubbleLoop passes rest

theorem bubbleLoop_perm (passes : Nat) (xs : List α) :
    (bubbleLoop passes xs).Perm xs := by
  induction passes generalizing xs with
  | zero => exact List.Perm.refl _
  | succ passes ih =>
    cases xs with
    | nil => exact List.Perm.nil
    | cons x xs =>
      cases h : bubblePass x xs with
      | mk m rest =>
        simp only [bubbleLoop, h]
        exact ((ih rest).cons m).trans (by simpa [h] using bubblePass_perm x xs)

theorem bubbleLoop_sorted (passes : Nat) (xs : List α) (h : xs.length ≤ passes + 1) :
    (bubbleLoop passes xs).Pairwise (· ≤ ·) := by
  induction passes generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [bubbleLoop]
    | cons x xs =>
      cases xs with
      | nil => simp [bubbleLoop]
      | cons y ys => simp at h
  | succ passes ih =>
    cases xs with
    | nil => simp [bubbleLoop]
    | cons x xs =>
      cases he : bubblePass x xs with
      | mk m rest =>
        have hinv := bubblePass_invariant x xs
        rw [he] at hinv
        obtain ⟨hp, hmin⟩ := hinv
        have hlen : rest.length = xs.length := by simpa [he] using bubblePass_tail_length x xs
        have hs : rest.length ≤ passes + 1 := by simp only [List.length_cons] at h; omega
        simp only [bubbleLoop, he, List.pairwise_cons]
        refine ⟨?_, ih rest hs⟩
        intro z hz
        exact hmin z (hp.mem_iff.mp
          (List.mem_cons_of_mem _ ((bubbleLoop_perm passes rest).mem_iff.mp hz)))

/-- Maintenance in one outer iteration, including the sorted-prefix property. -/
theorem bubbleOuterStep (fixed : List α) (x : α) (xs original : List α)
    (hp : (fixed ++ x :: xs).Perm original) (hs : fixed.Pairwise (· ≤ ·))
    (hcross : ∀ a ∈ fixed, ∀ b ∈ x :: xs, a ≤ b) :
    let (m, rest) := bubblePass x xs
    ((fixed ++ [m]) ++ rest).Perm original ∧
      (fixed ++ [m]).Pairwise (· ≤ ·) ∧
      ∀ a ∈ fixed ++ [m], ∀ b ∈ rest, a ≤ b := by
  cases h : bubblePass x xs with
  | mk m rest =>
    have hinv := bubblePass_invariant x xs
    rw [h] at hinv
    obtain ⟨hperm, hmin⟩ := hinv
    have hm : m ∈ x :: xs := hperm.mem_iff.mp (by simp)
    have hmem : ∀ b ∈ rest, b ∈ x :: xs := fun b hb =>
      hperm.mem_iff.mp (List.mem_cons_of_mem _ hb)
    simp only [h]
    refine ⟨?_, ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using
        ((List.Perm.refl fixed).append hperm).trans hp
    · refine List.pairwise_append.mpr ⟨hs, by simp, ?_⟩
      intro a ha b hb
      have hb' : b = m := by simpa using hb
      subst b
      exact hcross a ha m hm
    · intro a ha b hb
      rcases List.mem_append.mp ha with ha | ha
      · exact hcross a ha b (hmem b hb)
      · have ha' : a = m := by simpa using ha
        subst a
        exact hmin b (hmem b hb)

def bubbleSort (xs : List α) : List α := bubbleLoop (xs.length - 1) xs

theorem bubbleSort_correct (xs : List α) :
    (bubbleSort xs).Perm xs ∧ (bubbleSort xs).Pairwise (· ≤ ·) :=
  ⟨bubbleLoop_perm _ _, bubbleLoop_sorted _ _ (by omega)⟩

/-- Count the key comparison at each adjacent step. -/
def bubblePassCost : List α → Nat
  | [] => 0
  | _ :: xs => 1 + bubblePassCost xs

omit [LinearOrder α] in
@[simp] theorem bubblePassCost_eq (xs : List α) : bubblePassCost xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [bubblePassCost, ih, Nat.add_comm]

/-- Costs follow the actual lists returned by each pass. -/
def bubbleLoopCost : Nat → List α → Nat
  | 0, _ => 0
  | _ + 1, [] => 0
  | passes + 1, x :: xs => bubblePassCost xs + bubbleLoopCost passes (bubblePass x xs).2

def bubbleSortCost (xs : List α) : Nat := bubbleLoopCost (xs.length - 1) xs

private theorem bubbleLoopCost_double (p : Nat) (xs : List α) (h : xs.length = p + 1) :
    2 * bubbleLoopCost p xs = (p + 1) * p := by
  induction p generalizing xs with
  | zero => simp [bubbleLoopCost]
  | succ p ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      have hlen : xs.length = p + 1 := by simp only [List.length_cons] at h; omega
      have hrest := (bubblePass_tail_length x xs).trans hlen
      have hr := ih (bubblePass x xs).2 hrest
      simp only [bubbleLoopCost, bubblePassCost_eq, hlen, Nat.mul_add, Nat.add_mul,
        Nat.mul_one, Nat.one_mul, Nat.succ_eq_add_one] at hr ⊢
      omega

/-- The comparison count is the same in the best and worst cases. -/
theorem bubbleSortCost_exact (xs : List α) :
    2 * bubbleSortCost xs = xs.length * (xs.length - 1) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    unfold bubbleSortCost
    simp only [List.length_cons, Nat.add_sub_cancel]
    exact bubbleLoopCost_double xs.length (x :: xs) rfl

theorem bubbleSortCost_quadratic (xs : List α) (h : 2 ≤ xs.length) :
    xs.length ^ 2 ≤ 4 * bubbleSortCost xs ∧ 2 * bubbleSortCost xs ≤ xs.length ^ 2 := by
  have hdouble := bubbleSortCost_exact xs
  have hprod := Nat.mul_le_mul_left xs.length (show xs.length ≤ 2 * (xs.length - 1) by omega)
  have hmono := Nat.mul_le_mul_left xs.length (Nat.sub_le xs.length 1)
  rw [← Nat.mul_assoc, Nat.mul_comm xs.length 2, Nat.mul_assoc, ← hdouble] at hprod
  rw [pow_two]
  omega

end CLRS.GettingStarted
