import GettingStarted.Insertion

/-! CLRS Exercise 2.2-2: selection sort by exchanging with the first minimum. -/

namespace CLRS.GettingStarted
variable {α : Type*} [LinearOrder α]

/-- Index and value of the first minimum in the nonempty list x :: xs. -/
def leastIndexed (x : α) : List α → Nat × α
  | [] => (0, x)
  | y :: ys =>
    let result := leastIndexed y ys
    if x ≤ result.2 then (0, x) else (result.1 + 1, result.2)

theorem leastIndexed_minimum (x : α) (xs : List α) :
    (x :: xs)[(leastIndexed x xs).1]? = some (leastIndexed x xs).2 ∧
      ∀ a ∈ x :: xs, (leastIndexed x xs).2 ≤ a := by
  induction xs generalizing x with
  | nil => simp [leastIndexed]
  | cons y ys ih =>
    have h := ih y
    rw [leastIndexed]
    by_cases hxy : x ≤ (leastIndexed y ys).2
    · simp only [if_pos hxy, List.getElem?_cons_zero, true_and]
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact le_rfl
      · exact hxy.trans (h.2 a ha)
    · simp only [if_neg hxy, List.getElem?_cons_succ]
      refine ⟨h.1, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact le_of_not_ge hxy
      · exact h.2 a ha

/-- Swap the first item with the first minimum. Return that minimum and the
remaining suffix after the exchange. -/
def selectSwap (x : α) (xs : List α) : α × List α :=
  let (i, a) := leastIndexed x xs
  match i with
  | 0 => (a, xs)
  | i + 1 => (a, xs.set i x)

omit [LinearOrder α] in
private theorem set_swap_perm (xs : List α) (i : Nat) (old new : α)
    (h : xs[i]? = some old) : (old :: xs.set i new).Perm (new :: xs) := by
  induction xs generalizing i with
  | nil => simp at h
  | cons y ys ih =>
    cases i with
    | zero =>
      have hy : y = old := by simpa using h
      subst y
      exact List.Perm.swap new old ys
    | succ i =>
      have ht : ys[i]? = some old := by simpa using h
      simp only [List.set_cons_succ]
      exact (List.Perm.swap y old (ys.set i new)).trans
        (((ih i ht).cons y).trans (List.Perm.swap new y ys))

theorem selectSwap_perm (x : α) (xs : List α) :
    ((selectSwap x xs).1 :: (selectSwap x xs).2).Perm (x :: xs) := by
  have h := (leastIndexed_minimum x xs).1
  unfold selectSwap
  cases he : leastIndexed x xs with
  | mk i a =>
    rw [he] at h
    cases i with
    | zero =>
      have hx : x = a := by simpa using h
      simp [hx]
    | succ i =>
      exact set_swap_perm xs i a x (by simpa using h)

theorem selectSwap_length (x : α) (xs : List α) : (selectSwap x xs).2.length = xs.length := by
  have h := (selectSwap_perm x xs).length_eq
  simpa only [List.length_cons, Nat.succ_inj] using h

theorem selectSwap_minimum (x : α) (xs : List α) :
    ∀ a ∈ x :: xs, (selectSwap x xs).1 ≤ a := by
  have h := (leastIndexed_minimum x xs).2
  unfold selectSwap
  cases he : leastIndexed x xs with
  | mk i a =>
    rw [he] at h
    cases i <;> exact h

theorem selectSwap_le_remaining (x : α) (xs : List α) :
    ∀ a ∈ (selectSwap x xs).2, (selectSwap x xs).1 ≤ a := by
  intro a ha
  have hp := selectSwap_perm x xs
  exact selectSwap_minimum x xs a (hp.mem_iff.mp (List.mem_cons_of_mem _ ha))

/-- The selected prefix is sorted, precedes the remaining suffix in key order,
and together they contain exactly the input items. -/
def SelectionInvariant (input done pending : List α) : Prop :=
  done.Pairwise (· ≤ ·) ∧ (done ++ pending).Perm input ∧
    ∀ a ∈ done, ∀ b ∈ pending, a ≤ b

theorem selectionInvariant_initial (input : List α) :
    SelectionInvariant input [] input := by
  simp [SelectionInvariant]

theorem selectionInvariant_step {input done : List α} {x : α} {xs : List α}
    (h : SelectionInvariant input done (x :: xs)) :
    SelectionInvariant input (done ++ [(selectSwap x xs).1]) (selectSwap x xs).2 := by
  let chosen := selectSwap x xs
  have hp := selectSwap_perm x xs
  have hm : chosen.1 ∈ x :: xs := hp.mem_iff.mp (by simp [chosen])
  have hs : ∀ a ∈ done, a ≤ chosen.1 := fun a ha => h.2.2 a ha _ hm
  refine ⟨List.pairwise_append.mpr ⟨h.1, by simp, ?_⟩, ?_, ?_⟩
  · intro a ha b hb
    have he : b = chosen.1 := by simpa using hb
    rw [he]
    exact hs a ha
  · simpa only [List.append_assoc, List.singleton_append] using (hp.append_left done).trans h.2.1
  · intro a ha b hb
    rcases List.mem_append.mp ha with ha | ha
    · exact h.2.2 a ha b (hp.mem_iff.mp (List.mem_cons_of_mem _ hb))
    · have he : a = chosen.1 := by simpa using ha
      rw [he]
      exact selectSwap_le_remaining x xs b hb

/-- Once at most one element is pending, the final pass is unnecessary. -/
theorem selectionInvariant_finish {input done pending : List α}
    (h : SelectionInvariant input done pending) (hlen : pending.length ≤ 1) :
    (done ++ pending).Pairwise (· ≤ ·) ∧ (done ++ pending).Perm input := by
  refine ⟨List.pairwise_append.mpr ⟨h.1, ?_, h.2.2⟩, h.2.1⟩
  cases pending with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys => simp at hlen

def selectionSort : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: ys =>
    let chosen := selectSwap x (y :: ys)
    chosen.1 :: selectionSort chosen.2
termination_by xs => xs.length
decreasing_by have h := selectSwap_length x (y :: ys); simp only [List.length_cons] at h ⊢; omega

theorem selectionSort_perm : ∀ xs : List α, (selectionSort xs).Perm xs
  | [] => by rw [selectionSort]
  | [x] => by rw [selectionSort]
  | x :: y :: ys => by
    rw [selectionSort]
    exact ((selectionSort_perm (selectSwap x (y :: ys)).2).cons _).trans (selectSwap_perm _ _)
termination_by xs => xs.length
decreasing_by have h := selectSwap_length x (y :: ys); simp only [List.length_cons] at h ⊢; omega

theorem selectionSort_sorted : ∀ xs : List α, (selectionSort xs).Pairwise (· ≤ ·)
  | [] => by simp [selectionSort]
  | [x] => by simp [selectionSort]
  | x :: y :: ys => by
    rw [selectionSort]
    refine List.pairwise_cons.mpr ⟨?_, selectionSort_sorted (selectSwap x (y :: ys)).2⟩
    intro a ha
    exact selectSwap_le_remaining x (y :: ys) a ((selectionSort_perm _).mem_iff.mp ha)
termination_by xs => xs.length
decreasing_by have h := selectSwap_length x (y :: ys); simp only [List.length_cons] at h ⊢; omega

/-- One scan of the suffix makes n-1 key comparisons when n items remain.
The arithmetic counts only key comparisons in the minimum-finding scans. -/
def selectionComparisons : Nat → Nat
  | 0 => 0
  | n + 1 => n + selectionComparisons n

theorem selectionComparisons_exact (n : Nat) :
    2 * selectionComparisons n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ k =>
      simp only [selectionComparisons, Nat.succ_eq_add_one, Nat.add_sub_cancel,
        Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at ih ⊢
      omega

/-- Both best and worst case have a quadratic number of comparisons. -/
theorem selectionComparisons_quadratic (n : Nat) (hn : 2 ≤ n) :
    n ^ 2 ≤ 4 * selectionComparisons n ∧ selectionComparisons n ≤ n ^ 2 := by
  have he := selectionComparisons_exact n
  have hsplit : n - 1 + 1 = n := by omega
  have hprod : n * (n - 1) + n = n ^ 2 := by
    calc
      _ = n * (n - 1 + 1) := by simp only [Nat.mul_add, Nat.mul_one]
      _ = n ^ 2 := by rw [hsplit, Nat.pow_two]
  have hb : n ≤ n * (n - 1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left n (by omega : 1 ≤ n - 1)
  omega

end CLRS.GettingStarted
