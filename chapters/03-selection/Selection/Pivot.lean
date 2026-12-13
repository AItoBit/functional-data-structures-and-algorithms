import Selection.Spec

/-! Chapter 3, §3.2 and Exercises 3.7–3.8. -/

namespace FunctionalDataStructures.Selection

variable {α : Type*}

/-- Consecutive groups, with any incomplete group retained at the end. -/
def chop (s : Nat) (xs : List α) : List (List α) :=
  if _hs : s = 0 then []
  else if _hx : xs.length = 0 then []
  else xs.take s :: chop s (xs.drop s)
termination_by xs.length
decreasing_by simp; cases xs <;> simp_all; all_goals omega

theorem chop_nil (s : Nat) : chop s ([] : List α) = [] := by
  rw [chop]
  by_cases h : s = 0 <;> simp [h]

theorem chop_cons {s : Nat} (hs : 0 < s) {xs : List α} (hx : xs ≠ []) :
    chop s xs = xs.take s :: chop s (xs.drop s) := by
  rw [chop, dif_neg (by omega), dif_neg (by simpa using hx)]

theorem chop_flatten {s : Nat} (hs : 0 < s) (xs : List α) :
    (chop s xs).flatten = xs := by
  by_cases hx : xs = []
  · subst xs
    rw [chop_nil, List.flatten_nil]
  · rw [chop_cons hs hx, List.flatten_cons, chop_flatten hs]
    exact List.take_append_drop s xs
termination_by xs.length
decreasing_by simp; cases xs <;> simp_all; all_goals omega

theorem chop_mem_length {s : Nat} {xs ys : List α} (h : ys ∈ chop s xs) :
    0 < ys.length ∧ ys.length ≤ s := by
  by_cases hs : 0 < s
  · by_cases hx : xs = []
    · simp [hx, chop_nil] at h
    · rw [chop_cons hs hx] at h
      rcases List.mem_cons.mp h with rfl | h
      · have : 0 < xs.length := List.length_pos_iff.mpr hx
        rw [List.length_take]
        omega
      · exact chop_mem_length h
  · have hs' : s = 0 := by omega
    rw [chop, dif_pos hs'] at h
    simp at h
termination_by xs.length
decreasing_by simp; cases xs <;> simp_all; all_goals omega

theorem chop_mem_ne_nil {s : Nat} {xs ys : List α} (h : ys ∈ chop s xs) : ys ≠ [] :=
  List.length_pos_iff.mp (chop_mem_length h).1

theorem chop_mem_subset {s : Nat} {xs ys : List α} {x : α}
    (hs : 0 < s) (hy : ys ∈ chop s xs) (hx : x ∈ ys) : x ∈ xs := by
  rw [← chop_flatten hs xs]
  exact List.mem_flatten.mpr ⟨ys, hy, hx⟩

private theorem ceiling_sub {s n : Nat} (hs : 0 < s) (hn : 0 < n) :
    (n + s - 1) / s = (n - s + s - 1) / s + 1 := by
  by_cases h : s ≤ n
  · have h' : n + s - 1 = (n - s + s - 1) + s := by omega
    rw [h', Nat.add_div_right _ hs]
  · have h' : n - s + s - 1 < s := by omega
    rw [Nat.div_eq_of_lt h', Nat.div_eq_sub_div hs (by omega)]
    rw [Nat.div_eq_of_lt (by omega : n + s - 1 - s < s)]

theorem chop_length {s : Nat} (hs : 0 < s) (xs : List α) :
    (chop s xs).length = (xs.length + s - 1) / s := by
  by_cases hx : xs = []
  · subst xs
    simp [chop_nil, Nat.div_eq_of_lt (by omega : s - 1 < s)]
  · rw [chop_cons hs hx, List.length_cons, chop_length hs, List.length_drop]
    exact (ceiling_sub hs (List.length_pos_iff.mpr hx)).symm
termination_by xs.length
decreasing_by simp; cases xs <;> simp_all; all_goals omega

section Pivot

variable [LinearOrder α]

/-- Every chunk is nonempty, so every chunk contributes its lower median. -/
def chunkMedians (s : Nat) (xs : List α) : List α :=
  (chop s xs).filterMap median

omit [LinearOrder α] in
private theorem length_filterMap_of_total {β : Type*} (f : α → Option β) (xs : List α)
    (h : ∀ x ∈ xs, ∃ y, f x = some y) : (xs.filterMap f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨y, hy⟩ := h x (by simp)
    simp [hy, ih (fun z hz => h z (by simp [hz]))]

theorem chunkMedians_length {s : Nat} (hs : 0 < s) (xs : List α) :
    (chunkMedians s xs).length = (xs.length + s - 1) / s := by
  rw [chunkMedians, length_filterMap_of_total, chop_length hs]
  exact fun ys hy => median_some_of_ne_nil (chop_mem_ne_nil hy)

theorem chunkMedians_mem {s : Nat} (hs : 0 < s) {a : α} {xs : List α}
    (h : a ∈ chunkMedians s xs) : a ∈ xs := by
  obtain ⟨ys, hy, hm⟩ := List.mem_filterMap.mp h
  exact chop_mem_subset hs hy (median_mem hm)

omit [LinearOrder α] in
private theorem filter_length_mono (p q : α → Bool) (xs : List α)
    (h : ∀ x, p x → q x) : (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases hp : p x
    · simp [List.filter_cons, hp, h x hp, ih]
    · by_cases hq : q x <;> simp [List.filter_cons, hp, hq] <;> omega

/-- Chunks whose median passes the predicate can contribute their full size.
Each other chunk contributes at most half the prescribed chunk size. -/
private theorem filter_flatten_le (p : α → Bool) (s : Nat) (xss : List (List α))
    (hsize : ∀ xs ∈ xss, xs ≠ [] ∧ xs.length ≤ s)
    (hsmall : ∀ xs ∈ xss, ∀ m, median xs = some m → ¬ p m →
      (xs.filter p).length ≤ s / 2) :
    (xss.flatten.filter p).length ≤ s / 2 * xss.length +
      (s - s / 2) * ((xss.filterMap median).filter p).length := by
  induction xss with
  | nil => simp
  | cons xs xss ih =>
    have hhead := hsize xs (by simp)
    obtain ⟨m, hm⟩ := median_some_of_ne_nil hhead.1
    have htail := ih (fun ys hy => hsize ys (by simp [hy]))
      (fun ys hy => hsmall ys (by simp [hy]))
    simp only [List.flatten_cons, List.filter_append, List.length_append, List.length_cons,
      Nat.mul_succ, List.filterMap_cons_some hm, List.filter_cons]
    split
    · simp only [List.length_cons, Nat.mul_succ]
      have hcap := (List.length_filter_le p xs).trans hhead.2
      have hhalf : s / 2 ≤ s := by omega
      omega
    · have hcap := hsmall xs (by simp) m hm (by assumption)
      omega

/-- Exercise 3.8, in integer form, for the number strictly below the pivot.
The factor counting chunks is the ceiling of the input length divided by s. -/
theorem pivot_lower_general {s : Nat} (hs : 0 < s) (xs : List α) {p : α}
    (hp : median (chunkMedians s xs) = some p) :
    (lower p xs).length ≤ s / 2 * ((xs.length + s - 1) / s) +
      (s - s / 2) * (((xs.length + s - 1) / s) / 2) := by
  have h := filter_flatten_le (fun x => decide (x < p)) s (chop s xs)
    (fun ys hy => ⟨chop_mem_ne_nil hy, (chop_mem_length hy).2⟩)
    (by
      intro ys hy m hm hmp
      have hpm : p ≤ m := le_of_not_gt (fun hm' => hmp (by simp [hm']))
      have hf := filter_length_mono (fun x => decide (x < p)) (fun x => decide (x < m))
        ys (fun x hx => by
          exact decide_eq_true (lt_of_lt_of_le (of_decide_eq_true hx) hpm))
      have hmed := (median_halves hm).1
      have hsize := (chop_mem_length hy).2
      exact hf.trans (hmed.trans (by omega)))
  rw [chop_flatten hs, chop_length hs] at h
  have hmed := (median_halves hp).1
  rw [chunkMedians_length hs] at hmed
  have hstep := Nat.mul_le_mul_left (s - s / 2) hmed
  exact h.trans (Nat.add_le_add_left hstep _)

/-- Exercise 3.8, in integer form, for the number strictly above the pivot. -/
theorem pivot_upper_general {s : Nat} (hs : 0 < s) (xs : List α) {p : α}
    (hp : median (chunkMedians s xs) = some p) :
    (upper p xs).length ≤ s / 2 * ((xs.length + s - 1) / s) +
      (s - s / 2) * (((xs.length + s - 1) / s) / 2) := by
  have h := filter_flatten_le (fun x => decide (p < x)) s (chop s xs)
    (fun ys hy => ⟨chop_mem_ne_nil hy, (chop_mem_length hy).2⟩)
    (by
      intro ys hy m hm hmp
      have hmp' : m ≤ p := le_of_not_gt (fun hm' => hmp (by simp [hm']))
      have hf := filter_length_mono (fun x => decide (p < x)) (fun x => decide (m < x))
        ys (fun x hx => by
          exact decide_eq_true (lt_of_le_of_lt hmp' (of_decide_eq_true hx)))
      have hmed := (median_halves hm).2
      have hsize := (chop_mem_length hy).2
      exact hf.trans (hmed.trans (by omega)))
  rw [chop_flatten hs, chop_length hs] at h
  have hmed := (median_halves hp).2
  rw [chunkMedians_length hs] at hmed
  have hstep := Nat.mul_le_mul_left (s - s / 2) hmed
  exact h.trans (Nat.add_le_add_left hstep _)

/-- Theorem 3.6 for the lower partition. -/
theorem pivot_lower_bound (xs : List α) {p : α} (hp : median (chunkMedians 5 xs) = some p) :
    (lower p xs).length ≤ (7 * xs.length + 39) / 10 := by
  have h := pivot_lower_general (by decide : 0 < 5) xs hp
  omega

/-- Theorem 3.6 for the upper partition. -/
theorem pivot_upper_bound (xs : List α) {p : α} (hp : median (chunkMedians 5 xs) = some p) :
    (upper p xs).length ≤ (7 * xs.length + 39) / 10 := by
  have h := pivot_upper_general (by decide : 0 < 5) xs hp
  omega

/-- The factor on the combined lengths of the pivot and recursive subproblems.
The ceiling in the chunk count only adds a constant when the group size is fixed. -/
theorem pivot_combined_bound {s : Nat} (hs : 0 < s) (xs : List α) {p : α}
    (hp : median (chunkMedians s xs) = some p) :
    2 * ((chunkMedians s xs).length + max (lower p xs).length (upper p xs).length) ≤
      (s + s / 2 + 2) * ((xs.length + s - 1) / s) := by
  let m := (xs.length + s - 1) / s
  have hmax : max (lower p xs).length (upper p xs).length ≤
      s / 2 * m + (s - s / 2) * (m / 2) :=
    max_le (pivot_lower_general hs xs hp) (pivot_upper_general hs xs hp)
  have hm : 2 * (m / 2) ≤ m := by omega
  rw [chunkMedians_length hs]
  change 2 * (m + _) ≤ (s + s / 2 + 2) * m
  calc
    _ ≤ 2 * (m + (s / 2 * m + (s - s / 2) * (m / 2))) :=
      Nat.mul_le_mul_left 2 (Nat.add_le_add_left hmax m)
    _ = (2 + 2 * (s / 2)) * m + (s - s / 2) * (2 * (m / 2)) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
      ac_rfl
    _ ≤ (2 + 2 * (s / 2)) * m + (s - s / 2) * m :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hm) _
    _ = _ := by
      rw [← Nat.add_mul]
      congr 1
      omega

/-- Five is the least size for which the coefficient from this general bound
gives strict contraction: (s + floor(s/2) + 2) / (2s) < 1. -/
theorem pivot_contraction_iff (s : Nat) : s + s / 2 + 2 < 2 * s ↔ 5 ≤ s := by
  omega

end Pivot

section TightExample

private def tightBlocks (n : Nat) : List (List Nat) :=
  List.replicate (n + 1) [1, 1, 1, 1, 1] ++ List.replicate n [0, 0, 0, 1, 1]

/-- Exercise 3.7. The final singleton lowers the total length more than it lowers
the number of elements strictly above zero. -/
def tightFamily (n : Nat) : List Nat := (tightBlocks n).flatten ++ [0]

private theorem chop_tightBlocks (xss : List (List Nat))
    (hsize : ∀ xs ∈ xss, xs.length = 5) :
    chop 5 (xss.flatten ++ [0]) = xss ++ [[0]] := by
  induction xss with
  | nil =>
    simp only [List.flatten_nil, List.nil_append]
    rw [chop_cons (by decide : 0 < 5) (by simp : ([0] : List Nat) ≠ [])]
    simp [chop_nil]
  | cons xs xss ih =>
    have hlen := hsize xs (by simp)
    rw [List.flatten_cons, List.append_assoc]
    have hne : xs ++ (xss.flatten ++ [0]) ≠ [] := by simp
    rw [chop_cons (by decide : 0 < 5) hne, ← hlen]
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length,
      List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]
    rw [hlen, ih (fun ys hy => hsize ys (by simp [hy]))]
    rfl

private theorem filterMap_replicate_some {β γ : Type*} (f : β → Option γ)
    (x : β) (y : γ) (h : f x = some y) (n : Nat) :
    (List.replicate n x).filterMap f = List.replicate n y := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, h, ih]

private theorem chunkMedians_tightFamily (n : Nat) :
    chunkMedians 5 (tightFamily n) = List.replicate (n + 1) 1 ++ List.replicate (n + 1) 0 := by
  rw [chunkMedians, tightFamily, chop_tightBlocks]
  · have hhi : median ([1, 1, 1, 1, 1] : List Nat) = some 1 := by
      unfold median
      exact select_sorted _ (by decide)
    have hlo : median ([0, 0, 0, 1, 1] : List Nat) = some 0 := by
      unfold median
      exact select_sorted _ (by decide)
    have hlast : median ([0] : List Nat) = some 0 := by
      unfold median
      exact select_sorted _ (by decide)
    simp only [tightBlocks, List.filterMap_append, filterMap_replicate_some _ _ _ hhi,
      filterMap_replicate_some _ _ _ hlo, List.filterMap_cons_some hlast, List.filterMap_nil,
      List.append_assoc]
    rw [← List.replicate_succ']
  · intro xs hx
    rcases List.mem_append.mp hx with hx | hx <;>
      rw [List.eq_of_mem_replicate hx] <;> rfl

theorem tightFamily_pivot (n : Nat) : median (chunkMedians 5 (tightFamily n)) = some 0 := by
  rw [chunkMedians_tightFamily, median]
  have hi : ((List.replicate (n + 1) 1 ++ List.replicate (n + 1) 0 : List Nat).length - 1) / 2 = n := by
    simp only [List.length_append, List.length_replicate]
    omega
  rw [hi, select_of_sorted_perm n List.perm_append_comm]
  · rw [List.getElem?_append_left (by simp)]
    exact List.getElem?_replicate_of_lt (by omega)
  · apply List.pairwise_append.mpr
    simp [List.forall_mem_replicate]

private theorem length_filter_flatten_replicate (p : Nat → Bool) (xs : List Nat) (n : Nat) :
    (((List.replicate n xs).flatten).filter p).length = (xs.filter p).length * n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.mul_succ, Nat.add_comm, Nat.mul_comm]

private theorem length_flatten_replicate (xs : List Nat) (n : Nat) :
    (List.replicate n xs).flatten.length = xs.length * n := by
  simpa using length_filter_flatten_replicate (fun _ => true) xs n

theorem tightFamily_length (n : Nat) : (tightFamily n).length = 10 * n + 6 := by
  simp [tightFamily, tightBlocks, length_flatten_replicate]
  omega

theorem tightFamily_length_strict (n : Nat) :
    (tightFamily n).length < (tightFamily (n + 1)).length := by
  simp only [tightFamily_length]
  omega

theorem tightFamily_upper_count (n : Nat) :
    (upper 0 (tightFamily n)).length = 7 * n + 5 := by
  simp [tightFamily, tightBlocks, upper, length_filter_flatten_replicate]
  omega

/-- Strictly more than 70% of this family lies above its median of medians. -/
theorem tightFamily_more_than_seventy_percent (n : Nat) :
    ∃ p, median (chunkMedians 5 (tightFamily n)) = some p ∧
      7 * (tightFamily n).length < 10 * (upper p (tightFamily n)).length := by
  refine ⟨0, tightFamily_pivot n, ?_⟩
  rw [tightFamily_length, tightFamily_upper_count]
  omega

end TightExample

end FunctionalDataStructures.Selection
