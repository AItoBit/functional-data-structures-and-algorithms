import GettingStarted.Insertion
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Induction
import Mathlib.Tactic.Ring

/-! CLRS Problem 2-4: strict positional inversions. -/

namespace CLRS.GettingStarted

variable {α : Type*} [LinearOrder α]

/-- Count occurrences strictly smaller than the head, then continue with the tail. -/
def inversionCount : List α → Nat
  | [] => 0
  | x :: xs => xs.countP (fun y => decide (y < x)) + inversionCount xs

/-- The actual pairs of positions, numbered from the supplied first index. -/
def inversionPairsFrom : Nat → List α → List (Nat × Nat)
  | _, [] => []
  | i, x :: xs =>
    ((xs.zipIdx (i + 1)).filterMap fun (y, j) =>
      if y < x then some (i, j) else none) ++ inversionPairsFrom (i + 1) xs

private theorem inversionRow_length (x : α) (xs : List α) (i j : Nat) :
    ((xs.zipIdx j).filterMap fun (y, k) =>
      if y < x then some (i, k) else none).length =
      xs.countP (fun y => decide (y < x)) := by
  induction xs generalizing j with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : y < x <;> simp [List.zipIdx_cons, h, ih]

theorem inversionPairsFrom_length (i : Nat) (xs : List α) :
    (inversionPairsFrom i xs).length = inversionCount xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [inversionPairsFrom, inversionCount, List.length_append, inversionRow_length, ih]

/-- The enumerator lists exactly the strictly inverted index pairs. -/
theorem inversionPairsFrom_mem_iff (base i j : Nat) (xs : List α) :
    (i, j) ∈ inversionPairsFrom base xs ↔
      base ≤ i ∧ i < j ∧
        ∃ x y, xs[i - base]? = some x ∧ xs[j - base]? = some y ∧ y < x := by
  induction xs generalizing base with
  | nil => simp [inversionPairsFrom]
  | cons a xs ih =>
    rw [inversionPairsFrom, List.mem_append, ih]
    constructor
    · rintro (h | ⟨hi, hij, x, y, hx, hy, hxy⟩)
      · obtain ⟨⟨y, k⟩, hmem, hpair⟩ := List.mem_filterMap.mp h
        dsimp only at hpair
        split at hpair
        · rename_i hya
          have hp := Option.some.inj hpair
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
          obtain ⟨hij, hy⟩ := List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mp hmem
          refine ⟨le_rfl, by omega, a, y, by simp, ?_, hya⟩
          rw [show k - base = k - (base + 1) + 1 by omega, List.getElem?_cons_succ]
          exact hy
        · contradiction
      · refine ⟨by omega, hij, x, y, ?_, ?_, hxy⟩
        · rw [show i - base = i - (base + 1) + 1 by omega, List.getElem?_cons_succ]
          exact hx
        · rw [show j - base = j - (base + 1) + 1 by omega, List.getElem?_cons_succ]
          exact hy
    · rintro ⟨hi, hij, x, y, hx, hy, hxy⟩
      have hy' : xs[j - (base + 1)]? = some y := by
        rwa [show j - base = j - (base + 1) + 1 by omega, List.getElem?_cons_succ] at hy
      by_cases he : i = base
      · subst i
        simp at hx
        subst x
        apply Or.inl
        apply List.mem_filterMap.mpr
        exact ⟨(y, j), List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨by omega, hy'⟩,
          by simp [hxy]⟩
      · apply Or.inr
        refine ⟨by omega, hij, x, y, ?_, hy', hxy⟩
        rwa [show i - base = i - (base + 1) + 1 by omega, List.getElem?_cons_succ] at hx

theorem inversionPairs_example :
    inversionPairsFrom 1 [2, 3, 8, 6, 1] = [(1, 5), (2, 5), (3, 4), (3, 5), (4, 5)] := by
  decide

/-- Number of unordered pairs of distinct positions. -/
def pairCapacity : Nat → Nat
  | 0 => 0
  | n + 1 => n + pairCapacity n

theorem pairCapacity_double (n : Nat) : 2 * pairCapacity n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pairCapacity, Nat.succ_eq_add_one, Nat.add_one_sub_one, Nat.mul_add, ih]
    cases n with
    | zero => rfl
    | succ k =>
      simp only [Nat.succ_eq_add_one, Nat.add_one_sub_one]
      ring

theorem pairCapacity_closed (n : Nat) : pairCapacity n = n * (n - 1) / 2 := by
  have h := pairCapacity_double n
  omega

theorem inversionCount_le (xs : List α) : inversionCount xs ≤ pairCapacity xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa only [inversionCount, List.length_cons, pairCapacity] using
      Nat.add_le_add (List.countP_le_length (p := fun y => decide (y < x)) (l := xs)) ih

theorem inversionCount_of_descending (xs : List α)
    (h : xs.Pairwise (fun a b => b < a)) : inversionCount xs = pairCapacity xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hh := List.pairwise_cons.mp h
    have hc : xs.countP (fun y => decide (y < x)) = xs.length := by
      rw [List.countP_eq_length_filter, List.filter_eq_self.mpr]
      exact fun y hy => decide_eq_true (hh.1 y hy)
    simp only [inversionCount, hc, List.length_cons, pairCapacity, ih hh.2]

/-- The reverse ordering attains the upper bound for the keys 1 through n. -/
theorem reversedRange_max_inversions (n : Nat) :
    inversionCount (((List.range n).map (· + 1)).reverse) = n * (n - 1) / 2 := by
  rw [inversionCount_of_descending, List.length_reverse, List.length_map, List.length_range,
    pairCapacity_closed]
  rw [List.pairwise_reverse, List.pairwise_map]
  exact List.pairwise_lt_range.imp (fun h => Nat.succ_lt_succ h)

/-- Cross-inversions with the first index in the left half, grouped by the right key. -/
def crossInversions (xs : List α) : List α → Nat
  | [] => 0
  | y :: ys => xs.countP (fun x => decide (y < x)) + crossInversions xs ys

@[simp] theorem crossInversions_nil_left (ys : List α) :
    crossInversions ([] : List α) ys = 0 := by
  induction ys <;> simp [crossInversions, *]

theorem crossInversions_cons_left (x : α) (xs ys : List α) :
    crossInversions (x :: xs) ys =
      ys.countP (fun y => decide (y < x)) + crossInversions xs ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : y < x <;> simp [crossInversions, List.countP_cons, h, ih] <;> omega

theorem crossInversions_perm {xs xs' ys ys' : List α}
    (hx : xs.Perm xs') (hy : ys.Perm ys') :
    crossInversions xs ys = crossInversions xs' ys' := by
  have hs : ∀ l : List α, crossInversions xs l = crossInversions xs' l := by
    intro l
    induction l with
    | nil => rfl
    | cons y l ih => simp only [crossInversions, ih, hx.countP_eq]
  rw [hs ys]
  induction hy with
  | nil => rfl
  | cons y _ ih => simp only [crossInversions, ih]
  | swap x y l => simp only [crossInversions]; omega
  | trans _ _ ih ih' => exact ih.trans ih'

theorem inversionCount_append (xs ys : List α) :
    inversionCount (xs ++ ys) =
      inversionCount xs + inversionCount ys + crossInversions xs ys := by
  induction xs with
  | nil => simp [inversionCount]
  | cons x xs ih =>
    simp only [List.cons_append, inversionCount, List.countP_append, ih,
      crossInversions_cons_left]
    omega


omit [LinearOrder α] in
/-- Shifts are exactly the strictly inverted pairs in the input, including
for records sorted by key and inputs with repeated keys. -/
theorem insertionShiftCount_eq_inversions {κ : Type*} [LinearOrder κ]
    (key : α → κ) (xs : List α) :
    insertionShiftCount key xs = inversionCount (xs.map key) := by
  induction xs using List.reverseRecOn with
  | nil => simp [insertionShiftCount, countedInsertionKey, inversionCount]
  | append_singleton xs x ih =>
    rw [insertionShiftCount_append_singleton, ih, List.map_append, List.map_singleton,
      inversionCount_append]
    simp [inversionCount, crossInversions, List.countP_eq_length_filter, List.filter_map, Function.comp_def]

/-- Merge output, cross-inversions, and comparisons between two heads.
The parameter remaining keeps the left length available without repeated scans. -/
def mergeCountAux : List α → List α → Nat → List α × Nat × Nat
  | [], ys, _ => (ys, 0, 0)
  | xs, [], _ => (xs, 0, 0)
  | x :: xs, y :: ys, remaining =>
    if x ≤ y then
      let rest := mergeCountAux xs (y :: ys) (remaining - 1)
      (x :: rest.1, rest.2.1, rest.2.2 + 1)
    else
      let rest := mergeCountAux (x :: xs) ys remaining
      (y :: rest.1, remaining + rest.2.1, rest.2.2 + 1)
termination_by xs ys _ => xs.length + ys.length

def mergeCount (xs ys : List α) : List α × Nat × Nat :=
  mergeCountAux xs ys xs.length

private theorem mergeCountAux_list (xs ys : List α) (remaining : Nat) :
    (mergeCountAux xs ys remaining).1 = xs.merge ys (fun a b => decide (a ≤ b)) := by
  fun_induction mergeCountAux xs ys remaining <;>
    simp [mergeCountAux, List.cons_merge_cons, *]

theorem mergeCount_perm (xs ys : List α) : (mergeCount xs ys).1.Perm (xs ++ ys) := by
  rw [mergeCount, mergeCountAux_list]
  exact List.merge_perm_append _

theorem mergeCount_sorted {xs ys : List α} (hx : xs.Pairwise (· ≤ ·))
    (hy : ys.Pairwise (· ≤ ·)) : (mergeCount xs ys).1.Pairwise (· ≤ ·) := by
  rw [mergeCount, mergeCountAux_list]
  simpa only [decide_eq_true_eq] using
    (List.sorted_merge (le := fun (x y : α) => decide (x ≤ y))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total) xs ys
      (by simpa only [decide_eq_true_eq] using hx) (by simpa only [decide_eq_true_eq] using hy))

private theorem mergeCountAux_cross (xs ys : List α) (remaining : Nat)
    (hlen : remaining = xs.length) (hx : xs.Pairwise (· ≤ ·))
    (hy : ys.Pairwise (· ≤ ·)) :
    (mergeCountAux xs ys remaining).2.1 = crossInversions xs ys := by
  fun_induction mergeCountAux xs ys remaining
  · simp [mergeCountAux]
  · simp [mergeCountAux, crossInversions]
  · rename_i x xs y ys r hxy ih
    rw [mergeCountAux, if_pos hxy, crossInversions_cons_left]
    have hz : (y :: ys).countP (fun z => decide (z < x)) = 0 := by
      apply List.countP_eq_zero.mpr
      intro z hz hlt
      have hyz : y ≤ z := by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact le_rfl
        · exact (List.pairwise_cons.mp hy).1 z hz
      exact (not_lt_of_ge (hxy.trans hyz)) (of_decide_eq_true hlt)
    rw [hz, Nat.zero_add]
    exact ih (by simp [hlen]) (List.Pairwise.of_cons hx) hy
  · rename_i x xs y ys r hxy ih
    rw [mergeCountAux, if_neg hxy, crossInversions]
    have hc : (x :: xs).countP (fun z => decide (y < z)) = r := by
      rw [hlen, List.countP_eq_length_filter, List.filter_eq_self.mpr]
      intro z hz
      apply decide_eq_true
      have hxz : x ≤ z := by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact le_rfl
        · exact (List.pairwise_cons.mp hx).1 z hz
      exact (lt_of_not_ge hxy).trans_le hxz
    dsimp only
    rw [hc, ih hlen hx (List.Pairwise.of_cons hy)]

theorem mergeCount_cross {xs ys : List α} (hx : xs.Pairwise (· ≤ ·))
    (hy : ys.Pairwise (· ≤ ·)) : (mergeCount xs ys).2.1 = crossInversions xs ys :=
  mergeCountAux_cross _ _ _ rfl hx hy

private theorem mergeCountAux_comparisons (xs ys : List α) (remaining : Nat) :
    min xs.length ys.length ≤ (mergeCountAux xs ys remaining).2.2 ∧
      (mergeCountAux xs ys remaining).2.2 ≤ xs.length + ys.length := by
  fun_induction mergeCountAux xs ys remaining <;>
    simp [mergeCountAux, *] at * <;> omega

theorem mergeCount_comparisons (xs ys : List α) :
    min xs.length ys.length ≤ (mergeCount xs ys).2.2 ∧
      (mergeCount xs ys).2.2 ≤ xs.length + ys.length :=
  mergeCountAux_comparisons _ _ _

/-- An inversion-counting merge sort, carrying exact head-comparison counts. -/
def sortCountInversions (xs : List α) : List α × Nat × Nat :=
  if _h : xs.length ≤ 1 then (xs, 0, 0)
  else
    let l := sortCountInversions (xs.take (xs.length / 2))
    let r := sortCountInversions (xs.drop (xs.length / 2))
    let merged := mergeCount l.1 r.1
    (merged.1, l.2.1 + r.2.1 + merged.2.1, l.2.2 + r.2.2 + merged.2.2)
termination_by xs.length
decreasing_by all_goals simp; omega

theorem sortCountInversions_spec (xs : List α) :
    (sortCountInversions xs).1.Perm xs ∧
      (sortCountInversions xs).1.Pairwise (· ≤ ·) ∧
      (sortCountInversions xs).2.1 = inversionCount xs := by
  fun_induction sortCountInversions xs with
  | case1 xs h =>
    rw [sortCountInversions, dif_pos h]
    cases xs with
    | nil => simp [inversionCount]
    | cons x xs =>
      cases xs with
      | nil => simp [inversionCount]
      | cons y ys => simp at h
  | case2 xs h ihl ihr =>
    rw [sortCountInversions, dif_neg h]
    dsimp only
    refine ⟨?_, mergeCount_sorted ihl.2.1 ihr.2.1, ?_⟩
    · exact (mergeCount_perm _ _).trans ((ihl.1.append ihr.1).trans
        (by rw [List.take_append_drop]))
    · rw [ihl.2.2, ihr.2.2, mergeCount_cross ihl.2.1 ihr.2.1,
        crossInversions_perm ihl.1 ihr.1, ← inversionCount_append, List.take_append_drop]


theorem inversionComparisons_le_pow (xs : List α) (k : Nat) (h : xs.length ≤ 2 ^ k) :
    (sortCountInversions xs).2.2 ≤ k * xs.length := by
  induction k generalizing xs with
  | zero =>
    rw [sortCountInversions, dif_pos (by simpa using h)]
    simp
  | succ k ih =>
    by_cases hshort : xs.length ≤ 1
    · simp [sortCountInversions, hshort]
    · rw [Nat.pow_succ] at h
      let ys := xs.take (xs.length / 2)
      let zs := xs.drop (xs.length / 2)
      have hys : ys.length = xs.length / 2 := by simp [ys]; omega
      have hzs : zs.length = xs.length - xs.length / 2 := by simp [zs]
      have hsum : ys.length + zs.length = xs.length := by omega
      have hl := ih ys (by omega)
      have hr := ih zs (by omega)
      have hm := (mergeCount_comparisons (sortCountInversions ys).1
        (sortCountInversions zs).1).2
      rw [(sortCountInversions_spec ys).1.length_eq, (sortCountInversions_spec zs).1.length_eq,
        hsum] at hm
      rw [sortCountInversions, dif_neg hshort]
      change (sortCountInversions ys).2.2 + (sortCountInversions zs).2.2 +
        (mergeCount (sortCountInversions ys).1 (sortCountInversions zs).1).2.2 ≤
        (k + 1) * xs.length
      calc
        _ ≤ k * ys.length + k * zs.length + xs.length :=
          Nat.add_le_add (Nat.add_le_add hl hr) hm
        _ = _ := by rw [← Nat.mul_add, hsum, Nat.add_mul, Nat.one_mul]

theorem inversionComparisons_ge_pow (xs : List α) (k : Nat) (h : 2 ^ k ≤ xs.length) :
    k * 2 ^ k ≤ 2 * (sortCountInversions xs).2.2 := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    rw [Nat.pow_succ] at h
    have hlong : ¬ xs.length ≤ 1 := by omega
    let ys := xs.take (xs.length / 2)
    let zs := xs.drop (xs.length / 2)
    have hys : ys.length = xs.length / 2 := by simp [ys]; omega
    have hzs : zs.length = xs.length - xs.length / 2 := by simp [zs]
    have hl := ih ys (by omega)
    have hr := ih zs (by omega)
    have hm := (mergeCount_comparisons (sortCountInversions ys).1
      (sortCountInversions zs).1).1
    rw [(sortCountInversions_spec ys).1.length_eq, (sortCountInversions_spec zs).1.length_eq,
      hys, hzs] at hm
    rw [sortCountInversions, dif_neg hlong]
    change (k+1) * 2 ^ (k+1) ≤ 2 * ((sortCountInversions ys).2.2 +
      (sortCountInversions zs).2.2 +
      (mergeCount (sortCountInversions ys).1 (sortCountInversions zs).1).2.2)
    simp only [Nat.pow_succ, Nat.succ_mul, Nat.mul_assoc, Nat.mul_two, Nat.mul_add]
    omega

/-- At powers of two the exact comparison counts are between one-half and
one times n log₂ n, even when keys repeat. -/
theorem inversionComparisons_pow_two (xs : List α) (k : Nat) (h : xs.length = 2 ^ k) :
    k * 2 ^ k ≤ 2 * (sortCountInversions xs).2.2 ∧
      (sortCountInversions xs).2.2 ≤ k * 2 ^ k := by
  refine ⟨inversionComparisons_ge_pow xs k h.ge, ?_⟩
  simpa only [h] using inversionComparisons_le_pow xs k h.le

/-- Comparison bounds for every positive length, using integer logarithms. -/
theorem inversionComparisons_bounds (xs : List α) (h : xs ≠ []) :
    Nat.log 2 xs.length * xs.length ≤ 4 * (sortCountInversions xs).2.2 ∧
      (sortCountInversions xs).2.2 ≤ Nat.clog 2 xs.length * xs.length := by
  have hn : xs.length ≠ 0 := by simpa
  let k := Nat.log 2 xs.length
  have hl := inversionComparisons_ge_pow xs k (Nat.pow_log_le_self 2 hn)
  have hu : xs.length ≤ 2 ^ k * 2 := by
    have h' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) xs.length
    rw [Nat.pow_succ] at h'
    exact h'.le
  refine ⟨?_, inversionComparisons_le_pow xs _ (Nat.le_pow_clog (by decide : 1 < 2) _)⟩
  calc
    k * xs.length ≤ k * (2 ^ k * 2) := Nat.mul_le_mul_left _ hu
    _ ≤ 4 * (sortCountInversions xs).2.2 := by
      rw [← Nat.mul_assoc]
      omega

end CLRS.GettingStarted
