import GettingStarted.Insertion
import GettingStarted.Merge

/-! Problem 2-1. Sort small runs by insertion sort, then merge adjacent runs. -/

namespace CLRS.GettingStarted

universe u
variable {α : Type u}

/-- The final block may be shorter. A cutoff of zero is treated as one. -/
def insertionBlocks (k : Nat) (xs : List α) : List (List α) :=
  if _h : xs.length = 0 then [] else
    xs.take (max 1 k) :: insertionBlocks k (xs.drop (max 1 k))
termination_by xs.length
decreasing_by simp only [List.length_drop]; omega

theorem insertionBlocks_flatten (k : Nat) (xs : List α) :
    (insertionBlocks k xs).flatten = xs := by
  fun_induction insertionBlocks k xs with
  | case1 xs h => simp [List.length_eq_zero_iff.mp h, insertionBlocks]
  | case2 xs h ih =>
    rw [insertionBlocks, dif_neg h, List.flatten_cons, ih, List.take_append_drop]

/-- For an exact multiple of the cutoff there are exactly r equal-size runs. -/
theorem insertionBlocks_uniform (k r : Nat) (xs : List α) (hk : 0 < k)
    (hlen : xs.length = k * r) :
    (insertionBlocks k xs).length = r ∧ ∀ ys ∈ insertionBlocks k xs, ys.length = k := by
  induction r generalizing xs with
  | zero =>
    have hnil : xs = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    simp [hnil, insertionBlocks]
  | succ r ih =>
    rw [Nat.mul_succ] at hlen
    have hnil : xs.length ≠ 0 := by omega
    rw [insertionBlocks, dif_neg hnil, max_eq_right (by omega : 1 ≤ k)]
    have hdrop : (xs.drop k).length = k * r := by rw [List.length_drop, hlen]; omega
    obtain ⟨hl, hm⟩ := ih _ hdrop
    refine ⟨by simp [hl], ?_⟩
    intro ys hys
    rcases List.mem_cons.mp hys with rfl | hys
    · simp [List.length_take, hlen]
    · exact hm ys hys

section Linear
variable [LinearOrder α]

/-- Insertion sort the runs and merge them by consecutive pairs. -/
def hybridSort (k : Nat) (xs : List α) : List α :=
  mergeAll ((insertionBlocks k xs).map insertionSort)

private theorem sortRuns_perm (xss : List (List α)) :
    (xss.map insertionSort).flatten.Perm xss.flatten := by
  induction xss with
  | nil => exact List.Perm.refl _
  | cons xs xss ih =>
    simp only [List.map_cons, List.flatten_cons]
    exact (insertionSort_perm xs).append ih

theorem hybridSort_perm (k : Nat) (xs : List α) : (hybridSort k xs).Perm xs := by
  unfold hybridSort
  exact (mergeAll_perm _).trans ((sortRuns_perm _).trans
    (by rw [insertionBlocks_flatten]))

theorem hybridSort_sorted (k : Nat) (xs : List α) : (hybridSort k xs).Pairwise (· ≤ ·) := by
  unfold hybridSort
  apply mergeAll_sorted
  intro ys hy
  obtain ⟨zs, _, rfl⟩ := List.mem_map.mp hy
  exact insertionSort_sorted zs

/-- Count a unit of outer work per item, in addition to the insertion shifts. -/
def runSortWork : List (List α) → Nat
  | [] => 0
  | xs :: xss => xs.length + insertionShiftCount id xs + runSortWork xss

theorem runSortWork_le (xss : List (List α)) (k : Nat)
    (h : ∀ xs ∈ xss, xs.length = k) :
    2 * runSortWork xss ≤ k * (k + 1) * xss.length := by
  induction xss with
  | nil => simp [runSortWork]
  | cons xs xss ih =>
    have hl := h xs (by simp)
    have htail := ih (fun ys hy => h ys (by simp [hy]))
    have hshift := insertionShiftCount_le id xs
    rw [hl] at hshift
    cases k with
    | zero =>
      simp only [runSortWork, hl, List.length_cons, Nat.zero_mul, Nat.zero_add] at *
      omega
    | succ k =>
      simp only [runSortWork, hl, List.length_cons, Nat.mul_succ, Nat.succ_mul,
        Nat.mul_one, Nat.one_mul, Nat.add_sub_cancel] at *
      omega

theorem runSortWork_descending (xss : List (List α)) (k : Nat)
    (hl : ∀ xs ∈ xss, xs.length = k)
    (hd : ∀ xs ∈ xss, xs.Pairwise (fun a b => b < a)) :
    2 * runSortWork xss = k * (k + 1) * xss.length := by
  induction xss with
  | nil => simp [runSortWork]
  | cons xs xss ih =>
    have hlen := hl xs (by simp)
    have htail := ih (fun ys hy => hl ys (by simp [hy]))
      (fun ys hy => hd ys (by simp [hy]))
    have hshift := insertionShiftCount_reverse id xs (hd xs (by simp))
    rw [hlen] at hshift
    cases k with
    | zero =>
      simp only [runSortWork, hlen, List.length_cons, Nat.zero_mul, Nat.zero_add] at *
      omega
    | succ k =>
      simp only [runSortWork, hlen, List.length_cons, Nat.mul_succ, Nat.succ_mul,
        Nat.mul_one, Nat.one_mul, Nat.add_sub_cancel] at *
      omega

/-- Cost of the two phases, ignoring list construction overhead and using
the chapter's charged array passes and comparisons. -/
def hybridWork (k : Nat) (xs : List α) : Nat :=
  runSortWork (insertionBlocks k xs) +
    CmergeAll ((insertionBlocks k xs).map insertionSort)

theorem hybridWork_le (k r : Nat) (xs : List α) (hk : 0 < k)
    (hlen : xs.length = k * r) :
    hybridWork k xs ≤ xs.length * (k + Nat.clog 2 r) := by
  obtain ⟨hr, hu⟩ := insertionBlocks_uniform k r xs hk hlen
  have hins := runSortWork_le (insertionBlocks k xs) k hu
  rw [hr] at hins
  have hmerge := CmergeAll_le ((insertionBlocks k xs).map insertionSort)
  rw [(sortRuns_perm _).length_eq, insertionBlocks_flatten, List.length_map, hr] at hmerge
  change CmergeAll _ ≤ xs.length * Nat.clog 2 r at hmerge
  have hmul : k * (k + 1) * r ≤ 2 * (xs.length * k) := by
    calc
      k * (k + 1) * r = (k * r) * (k + 1) := by ring
      _ ≤ (k * r) * (2 * k) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (xs.length * k) := by rw [hlen]; ring
  unfold hybridWork
  rw [Nat.mul_add]
  omega

private theorem CmergeAdj_uniform_lower (xss : List (List α)) (m : Nat)
    (he : xss.length % 2 = 0) (h : ∀ xs ∈ xss, xs.length = m) :
    m * xss.length ≤ 2 * CmergeAdj xss := by
  fun_induction CmergeAdj xss with
  | case1 => simp [CmergeAdj]
  | case2 xs => simp at he
  | case3 xs ys rest ih =>
    have hxe := h xs (by simp)
    have hye := h ys (by simp)
    have hr := ih (by simp only [List.length_cons] at he; omega)
      (fun zs hz => h zs (by simp [hz]))
    have hm := comparisonsMerge_ge_min xs ys
    rw [hxe, hye, min_self] at hm
    simp only [CmergeAdj, List.length_cons, Nat.mul_succ, Nat.mul_add]
    omega

/-- Equal-size runs in a complete merge tree require at least half the
per-level upper bound in comparisons, regardless of their keys. -/
theorem CmergeAll_uniform_pow_lower (xss : List (List α)) (m k : Nat)
    (h : ∀ xs ∈ xss, xs.length = m) (hlen : xss.length = 2 ^ k) :
    m * k * 2 ^ k ≤ 2 * CmergeAll xss := by
  induction k generalizing m xss with
  | zero => simp
  | succ k ih =>
    have hp := Nat.two_pow_pos k
    cases xss with
    | nil => simp only [List.length_nil, Nat.pow_succ] at hlen; omega
    | cons xs rest =>
      cases rest with
      | nil =>
        simp only [List.length_singleton, Nat.pow_succ] at hlen
        omega
      | cons ys zss =>
        let xss := xs :: ys :: zss
        change m * (k + 1) * 2 ^ (k + 1) ≤ 2 * CmergeAll xss
        change xss.length = 2 ^ (k + 1) at hlen
        have hLen' := hlen
        rw [Nat.pow_succ] at hLen'
        have he : xss.length % 2 = 0 := by omega
        have hNext : (mergeAdj xss).length = 2 ^ k := by rw [mergeAdj_length]; omega
        have hCost := CmergeAdj_uniform_lower xss m he h
        have hRec := ih _ (2 * m) (mergeAdj_uniform xss m he h) hNext
        rw [hlen] at hCost
        change m * (k + 1) * 2 ^ (k + 1) ≤ 2 * CmergeAll (xs :: ys :: zss)
        rw [CmergeAll]
        change m * (k + 1) * 2 ^ (k + 1) ≤ 2 * (CmergeAdj xss + CmergeAll (mergeAdj xss))
        rw [show m * (k + 1) * 2 ^ (k + 1) = m * 2 ^ (k + 1) + (2 * m) * k * 2 ^ k by
          rw [Nat.pow_succ]; ring, Nat.mul_add]
        omega

private theorem mergeAdj_append_even (xss yss : List (List α)) (he : xss.length % 2 = 0) :
    mergeAdj (xss ++ yss) = mergeAdj xss ++ mergeAdj yss := by
  fun_induction mergeAdj xss with
  | case1 => rfl
  | case2 xs => simp at he
  | case3 xs ys rest ih =>
    simp only [List.cons_append, mergeAdj]
    rw [ih (by simp only [List.length_cons] at he; omega)]

private theorem CmergeAdj_append_even (xss yss : List (List α)) (he : xss.length % 2 = 0) :
    CmergeAdj (xss ++ yss) = CmergeAdj xss + CmergeAdj yss := by
  fun_induction CmergeAdj xss with
  | case1 => simp [CmergeAdj]
  | case2 xs => simp at he
  | case3 xs ys rest ih =>
    simp only [List.cons_append, CmergeAdj]
    rw [ih (by simp only [List.length_cons] at he; omega), Nat.add_assoc]

/-- Every level of merging on a complete prefix occurs in the larger run list. -/
private theorem CmergeAll_prefix_le_of_power (xss yss : List (List α)) (k : Nat)
    (h : xss.length = 2 ^ k) : CmergeAll xss ≤ CmergeAll (xss ++ yss) := by
  induction k generalizing xss yss with
  | zero =>
    cases xss with
    | nil => simp at h
    | cons xs rest =>
      cases rest with
      | nil => simp [CmergeAll]
      | cons ys rest => simp at h
  | succ k ih =>
    have hp := Nat.two_pow_pos k
    rw [Nat.pow_succ] at h
    cases xss with
    | nil => simp at h
    | cons xs rest =>
      cases rest with
      | nil => simp only [List.length_singleton] at h; omega
      | cons ys rest =>
        let xss := xs :: ys :: rest
        change xss.length = 2 ^ k * 2 at h
        have he : xss.length % 2 = 0 := by omega
        have hnext : (mergeAdj xss).length = 2 ^ k := by rw [mergeAdj_length]; omega
        have hb := ih (mergeAdj xss) (mergeAdj yss) hnext
        change CmergeAll (xs :: ys :: rest) ≤ CmergeAll (xs :: ys :: (rest ++ yss))
        rw [CmergeAll, CmergeAll]
        change CmergeAdj xss + CmergeAll (mergeAdj xss) ≤
          CmergeAdj (xss ++ yss) + CmergeAll (mergeAdj (xss ++ yss))
        rw [CmergeAdj_append_even _ _ he, mergeAdj_append_even _ _ he]
        omega

/-- The incomplete final portion cannot erase the comparison cost of the
largest complete prefix. Its length is at least half the run count. -/
theorem CmergeAll_uniform_log_lower (xss : List (List α)) (m : Nat)
    (h : ∀ xs ∈ xss, xs.length = m) :
    m * Nat.log 2 xss.length * xss.length ≤ 4 * CmergeAll xss := by
  by_cases hnil : xss.length = 0
  · simp [hnil]
  ·
    let k := Nat.log 2 xss.length
    let q := 2 ^ k
    have hql : q ≤ xss.length := Nat.pow_log_le_self _ (by omega)
    have hqu : xss.length ≤ 2 * q := by
      have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) xss.length
      rw [Nat.pow_succ, Nat.mul_comm] at hh
      exact hh.le
    let pref := xss.take q
    let suff := xss.drop q
    have hLen : pref.length = q := by simp [pref, min_eq_left hql]
    have hU : ∀ xs ∈ pref, xs.length = m := fun xs hx =>
      h xs (List.mem_of_mem_take hx)
    have hcost := CmergeAll_uniform_pow_lower pref m k hU hLen
    have hprefix := CmergeAll_prefix_le_of_power pref suff k hLen
    have hsplit : pref ++ suff = xss := List.take_append_drop _ _
    rw [hsplit] at hprefix
    change m * k * xss.length ≤ _
    have hh := Nat.mul_le_mul_left (m * k) hqu
    rw [show m * k * (2 * q) = 2 * (m * k * q) by ring] at hh
    change m * k * q ≤ _ at hcost
    omega

theorem hybridWork_descending_lower (k r : Nat) (xs : List α) (hk : 0 < k)
    (hlen : xs.length = k * r)
    (hd : ∀ ys ∈ insertionBlocks k xs, ys.Pairwise (fun a b => b < a)) :
    xs.length * (k + Nat.log 2 r) ≤ 4 * hybridWork k xs := by
  obtain ⟨hr, hu⟩ := insertionBlocks_uniform k r xs hk hlen
  have hins := runSortWork_descending _ k hu hd
  rw [hr] at hins
  have hk' : xs.length * k ≤ k * (k + 1) * r := by
    calc
      xs.length * k = (k * r) * k := by rw [hlen]
      _ ≤ (k * r) * (k + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      _ = k * (k + 1) * r := by ring
  have hU : ∀ ys ∈ (insertionBlocks k xs).map insertionSort, ys.length = k := by
    intro ys hy
    obtain ⟨zs, hz, rfl⟩ := List.mem_map.mp hy
    exact (insertionSort_perm zs).length_eq.trans (hu zs hz)
  have hlo := CmergeAll_uniform_log_lower _ k hU
  rw [List.length_map, hr] at hlo
  rw [show k * Nat.log 2 r * r = xs.length * Nat.log 2 r by rw [hlen]; ring] at hlo
  unfold hybridWork
  rw [Nat.mul_add]
  omega

end Linear

/-- The extra insertion work stays within an n lg n bound exactly when
the cutoff itself stays within a logarithmic bound. This uniform criterion
uses explicit constants in place of asymptotic notation. -/
theorem hybrid_cutoff_criterion (n k r C : Nat) (hn : 0 < n) (hr : r ≤ n) :
    (n * (k + Nat.clog 2 r) ≤ C * (n * Nat.clog 2 n) →
      k ≤ C * Nat.clog 2 n) ∧
    (k ≤ C * Nat.clog 2 n →
      n * (k + Nat.clog 2 r) ≤ (C + 1) * (n * Nat.clog 2 n)) := by
  have hlog := Nat.clog_mono_right 2 hr
  constructor
  · intro h
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      n * k ≤ n * (k + Nat.clog 2 r) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      _ ≤ C * (n * Nat.clog 2 n) := h
      _ = n * (C * Nat.clog 2 n) := by ring
  · intro h
    calc
      n * (k + Nat.clog 2 r) ≤ n * (C * Nat.clog 2 n + Nat.clog 2 n) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add h hlog)
      _ = (C + 1) * (n * Nat.clog 2 n) := by ring

end CLRS.GettingStarted
