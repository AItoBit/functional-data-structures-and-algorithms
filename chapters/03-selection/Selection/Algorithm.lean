import Selection.Pivot
import Selection.Recurrence
import Sorting.Insertion

/-! Chapter 3, §§3.3–3.4 and Exercise 3.6. -/

namespace FunctionalDataStructures.Selection

open FunctionalDataStructures.Sorting (insort insortKey_perm Tinsort Tinsort_quadratic)

variable {α : Type*} [LinearOrder α]

/-! ## The executable primitives and the Appendix B.2 cost model -/

def slowSelect (k : Nat) (xs : List α) : Option α := (insort xs)[k]?

def slowMedian (xs : List α) : Option α := slowSelect ((xs.length - 1) / 2) xs

theorem slowSelect_eq_select (k : Nat) (xs : List α) :
    slowSelect k xs = select k xs := by
  symm
  exact select_of_sorted_perm k (insortKey_perm id xs)
    (FunctionalDataStructures.Sorting.insortKey_sorted id xs)

theorem slowMedian_eq_median (xs : List α) : slowMedian xs = median xs :=
  slowSelect_eq_select _ xs

def slowChunkMedians (s : Nat) (xs : List α) : List α :=
  (chop s xs).filterMap slowMedian

theorem slowChunkMedians_eq (s : Nat) (xs : List α) :
    slowChunkMedians s xs = chunkMedians s xs := by
  have hf : (slowMedian : List α → Option α) = median := funext slowMedian_eq_median
  simp only [slowChunkMedians, chunkMedians, hf]

/-- Partition in a single traversal while keeping the order in each bucket. -/
def partition3 (pivot : α) : List α → List α × List α × List α
  | [] => ([], [], [])
  | x :: xs =>
    let (lo, eq, hi) := partition3 pivot xs
    if x < pivot then (x :: lo, eq, hi)
    else if pivot < x then (lo, eq, x :: hi)
    else (lo, x :: eq, hi)

theorem partition3_eq (pivot : α) (xs : List α) :
    partition3 pivot xs = (lower pivot xs, equal pivot xs, upper pivot xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [partition3, ih]
    by_cases hlt : x < pivot
    · have hnot : ¬ pivot < x := not_lt_of_ge hlt.le
      simp [lower, equal, upper, hlt, hnot, ne_of_lt hlt]
    · by_cases hgt : pivot < x
      · simp [lower, equal, upper, hlt, hgt, ne_of_gt hgt]
      · have heq : x = pivot := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        subst x
        simp [lower, equal, upper]

/-- The nonrecursive cost of take and drop is charged by length in Appendix B. -/
def chopCost (s n : Nat) : Nat :=
  if _h : s = 0 ∨ n = 0 then 1
  else (min s n + 1) + (min s n + 1) + chopCost s (n - s) + 1
termination_by n
decreasing_by omega

theorem chopCost_le (s n : Nat) : chopCost s n ≤ 5 * n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [chopCost]
    split
    · omega
    · rename_i h
      have hdec : n - s < n := by omega
      have hrec := ih (n - s) hdec
      omega

def slowSelectCost (k : Nat) (xs : List α) : Nat := Tinsort xs + (k + 1)

def slowMedianCost (xs : List α) : Nat :=
  xs.length + 1 + slowSelectCost ((xs.length - 1) / 2) xs

def mapSlowMedianCost : List (List α) → Nat
  | [] => 1
  | ys :: yss => slowMedianCost ys + mapSlowMedianCost yss + 1

theorem slowMedianCost_le (xs : List α) (hlen : xs.length ≤ 5) :
    slowMedianCost xs ≤ 47 := by
  have hc := Tinsort_quadratic xs
  have hsq : (xs.length + 1) ^ 2 ≤ 6 ^ 2 := Nat.pow_le_pow_left (by omega) _
  unfold slowMedianCost slowSelectCost
  omega

theorem mapSlowMedianCost_le (xss : List (List α)) (hs : ∀ ys ∈ xss, ys.length ≤ 5) :
    mapSlowMedianCost xss ≤ 48 * xss.length + 1 := by
  induction xss with
  | nil => exact le_rfl
  | cons ys yss ih =>
    have hy := slowMedianCost_le ys (hs ys (by simp))
    have hr := ih (fun zs hz => hs zs (by simp [hz]))
    simp only [mapSlowMedianCost, List.length_cons]
    omega

/-- Count a function entry, input length, chopping, mapping, the single
partition pass, and the length of the lower partition. -/
def localPartitionCost (xs lo : List α) : Nat :=
  1 + (xs.length + 1) + chopCost 5 xs.length + mapSlowMedianCost (chop 5 xs) +
    (xs.length + 1) + (lo.length + 1)

private theorem localPartitionCost_le (xs lo eq : List α)
    (hlo : lo.length ≤ xs.length) (heq : eq.length ≤ xs.length) :
    localPartitionCost xs lo + (eq.length + 1) ≤ 19 * xs.length + 54 := by
  have hc := chopCost_le 5 xs.length
  have hm := mapSlowMedianCost_le (chop 5 xs) (fun ys hy => (chop_mem_length hy).2)
  have hn := chop_length (s := 5) (by decide) xs
  unfold localPartitionCost
  omega

private theorem localSlowCost_le (k : Nat) (xs : List α)
    (hk : k < xs.length) (hn : xs.length ≤ 20) :
    1 + (xs.length + 1) + slowSelectCost k xs ≤ 483 := by
  have hc := Tinsort_quadratic xs
  have hsq : (xs.length + 1) ^ 2 ≤ 21 ^ 2 := Nat.pow_le_pow_left (by omega) _
  unfold slowSelectCost
  omega

/-- Proofs are erased. When tracking is off, the algorithm skips the timing work. -/
private def charge (track : Bool) (cost : Unit → Nat) : Nat :=
  if track then cost () else 0

private theorem charge_le (track : Bool) (cost : Unit → Nat) : charge track cost ≤ cost () := by
  cases track <;> simp [charge]

structure SelectionResult (cutoff k : Nat) (xs : List α) where
  value : α
  agrees : select k xs = some value
  calls : Nat
  bounded : cutoff = 20 → calls ≤ timeBound xs.length

private def slowResult (track : Bool) (cutoff k : Nat) (xs : List α) (hk : k < xs.length)
    (hlen : xs.length ≤ cutoff) : SelectionResult cutoff k xs := by
  let ys := insort xs
  have hys : k < ys.length := (insortKey_perm id xs).length_eq.symm ▸ hk
  let a := ys[k]
  refine ⟨a, ?_, charge track (fun () => 1 + (xs.length + 1) + slowSelectCost k xs), ?_⟩
  · rw [← slowSelect_eq_select]
    exact List.getElem?_eq_getElem hys
  · intro hc
    have h20 : xs.length ≤ 20 := hc ▸ hlen
    rw [timeBound_base h20]
    exact (charge_le _ _).trans (localSlowCost_le k xs hk h20)

private theorem timeBound_branch (n first second localCost : Nat)
    (hn : 20 < n) (hfirst : first ≤ timeBound (smallArg n))
    (hsecond : second ≤ timeBound (largeArg n)) (hlocal : localCost ≤ 19 * n + 54) :
    first + second + localCost ≤ timeBound n := by
  rw [timeBound_step hn]
  omega

private theorem length_smallArg_of_medians (xs : List α) :
    (slowChunkMedians 5 xs).length = smallArg xs.length := by
  rw [slowChunkMedians_eq, chunkMedians_length (by decide : 0 < 5)]
  unfold smallArg
  omega

private theorem upperRank {k lo eq hi n : Nat} (hk : k < n)
    (hmid : ¬ k < lo + eq) (hs : lo + eq + hi = n) : k - lo - eq < hi := by omega

/-- Certified median-of-medians with a configurable cutoff at least one.
The only recursive calls are on the chunk medians and the chosen strict bucket. -/
def momCore (track : Bool) (cutoff : Nat) (hcut : 1 ≤ cutoff)
    (k : Nat) (xs : List α) (hk : k < xs.length) : SelectionResult cutoff k xs := by
  let n := xs.length
  if hshort : n ≤ cutoff then
    exact slowResult track cutoff k xs hk hshort
  else
    have hlen : 1 < xs.length :=
      Nat.lt_of_le_of_lt hcut (Nat.lt_of_not_ge hshort)
    let ms := slowChunkMedians 5 xs
    let idx := (smallArg n - 1) / 2
    have hms : ms.length = smallArg xs.length := length_smallArg_of_medians xs
    have hidx : idx < ms.length := by
      unfold idx
      rw [hms]
      unfold smallArg
      omega
    have hmsdec : ms.length < xs.length := by
      rw [hms]
      unfold smallArg
      omega
    let m := momCore track cutoff hcut idx ms hidx
    let p := m.value
    have hp : median (chunkMedians 5 xs) = some p := by
      change select (((chunkMedians 5 xs).length - 1) / 2) (chunkMedians 5 xs) = some p
      rw [← slowChunkMedians_eq]
      change select ((ms.length - 1) / 2) ms = some p
      rw [hms]
      exact m.agrees
    have hpm : p ∈ xs := chunkMedians_mem (by decide : 0 < 5) (median_mem hp)
    let buckets := partition3 p xs
    let lo := buckets.1
    let eq := buckets.2.1
    let hi := buckets.2.2
    have hlo : lo = lower p xs := congrArg Prod.fst (partition3_eq p xs)
    have heq : eq = equal p xs := congrArg (fun b => b.2.1) (partition3_eq p xs)
    have hhi : hi = upper p xs := congrArg (fun b => b.2.2) (partition3_eq p xs)
    have hldec : lo.length < xs.length := by simpa only [hlo] using lower_length_lt hpm
    have hhdec : hi.length < xs.length := by simpa only [hhi] using upper_length_lt hpm
    have helen : eq.length ≤ xs.length := by
      rw [heq]
      exact List.length_filter_le _ _
    have hcount : lo.length + eq.length + hi.length = xs.length := by
      rw [hlo, heq, hhi]
      exact partition_lengths p xs
    have hspec := select_partition hk p
    rw [← hlo, ← heq, ← hhi] at hspec
    let base := fun () => localPartitionCost xs lo
    let withEqual := fun () => base () + (eq.length + 1)
    have hlocal : withEqual () ≤ 19 * xs.length + 54 :=
      localPartitionCost_le xs lo eq (Nat.le_of_lt hldec) helen
    let nl := lo.length
    if hleft : k < nl then
      let r := momCore track cutoff hcut k lo hleft
      refine ⟨r.value, ?_, m.calls + r.calls + charge track base, ?_⟩
      · rw [hspec, if_pos hleft]
        exact r.agrees
      · intro hc
        have hlarge : lo.length ≤ largeArg xs.length := by
          rw [hlo]
          exact pivot_lower_bound xs hp
        exact timeBound_branch _ _ _ _ (hc ▸ Nat.lt_of_not_ge hshort) (by simpa only [hms] using m.bounded hc)
          ((r.bounded hc).trans (timeBound_mono hlarge))
          ((charge_le _ _).trans (Nat.le_trans (Nat.le_add_right _ _) hlocal))
    else
      let ne := eq.length
      if hmid : k < nl + ne then
        refine ⟨p, by rw [hspec, if_neg hleft, if_pos hmid],
          m.calls + 0 + charge track withEqual, ?_⟩
        intro hc
        exact timeBound_branch _ _ _ _ (hc ▸ Nat.lt_of_not_ge hshort) (by simpa only [hms] using m.bounded hc) (Nat.zero_le _)
          ((charge_le _ _).trans hlocal)
      else
        have hright : k - lo.length - eq.length < hi.length := upperRank hk hmid hcount
        let r := momCore track cutoff hcut (k - nl - ne) hi hright
        refine ⟨r.value, ?_, m.calls + r.calls + charge track withEqual, ?_⟩
        · rw [hspec, if_neg hleft, if_neg hmid]
          exact r.agrees
        · intro hc
          have hlarge : hi.length ≤ largeArg xs.length := by
            rw [hhi]
            exact pivot_upper_bound xs hp
          exact timeBound_branch _ _ _ _ (hc ▸ Nat.lt_of_not_ge hshort) (by simpa only [hms] using m.bounded hc)
            ((r.bounded hc).trans (timeBound_mono hlarge)) ((charge_le _ _).trans hlocal)
termination_by xs.length
decreasing_by
  all_goals first
  | exact hmsdec
  | change lo.length < xs.length; exact hldec
  | change hi.length < xs.length; exact hhdec

/-- The chapter's algorithm, with cutoff 20 and zero-based rank. -/
def momSelect (k : Nat) (xs : List α) : Option α :=
  if hk : k < xs.length then some (momCore false 20 (by decide) k xs hk).value else none

/-- Counts the calls in the corresponding valid-rank execution, by §§3.3–3.4. -/
def TmomSelect (k : Nat) (xs : List α) : Nat :=
  if hk : k < xs.length then (momCore true 20 (by decide) k xs hk).calls else 0

theorem momSelect_correct (k : Nat) (xs : List α) : momSelect k xs = select k xs := by
  unfold momSelect
  split
  · exact (momCore false 20 (by decide) k xs _).agrees.symm
  · rename_i h
    cases hs : select k xs with
    | none => rfl
    | some a => exact (h (select_index_lt hs)).elim

/-- Equation (3.14). -/
theorem TmomSelect_le (k : Nat) (xs : List α) (hk : k < xs.length) :
    TmomSelect k xs ≤ timeBound xs.length := by
  rw [TmomSelect, dif_pos hk]
  exact (momCore true 20 (by decide) k xs hk).bounded rfl

/-- Theorem 3.10, with explicit constants uniform in the rank. -/
theorem TmomSelect_linear (k : Nat) (xs : List α) (hk : k < xs.length) :
    TmomSelect k xs ≤ 1000 * xs.length + 483 :=
  (TmomSelect_le k xs hk).trans (timeBound_linear xs.length)

/-- Cutoff one still sorts every valid rank by median of medians. -/
theorem cutoff_one_correct (k : Nat) (xs : List α) (hk : k < xs.length) :
    some (momCore false 1 (by decide) k xs hk).value = select k xs :=
  (momCore false 1 (by decide) k xs hk).agrees.symm

/-- At cutoff zero the singleton case would call itself before selecting a bucket. -/
theorem cutoff_zero_singleton_repeats (x : α) :
    ¬ ([x] : List α).length ≤ 0 ∧
      (smallArg ([x] : List α).length - 1) / 2 = 0 ∧
      slowChunkMedians 5 [x] = [x] := by
  rw [slowChunkMedians_eq]
  simp [smallArg, chunkMedians, chop, median, select, sortValues]

end FunctionalDataStructures.Selection
