import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Data.Nat.Log

/-!
# Problem 4-2. Parameter passing in binary search and merge sort

One unit is charged per inspected key, copied element or pointer passed.
Each nonempty call has a charge a + b n, where a and b stay fixed across
the entire recursion. The parameter N in a full-array copy is the original
array size. Integer splits are used for every size.
-/

namespace CLRS.Divide.Passing
open Filter Real Asymptotics

/-- Count the calls that inspect an element in the worst-case search.
The larger remaining side after testing the midpoint has size ⌊n/2⌋. -/
def search (a b : ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else search a b (n/2) + a + b*n
termination_by n
decreasing_by omega

/-- Include the linear merge charge in b. A singleton also costs a + b. -/
def merge (a b : ℕ) (n : ℕ) : ℕ :=
  if n ≤ 1 then a + b*n
  else merge a b (n/2) + merge a b ((n+1)/2) + a + b*n
termination_by n
decreasing_by all_goals omega

theorem search_bounds (a b n : ℕ) (hn : 0 < n) :
    a * (Nat.log 2 n + 1) + b*n ≤ search a b n ∧
    search a b n ≤ a * (Nat.log 2 n + 1) + 2*b*n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [search, if_neg (by omega)]
    by_cases h : n = 1
    · subst n
      simp [search]
      omega
    obtain ⟨hl,hu⟩ := ih (n/2) (by omega) (by omega)
    have hlog : Nat.log 2 (n / 2) + 1 = Nat.log 2 n := by
      rw [Nat.log_div_base]
      have := Nat.log_pos (by decide : 1 < 2) (show 2 ≤ n by omega)
      omega
    rw [hlog] at hl hu
    have hm := Nat.mul_le_mul_left b (show 2 * (n / 2) ≤ n by omega)
    constructor <;> nlinarith

theorem merge_bounds (a b n : ℕ) (hn : 0 < n) :
    a * (2*n - 1) + b*n*(Nat.log 2 n + 1) ≤ merge a b n ∧
    merge a b n ≤ a * (2*n - 1) + b*n*(Nat.clog 2 n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 1
    · have he : n = 1 := by omega
      subst n
      simp [merge]
    rw [merge, if_neg h]
    let l := n / 2
    let r := (n+1) / 2
    have hs : l+r = n := by unfold l r; omega
    have hl : 0 < l := by unfold l; omega
    have hr : 0 < r := by unfold r; omega
    have h₁ := ih l (by omega) hl
    have h₂ := ih r (by omega) hr
    have hlog : Nat.log 2 l + 1 = Nat.log 2 n := by
      unfold l
      rw [Nat.log_div_base]
      have := Nat.log_pos (by decide : 1 < 2) (show 2 ≤ n by omega)
      omega
    have hclog : Nat.clog 2 r + 1 = Nat.clog 2 n := by
      rw [Nat.clog_of_two_le (by decide : 1 < 2) (show 2 ≤ n by omega)]
      rw [show r = (n+2-1)/2 by unfold r; omega]
    have hle : l ≤ r := by unfold l r; omega
    have ha : a * (2*l-1) + a * (2*r-1) + a = a * (2*n-1) := by
      rw [← Nat.mul_add, ← Nat.mul_succ, show (2*l-1 + (2*r-1)).succ = 2*n-1 by omega]
    have hb (d : ℕ) : b*l*d + b*r*d + b*n = b*n*(d+1) := by
      rw [← Nat.add_mul, ← Nat.mul_add, hs, Nat.mul_succ]
    constructor
    · have hrl : Nat.log 2 n ≤ Nat.log 2 r + 1 := hlog.symm.le.trans (Nat.succ_le_succ (Nat.log_mono_right hle))
      have hleft := h₁.1
      rw [hlog] at hleft
      have hright := (Nat.add_le_add_left (Nat.mul_le_mul_left (b*r) hrl) (a * (2*r - 1))).trans h₂.1
      have hu := hb (Nat.log 2 n)
      change _ ≤ merge a b l + merge a b r + a + b*n
      omega
    · have hlr : Nat.clog 2 l + 1 ≤ Nat.clog 2 n :=
        (Nat.succ_le_succ (Nat.clog_mono_right 2 hle)).trans hclog.le
      have hright := h₂.2
      rw [hclog] at hright
      have hleft := h₁.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (b*l) hlr) (a * (2*l - 1)))
      have hu := hb (Nat.clog 2 n)
      change merge a b l + merge a b r + a + b*n ≤ _
      omega

/-- Search charges one comparison and the parameter. Merge sort charges
one linear pass and the parameter. The six recurrences below keep N fixed. -/
def searchPointer (n : ℕ) := search 2 0 n
def searchFull (N n : ℕ) := search (N+1) 0 n
def searchRange (n : ℕ) := search 1 1 n
def mergePointer (n : ℕ) := merge 1 1 n
def mergeFull (N n : ℕ) := merge N 1 n
def mergeRange (n : ℕ) := merge 0 2 n

theorem search_recurrences (N n : ℕ) (hn : 0 < n) :
    searchPointer n = searchPointer (n/2) + 2 ∧
    searchFull N n = searchFull N (n/2) + (N+1) ∧
    searchRange n = searchRange (n/2) + 1 + n := by
  unfold searchPointer searchFull searchRange
  rw [search.eq_1 2 0 n, search.eq_1 (N+1) 0 n, search.eq_1 1 1 n]
  simp [hn.ne']

theorem merge_recurrences (N n : ℕ) (hn : 1 < n) :
    mergePointer n = mergePointer (n/2) + mergePointer ((n+1)/2) + 1 + n ∧
    mergeFull N n = mergeFull N (n/2) + mergeFull N ((n+1)/2) + N + n ∧
    mergeRange n = mergeRange (n/2) + mergeRange ((n+1)/2) + 2*n := by
  unfold mergePointer mergeFull mergeRange
  rw [merge.eq_1 1 1 n, merge.eq_1 N 1 n, merge.eq_1 0 2 n]
  simp [not_le.mpr hn]

/-- Search uses logarithmically many pointers, logarithmically many
full copies, or a geometric series of shrinking copies. -/
theorem search_solutions (N n : ℕ) (hn : 0 < n) :
    searchPointer n = 2 * (Nat.log 2 n + 1) ∧
    searchFull N n = (N+1) * (Nat.log 2 n + 1) ∧
    n ≤ searchRange n ∧ searchRange n ≤ 4*n := by
  unfold searchPointer searchFull searchRange
  have hp := search_bounds 2 0 n hn
  have hf := search_bounds (N+1) 0 n hn
  have hr := search_bounds 1 1 n hn
  have hl := Nat.log_le_self 2 n
  omega

/-- The factor 2n−1 is the exact number of nonempty calls. A full-copy
algorithm with n = N therefore takes quadratic time. -/
theorem merge_solutions (N n : ℕ) (hn : 0 < n) (hN : n ≤ N) :
    n * (Nat.log 2 n + 1) ≤ mergePointer n ∧
    mergePointer n ≤ 3*n*(Nat.clog 2 n + 1) ∧
    N*n ≤ mergeFull N n ∧ mergeFull N n ≤ 4*N*n ∧
    2*n*(Nat.log 2 n + 1) ≤ mergeRange n ∧
    mergeRange n ≤ 2*n*(Nat.clog 2 n + 1) := by
  unfold mergePointer mergeFull mergeRange
  have hp := merge_bounds 1 1 n hn
  have hf := merge_bounds N 1 n hn
  have hr := merge_bounds 0 2 n hn
  have hcl : Nat.clog 2 n ≤ n := (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp Nat.lt_two_pow_self.le
  simp only [one_mul, zero_mul, zero_add] at hp hf hr
  refine ⟨by omega, hp.2.trans ?_, ?_, hf.2.trans ?_, hr⟩
  · have := Nat.mul_le_mul_left n (show 1 ≤ Nat.clog 2 n + 1 by omega)
    nlinarith [show 2*n-1 ≤ 2*n by omega]
  · exact (Nat.mul_le_mul_left N (show n ≤ 2*n-1 by omega)).trans
      ((Nat.le_add_right _ _).trans hf.1)
  · have t := Nat.mul_le_mul_left N (show 2*n-1 ≤ 2*n by omega)
    have u := Nat.mul_le_mul_left n (show Nat.clog 2 n + 1 ≤ 2*N by omega)
    nlinarith

end CLRS.Divide.Passing
