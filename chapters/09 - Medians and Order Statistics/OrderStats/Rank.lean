import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fin.Tuple.Sort

/-! # The rank convention used in Chapter 9 -/
namespace CLRS.OrderStats.Rank
variable {α : Type*} [LinearOrder α]

/-- Index zero names the first order statistic. -/
def statistic {n : ℕ} (a : Fin n → α) (i : Fin n) : α := a (Tuple.sort a i)

theorem statistic_monotone {n : ℕ} (a : Fin n → α) : Monotone (statistic a) :=
  Tuple.monotone_sort a

theorem statistic_perm {n : ℕ} (a : Fin n → α) :
    (List.ofFn (statistic a)).Perm (List.ofFn a) :=
  Equiv.Perm.ofFn_comp_perm (Tuple.sort a) a

def lowerIndex {n : ℕ} (hn : 0 < n) : Fin n := ⟨(n-1)/2,by omega⟩
def upperIndex {n : ℕ} (hn : 0 < n) : Fin n := ⟨n/2,by omega⟩

theorem median_positions {n : ℕ} (hn : 0 < n) :
    (lowerIndex hn).val + 1 = (n+1)/2 ∧
    (upperIndex hn).val + 1 = (n+2)/2 := by
  simp only [lowerIndex,upperIndex]
  omega

theorem median_odd (k : ℕ) :
    lowerIndex (show 0 < 2*k+1 by omega) = upperIndex (show 0 < 2*k+1 by omega) := by
  apply Fin.ext
  simp only [lowerIndex,upperIndex]
  omega

theorem median_even {k : ℕ} (hk : 0 < k) :
    (lowerIndex (show 0 < 2*k by omega)).val+1 = k ∧
    (upperIndex (show 0 < 2*k by omega)).val+1 = k+1 := by
  simp only [lowerIndex,upperIndex]
  omega

theorem median_distinct {n : ℕ} (hn : 0 < n) (he : n % 2 = 0)
    (a : Fin n → α) (nd : Function.Injective a) :
    statistic a (lowerIndex hn) < statistic a (upperIndex hn) := by
  have H : StrictMono (statistic a) :=
    (statistic_monotone a).strictMono_of_injective (nd.comp (Tuple.sort a).injective)
  apply H
  change (n-1)/2 < n/2
  omega

end CLRS.OrderStats.Rank
