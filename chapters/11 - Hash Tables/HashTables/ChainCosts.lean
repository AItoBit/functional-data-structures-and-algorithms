import HashTables.ChainProbability
import HashTables.Chaining

/-! Connect the chaining probability estimates to the executable scan. -/
namespace CLRS.HashTables.Chaining

open Finset
open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

theorem build_range_step (h : ℕ → ι) (n : ℕ) :
    build h (List.range (n+1)) = insert h (build h (List.range n)) n := by
  simp [build, List.range_succ, List.foldl_append]

/-- Number of visited nodes in the actual scan after the specified insertions. -/
def visits (h : ℕ → ι) (n k : ℕ) : ℕ := (search h (build h (List.range n)) k).2

theorem visits_insert_self (h : ℕ → ι) (n : ℕ) : visits h (n+1) n = 1 := by
  simp [visits, build_range_step, search, insert, scan]

theorem visits_insert_other (h : ℕ → ι) (n k : ℕ) (hk : k ≠ n) :
    visits h (n+1) k = visits h n k + if h k = h n then 1 else 0 := by
  by_cases e : h k = h n
  · simp [visits, build_range_step, search, insert, scan, e, hk]
  · simp [visits, build_range_step, search, insert, scan, e]

theorem visits_missing (h : ℕ → ι) {n k : ℕ} (hk : n ≤ k) :
    visits h n k = ∑ i ∈ range n, if h i = h k then 1 else 0 := by
  induction n with
  | zero => simp [visits, search, build, empty, scan]
  | succ n ih =>
    rw [visits_insert_other h n k (by omega), sum_range_succ, ih (by omega)]
    simp [eq_comm]

/-- The extra successful visit at insertion is shared exactly once by each pair
of colliding keys, since the newly inserted key precedes the older key. -/
theorem sum_visits_stored (h : ℕ → ι) (n : ℕ) :
    (∑ k ∈ range n, visits h n k) = n +
      ∑ j ∈ range n, ∑ i ∈ range j, if h i = h j then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, visits_insert_self, sum_range_succ]
    have eq (k : ℕ) (hk : k ∈ range n) :
        visits h (n+1) k = visits h n k + if h k = h n then 1 else 0 :=
      visits_insert_other h n k (ne_of_lt (mem_range.mp hk))
    rw [sum_congr rfl eq, sum_add_distrib, ih]
    omega

variable {Ω : Type*} [Fintype Ω] {m : ℕ}

theorem mean_missing_visits {h : Ω → ℕ → Fin m} {n : ℕ} (hm : 0 < m)
    (hu : UniformPairs h n) :
    mean (fun o => (visits (h o) n n : ℚ)) = (n : ℚ) / m := by
  have eq (o : Ω) : (visits (h o) n n : ℚ) = unsuccessful h n o := by
    rw [visits_missing (h o) le_rfl, Nat.cast_sum]
    simp only [unsuccessful, collide, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
  rw [funext eq]
  exact mean_unsuccessful hm hu

theorem mean_stored_visits [Nonempty Ω] {h : Ω → ℕ → Fin m} {n : ℕ} (hm : 0 < m)
    (hn : 0 < n) (hu : UniformPairs h n) :
    mean (fun o => (∑ k ∈ range n, (visits (h o) n k : ℚ)) / n) =
      1 + (n-1 : ℕ) / (2 * (m : ℚ)) := by
  have eq (o : Ω) : (∑ k ∈ range n, (visits (h o) n k : ℚ)) / n = successful h n o := by
    rw [← Nat.cast_sum, sum_visits_stored]
    simp only [successful, collisions, collide, Nat.cast_add, Nat.cast_sum,
      apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
  rw [funext eq]
  exact mean_successful hm hn hu

end CLRS.HashTables.Chaining
