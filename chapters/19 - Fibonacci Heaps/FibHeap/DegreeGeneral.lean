import FibHeap.Degree
import Mathlib.Data.Nat.Log

namespace CLRS.FibHeap.Degree.Shape

private theorem elem_le_sum (xs : List α) (w : α → ℕ) {j : ℕ} (hj : j < xs.length) :
    w (xs[j]'hj) ≤ (xs.map w).sum := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => simp
    | succ j =>
      have le := ih (j := j) (by simpa using hj)
      simp
      omega

private theorem two_le_sum (xs : List α) (w : α → ℕ) {i j : ℕ}
    (lt : i < j) (hj : j < xs.length) :
    w (xs[i]'(lt.trans hj)) + w (xs[j]'hj) ≤ (xs.map w).sum := by
  induction xs generalizing i j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => omega
    | succ j =>
      have hj' : j < xs.length := by simpa using hj
      cases i with
      | zero =>
        have le := elem_le_sum xs w hj'
        simpa using Nat.add_le_add_left le (w x)
      | succ i =>
        have le := ih (show i < j by omega) hj'
        simp
        omega

/-- Exercise 19.4-2. Every positive cut threshold gives a logarithmic
degree bound. The two youngest children both have degree at least
the parent's degree minus twice the threshold. -/
theorem generalized_power (k : ℕ) (hk : 0 < k) (s : Shape) (v : Valid k s) :
    2^(s.degree/(2*k)) ≤ s.size := by
  cases hs : s with
  | node cs =>
    rw [hs,Valid] at v
    rw [size]
    change 2^(cs.length/(2*k)) ≤ _
    by_cases small : cs.length < 2*k
    · rw [Nat.div_eq_of_lt small]
      simp
    · have h2 : 2 ≤ cs.length := by omega
      let i := cs.length-2
      let j := cs.length-1
      have lt : i < j := by dsimp [i,j]; omega
      have hj : j < cs.length := by dsimp [j]; omega
      have hi : i < cs.length := lt.trans hj
      let a := cs[i]'hi
      let b := cs[j]'hj
      have ma : a ∈ cs := List.getElem_mem hi
      have mb : b ∈ cs := List.getElem_mem hj
      have da : i+1 ≤ a.degree+k := child_degree (v.1 i hi)
      have db : j+1 ≤ b.degree+k := child_degree (v.1 j hj)
      have qa := generalized_power k hk a (v.2 a ma)
      have qb := generalized_power k hk b (v.2 b mb)
      have lowerA : cs.length-2*k ≤ a.degree := by dsimp [i] at da; omega
      have lowerB : cs.length-2*k ≤ b.degree := by dsimp [j] at db; omega
      have la := (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.div_le_div_right (c := 2*k) lowerA)).trans qa
      have lb := (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.div_le_div_right (c := 2*k) lowerB)).trans qb
      have le : a.size + b.size ≤ (cs.map size).sum := two_le_sum cs size lt hj
      have eq : cs.length/(2*k) = (cs.length-2*k)/(2*k)+1 := by
        have law := Nat.add_div_right (cs.length-2*k) (show 0 < 2*k by omega)
        have ex : cs.length-2*k+2*k = cs.length := by omega
        rwa [ex] at law
      rw [eq, Nat.pow_succ]
      omega
termination_by sizeOf s
decreasing_by
  all_goals rw [hs]
  · exact Nat.lt_trans (List.sizeOf_lt_of_mem ma) (by simp_wf)
  · exact Nat.lt_trans (List.sizeOf_lt_of_mem mb) (by simp_wf)

theorem generalized_degree (k : ℕ) (hk : 0 < k) (s : Shape) (v : Valid k s)
    (n : ℕ) (hn : s.size ≤ n) : s.degree < (2*k)*(Nat.log 2 n+1) := by
  have pow := (generalized_power k hk s v).trans hn
  have quot := Nat.le_log_of_pow_le (by decide : 1 < 2) pow
  have bound := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*k)).mp (Nat.lt_succ_of_le quot)
  simpa [Nat.mul_comm] using bound

end CLRS.FibHeap.Degree.Shape
