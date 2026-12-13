import DisjointSets.Ackermann
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace CLRS.DisjointSets.Ackermann

open Function

/-- Auxiliary functions from §21.4. The finite bounds are justified by
`level_lt` and `iteration_max`. The latter also gives a convenient way to
use the maximality of the auxiliary iteration function. -/
def level (a r p : ℕ) : ℕ :=
  Nat.findGreatest (fun k => A k r ≤ p) (a-1)

def iteration (a r p : ℕ) : ℕ :=
  Nat.findGreatest (fun i => (A (level a r p))^[i] r ≤ p) r

theorem level_lt {a r p : ℕ} (ar : 0 < r) (rp : r < p) (hp : p < A a 1) :
    level a r p < a := by
  have h := Nat.findGreatest_le (P := fun k => A k r ≤ p) (a-1)
  have ha : a ≠ 0 := by
    intro e
    subst a
    change p < 2 at hp
    omega
  unfold level
  omega

theorem level_hit {a r p : ℕ} (rp : r < p) : A (level a r p) r ≤ p :=
  Nat.findGreatest_spec (P := fun k => A k r ≤ p) (m:=0) (Nat.zero_le _) rp

theorem level_max {a r p k : ℕ} (hk : k < a) (hit : A k r ≤ p) : k ≤ level a r p :=
  Nat.le_findGreatest (by omega) hit

theorem level_next_gt {a r p : ℕ} (ar : 0 < r) (rp : r < p) (hp : p < A a 1) :
    p < A (level a r p + 1) r := by
  have h := level_lt ar rp hp
  by_cases e : level a r p + 1 = a
  · rw [e]
    exact hp.trans_le ((A_arg a).monotone ar)
  · apply Nat.lt_of_not_ge
    intro g
    have := level_max (show level a r p + 1 < a by omega) g
    omega

theorem level_mono (a r : ℕ) {p q : ℕ} (h : p ≤ q) :
    level a r p ≤ level a r q :=
  Nat.findGreatest_mono_left (fun _ t => t.trans h) _

theorem iteration_le (a r p : ℕ) : iteration a r p ≤ r :=
  Nat.findGreatest_le _

theorem iteration_pos {a r p : ℕ} (ar : 0 < r) (rp : r < p) :
    0 < iteration a r p := by
  apply Nat.findGreatest_pos.2
  exact ⟨1,by omega,ar,by simpa only [iterate_one] using level_hit (a:=a) rp⟩

theorem iteration_hit {a r p : ℕ} (rp : r < p) :
    (A (level a r p))^[iteration a r p] r ≤ p :=
  Nat.findGreatest_spec (P := fun i => (A (level a r p))^[i] r ≤ p) (m:=0) (Nat.zero_le _) (by simpa using rp.le)

theorem iteration_max {a r p i : ℕ} (ar : 0 < r) (rp : r < p) (hp : p < A a 1)
    (hi : (A (level a r p))^[i] r ≤ p) : i ≤ iteration a r p := by
  have hr : i ≤ r := by
    by_contra! h
    have bad : A (level a r p + 1) r ≤ (A (level a r p))^[i] r :=
      (iter_index (A_gt _) r).monotone h
    exact (Nat.not_le_of_lt (level_next_gt ar rp hp)) (bad.trans hi)
  exact Nat.le_findGreatest hr hi

theorem iteration_mono {a r p q : ℕ} (h : p ≤ q) (e : level a r p = level a r q) :
    iteration a r p ≤ iteration a r q := by
  unfold iteration
  rw [e]
  exact Nat.findGreatest_mono_left (fun _ t => t.trans h) _

/-- Potential paid off by the parent rank. Root potential is the full
budget `a*r`; rank-zero nodes have zero budget. -/
def credit (a r p : ℕ) : ℕ := level a r p * r + iteration a r p

def potential (a r p : ℕ) : ℕ :=
  if r = p then a*r else a*r - credit a r p

theorem credit_le {a r p : ℕ} (hr : 0 < r) (rp : r < p) (hp : p < A a 1) :
    credit a r p ≤ a*r := by
  have h := Nat.mul_le_mul_right r (show level a r p + 1 ≤ a from level_lt hr rp hp)
  rw [Nat.add_mul, Nat.one_mul] at h
  exact (Nat.add_le_add_left (iteration_le _ _ _) _).trans h

theorem credit_mono (a r : ℕ) {p q : ℕ} (h : p ≤ q) :
    credit a r p ≤ credit a r q := by
  have m := level_mono a r h
  rcases Nat.eq_or_lt_of_le m with e | e
  · unfold credit
    rw [e]
    exact Nat.add_le_add_left (iteration_mono h e) _
  · have g := Nat.mul_le_mul_right r (show level a r p + 1 ≤ level a r q from e)
    rw [Nat.add_mul, Nat.one_mul] at g
    have t := iteration_le a r p
    unfold credit
    omega

theorem potential_mono {a r p q : ℕ} (rp : r ≤ p) (pq : p ≤ q) :
    potential a r q ≤ potential a r p := by
  rcases Nat.eq_or_lt_of_le rp with rfl | rp
  · unfold potential
    rw [if_pos (rfl : r = r)]
    split <;> omega
  · have g := credit_mono a r pq
    unfold potential
    rw [if_neg rp.ne, if_neg (rp.trans_le pq).ne]
    omega

theorem potential_root (a r : ℕ) : potential a r r = a*r := by simp [potential]

theorem potential_zero (a p : ℕ) : potential a 0 p = 0 := by simp [potential]

/-- At a later node with the same level, one further application of the
Ackermann function fits below the final parent rank. This pays for the
earlier compression edge. -/
theorem potential_drop {a r p y q R : ℕ}
    (ar : 0 < r) (rp : r < p) (py : p ≤ y) (yq : y < q) (qR : q ≤ R)
    (hR : R < A a 1) (same : level a r p = level a y q) :
    potential a r R + 1 ≤ potential a r p := by
  have rR := rp.trans_le (py.trans (yq.le.trans qR))
  have pR := py.trans (yq.le.trans qR)
  have am := level_mono a r pR
  have more : (A (level a r p))^[iteration a r p+1] r ≤ R := by
    rw [iterate_succ_apply']
    exact (((A_arg _).monotone ((iteration_hit rp).trans py)).trans
      (by rw [same]; exact level_hit yq)).trans qR
  have grow : credit a r p < credit a r R := by
    rcases Nat.eq_or_lt_of_le am with e | e
    · have increased := iteration_max ar rR hR (show
        (A (level a r R))^[iteration a r p + 1] r ≤ R by rw [← e]; exact more)
      unfold credit
      rw [e]
      omega
    · have g := Nat.mul_le_mul_right r (show level a r p + 1 ≤ level a r R from e)
      rw [Nat.add_mul, Nat.one_mul] at g
      have i := iteration_le a r p
      have j := iteration_pos (a:=a) ar rR
      unfold credit
      omega
  have bound := credit_le ar rR hR
  simp only [potential,if_neg rp.ne,if_neg rR.ne]
  omega

/-- A concrete counterexample to exercise 21.4-5. The consecutive rank
edges 1→3 and 3→4 have levels one and zero even though all ranks rise. -/
theorem levels_not_monotone :
    level 3 1 3 = 1 ∧ level 3 3 4 = 0 := by decide

end CLRS.DisjointSets.Ackermann
