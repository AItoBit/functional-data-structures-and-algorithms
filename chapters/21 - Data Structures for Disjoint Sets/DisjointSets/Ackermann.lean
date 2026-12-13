import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Function.Iterate

namespace CLRS.DisjointSets.Ackermann

open Function

/-- CLRS Ackermann hierarchy. Level zero increments its argument; the
next level iterates the previous one `j+1` times starting at `j`. -/
def A : ℕ → ℕ → ℕ
  | 0 => Nat.succ
  | k+1 => fun j => (A k)^[j+1] j

theorem iter_ge {f : ℕ → ℕ} (hf : ∀ j, j ≤ f j) (i j : ℕ) :
    j ≤ f^[i] j := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hf _)

theorem iter_strictMono {f : ℕ → ℕ} (hf : StrictMono f) (i : ℕ) :
    StrictMono f^[i] := by
  induction i with
  | zero => exact fun _ _ h => h
  | succ i ih =>
    intro x y h
    simpa only [iterate_succ_apply'] using hf (ih h)

theorem iter_index {f : ℕ → ℕ} (hf : ∀ j, j < f j) (j : ℕ) :
    StrictMono (fun i => f^[i] j) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [iterate_succ_apply']
  exact hf _

theorem A_gt (k j : ℕ) : j < A k j := by
  induction k generalizing j with
  | zero => exact Nat.lt_succ_self j
  | succ k ih =>
    show j < (A k)^[j+1] j
    rw [iterate_succ_apply']
    exact (iter_ge (fun x => (ih x).le) j j).trans_lt (ih _)

theorem A_arg (k : ℕ) : StrictMono (A k) := by
  induction k with
  | zero => exact fun _ _ h => Nat.succ_lt_succ h
  | succ k ih =>
    intro x y h
    show (A k)^[x+1] x < (A k)^[y+1] y
    exact (iter_strictMono ih _ h).trans_le
      ((iter_index (A_gt k) y).monotone (Nat.succ_le_succ h.le))

theorem A_level_succ {j : ℕ} (hj : 0 < j) (k : ℕ) :
    A k j < A (k+1) j := by
  have q := iter_index (A_gt k) j (show 1 < j+1 by omega)
  simpa only [A, iterate_one] using q

theorem A_level {j : ℕ} (hj : 0 < j) : StrictMono (fun k => A k j) :=
  strictMono_nat_of_lt_succ (A_level_succ hj)

theorem A_lower (k : ℕ) : k+2 ≤ A k 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h := A_level_succ (j := 1) (by decide) k
    omega

theorem alpha_exists (n : ℕ) : ∃ k, n ≤ A k 1 :=
  ⟨n,(Nat.le_add_right n 2).trans (A_lower n)⟩

noncomputable def alpha (n : ℕ) : ℕ := Nat.find (alpha_exists n)

theorem alpha_spec (n : ℕ) : n ≤ A (alpha n) 1 :=
  Nat.find_spec (alpha_exists n)

theorem alpha_min {n k : ℕ} (hk : n ≤ A k 1) : alpha n ≤ k :=
  Nat.find_min' (alpha_exists n) hk

theorem alpha_le_iff (n k : ℕ) : alpha n ≤ k ↔ n ≤ A k 1 :=
  ⟨fun h => (alpha_spec n).trans ((A_level (j:=1) (by decide)).monotone h), alpha_min⟩

theorem A₀_iter (i j : ℕ) : (A 0)^[i] j = j+i := by
  induction i with
  | zero => simp
  | succ i ih => rw [iterate_succ_apply', ih]; rfl

theorem A₁ (j : ℕ) : A 1 j = 2*j+1 := by
  change (A 0)^[j+1] j = _
  rw [A₀_iter]
  omega

theorem A₁_iter (i j : ℕ) : (A 1)^[i] j + 1 = 2^i*(j+1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply', A₁, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 (j+1), ← Nat.mul_assoc, ← ih]
    omega

theorem A₂ (j : ℕ) : A 2 j = 2^(j+1)*(j+1)-1 := by
  have e := A₁_iter (j+1) j
  change A 2 j + 1 = _ at e
  omega

theorem A₃_one : A 3 1 = 2047 := by
  change (A 2)^[2] 1 = _
  rw [iterate_succ_apply', iterate_one, A₂, A₂]

theorem alpha_small : (∀ n ≤ 2, alpha n = 0) ∧ alpha 3 = 1 ∧
    (∀ n, 4 ≤ n → n ≤ 7 → alpha n = 2) ∧
    ∀ n, 8 ≤ n → n ≤ 2047 → alpha n = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n h
    have := (alpha_le_iff n 0).2 h
    omega
  · have a := (alpha_le_iff 3 1).2 (by decide)
    have b : ¬ alpha 3 ≤ 0 := by rw [alpha_le_iff]; decide
    omega
  · intro n h₁ h₂
    have a := (alpha_le_iff n 2).2 h₂
    have b : ¬ alpha n ≤ 1 := by rw [alpha_le_iff]; change ¬ n ≤ 3; omega
    omega
  · intro n h₁ h₂
    have a := (alpha_le_iff n 3).2 (A₃_one ▸ h₂)
    have b : ¬ alpha n ≤ 2 := by rw [alpha_le_iff]; change ¬ n ≤ 7; omega
    omega

/-- Exercise 21.4-6. The logarithm is rounded up because the threshold
`A k 1` is an integer. The integer identity is
`ceil(log₂(n+1)) = log₂(n)+1` for positive n. -/
noncomputable def alphaLog (n : ℕ) : ℕ :=
  alpha (if n = 0 then 0 else Nat.log 2 n + 1)

theorem alphaLog_small {n : ℕ} (h : n < 2^2047) : alphaLog n ≤ 3 := by
  unfold alphaLog
  rw [alpha_le_iff, A₃_one]
  split
  · decide
  · have q : Nat.log 2 n < 2047 := Nat.log_lt_of_lt_pow (by assumption) h
    omega

end CLRS.DisjointSets.Ackermann
