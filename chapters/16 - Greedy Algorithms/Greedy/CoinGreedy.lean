import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

namespace CLRS.Greedy.CoinGreedy

structure US where
  quarters : ℕ
  dimes : ℕ
  nickels : ℕ
  pennies : ℕ
  deriving Repr, DecidableEq

def US.amount (c : US) := 25*c.quarters + 10*c.dimes + 5*c.nickels + c.pennies

def US.count (c : US) := c.quarters + c.dimes + c.nickels + c.pennies

def US.greedy (n : ℕ) : US := ⟨n/25,(n%25)/10,(n%25%10)/5,n%25%10%5⟩

theorem US.greedy_amount (n : ℕ) : (US.greedy n).amount = n := by
  simp [US.greedy, US.amount]
  omega

def US.Normal (c : US) :=
  c.pennies < 5 ∧ c.nickels < 2 ∧ c.dimes < 3 ∧ (c.dimes = 2 → c.nickels = 0)

theorem US.normal_greedy (c : US) (h : c.Normal) : c = US.greedy c.amount := by
  obtain ⟨q,d,k,p⟩ := c
  simp only [US.Normal] at h
  obtain ⟨hp,hk,hd,last⟩ := h
  have r : 10*d + 5*k + p < 25 := by
    by_cases e : d = 2
    · have := last e; omega
    · omega
  have total : 25*q + 10*d + 5*k + p = (10*d+5*k+p)+25*q := by omega
  have div : (25*q + 10*d+5*k+p)/25 = q := by
    rw [total, Nat.add_mul_div_left _ _ (by decide : 0 < 25), Nat.div_eq_of_lt r, Nat.zero_add]
  have mod : (25*q + 10*d+5*k+p)%25 = 10*d+5*k+p := by
    rw [total, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r]
  simp only [US.greedy, US.amount, div, mod, US.mk.injEq, true_and]
  omega

theorem US.step (c : US) (h : ¬ c.Normal) : ∃ t : US, t.amount = c.amount ∧ t.count < c.count := by
  obtain ⟨q,d,k,p⟩ := c
  simp only [US.Normal] at h
  by_cases hp : p < 5
  · by_cases hk : k < 2
    · by_cases hd : d < 3
      · have dq : d = 2 := by_contra (fun he => h ⟨hp,hk,hd,fun h => (he h).elim⟩)
        have kpos : 0 < k := by_contra (fun he => h ⟨hp,hk,hd,fun _ => by omega⟩)
        exact ⟨⟨q+1,d-2,k-1,p⟩, by simp [US.amount]; omega, by simp [US.count]; omega⟩
      · exact ⟨⟨q+1,d-3,k+1,p⟩, by simp [US.amount]; omega, by simp [US.count]; omega⟩
    · exact ⟨⟨q,d+1,k-2,p⟩, by simp [US.amount]; omega, by simp [US.count]; omega⟩
  · exact ⟨⟨q,d,k+1,p-5⟩, by simp [US.amount]; omega, by simp [US.count]; omega⟩

theorem US.greedy_optimal (c : US) : (US.greedy c.amount).count ≤ c.count := by
  by_cases h : c.Normal
  · rw [← c.normal_greedy h]
  · obtain ⟨t,eq,lt⟩ := c.step h
    rw [← eq]
    exact (US.greedy_optimal t).trans lt.le
termination_by c.count

/-- Least significant digit first. The top denomination has no digit cap. -/
def worth (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + base * worth base xs

def digits (base : ℕ) : ℕ → ℕ → List ℕ
  | 0, n => [n]
  | k+1, n => n%base :: digits base k (n/base)

theorem digits_length (base k n : ℕ) : (digits base k n).length = k+1 := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [digits, ih]

theorem digits_worth (base k n : ℕ) : worth base (digits base k n) = n := by
  induction k generalizing n with
  | zero => simp [digits, worth]
  | succ k ih => simp only [digits, worth, ih]; exact Nat.mod_add_div n base

theorem digits_optimal (base k : ℕ) (hb : 1 < base) (xs : List ℕ) (len : xs.length = k+1) :
    (digits base k (worth base xs)).sum ≤ xs.sum := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at len
    | cons x ys =>
      have : ys = [] := by simpa using len
      subst ys
      simp [digits, worth]
  | succ k ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      cases xs with
      | nil => simp at len
      | cons y ys =>
        have len' : ((y+x/base)::ys).length = k+1 := by simp at len ⊢; omega
        have hbp : 0 < base := by omega
        have he : worth base (x::y::ys) / base = worth base ((y+x/base)::ys) := by
          simp only [worth, Nat.add_mul_div_left _ _ hbp]
          omega
        have hm : worth base (x::y::ys) % base = x % base := by
          simp [worth, Nat.add_mod, Nat.mul_mod_right]
        have smaller : x%base + x/base ≤ x := by
          have eq := Nat.mod_add_div x base
          have mul := Nat.le_mul_of_pos_left (x/base) hbp
          omega
        have opt := ih _ len'
        rw [digits,List.sum_cons,he,hm]
        simp only [List.sum_cons] at opt ⊢
        omega

/-- A penny system whose greedy choice is strictly worse at six cents. -/
theorem noncanonical : (4+1+1 : ℕ) = 3+3 ∧ ([3,3] : List ℕ).length < ([4,1,1] : List ℕ).length :=
  by decide

end CLRS.Greedy.CoinGreedy
