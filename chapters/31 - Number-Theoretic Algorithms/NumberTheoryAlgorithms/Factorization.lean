import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace CLRS.NumberTheoryAlgorithms

/-- Trial division with the least-factor search bounded by the square root
inside Mathlib's executable minFac algorithm. -/
def trialPrime (n : ℕ) : Bool := decide (n ≠ 1 ∧ n.minFac = n)

theorem trialPrime_correct (n : ℕ) : trialPrime n = true ↔ n.Prime := by
  rw [trialPrime,decide_eq_true_eq]
  exact ⟨fun ⟨ne,h⟩ => h ▸ Nat.minFac_prime ne,fun h => ⟨h.ne_one,h.minFac_eq⟩⟩

theorem trial_factor_bound {n : ℕ} (h : 2 ≤ n) (np : ¬ n.Prime) :
    n.minFac.Prime ∧ n.minFac ∣ n ∧ n.minFac ^ 2 ≤ n :=
  ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd n,Nat.minFac_sq_le_self (by omega) np⟩

/-- Deterministic complete factorization by repeated certified trial division.
Zero has no such factorization; the empty list represents 1. -/
def trialFactors (n : ℕ) : List ℕ :=
  if h : 1 < n then n.minFac :: trialFactors (n / n.minFac) else []
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (Nat.minFac_prime (by omega)).one_lt

theorem trialFactors_prime (n : ℕ) (p : ℕ) (h : p ∈ trialFactors n) : p.Prime := by
  rw [trialFactors] at h
  split at h
  · rcases List.mem_cons.mp h with e|tail
    · subst p
      exact Nat.minFac_prime (by omega)
    · exact trialFactors_prime _ _ tail
  · simp at h
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (Nat.minFac_prime (by omega)).one_lt

theorem trialFactors_product {n : ℕ} (h0 : 0 < n) : (trialFactors n).prod = n := by
  rw [trialFactors]
  split
  · rename_i h
    have divPos : 0 < n / n.minFac := Nat.div_pos
      (Nat.le_of_dvd h0 (Nat.minFac_dvd n)) (Nat.minFac_prime (by omega)).pos
    rw [List.prod_cons,trialFactors_product divPos,Nat.mul_comm,
      Nat.div_mul_cancel (Nat.minFac_dvd n)]
  · have eq : n = 1 := by omega
    simpa [eq]
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (Nat.minFac_prime (by omega)).one_lt

/-- Integer subtraction ensures that c=1 gives x²−1 even at residue zero. -/
def rhoMap (n : ℕ) (c x : ℤ) : ℤ := (x ^ 2-c) % n

structure RhoState where
  index : ℕ
  current : ℤ
  saved : ℤ
  checkpoint : ℕ

def rhoInit (n : ℕ) (seed : ℤ) : RhoState := ⟨1,seed % n,seed % n,2⟩

def rhoCandidate (n : ℕ) (c : ℤ) (s : RhoState) : ℕ :=
  (s.saved-rhoMap n c s.current).natAbs.gcd n

def rhoAdvance (n : ℕ) (c : ℤ) (s : RhoState) : RhoState :=
  let i := s.index + 1
  let x := rhoMap n c s.current
  if i = s.checkpoint then ⟨i,x,x,2*s.checkpoint⟩
  else ⟨i,x,s.saved,s.checkpoint⟩

def rhoSearch (n : ℕ) (c : ℤ) : ℕ → RhoState → Option ℕ
  | 0, _ => none
  | k+1, s =>
    let d := rhoCandidate n c s
    if 1 < d ∧ d < n then some d
    else rhoSearch n c k (rhoAdvance n c s)

/-- First nontrivial factor found by the checkpoint-doubling Pollard rho search. -/
def pollardRho (n : ℕ) (fuel : ℕ) (seed : ℤ) (c : ℤ := 1) : Option ℕ :=
  rhoSearch n c fuel (rhoInit n seed)

theorem rhoSearch_sound {n k d : ℕ} {c : ℤ} {s : RhoState}
    (h : rhoSearch n c k s = some d) : 1 < d ∧ d < n ∧ d ∣ n := by
  induction k generalizing s with
  | zero => simp [rhoSearch] at h
  | succ k ih =>
    simp only [rhoSearch] at h
    split at h
    · rename_i positive
      obtain rfl := Option.some.inj h
      exact ⟨positive.1,positive.2,Nat.gcd_dvd_right _ _⟩
    · exact ih h

theorem pollardRho_sound {n k d : ℕ} {c seed : ℤ}
    (h : pollardRho n k seed c = some d) : 1 < d ∧ d < n ∧ d ∣ n :=
  rhoSearch_sound h

def rhoOrbit (n : ℕ) (c : ℤ) : ℕ → RhoState → RhoState
  | 0, s => s
  | k+1, s => rhoOrbit n c k (rhoAdvance n c s)

theorem rhoSearch_none {n k : ℕ} {c : ℤ} {s : RhoState} :
    rhoSearch n c k s = none ↔
      ∀ j < k, ¬ (1 < rhoCandidate n c (rhoOrbit n c j s) ∧
                    rhoCandidate n c (rhoOrbit n c j s) < n) := by
  induction k generalizing s with
  | zero => simp [rhoSearch]
  | succ k ih =>
    simp only [rhoSearch]
    by_cases h : 1 < rhoCandidate n c s ∧ rhoCandidate n c s < n
    · rw [if_pos h]
      simp only [reduceCtorEq, false_iff]
      exact fun q => (q 0 (Nat.zero_lt_succ k)) h
    · rw [if_neg h,ih]
      constructor
      · intro all j hj
        cases j with
        | zero => exact h
        | succ j => exact all j (Nat.lt_of_succ_lt_succ hj)
      · intro all j hj
        exact all (j+1) (Nat.succ_lt_succ hj)

theorem rhoMap_congr {n p : ℕ} (hp : p ∣ n) (c x : ℤ) :
    rhoMap n c x ≡ rhoMap p c x [ZMOD (p : ℤ)] := by
  have hn : (rhoMap n c x) ≡ x ^ 2 - c [ZMOD (n : ℤ)] := Int.mod_modEq _ _
  have hx : (rhoMap p c x) ≡ x ^ 2 - c [ZMOD (p : ℤ)] := Int.mod_modEq _ _
  exact (hn.of_dvd (by exact_mod_cast hp)).trans hx.symm

/-- The chapter's reporting variant continues after each discovery. -/
def rhoReports (n : ℕ) (c : ℤ) : ℕ → RhoState → List (ℕ × ℕ)
  | 0, _ => []
  | k+1, s =>
    let d := rhoCandidate n c s
    let r := rhoReports n c k (rhoAdvance n c s)
    if 1 < d ∧ d < n then ((s.index+1,d)::r) else r

theorem rhoReports_sound {n k i d : ℕ} {c : ℤ} {s : RhoState}
    (h : (i,d) ∈ rhoReports n c k s) : 1 < d ∧ d < n ∧ d ∣ n := by
  induction k generalizing s with
  | zero => simp [rhoReports] at h
  | succ k ih =>
    simp only [rhoReports] at h
    split at h
    · rename_i proper
      rcases List.mem_cons.mp h with e|tail
      · have dEq := (Prod.mk.inj e).2
        subst d
        exact ⟨proper.1,proper.2,Nat.gcd_dvd_right _ _⟩
      · exact ih tail
    · exact ih h

/-- Chapter 31 Figure 31.7, including the later discovery requested in Exercise 31.9-1. -/
theorem rho_1387_trace : rhoReports 1387 1 11 (rhoInit 1387 2) =
    [(7,19),(11,19),(12,73)] := by decide +kernel

/-- A batch collision test uses one gcd for the product of saved-minus-current
differences. Every divisor exposed by an individual difference divides the batch gcd. -/
theorem rho_batch_detects {n p : ℕ} (h : p ∣ n) (diffs : List ℕ)
    (collision : ∃ d ∈ diffs, p ∣ d) : p ∣ diffs.prod.gcd n := by
  apply Nat.dvd_gcd _ h
  obtain ⟨d,hd,dvd⟩ := collision
  induction diffs with
  | nil => simp at hd
  | cons a xs ih =>
    rcases List.mem_cons.mp hd with rfl|tail
    · exact dvd.trans (dvd_mul_right _ _)
    · exact (ih tail).trans (dvd_mul_left _ _)

end CLRS.NumberTheoryAlgorithms
