import NumberTheoryAlgorithms.Powers
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Commute

namespace CLRS.NumberTheoryAlgorithms

/-- Factor out the power of two by repeatedly halving a positive even input.
The convention for zero is (0,0). -/
def splitTwos (e : ℕ) : ℕ × ℕ :=
  if h : 0 < e ∧ e % 2 = 0 then
    let q := splitTwos (e / 2)
    (q.1 + 1,q.2)
  else (0,e)
termination_by e
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem splitTwos_product (e : ℕ) :
    2 ^ (splitTwos e).1 * (splitTwos e).2 = e := by
  rw [splitTwos]
  split
  · rename_i h
    have q := splitTwos_product (e / 2)
    dsimp only
    rw [pow_succ, mul_right_comm, q]
    omega
  · simp
termination_by e
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem splitTwos_odd {e : ℕ} (he : 0 < e) : (splitTwos e).2 % 2 = 1 := by
  rw [splitTwos]
  split
  · rename_i h
    have hp : 0 < e / 2 := by omega
    exact splitTwos_odd hp
  · omega
termination_by e
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

/-- True if the squaring sequence finds a nontrivial square root of one,
or if its final residue differs from one. -/
def witnessChain {R : Type} [Ring R] [DecidableEq R] : ℕ → R → Bool
  | 0, x => decide (x ≠ 1)
  | k+1, x =>
    let y := x ^ 2
    if y = 1 ∧ x ≠ 1 ∧ x ≠ -1 then true else witnessChain k y

theorem witnessChain_field {R : Type} [Ring R] [NoZeroDivisors R] [DecidableEq R]
    (k : ℕ) (x : R) (h : x ^ (2 ^ k) = 1) : witnessChain k x = false := by
  induction k generalizing x with
  | zero => simpa [witnessChain] using h
  | succ k ih =>
    have h' : (x ^ 2) ^ (2 ^ k) = 1 := by
      rwa [← pow_mul, mul_comm 2, ← pow_succ]
    have trivial : ¬ (x ^ 2 = 1 ∧ x ≠ 1 ∧ x ≠ -1) := by
      rintro ⟨eq,n1,n2⟩
      exact (sq_eq_one_iff.mp eq).elim n1 n2
    simp only [witnessChain,if_neg trivial,ih _ h']

theorem witnessChain_terminal {R : Type} [Ring R] [DecidableEq R]
    (k : ℕ) (x : R) (h : witnessChain k x = false) : x ^ (2 ^ k) = 1 := by
  induction k generalizing x with
  | zero => simpa [witnessChain] using h
  | succ k ih =>
    simp only [witnessChain] at h
    split at h
    · contradiction
    · rw [pow_succ, mul_comm, pow_mul]
      exact ih _ h

theorem witnessChain_passes_shape {R : Type} [Ring R] [DecidableEq R]
    (k : ℕ) (x : R) (ok : witnessChain k x = false) :
    x = 1 ∨ ∃ j < k, x ^ (2 ^ j) = -1 := by
  induction k generalizing x with
  | zero =>
    left
    simpa [witnessChain] using ok
  | succ k ih =>
    simp only [witnessChain] at ok
    split at ok
    · contradiction
    · rename_i noRoot
      rcases ih (x ^ 2) ok with one | ⟨j,hj,hp⟩
      · by_cases eq : x = 1
        · exact Or.inl eq
        · right
          refine ⟨0,Nat.zero_lt_succ _,?_⟩
          simp only [pow_zero,pow_one]
          by_contra neg
          exact noRoot ⟨one,eq,neg⟩
      · right
        refine ⟨j+1,Nat.succ_lt_succ hj,?_⟩
        rwa [pow_succ,mul_comm,pow_mul]

theorem witnessChain_one {R : Type} [Ring R] [DecidableEq R]
    (k : ℕ) : witnessChain k (1 : R) = false := by
  induction k with
  | zero => simp [witnessChain]
  | succ k ih => simpa [witnessChain] using ih

/-- Fermat's base-two compositeness test, used only for odd inputs above two. -/
def fermatWitness (n a : ℕ) : Bool := decide ((a : ZMod n) ^ (n-1) ≠ 1)

/-- The chapter's strong witness procedure on an odd n > 2. -/
def millerWitness (n a : ℕ) : Bool :=
  let p := splitTwos (n-1)
  witnessChain p.1 (modPow n a p.2 : ZMod n)

/-- The bases are supplied by the caller so the deterministic witness kernel
can be tested independently of the random source. -/
def millerRabin (n : ℕ) (bases : List ℕ) : Bool :=
  !bases.any (millerWitness n)

theorem nonwitness_fermat {n a : ℕ} (h : millerWitness n a = false) :
    (a : ZMod n) ^ (n-1) = 1 := by
  simp only [millerWitness,modPow_correct,ZMod.natCast_mod,Nat.cast_pow] at h
  have eq := witnessChain_terminal _ _ h
  rw [← pow_mul, mul_comm, splitTwos_product] at eq
  exact eq

theorem witness_false_of_fermat_and_domain {n a : ℕ} [NoZeroDivisors (ZMod n)]
    (h : (a : ZMod n) ^ (n-1) = 1) : millerWitness n a = false := by
  simp only [millerWitness,modPow_correct,ZMod.natCast_mod,Nat.cast_pow]
  apply witnessChain_field
  rw [← pow_mul, mul_comm, splitTwos_product]
  exact h

theorem fermat_little {n a : ℕ} (p : n.Prime) (ha : 0 < a) (hlt : a < n) :
    (a : ZMod n) ^ (n-1) = 1 := by
  letI : Fact n.Prime := ⟨p⟩
  letI : NeZero n := ⟨p.ne_zero⟩
  have hn : (a : ZMod n) ≠ 0 := by
    intro hz
    exact (not_le_of_gt hlt) (Nat.le_of_dvd ha ((ZMod.natCast_zmod_eq_zero_iff_dvd a n).mp hz))
  let u := Units.mk0 (a : ZMod n) hn
  have h : u ^ (n-1) = 1 := by
    have card : Fintype.card (ZMod n)ˣ = n-1 := by rw [Fintype.card_units,ZMod.card]
    rw [← card]
    exact pow_card_eq_one
  exact congrArg Units.val h

theorem millerWitness_sound {n a : ℕ} (ha : 0 < a) (hlt : a < n)
    (w : millerWitness n a = true) : ¬ n.Prime := by
  intro p
  letI : Fact n.Prime := ⟨p⟩
  rw [witness_false_of_fermat_and_domain (fermat_little p ha hlt)] at w
  contradiction

theorem millerRabin_rejection_sound {n : ℕ} {bases : List ℕ}
    (bounds : ∀ a ∈ bases, 0 < a ∧ a < n)
    (h : millerRabin n bases = false) : ¬n.Prime := by
  have hex : (bases.any (millerWitness n)) = true := by simpa [millerRabin] using h
  obtain ⟨a,ha,hw⟩ := List.any_eq_true.mp hex
  exact millerWitness_sound (bounds a ha).1 (bounds a ha).2 hw

/-- A nonwitness must lie in the units, since its (n−1)st power is one. -/
theorem nonwitness_unit {n a : ℕ} (hn : 1 < n) (h : millerWitness n a = false) :
    IsUnit (a : ZMod n) := by
  have poweq := nonwitness_fermat h
  have ex : n-1 = (n-2) + 1 := by omega
  rw [ex,pow_succ,mul_comm] at poweq
  exact isUnit_of_mul_eq_one _ _ poweq

private theorem proper_gcd_of_zero_product (n : ℕ) (hn : 1 < n) (a b : ℤ)
    (ha : (a : ZMod n) ≠ 0) (hb : (b : ZMod n) ≠ 0)
    (hp : (a : ZMod n)*(b : ZMod n) = 0) :
    1 < a.gcd n ∧ a.gcd n < n ∧ a.gcd n ∣ n := by
  have nz : 0 < a.gcd n := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast (show n ≠ 0 by omega))
  have dv : a.gcd n ∣ n := Int.natCast_dvd_natCast.mp Int.gcd_dvd_right
  have notFull : a.gcd n ≠ n := by
    intro eq
    have d : (n : ℤ) ∣ a := eq ▸ Int.gcd_dvd_left
    exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d)
  have notOne : a.gcd n ≠ 1 := by
    intro eq
    have key := congrArg (fun z : ℤ => (z : ZMod n)) (Int.gcd_eq_gcd_ab a n)
    rw [eq] at key
    simp at key
    apply hb
    calc
      (b : ZMod n) = (a : ZMod n) * (a.gcdA n : ZMod n) * (b : ZMod n) := by
        rw [← key,one_mul]
      _ = ((a : ZMod n) * (b : ZMod n)) * (a.gcdA n : ZMod n) := mul_right_comm _ _ _
      _ = 0 := by rw [hp,zero_mul]
  have le := Nat.le_of_dvd (show 0 < n by omega) dv
  exact ⟨by omega,by omega,dv⟩

/-- A nontrivial square root of one supplies both proper factors (Exercise 31.8-3). -/
theorem root_one_factors (n : ℕ) (hn : 1 < n) (x : ℤ)
    (sq : (x : ZMod n)^2 = 1) (pos : (x : ZMod n) ≠ 1) (neg : (x : ZMod n) ≠ -1) :
    (1 < (x-1).gcd n ∧ (x-1).gcd n < n ∧ (x-1).gcd n ∣ n) ∧
    (1 < (x+1).gcd n ∧ (x+1).gcd n < n ∧ (x+1).gcd n ∣ n) := by
  have ha : ((x-1 : ℤ) : ZMod n) ≠ 0 := by simpa using sub_ne_zero.mpr pos
  have hb : ((x+1 : ℤ) : ZMod n) ≠ 0 := by
    intro h
    apply neg
    exact eq_neg_of_add_eq_zero_left (by simpa using h)
  have hp : ((x-1 : ℤ) : ZMod n)*((x+1 : ℤ) : ZMod n) = 0 := by
    push_cast
    calc
      _ = (x : ZMod n)^2-1 := by ring
      _ = 0 := by rw [sq,sub_self]
  exact ⟨proper_gcd_of_zero_product n hn _ _ ha hb hp,
    proper_gcd_of_zero_product n hn _ _ hb ha (by rwa [mul_comm])⟩

end CLRS.NumberTheoryAlgorithms
