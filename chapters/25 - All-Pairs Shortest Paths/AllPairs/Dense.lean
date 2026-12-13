import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Cost model for Problem 25-2. A d-ary min-heap has at most the stated
number of levels; a rise visits one parent per level, while a fall
examines at most d children per level. Charges count comparisons and
indexed accesses, not actual runtime of the scan-based indexed Dijkstra.
-/
namespace CLRS.AllPairs.Dense

def levels (d n : ℕ) : ℕ := Nat.clog d n + 1

def insertWork (d n : ℕ) : ℕ := levels d n

def decreaseWork (d n : ℕ) : ℕ := levels d n

def extractWork (d n : ℕ) : ℕ := d * levels d n

theorem levels_bound (d n k : ℕ) (branch : 1 < d) (capacity : n ≤ d^k) :
    levels d n ≤ k+1 := Nat.succ_le_succ ((Nat.le_pow_iff_clog_le branch).1 capacity)

/-- There are n insertions, n extractions, and at most one decrease
and one additional unit of edge processing per input edge. -/
def singleWork (n m d : ℕ) : ℕ :=
  levels d n * (n + n*d + 2*m)

theorem charge_bound (n m d : ℕ) :
    n*insertWork d n + n*extractWork d n + m*(decreaseWork d n+1) ≤ singleWork n m d := by
  unfold insertWork decreaseWork extractWork singleWork
  have pos : 1 ≤ levels d n := by simp [levels]
  have mm := Nat.mul_le_mul_left m pos
  simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc] at *
  nlinarith

def allWork (n m d : ℕ) : ℕ := n * singleWork n m d

/-- Augmented Bellman–Ford scans, indexed adjacency preparation,
and writing n² cells. -/
def setupWork (n m : ℕ) : ℕ :=
  (n+1) + (n+1)*(m+n) + n+m + n*n

def johnsonWork (n m d : ℕ) : ℕ := setupWork n m + allWork n m d

theorem setup_bound (n m : ℕ) (vertices : 0 < n) (enough : n ≤ m) :
    setupWork n m ≤ 9*(n*m) := by
  unfold setupWork
  have hm : 1 ≤ m := vertices.trans_le enough
  have f₁ : n*n ≤ n*m := Nat.mul_le_mul_left _ enough
  have f₂ : 1*n ≤ m*n := Nat.mul_le_mul_right _ hm
  have f₃ : 1*m ≤ n*m := Nat.mul_le_mul_right _ vertices
  simp only [Nat.one_mul] at f₂ f₃
  have f₄ : 1 ≤ n*m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  nlinarith

noncomputable def arity (n : ℕ) (ε : ℝ) : ℕ := ⌈(n : ℝ)^ε⌉₊ + 2

noncomputable def exponentBound (ε : ℝ) : ℕ := ⌈(1 : ℝ)/ε⌉₊

theorem arity_capacity (n : ℕ) (ε : ℝ) (hn : 1 ≤ n) (he : 0 < ε) :
    n ≤ (arity n ε) ^ exponentBound ε := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hεk : 1 ≤ ε * (exponentBound ε : ℝ) := by
    have q := Nat.le_ceil ((1 : ℝ)/ε)
    rwa [div_le_iff₀ he, mul_comm] at q
  have ge : (n : ℝ)^ε ≤ arity n ε := by
    unfold arity
    rw [Nat.cast_add]
    linarith [Nat.le_ceil ((n : ℝ)^ε)]
  have monotone := Real.rpow_le_rpow_of_exponent_le hnr hεk
  rw [Real.rpow_one, Real.rpow_mul (by positivity), Real.rpow_natCast] at monotone
  have final := monotone.trans (pow_le_pow_left₀ (by positivity) ge (exponentBound ε))
  exact_mod_cast final

theorem arity_size (n : ℕ) (ε : ℝ) (hn : 1 ≤ n) (he : 0 < ε) :
    (n : ℝ)^ε ≤ arity n ε ∧ (arity n ε : ℝ) ≤ 4*((n : ℝ)^ε) := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : 1 ≤ (n : ℝ)^ε := Real.one_le_rpow hnr he.le
  unfold arity
  rw [Nat.cast_add]
  constructor
  · have q := Nat.le_ceil ((n : ℝ)^ε)
    linarith
  · have q := Nat.ceil_lt_add_one (a := (n : ℝ)^ε) (by positivity)
    norm_num at q ⊢
    linarith

theorem arity_height (n : ℕ) (ε : ℝ) (hn : 1 ≤ n) (he : 0 < ε) :
    levels (arity n ε) n ≤ exponentBound ε + 1 :=
  levels_bound _ _ _ (by unfold arity; omega) (arity_capacity n ε hn he)

noncomputable def singleFactor (ε c : ℝ) : ℝ := ((exponentBound ε : ℝ)+1)*(5/c+2)

/-- The lower half of ε-density suffices. For fixed ε and density
constant c, the displayed multiplier is independent of the graph size. -/
theorem epsilon_dense_single (n m : ℕ) (ε c : ℝ) (hn : 1 ≤ n)
    (he : 0 < ε) (hc : 0 < c) (dense : c*(n : ℝ)*(n : ℝ)^ε ≤ m) :
    (singleWork n m (arity n ε) : ℝ) ≤ singleFactor ε c * m := by
  let d := arity n ε
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have np : 1 ≤ (n : ℝ)^ε := Real.one_le_rpow hnr he.le
  have p := (arity_size n ε hn he).2
  have hd : (n : ℝ)*(d : ℝ) ≤ 4*(n : ℝ)*(n : ℝ)^ε := by
    nlinarith [mul_le_mul_of_nonneg_left p (show (0 : ℝ) ≤ n by positivity)]
  have hm : c*(n : ℝ) ≤ m := by
    have step := mul_le_mul_of_nonneg_left np (show 0 ≤ c*(n : ℝ) by positivity)
    nlinarith
  have coeff : (n : ℝ) + n*(d : ℝ) ≤ 5/c * m := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    have mult : c*((n : ℝ)*(d : ℝ)) ≤ c*(4*(n : ℝ)*(n : ℝ)^ε) :=
      mul_le_mul_of_nonneg_left hd hc.le
    nlinarith
  have dep : (levels d n : ℝ) ≤ (exponentBound ε : ℝ)+1 := by
    exact_mod_cast arity_height n ε hn he
  unfold singleWork singleFactor
  push_cast
  change (levels d n : ℝ) * (n+n*(d : ℝ)+2*m) ≤ _
  calc
    _ ≤ ((exponentBound ε : ℝ)+1)*(n+n*(d : ℝ)+2*m) :=
      mul_le_mul_of_nonneg_right dep (by positivity)
    _ ≤ ((exponentBound ε : ℝ)+1)*(5/c * m+2*m) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

theorem epsilon_dense_all (n m : ℕ) (ε c : ℝ) (hn : 1 ≤ n)
    (he : 0 < ε) (hc : 0 < c) (dense : c*(n : ℝ)*(n : ℝ)^ε ≤ m) :
    (allWork n m (arity n ε) : ℝ) ≤ singleFactor ε c * (n*m) := by
  have q := mul_le_mul_of_nonneg_left (epsilon_dense_single n m ε c hn he hc dense)
    (show (0 : ℝ) ≤ n by positivity)
  unfold allWork
  push_cast
  nlinarith

theorem epsilon_dense_johnson (n m : ℕ) (ε c : ℝ) (hn : 1 ≤ n) (sparse : n ≤ m)
    (he : 0 < ε) (hc : 0 < c) (dense : c*(n : ℝ)*(n : ℝ)^ε ≤ m) :
    (johnsonWork n m (arity n ε) : ℝ) ≤ (9+singleFactor ε c) * (n*m) := by
  have q : (setupWork n m : ℝ) ≤ 9*((n : ℝ)*m) := by exact_mod_cast setup_bound n m hn sparse
  have r := epsilon_dense_all n m ε c hn he hc dense
  unfold johnsonWork
  push_cast
  nlinarith

end CLRS.AllPairs.Dense
