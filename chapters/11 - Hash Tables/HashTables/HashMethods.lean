import Mathlib.Data.Real.GoldenRatio
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Division and multiplication hashes, including exact chapter examples. -/
namespace CLRS.HashTables.Methods

def division (m k : ℕ) := k % m

theorem division_range {m : ℕ} (hm : 0 < m) (k : ℕ) : division m k < m :=
  Nat.mod_lt _ hm

example : division 12 100 = 4 := by decide

/-- Radix accumulation. In the proof specification the accumulator can grow
without a word bound. -/
def value (radix : ℕ) (digits : List ℕ) : ℕ :=
  digits.foldl (fun acc digit => acc * radix + digit) 0

/-- Division hashing with a single bounded accumulator. Each iteration
reduces the product and next digit modulo the table size. -/
def divisionDigits (radix m : ℕ) (digits : List ℕ) : ℕ :=
  digits.foldl (fun acc digit => (acc * radix + digit) % m) 0

theorem divisionDigits_fold (radix m : ℕ) (digits : List ℕ) (acc : ℕ) :
    digits.foldl (fun acc digit => (acc * radix + digit) % m) (acc % m) =
      (digits.foldl (fun acc digit => acc * radix + digit) acc) % m := by
  induction digits generalizing acc with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.foldl_cons]
    have eq : ((acc % m) * radix + d) % m = (acc * radix + d) % m := by
      conv_lhs => rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
      rw [← Nat.mul_mod, ← Nat.add_mod]
    rw [eq, ih]

theorem divisionDigits_correct (radix m : ℕ) (digits : List ℕ) :
    divisionDigits radix m digits = division m (value radix digits) := by
  simpa [divisionDigits, division, value] using divisionDigits_fold radix m digits 0

/-- A 39-bit temporary suffices for radix-128 digits and a 32-bit modulus.
The reduced accumulator fits in one 32-bit word. -/
theorem radix128_word_bound {m acc digit : ℕ} (hm : m ≤ 2^32) (ha : acc < m)
    (hd : digit < 128) :
    acc * 128 + digit < 2^39 ∧ (acc * 128 + digit) % m < 2^32 := by
  constructor
  · omega
  · exact (Nat.mod_lt _ (by omega)).trans_le hm

theorem digit_sum_step (m : ℕ) (digits : List ℕ) (acc : ℕ) :
    digits.foldl (fun acc digit => (acc * (m + 1) + digit) % m) (acc % m) =
      (acc + digits.sum) % m := by
  induction digits generalizing acc with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldl_cons, List.sum_cons]
    have eq : ((acc % m) * (m + 1) + d) % m = (acc + d) % m := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add]
      rw [Nat.mod_mod, Nat.mod_add_mod]
    rw [eq, ih, Nat.add_assoc]

/-- Radix equal to the modulus plus one loses character order. -/
theorem division_permuted {m : ℕ} {xs ys : List ℕ} (h : xs.Perm ys) :
    divisionDigits (m + 1) m xs = divisionDigits (m + 1) m ys := by
  have h2 := digit_sum_step m ys 0
  rw [← h.sum_eq] at h2
  simpa [divisionDigits] using
    (digit_sum_step m xs 0).trans h2.symm

theorem division_mersenne {p : ℕ} {xs ys : List ℕ} (h : xs.Perm ys) :
    divisionDigits (2^p) (2^p - 1) xs = divisionDigits (2^p) (2^p - 1) ys := by
  have hp : (0 : ℕ) < 2^p := Nat.two_pow_pos _
  have eq : 2^p - 1 + 1 = 2^p := by omega
  simpa [eq] using (division_permuted (m := 2^p - 1) h)

/-- Filter candidates using the cached hash and compare the full keys only
on a hash match. The cost records full-key equality checks. -/
def cachedSearch [DecidableEq α] [DecidableEq β] (h : α → β) (k : α) :
    List α → Bool × ℕ
  | [] => (false, 0)
  | x :: xs =>
    if h x = h k then
      if x = k then (true, 1)
      else let r := cachedSearch h k xs; (r.1, r.2 + 1)
    else cachedSearch h k xs

theorem cachedSearch_correct [DecidableEq α] [DecidableEq β] (h : α → β) (k : α)
    (xs : List α) : (cachedSearch h k xs).1 = true ↔ k ∈ xs := by
  induction xs with
  | nil => simp [cachedSearch]
  | cons x xs ih =>
    by_cases hk : x = k
    · simp [cachedSearch, hk]
    · by_cases hh : h x = h k <;> simp [cachedSearch, hh, hk, ih, Ne.symm hk]

theorem cachedSearch_cost [DecidableEq α] [DecidableEq β] (h : α → β) (k : α)
    (xs : List α) :
    (cachedSearch h k xs).2 ≤ (xs.filter fun x => decide (h x = h k)).length := by
  induction xs with
  | nil => simp [cachedSearch]
  | cons x xs ih =>
    by_cases hh : h x = h k
    · by_cases hk : x = k
      · simp [cachedSearch, hh, hk]
      · simpa [cachedSearch, hh, hk] using ih
    · simpa [cachedSearch, hh] using ih

/-- The executable variant consumes cached key-hash pairs and takes
the query hash as an argument so that it is computed only once. -/
def scanCache [DecidableEq α] [DecidableEq β] (k : α) (queryHash : β) :
    List (α × β) → Bool × ℕ
  | [] => (false, 0)
  | (x, cached) :: rest =>
    if cached = queryHash then
      if x = k then (true, 1)
      else let r := scanCache k queryHash rest; (r.1, r.2 + 1)
    else scanCache k queryHash rest

theorem scanCache_eq [DecidableEq α] [DecidableEq β] (h : α → β) (k : α)
    (xs : List (α × β)) (valid : ∀ x ∈ xs, x.2 = h x.1) :
    scanCache k (h k) xs = cachedSearch h k (xs.map Prod.fst) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨key, hash⟩ := x
    have hh := valid (key, hash) List.mem_cons_self
    change hash = h key at hh
    have ht := ih (fun y hy => valid y (List.mem_cons_of_mem _ hy))
    simp only [scanCache, List.map_cons, cachedSearch, hh, ht]

theorem scanCache_correct [DecidableEq α] [DecidableEq β] (h : α → β) (k : α)
    (xs : List (α × β)) (valid : ∀ x ∈ xs, x.2 = h x.1) :
    (scanCache k (h k) xs).1 = true ↔ k ∈ xs.map Prod.fst := by
  rw [scanCache_eq h k xs valid, cachedSearch_correct]

theorem scanCache_cost [DecidableEq α] [DecidableEq β] (h : α → β) (k : α)
    (xs : List (α × β)) (valid : ∀ x ∈ xs, x.2 = h x.1) :
    (scanCache k (h k) xs).2 ≤ ((xs.map Prod.fst).filter fun x => decide (h x = h k)).length := by
  rw [scanCache_eq h k xs valid]
  exact cachedSearch_cost h k (xs.map Prod.fst)

/-- Scaling a unit-interval key divides the unit interval into equal-length
half-open buckets. -/
theorem equal_width_buckets {m : ℕ} (hm : 0 < m) (key : ℝ) (i : ℤ) :
    ⌊(m : ℝ) * key⌋ = i ↔ (i : ℝ) / m ≤ key ∧ key < ((i : ℝ) + 1) / m := by
  have pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [Int.floor_eq_iff, div_le_iff₀ pos, lt_div_iff₀ pos, mul_comm key]

noncomputable def multiplication (m k : ℕ) (a : ℝ) : ℤ :=
  ⌊(m : ℝ) * Int.fract ((k : ℝ) * a)⌋

theorem multiplication_range {m : ℕ} (hm : 0 < m) (k : ℕ) (a : ℝ) :
    0 ≤ multiplication m k a ∧ multiplication m k a < (m : ℤ) := by
  constructor
  · apply Int.floor_nonneg.mpr
    exact mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)
  · apply Int.floor_lt.mpr
    rw [Int.cast_natCast]
    exact mul_lt_of_lt_one_right (Nat.cast_pos.mpr hm) (Int.fract_lt_one _)

/-- Low product word followed by extraction of its highest `p` bits. -/
def wordMultiplication (w p k s : ℕ) : ℕ := (k * s % 2^w) / 2^(w - p)

theorem wordMultiplication_correct {w p : ℕ} (h : p ≤ w) (k s : ℕ) :
    multiplication (2^p) k ((s : ℝ) / (2^w : ℝ)) = (wordMultiplication w p k s : ℤ) := by
  unfold multiplication wordMultiplication
  rw [← mul_div_assoc]
  have frac : Int.fract ((k : ℝ) * s / 2^w) =
      ((k * s % 2^w : ℕ) : ℝ) / 2^w := by
    exact_mod_cast (Int.fract_div_natCast_eq_div_natCast_mod (k := ℝ)
      (m := k * s) (n := 2^w))
  rw [frac]
  have poweq : (2 : ℝ)^w = (2 : ℝ)^p * (2 : ℝ)^(w-p) := by
    rw [← pow_add, Nat.add_sub_of_le h]
  rw [Nat.cast_pow, Nat.cast_ofNat, poweq]
  have eq : (2:ℝ)^p * (((k * s % 2^w : ℕ) : ℝ) / ((2:ℝ)^p * (2:ℝ)^(w-p))) =
      ((k * s % 2^w : ℕ) : ℝ) / (2:ℝ)^(w-p) := by
    field_simp
    ring
  have powcast : ((2^(w-p) : ℕ) : ℝ) = (2:ℝ)^(w-p) := by simp
  rw [eq, ← powcast]
  rw [← Int.natCast_floor_eq_floor (by positivity), Nat.floor_div_eq_div]

theorem wordMultiplication_example : wordMultiplication 32 14 123456 2654435769 = 67 := by
  decide

noncomputable def knuth : ℝ := (Real.sqrt 5 - 1) / 2

theorem knuth_lower : (6180339887 / 10000000000 : ℝ) < knuth := by
  unfold knuth
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hn := Real.sqrt_nonneg (5:ℝ)
  nlinarith [sq_nonneg (Real.sqrt (5:ℝ) - 22360679774 / 10000000000)]

theorem knuth_upper : knuth < (6180339888 / 10000000000 : ℝ) := by
  unfold knuth
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hn := Real.sqrt_nonneg (5:ℝ)
  nlinarith [sq_nonneg (Real.sqrt (5:ℝ) - 22360679776 / 10000000000)]

private theorem multiplication_floor (k : ℕ) (a : ℝ) (q r : ℤ)
    (hl : (q : ℝ) + (r : ℝ) / 1000 ≤ (k : ℝ) * a)
    (hu : (k : ℝ) * a < (q : ℝ) + ((r : ℝ) + 1) / 1000)
    (hr₁ : 0 ≤ r) (hr₂ : r < 1000) :
    multiplication 1000 k a = r := by
  have hr₁' : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr₁
  have hr₂' : (r : ℝ) + 1 ≤ 1000 := by
    exact_mod_cast (show r + 1 ≤ 1000 by omega)
  have hq : ⌊(k : ℝ) * a⌋ = q := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  apply Int.floor_eq_iff.mpr
  unfold Int.fract
  rw [hq]
  constructor <;> push_cast <;> linarith

theorem knuth_locations : [61,62,63,64,65].map (fun k => multiplication 1000 k knuth) =
    [700,318,936,554,172] := by
  have lo := knuth_lower
  have hi := knuth_upper
  have h61 := multiplication_floor 61 knuth 37 700 (by norm_num; linarith)
    (by norm_num; linarith) (by decide) (by decide)
  have h62 := multiplication_floor 62 knuth 38 318 (by norm_num; linarith)
    (by norm_num; linarith) (by decide) (by decide)
  have h63 := multiplication_floor 63 knuth 38 936 (by norm_num; linarith)
    (by norm_num; linarith) (by decide) (by decide)
  have h64 := multiplication_floor 64 knuth 39 554 (by norm_num; linarith)
    (by norm_num; linarith) (by decide) (by decide)
  have h65 := multiplication_floor 65 knuth 40 172 (by norm_num; linarith)
    (by norm_num; linarith) (by decide) (by decide)
  simp [h61, h62, h63, h64, h65]

end CLRS.HashTables.Methods
