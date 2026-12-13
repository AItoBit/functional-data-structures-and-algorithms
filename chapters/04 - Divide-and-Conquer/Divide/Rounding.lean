import Divide.Exact

/-! # Recursion trees with rounding, §4.6.2

An expansion at a given depth requires the recurrence to hold at each
preceding level. This proviso matters when the base-case threshold exceeds
one. The all-integer master theorem in Divide.Cases uses shifted bounds
instead, allowing arbitrary finite initial segments.
-/

open Filter Real Asymptotics Finset
noncomputable section
namespace CLRS.Divide.Rounding

variable {a b : ℝ} {T f : ℕ → ℝ} {q : ℕ → ℕ}

/-- The transformation in (4.27) is iterated from the original input. -/
def up (b : ℝ) (n : ℕ) := ⌈(n:ℝ) / b⌉₊
def down (b : ℝ) (n : ℕ) := ⌊(n:ℝ) / b⌋₊
def depth (b : ℝ) (n : ℕ) := ⌊logb b n⌋₊

/-- Equation (4.29), also usable at any intermediate depth. -/
def levels (a : ℝ) (q : ℕ → ℕ) (f : ℕ → ℝ) (n d : ℕ) : ℝ :=
  ∑ j ∈ range d, a ^ j * f (q^[j] n)

/-- Exact form of (4.28) before estimating the cost of the leaves. -/
theorem unroll (n d : ℕ)
    (hr : ∀ j < d, T (q^[j] n) = a * T (q (q^[j] n)) + f (q^[j] n)) :
    T n = a^d * T (q^[d] n) + levels a q f n d := by
  induction d with
  | zero => simp [levels]
  | succ d ih =>
    have h := ih (fun i hi => hr i (by omega))
    rw [hr d (by omega)] at h
    rw [Function.iterate_succ_apply', levels, sum_range_succ, pow_succ]
    unfold levels at h
    linarith

theorem unroll_above (n d N : ℕ) (hr : ∀ m ≥ N, T m = a * T (q m) + f m)
    (h : ∀ j < d, N ≤ q^[j] n) :
    T n = a^d * T (q^[d] n) + levels a q f n d :=
  unroll n d (fun j hj => hr _ (h j hj))

/-- Each rounding error is at most one unit and shrinks by a factor 1/b
at the next step. This works even if the rounding directions are mixed. -/
theorem bounded_error (hb : 1 < b)
    (h : ∀ n, |(q n : ℝ) - n / b| ≤ 1) (n j : ℕ) :
    |(q^[j] n : ℝ) - n / b^j| < b / (b-1) := by
  have hp := zero_lt_one.trans hb
  have he : 1 + b / (b-1) / b = b / (b-1) := by
    have := sub_pos.mpr hb
    field_simp
    ring
  induction j with
  | zero => simp [div_pos hp (sub_pos.mpr hb)]
  | succ j ih =>
    rw [Function.iterate_succ_apply',pow_succ,← div_div]
    calc
      _ = |((q (q^[j] n):ℝ) - (q^[j] n:ℝ) / b) + ((q^[j] n:ℝ) - n/b^j) / b| := by
        congr 1
        ring
      _ ≤ _ := abs_add_le _ _
      _ < 1 + b / (b-1) / b := by
        rw [abs_div, abs_of_pos hp]
        exact add_lt_add_of_le_of_lt (h _) (div_lt_div_of_pos_right ih hp)
      _ = _ := he

/-- The ceiling estimate on page 105, with the lower bound as well. -/
theorem ceil_bounds (hb : 1 < b) (n j : ℕ) :
    n / b^j ≤ ((up b)^[j] n : ℝ) ∧ ((up b)^[j] n : ℝ) < n / b^j + b / (b-1) := by
  have hp := zero_lt_one.trans hb
  constructor
  · induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', pow_succ, ← div_div]
      exact (div_le_div_of_nonneg_right ih hp.le).trans (Nat.le_ceil _)
  · have hs : ∀ m, |(up b m:ℝ) - m/b| ≤ 1 := by
      intro m
      unfold up
      rw [abs_le]
      constructor <;> linarith [Nat.le_ceil ((m:ℝ)/b),
        Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)/b)]
    linarith [(abs_lt.mp (bounded_error hb hs n j)).2]

theorem floor_bounds (hb : 1 < b) (n j : ℕ) :
    n / b^j - b / (b-1) < ((down b)^[j] n : ℝ) ∧ ((down b)^[j] n : ℝ) ≤ n / b^j := by
  have hp := zero_lt_one.trans hb
  constructor
  · have hs : ∀ m, |(down b m:ℝ) - m/b| ≤ 1 := by
      intro m
      unfold down
      rw [abs_le]
      constructor <;> linarith [Nat.floor_le (by positivity : 0 ≤ (m:ℝ)/b),
        Nat.lt_floor_add_one ((m:ℝ)/b)]
    linarith [(abs_lt.mp (bounded_error hb hs n j)).1]
  · induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', pow_succ, ← div_div]
      exact (Nat.floor_le (by positivity : 0 ≤ ((down b)^[j] n : ℝ) / b)).trans
        (div_le_div_of_nonneg_right ih hp.le)

theorem depth_bounds (hb : 1 < b) {n : ℕ} (hn : 0 < n) :
    b ^ depth b n ≤ (n:ℝ) ∧ (n:ℝ) < b ^ (depth b n + 1) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hn'
  constructor
  · rw [← rpow_natCast, ← le_logb_iff_rpow_le hb hp]
    exact Nat.floor_le (logb_nonneg hb hn')
  · rw [← rpow_natCast, ← logb_lt_iff_lt_rpow hb hp, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _

theorem bounded_leaf (hb : 1 < b) {n : ℕ} (hn : 0 < n) :
    1 ≤ ((up b)^[depth b n] n : ℝ) ∧ ((up b)^[depth b n] n : ℝ) < b + b / (b-1) := by
  have hp := zero_lt_one.trans hb
  obtain ⟨hl,hu⟩ := ceil_bounds hb n (depth b n)
  obtain ⟨h₁,h₂⟩ := depth_bounds hb hn
  rw [pow_succ'] at h₂
  exact ⟨((one_le_div (pow_pos hp _)).mpr h₁).trans hl,
    hu.trans (add_lt_add_right ((div_lt_iff₀ (pow_pos hp _)).mpr h₂) _)⟩

/-- Omit k levels at the bottom to accommodate larger base cases. The
subproblem at the cut has size in a fixed bounded interval. -/
theorem cutoff_bounds (hb : 1 < b) {n k : ℕ} (hn : 0 < n) (hk : k ≤ depth b n) :
    b^k ≤ ((up b)^[depth b n - k] n : ℝ) ∧
    ((up b)^[depth b n - k] n : ℝ) < b^(k+1) + b / (b-1) := by
  have hp := zero_lt_one.trans hb
  obtain ⟨hl,hu⟩ := ceil_bounds hb n (depth b n - k)
  obtain ⟨h₁,h₂⟩ := depth_bounds hb hn
  constructor
  · apply le_trans _ hl
    rwa [le_div_iff₀ (pow_pos hp _), ← pow_add, Nat.add_sub_of_le hk]
  · apply hu.trans
    apply add_lt_add_right
    rwa [div_lt_iff₀ (pow_pos hp _), ← pow_add, show k+1+(depth b n-k) = depth b n+1 by omega]

/-- At the same cut the number of leaves is within a factor a^(k+1)
of n raised to the critical exponent. -/
theorem cutoff_leaves (ha : 1 ≤ a) (hb : 1 < b) {n k : ℕ}
    (hn : 0 < n) (hk : k ≤ depth b n) :
    a ^ (depth b n - k) ≤ (n:ℝ) ^ logb b a ∧
    (n:ℝ) ^ logb b a ≤ a^(k+1) * a^(depth b n-k) := by
  obtain ⟨h₁,h₂⟩ := depth_bounds hb hn
  have hp := logb_nonneg hb ha
  have hb' := zero_lt_one.trans hb
  constructor
  · apply le_trans (pow_le_pow_right₀ ha (Nat.sub_le (depth b n) k))
    rw [← Exact.leaf_power ha hb]
    exact Real.rpow_le_rpow (by positivity) h₁ hp
  · rw [← pow_add, show k+1+(depth b n-k) = depth b n+1 by omega, ← Exact.leaf_power ha hb]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) h₂.le hp

/-- Equations (4.28)–(4.29) with a fixed number of bottom levels removed
if necessary. The recurrence and strict cost positivity need only hold
at sizes ≥ b^k. For k=0 this is the height on page 105. -/
theorem ceil_expansion (ha : 1 ≤ a) (hb : 1 < b) (k : ℕ)
    (ht : ∀ i : ℕ, b^k ≤ (i:ℝ) → 0 < T i)
    (hr : ∀ i : ℕ, b^k ≤ (i:ℝ) → T i = a * T (up b i) + f i) :
    ∃ L : ℕ → ℝ, (L =Θ[atTop] (fun n : ℕ => (n:ℝ) ^ logb b a)) ∧
      ∀ n : ℕ, T n = L n + levels a (up b) f n (depth b n-k) := by
  let d (n : ℕ) := depth b n - k
  let child (n : ℕ) := (up b)^[d n] n
  let M := ⌈b^(k+1) + b / (b-1)⌉₊
  obtain ⟨B,hB⟩ := ((Set.finite_Iic M).image T).bddAbove
  obtain ⟨C,hC⟩ := ((Set.finite_Iic M).image (fun i => (T i)⁻¹)).bddAbove
  have ha' := zero_lt_one.trans_le ha
  have hb' := zero_lt_one.trans hb
  have he : ∀ᶠ n : ℕ in atTop, 0 < n ∧ k ≤ depth b n := by
    filter_upwards [eventually_gt_atTop 0,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (b^k)] with n hn hn'
    refine ⟨hn, Nat.le_floor ?_⟩
    rwa [le_logb_iff_rpow_le hb (by positivity),rpow_natCast]
  have bounds : ∀ᶠ n : ℕ in atTop,
      0 < T (child n) ∧ T (child n) ≤ B ∧ (T (child n))⁻¹ ≤ C ∧
      a ^ d n ≤ (n:ℝ) ^ logb b a ∧ (n:ℝ) ^ logb b a ≤ a^(k+1) * a^d n := by
    filter_upwards [he] with n hn
    obtain ⟨hl,hu⟩ := cutoff_bounds hb hn.1 hn.2
    have hm : child n ∈ Set.Iic M := Nat.cast_le (α := ℝ) |>.mp (hu.le.trans (Nat.le_ceil _))
    exact ⟨ht _ hl,hB (Set.mem_image_of_mem T hm), hC (Set.mem_image_of_mem _ hm),
      cutoff_leaves ha hb hn.1 hn.2⟩
  refine ⟨fun n => a^d n * T (child n), ⟨?_,?_⟩, ?_⟩
  · apply IsBigO.of_bound B
    filter_upwards [bounds] with n hn
    rw [Real.norm_of_nonneg (mul_pos (pow_pos ha' _) hn.1).le,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),mul_comm]
    exact mul_le_mul hn.2.1 hn.2.2.2.1 (by positivity) (hn.1.le.trans hn.2.1)
  · apply IsBigO.of_bound (a^(k+1)*C)
    filter_upwards [bounds] with n hn
    rw [Real.norm_of_nonneg (mul_pos (pow_pos ha' _) hn.1).le,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    apply hn.2.2.2.2.trans
    have hl : 1 ≤ C * T (child n) := by rw [← div_le_iff₀ hn.1, one_div]; exact hn.2.2.1
    calc
      _ ≤ (a ^ (k+1) * a ^ d n) * (C * T (child n)) :=
        le_mul_of_one_le_right (by positivity) hl
      _ = _ := by ring
  · intro n
    apply unroll
    intro j hj
    unfold d at hj
    apply hr
    apply le_trans _ (ceil_bounds hb n j).1
    rw [le_div_iff₀ (pow_pos hb' _),← pow_add]
    have hn : 0 < n := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h] at hj
      simp [depth,logb] at hj
    exact (pow_le_pow_right₀ hb.le (by omega : k+j ≤ depth b n)).trans (depth_bounds hb hn).1

end CLRS.Divide.Rounding
