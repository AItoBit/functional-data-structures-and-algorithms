import DynamicProgramming.Rod

namespace CLRS.DynamicProgramming.Rod

/-- On a cache miss the first trial cuts length one, recursively filling
the immediate smaller subproblem. All later trials then hit the cache. -/
def memoAt (p : ℕ → ℤ) : ℕ → Array Row → Array Row
  | 0, a => a
  | n+1, a =>
    if n+1 < a.size then a else
      let smaller := memoAt p n a
      smaller.push (choose p n smaller)

theorem memo_cache (p : ℕ → ℤ) (n k : ℕ) :
    memoAt p n (table p k) = table p (max n k) := by
  induction n with
  | zero => simp [memoAt]
  | succ n ih =>
    rw [memoAt, table_size]
    by_cases h : n+1 < k+1
    · simp [h, max_eq_right (by omega : n+1 ≤ k)]
    · simp only [if_neg h, ih]
      rw [max_eq_left (by omega : k ≤ n), max_eq_left (by omega : k ≤ n+1)]
      rfl

def memoized (p : ℕ → ℤ) (n : ℕ) := get (memoAt p n (table p 0)) n

theorem memoized_spec (p : ℕ → ℤ) (n : ℕ) : Optimal p n (memoized p n) := by
  simpa [memoized, memo_cache] using solve_spec p n

def feeValue (p : ℕ → ℤ) (c : ℤ) (xs : List ℕ) :=
  value p xs - c * ((xs.length - 1 : ℕ) : ℤ)

theorem adjusted_total (p : ℕ → ℤ) (c : ℤ) (xs : List ℕ) :
    value (fun i => p i - c) xs = value p xs - c * (xs.length : ℤ) := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    simp only [value, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at *
    rw [ih]
    ring

theorem adjusted_value (p : ℕ → ℤ) (c : ℤ) (xs : List ℕ) (h : xs ≠ []) :
    feeValue p c xs = value (fun i => p i - c) xs + c := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    rw [adjusted_total, feeValue]
    simp
    ring

def withFee (p : ℕ → ℤ) (c : ℤ) (n : ℕ) : Row :=
  let r := solve (fun i => p i - c) n
  {r with revenue := if n=0 then 0 else r.revenue+c}

theorem feasible_ne_nil {xs : List ℕ} {n : ℕ} (h : Feasible n xs) (pos : n ≠ 0) : xs ≠ [] := by
  intro e
  subst e
  exact pos h.1.symm

theorem withFee_spec (p : ℕ → ℤ) (c : ℤ) (n : ℕ) :
    Feasible n (withFee p c n).cuts ∧
      (withFee p c n).revenue = feeValue p c (withFee p c n).cuts ∧
      ∀ xs, Feasible n xs → feeValue p c xs ≤ (withFee p c n).revenue := by
  cases n with
  | zero =>
    change Feasible 0 [] ∧ (0 : ℤ) = feeValue p c [] ∧ ∀ xs, Feasible 0 xs → feeValue p c xs ≤ 0
    refine ⟨by simp [Feasible], by simp [feeValue, value], ?_⟩
    intro xs h
    cases xs with
    | nil => simp [feeValue, value]
    | cons x xs =>
      have hx := h.2 x (by simp)
      have hs := h.1
      simp at hs
      omega
  | succ n =>
    obtain ⟨h, r, upper⟩ := solve_spec (fun i => p i-c) (n+1)
    have e : n+1 ≠ 0 := by omega
    refine ⟨h, ?_, ?_⟩
    · rw [withFee, if_neg e, r, adjusted_value p c _ (feasible_ne_nil h e)]
    · intro xs hx
      rw [adjusted_value p c xs (feasible_ne_nil hx e), withFee, if_neg e]
      exact add_le_add_right (upper _ hx) _

/-- Select a piece of maximum density by cross multiplying positive lengths. -/
def densePiece (p : ℕ → ℤ) (n : ℕ) : ℕ :=
  (List.range' 1 n).foldl (fun j i => if p i*j > p j*i then i else j) 1

def greedy (p : ℕ → ℤ) : ℕ → ℕ → List ℕ
  | 0, _ | _, 0 => []
  | f+1, n+1 => let x := densePiece p (n+1); x :: greedy p f (n+1-x)

theorem density_counterexample :
    greedy samplePrice 4 4 = [3,1] ∧
      value samplePrice (greedy samplePrice 4 4) < (solve samplePrice 4).revenue := by decide

def limitedPrice (i : ℕ) : ℤ := if i=2 then 5 else if i=1 then 1 else 0
def limit (i : ℕ) : ℕ := if i=2 then 1 else 4

def Limited (n : ℕ) (xs : List ℕ) := Feasible n xs ∧ ∀ i, xs.count i ≤ limit i

theorem limited_price_bound (xs : List ℕ) :
    value limitedPrice xs ≤ (xs.sum : ℤ) + 3*(xs.count 2 : ℤ) := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    simp only [value, List.map_cons, List.sum_cons, Nat.cast_add, List.count_cons] at *
    by_cases h2 : x = 2
    · subst x
      simp [limitedPrice] at *
      omega
    · by_cases h1 : x=1
      · subst x
        simp [limitedPrice] at *
        omega
      · simp [limitedPrice, h2, h1] at *
        omega

theorem limited_best (xs : List ℕ) (h : Limited 4 xs) : value limitedPrice xs ≤ 7 := by
  have hc := h.2 2
  have hs := h.1.1
  have hv := limited_price_bound xs
  simp [limit] at hc
  omega

/-- The suffix of the constrained optimum is not an optimum for the
length-two subproblem with the original inventory. -/
theorem limited_substructure :
    Limited 4 [2,1,1] ∧ value limitedPrice [2,1,1] = 7 ∧
    Limited 2 [2] ∧ value limitedPrice [1,1] < value limitedPrice [2] ∧
    ¬ Limited 4 [2,2] := by
  refine ⟨⟨by simp [Feasible], ?_⟩, by decide, ⟨by simp [Feasible], ?_⟩, by decide, ?_⟩
  · intro i
    by_cases h : i=2
    · subst i; decide
    · have b := (List.count_le_length : ([2,1,1] : List ℕ).count i ≤ 3)
      simp only [List.length_cons, List.length_nil] at b
      simp [limit, h]
      omega
  · intro i
    by_cases h : i=2
    · subst i; decide
    · have b := (List.count_le_length : ([2] : List ℕ).count i ≤ 1)
      simp only [List.length_cons, List.length_nil] at b
      simp [limit, h]
      omega
  · intro h
    have bad : ¬ ([2,2] : List ℕ).count 2 ≤ limit 2 := by decide
    exact bad (h.2 2)

def fibPair : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | n+1 => let (a,b) := fibPair n; (b,a+b)

theorem fibPair_spec (n : ℕ) : fibPair n = (Nat.fib n, Nat.fib (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fibPair, ih, Nat.fib_add_two]

def fibVertices (n : ℕ) := List.range (n+1)
def fibEdges (n : ℕ) :=
  (List.range (n-1)).flatMap (fun i => [(i+2,i),(i+2,i+1)])

theorem fib_graph_counts (n : ℕ) :
    (fibVertices n).length = n+1 ∧ (fibEdges n).length = 2*(n-1) := by
  simp [fibVertices,fibEdges,List.length_flatMap, List.map_const, List.sum_replicate, Nat.mul_comm]

end CLRS.DynamicProgramming.Rod
