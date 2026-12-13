import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.List.Nodup

/-!
Input/output specifications for the introductory examples in §1.1.
The enumeration counts measure positional choices, so lists with repeated
values can give repeated candidates.
-/

namespace CLRS.Role

universe u v
variable {α : Type u}

/-! ### Shortest paths and traveling salesperson (Exercise 1.1-4) -/

/-- A missing edge is represented by `none`. -/
abbrev EdgeCosts (α : Type u) := α → α → Option Nat

/-- An empty sequence or a singleton traverses no edges. The endpoint
conditions in `PathWithCost` rule out the empty sequence. -/
def routeCost (w : EdgeCosts α) : List α → Option Nat
  | [] => some 0
  | [_] => some 0
  | a :: b :: xs => do
    let edge ← w a b
    let rest ← routeCost w (b :: xs)
    pure (edge + rest)

def PathWithCost (w : EdgeCosts α) (start finish : α) (route : List α) (cost : Nat) : Prop :=
  route.head? = some start ∧ route.getLast? = some finish ∧ routeCost w route = some cost

def IsShortestPath (w : EdgeCosts α) (start finish : α) (route : List α) (cost : Nat) : Prop :=
  PathWithCost w start finish route cost ∧
    ∀ other otherCost, PathWithCost w start finish other otherCost → cost ≤ otherCost

def tourRoute (depot : α) (order : List α) : List α := depot :: (order ++ [depot])

/-- The city list contains the depot and every required destination exactly once.
The actual itinerary returns to the depot after visiting its other cities. -/
def IsTour (w : EdgeCosts α) (cities : List α) (depot : α) (order : List α) (cost : Nat) : Prop :=
  cities.Nodup ∧ (depot :: order).Perm cities ∧ routeCost w (tourRoute depot order) = some cost

def IsOptimalTour
    (w : EdgeCosts α) (cities : List α) (depot : α) (order : List α) (cost : Nat) : Prop :=
  IsTour w cities depot order cost ∧
    ∀ other otherCost, IsTour w cities depot other otherCost → cost ≤ otherCost

theorem tour_is_closed_path {w : EdgeCosts α} {cities : List α} {depot : α}
    {order : List α} {cost : Nat} (h : IsTour w cities depot order cost) :
    PathWithCost w depot depot (tourRoute depot order) cost := by
  refine ⟨rfl, ?_, h.2.2⟩
  exact List.getLast?_concat (l := depot :: order) (a := depot)

def unitEdges : EdgeCosts α := fun _ _ => some 1

theorem unit_routeCost (route : List α) :
    routeCost unitEdges route = some (route.length - 1) := by
  induction route with
  | nil => rfl
  | cons a route ih =>
    cases route with
    | nil => rfl
    | cons b tail =>
      rw [routeCost, ih]
      change some (1 + ((b :: tail).length - 1)) = some ((a :: b :: tail).length - 1)
      simp [Nat.add_comm]

/-- The zero-edge loop is shortest from the depot to itself. Visiting every
city and returning has positive cost, even in a unit-cost network. -/
theorem shortest_closed_path_and_tour_differ :
    IsShortestPath unitEdges (0 : Nat) 0 [0] 0 ∧
    IsOptimalTour unitEdges [0, 1, 2] 0 [1, 2] 3 := by
  constructor
  · exact ⟨⟨rfl, rfl, rfl⟩, fun _ _ _ => Nat.zero_le _⟩
  · constructor
    · exact ⟨by decide, List.Perm.refl _, rfl⟩
    · intro other otherCost ht
      have hl := ht.2.1.length_eq
      have hc := ht.2.2
      rw [unit_routeCost] at hc
      have hc' := Option.some.inj hc
      simp only [tourRoute, List.length_cons, List.length_append, List.length_singleton] at hl hc'
      omega

/-! ### Longest common subsequences and enumeration counts -/

def IsLongestCommonSubsequence (xs ys zs : List α) : Prop :=
  zs.Sublist xs ∧ zs.Sublist ys ∧
    ∀ candidate : List α, candidate.Sublist xs → candidate.Sublist ys → candidate.length ≤ zs.length

/-- Each positional choice of a subsequence appears once, including choices
that have equal values when the source list has repeated elements. -/
def subsequenceChoices : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
    let choices := subsequenceChoices xs
    choices ++ choices.map (List.cons x)

theorem mem_subsequenceChoices {xs zs : List α} :
    zs ∈ subsequenceChoices xs ↔ zs.Sublist xs := by
  induction xs generalizing zs with
  | nil =>
    simp [subsequenceChoices]
  | cons x xs ih =>
    constructor
    · intro hz
      simp only [subsequenceChoices, List.mem_append, List.mem_map] at hz
      rcases hz with h | ⟨tail, ht, rfl⟩
      · exact List.Sublist.cons x (ih.mp h)
      · exact List.Sublist.cons₂ x (ih.mp ht)
    · intro hs
      simp only [subsequenceChoices, List.mem_append, List.mem_map]
      cases hs with
      | cons _ h => exact Or.inl (ih.mpr h)
      | cons₂ _ h => exact Or.inr ⟨_, ih.mpr h, rfl⟩

theorem subsequenceChoices_count (xs : List α) :
    (subsequenceChoices xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [subsequenceChoices, List.length_append, List.length_map, List.length_cons, ih,
      Nat.pow_succ]
    omega

theorem subsequence_pairs_count (xs ys : List α) :
    ((subsequenceChoices xs).flatMap (fun x => (subsequenceChoices ys).map (fun y => (x, y)))).length =
      (2 ^ xs.length) * (2 ^ ys.length) := by
  have count (as bs : List (List α)) :
      (as.flatMap (fun x => bs.map (fun y => (x, y)))).length = as.length * bs.length := by
    induction as with
    | nil => simp
    | cons a as ih =>
      simp [List.flatMap_cons, ih, Nat.add_mul, Nat.add_comm]
  rw [count, subsequenceChoices_count, subsequenceChoices_count]

/-! ### Dependency order and candidate permutations -/

def AppearsBefore (a b : α) (order : List α) : Prop :=
  ∃ pre middle post, order = pre ++ a :: (middle ++ b :: post)

def IsTopologicalOrder
    (dependsOn : α → α → Prop) (vertices order : List α) : Prop :=
  vertices.Nodup ∧ order.Perm vertices ∧
    ∀ prereq part, prereq ∈ vertices → part ∈ vertices → dependsOn part prereq →
      AppearsBefore prereq part order

private def insertionPositions (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertionPositions x ys).map (List.cons y)

private theorem insertionPositions_count (x : α) (xs : List α) :
    (insertionPositions x xs).length = xs.length + 1 := by
  induction xs <;> simp [insertionPositions, *]

private theorem insertionPositions_perm {x : α} {xs ys : List α}
    (h : ys ∈ insertionPositions x xs) : ys.Perm (x :: xs) := by
  induction xs generalizing ys with
  | nil =>
    simp [insertionPositions] at h
    subst ys
    exact List.Perm.refl _
  | cons a as ih =>
    simp only [insertionPositions, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨bs, hb, rfl⟩
    · exact List.Perm.refl _
    · exact ((ih hb).cons a).trans (List.Perm.swap x a as)

private theorem append_insert_mem (x : α) (pre post : List α) :
    pre ++ x :: post ∈ insertionPositions x (pre ++ post) := by
  induction pre with
  | nil =>
    cases post <;> simp [insertionPositions]
  | cons y ys ih =>
    simp only [List.cons_append, insertionPositions, List.mem_cons, List.mem_map]
    exact Or.inr ⟨_, ih, rfl⟩

def permutationChoices : List α → List (List α)
  | [] => [[]]
  | x :: xs => (permutationChoices xs).flatMap (insertionPositions x)

theorem mem_permutationChoices {xs ys : List α} :
    ys ∈ permutationChoices xs ↔ ys.Perm xs := by
  induction xs generalizing ys with
  | nil =>
    simp [permutationChoices, List.perm_nil]
  | cons x xs ih =>
    constructor
    · intro hm
      obtain ⟨zs, hz, hy⟩ := List.mem_flatMap.mp hm
      exact (insertionPositions_perm hy).trans ((ih.mp hz).cons x)
    · intro hp
      have hm : x ∈ ys := hp.symm.mem_iff.mp (by simp)
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem hm
      have hzs : (pre ++ post).Perm xs :=
        (List.perm_cons x).mp (List.perm_middle.symm.trans hp)
      exact List.mem_flatMap.mpr ⟨pre ++ post, ih.mpr hzs, append_insert_mem x pre post⟩

private theorem length_flatMap_constant {β : Type v} (xs : List α)
    (f : α → List β) (n : Nat) (h : ∀ a ∈ xs, (f a).length = n) :
    (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have hy := h y (by simp)
    have hys := ih (fun z hz => h z (by simp [hz]))
    simp [List.flatMap_cons, hy, hys, Nat.add_mul, Nat.add_comm]

theorem permutationChoices_count (xs : List α) :
    (permutationChoices xs).length = Nat.factorial xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [permutationChoices, length_flatMap_constant _ _ (xs.length + 1)]
    · simp [Nat.factorial_succ, ih, Nat.mul_comm]
    · intro ys hy
      rw [insertionPositions_count, (mem_permutationChoices.mp hy).length_eq]

/-- The factorial candidate count eventually exceeds every constant
multiple of an exponential with fixed positive base. -/
theorem factorial_eventually_dominates (base scale : Nat) (hbase : 0 < base) :
    ∃ threshold : Nat, ∀ n ≥ threshold, scale * base ^ n < n.factorial := by
  let m := 2 * base
  refine ⟨m + scale * base ^ m + 1, fun n hn => ?_⟩
  let extra := n - m
  have hn' : m + extra = n := by omega
  have hextra : scale * base ^ m < extra := by omega
  have hpow : scale * base ^ m < 2 ^ extra := hextra.trans (Nat.lt_two_pow_self (n := extra))
  have hpositive : 0 < base ^ extra := Nat.pow_pos hbase
  have hdouble : (2 * base) ^ extra ≤ (m + 1) ^ extra :=
    Nat.pow_le_pow_left (by simp [m]) extra
  calc
    scale * base ^ n = (scale * base ^ m) * base ^ extra := by
      rw [← hn', Nat.pow_add, Nat.mul_assoc]
    _ < 2 ^ extra * base ^ extra := Nat.mul_lt_mul_of_pos_right hpow hpositive
    _ = (2 * base) ^ extra := by rw [Nat.mul_pow]
    _ ≤ (m + 1) ^ extra := hdouble
    _ ≤ m.factorial * (m + 1) ^ extra := by
      have h := Nat.mul_le_mul_right ((m + 1) ^ extra) (Nat.factorial_pos m)
      simpa only [Nat.one_mul] using h
    _ ≤ n.factorial := by
      rw [← hn']
      exact Nat.factorial_mul_pow_le_factorial

theorem topological_order_is_candidate {dependsOn : α → α → Prop} {vertices order : List α}
    (h : IsTopologicalOrder dependsOn vertices order) :
    order ∈ permutationChoices vertices :=
  mem_permutationChoices.mpr h.2.1

/-! ### Convex hull and the discrete Fourier transform -/

abbrev Point2 := ℝ × ℝ

def interpolate (p q : Point2) (t : ℝ) : Point2 :=
  ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2)

/-- Planar convexity via line segments. This definition also covers degenerate
hulls, such as a single point or a collinear set. -/
def SegmentClosed (s : Set Point2) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → interpolate p q t ∈ s

/-- The smallest segment-closed superset, represented as an intersection. -/
def planarConvexHull (points : Set Point2) : Set Point2 :=
  {p | ∀ s : Set Point2, points ⊆ s → SegmentClosed s → p ∈ s}

theorem points_subset_planarConvexHull (points : Set Point2) :
    points ⊆ planarConvexHull points :=
  fun _ hp _ hsub _ => hsub hp

theorem planarConvexHull_minimal {points s : Set Point2}
    (hsub : points ⊆ s) (hclosed : SegmentClosed s) : planarConvexHull points ⊆ s :=
  fun _ hp => hp s hsub hclosed

theorem planarConvexHull_closed (points : Set Point2) :
    SegmentClosed (planarConvexHull points) :=
  fun p hp q hq t ht₀ ht₁ s hsub hc => hc p (hp s hsub hc) q (hq s hsub hc) t ht₀ ht₁

/-- A primitive root for the number of samples. For the forward complex
transform, the usual choice is the negative-exponent root. -/
def IsDFTRoot {R : Type v} [Monoid R] (n : Nat) (ω : R) : Prop :=
  ω ^ n = 1 ∧ ∀ j : Nat, 0 < j → j < n → ω ^ j ≠ 1

/-- The coefficient at frequency `k` is the weighted sum of all samples,
with multiplication by the supplied Fourier root. -/
def dft {R : Type v} [Semiring R] {n : Nat} (ω : R) (samples : Fin n → R)
    (k : Fin n) : R :=
  (List.ofFn (fun j : Fin n => samples j * ω ^ (j.val * k.val))).sum

theorem dft_zero_frequency {R : Type v} [Semiring R] {n : Nat} (ω : R) (samples : Fin n → R)
    (k : Fin n) (hk : k.val = 0) : dft ω samples k = (List.ofFn samples).sum := by
  simp [dft, hk]

/-! ### The transfer principle behind NP-completeness

The following model isolates the complexity consequence used in the chapter.
Polynomial reductions come with a cost bound, an output-size bound, and a
correctness equivalence. The result is conditional on having a polynomial
decider for the target problem.
-/

def PolynomiallyBounded (size quantity : α → Nat) : Prop :=
  ∃ coefficient degree : Nat, ∀ input,
    quantity input ≤ coefficient * (size input + 1) ^ degree

variable {β : Type v}

structure PolyDecision (size : α → Nat) (problem : α → Prop) where
  run : α → Bool
  steps : α → Nat
  correct : ∀ input, run input = true ↔ problem input
  bounded : PolynomiallyBounded size steps

structure PolyReduction
    (inputSize : α → Nat) (outputSize : β → Nat)
    (source : α → Prop) (target : β → Prop) where
  run : α → β
  steps : α → Nat
  correct : ∀ input, source input ↔ target (run input)
  bounded : PolynomiallyBounded inputSize steps
  outputBounded : PolynomiallyBounded inputSize (fun input => outputSize (run input))

theorem polynomiallyBounded_comp_add
    {inputSize : α → Nat} {outputSize : β → Nat} {f : α → β}
    {s : α → Nat} {t : β → Nat}
    (hs : PolynomiallyBounded inputSize s)
    (hf : PolynomiallyBounded inputSize (fun x => outputSize (f x)))
    (ht : PolynomiallyBounded outputSize t) :
    PolynomiallyBounded inputSize (fun x => s x + t (f x)) := by
  obtain ⟨c, b, hs⟩ := hs
  obtain ⟨d, a, hf⟩ := hf
  obtain ⟨e, k, ht⟩ := ht
  refine ⟨c + e * (d + 1) ^ k, b + a * k, fun x => ?_⟩
  let base := inputSize x + 1
  have hpos : 0 < base := Nat.succ_pos _
  have hone : 1 ≤ base ^ a := Nat.pow_pos hpos
  have hf' : outputSize (f x) + 1 ≤ (d + 1) * base ^ a := by
    have hh := Nat.add_le_add (hf x) hone
    simpa only [Nat.add_mul, Nat.one_mul] using hh
  have ht' : t (f x) ≤ (e * (d + 1) ^ k) * base ^ (a * k) := by
    calc
      t (f x) ≤ e * (outputSize (f x) + 1) ^ k := ht (f x)
      _ ≤ e * ((d + 1) * base ^ a) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf' _)
      _ = (e * (d + 1) ^ k) * base ^ (a * k) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
  calc
    s x + t (f x) ≤ c * base ^ b + (e * (d + 1) ^ k) * base ^ (a * k) :=
      Nat.add_le_add (hs x) ht'
    _ ≤ c * base ^ (b + a * k) + (e * (d + 1) ^ k) * base ^ (b + a * k) :=
      Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (by omega)))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (by omega)))
    _ = (c + e * (d + 1) ^ k) * (inputSize x + 1) ^ (b + a * k) := by
      rw [Nat.add_mul]

/-- A polynomial decider for a target transfers to every problem that
polynomially reduces to it. -/
def PolyReduction.pullbackDecision {inputSize : α → Nat} {outputSize : β → Nat}
    {source : α → Prop} {target : β → Prop}
    (reduction : PolyReduction inputSize outputSize source target)
    (decision : PolyDecision outputSize target) : PolyDecision inputSize source where
  run input := decision.run (reduction.run input)
  steps input := reduction.steps input + decision.steps (reduction.run input)
  correct input := (decision.correct (reduction.run input)).trans (reduction.correct input).symm
  bounded := polynomiallyBounded_comp_add reduction.bounded reduction.outputBounded decision.bounded

end CLRS.Role
