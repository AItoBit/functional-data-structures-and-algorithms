import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic

namespace CLRS.BTrees.Bounds

/-- Occupancy projection of a B-tree, retaining each node's key count
and omitting key values and separator constraints. -/
inductive Shape where
  | node (keys : ℕ) (children : List Shape)
  deriving Repr

namespace Shape

def Valid (t : ℕ) (root : Bool) : ℕ → Shape → Prop
  | 0, .node keys children =>
      children = [] ∧ keys ≤ 2*t-1 ∧ (if root then 1 else t-1) ≤ keys
  | h+1, .node keys children =>
      children.length = keys+1 ∧ keys ≤ 2*t-1 ∧
        (if root then 1 else t-1) ≤ keys ∧
        ∀ c ∈ children, Valid t false h c

def count : Shape → ℕ
  | .node keys children => keys + (children.map count).sum
termination_by s => sizeOf s
decreasing_by
  exact Nat.lt_trans (List.sizeOf_lt_of_mem ‹_ ∈ _›) (by simp; omega)

/-- Allow the distinguished empty root of height zero. -/
def ValidRoot (t h : ℕ) (s : Shape) : Prop :=
  (h = 0 ∧ s = .node 0 []) ∨ Valid t true h s

private theorem sum_mul_lower (xs : List α) (f : α → ℕ) (b : ℕ)
    (lo : ∀ x ∈ xs, b ≤ f x) : xs.length*b ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h₁ := lo x (by simp)
    have h₂ := ih (fun y hy => lo y (by simp [hy]))
    simp [Nat.succ_mul]
    omega

private theorem sum_mul_upper (xs : List α) (f : α → ℕ) (b : ℕ)
    (hi : ∀ x ∈ xs, f x ≤ b) : (xs.map f).sum ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h₁ := hi x (by simp)
    have h₂ := ih (fun y hy => hi y (by simp [hy]))
    simp [Nat.succ_mul]
    omega

private theorem scaled_count (keys len sum b : ℕ) (arity : len = keys+1)
    (pos : 1 ≤ b) (s : len * (b-1) ≤ sum) : len*b ≤ keys+sum+1 := by
  have add : b-1+1 = b := by omega
  have eq := congrArg (len * ·) add
  simp [Nat.mul_add] at eq
  omega

private theorem count_scaled (keys len sum b : ℕ) (arity : len = keys+1)
    (pos : 1 ≤ b) (s : sum ≤ len * (b-1)) : keys+sum+1 ≤ len*b := by
  have add : b-1+1 = b := by omega
  have eq := congrArg (len * ·) add
  simp [Nat.mul_add] at eq
  omega

theorem lower (t : ℕ) (ht : 1 ≤ t) (h : ℕ) (s : Shape) (root : Bool)
    (valid : Valid t root h s) :
    (if root then 2*t^h else t^(h+1)) ≤ s.count+1 := by
  induction h generalizing s root with
  | zero =>
    cases s with
    | node keys children =>
      obtain ⟨rfl, _, low⟩ := valid
      cases root <;> simp [count] at low ⊢ <;> omega
  | succ h ih =>
    cases s with
    | node keys children =>
      obtain ⟨arity, _, low, childrenValid⟩ := valid
      have each : ∀ c ∈ children, t^(h+1)-1 ≤ count c := by
        intro c hc
        have := ih c false (childrenValid c hc)
        simp at this
        omega
      have sum := sum_mul_lower children count _ each
      have pos : 1 ≤ t^(h+1) := Nat.one_le_pow _ _ ht
      have enough := scaled_count _ _ _ _ arity pos sum
      have deg : (if root then 2 else t) ≤ children.length := by
        cases root <;> simp at low ⊢ <;> omega
      have mul := Nat.mul_le_mul_right (t^(h+1)) deg
      rw [count]
      cases root with
      | false =>
        simp only [Bool.false_eq_true, if_false] at mul ⊢
        rw [Nat.pow_succ t (h+1), Nat.mul_comm (t^(h+1)) t]
        exact mul.trans enough
      | true =>
        simp only [if_true] at mul ⊢
        exact mul.trans enough

theorem upper (t : ℕ) (ht : 1 ≤ t) (h : ℕ) (s : Shape) (root : Bool)
    (valid : Valid t root h s) : s.count+1 ≤ (2*t)^(h+1) := by
  induction h generalizing s root with
  | zero =>
    cases s with
    | node keys children =>
      obtain ⟨rfl, high, _⟩ := valid
      simp [count]
      omega
  | succ h ih =>
    cases s with
    | node keys children =>
      obtain ⟨arity, high, _, childrenValid⟩ := valid
      have each : ∀ c ∈ children, count c ≤ (2*t)^(h+1)-1 := by
        intro c hc
        have := ih c false (childrenValid c hc)
        omega
      have sum := sum_mul_upper children count _ each
      have pos : 1 ≤ (2*t)^(h+1) := Nat.one_le_pow _ _ (by omega)
      have bound := count_scaled _ _ _ _ arity pos sum
      have deg : children.length ≤ 2*t := by omega
      have mul := Nat.mul_le_mul_right ((2*t)^(h+1)) deg
      rw [count, Nat.pow_succ _ (h+1), Nat.mul_comm ((2*t)^(h+1)) (2*t)]
      exact bound.trans mul

theorem height_bound (t : ℕ) (ht : 2 ≤ t) (h : ℕ) (s : Shape)
    (valid : Valid t true h s) :
    h ≤ Nat.log t ((s.count+1)/2) := by
  apply (Nat.le_log_of_pow_le (by omega : 1 < t))
  have b := lower t (by omega) h s true valid
  simp at b
  omega

/-- Uniform witnesses attain the capacity bound and the nonroot minimum.
The root of a minimum-size nonempty tree is constructed separately. -/
def uniform (keys : ℕ) : ℕ → Shape
  | 0 => .node keys []
  | h+1 => .node keys (List.replicate (keys+1) (uniform keys h))

theorem uniform_valid (t keys : ℕ) (lo : t-1 ≤ keys) (hi : keys ≤ 2*t-1)
    (h : ℕ) : Valid t false h (uniform keys h) := by
  induction h with
  | zero => exact ⟨rfl, hi, lo⟩
  | succ h ih =>
    refine ⟨List.length_replicate,hi,lo,?_⟩
    intro c hc
    exact (List.eq_of_mem_replicate hc).symm ▸ ih

private theorem sum_replicated (n k : ℕ) :
    (List.replicate n k).sum = n*k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

theorem uniform_count (keys h : ℕ) :
    (uniform keys h).count+1 = (keys+1)^(h+1) := by
  induction h with
  | zero => simp [uniform, count]
  | succ h ih =>
    rw [uniform, count, List.map_replicate, sum_replicated]
    rw [Nat.pow_succ _ (h+1), ← ih, Nat.mul_comm _ (keys+1),
      Nat.mul_add, Nat.mul_one]
    omega

def minRoot (t : ℕ) : ℕ → Shape
  | 0 => .node 1 []
  | h+1 => .node 1 (List.replicate 2 (uniform (t-1) h))

theorem minRoot_valid (t : ℕ) (ht : 1 ≤ t) (h : ℕ) : Valid t true h (minRoot t h) := by
  cases h with
  | zero => exact ⟨rfl, by omega, by simp⟩
  | succ h =>
    refine ⟨List.length_replicate, by omega, by simp, ?_⟩
    intro c hc
    exact (List.eq_of_mem_replicate hc).symm ▸ uniform_valid t (t-1) (by omega) (by omega) h

theorem minRoot_count (t : ℕ) (ht : 1 ≤ t) (h : ℕ) :
    (minRoot t h).count+1 = 2*t^h := by
  cases h with
  | zero => simp [minRoot, count]
  | succ h =>
    have eq := uniform_count (t-1) h
    have e : t-1+1 = t := by omega
    rw [e] at eq
    rw [minRoot,count,List.map_replicate,sum_replicated,←eq,Nat.mul_add]
    omega

theorem max_attained (t : ℕ) (ht : 1 ≤ t) (h : ℕ) :
    ∃ s, Valid t true h s ∧ s.count+1 = (2*t)^(h+1) := by
  have two : 1 ≤ 2*t-1 := by omega
  have e : 2*t-1+1 = 2*t := by omega
  refine ⟨uniform (2*t-1) h, ?_, by simpa only [e] using uniform_count (2*t-1) h⟩
  cases h with
  | zero => exact ⟨rfl, Nat.le_refl _, two⟩
  | succ h =>
    refine ⟨List.length_replicate, Nat.le_refl _, two, ?_⟩
    intro c hc
    exact (List.eq_of_mem_replicate hc).symm ▸ uniform_valid t (2*t-1) (by omega) (Nat.le_refl _) h

/-- Exercise 18.1-1. Degree one permits arbitrarily tall trees with one key. -/
theorem degree_one (h : ℕ) : ∃ s, Valid 1 true h s ∧ s.count = 1 := by
  refine ⟨minRoot 1 h, minRoot_valid 1 (by decide) h, ?_⟩
  have eq := minRoot_count 1 (by decide) h
  simp at eq
  omega

def consonants : Shape :=
  .node 1 [.node 2 [.node 2 [], .node 2 [], .node 3 []],
    .node 3 [.node 2 [], .node 2 [], .node 2 [], .node 2 []]]

/-- Exercise 18.1-2. The largest node of Figure 18.1 has three keys and
its smallest nonroot nodes have two keys. -/
theorem consonants_degree (t : ℕ) : Valid t true 2 consonants ↔ 2 ≤ t ∧ t ≤ 3 := by
  simp [Valid,consonants]
  omega

def fiveA : Shape := .node 1 [.node 1 [], .node 3 []]
def fiveB : Shape := .node 1 [.node 2 [], .node 2 []]
def fiveC : Shape := .node 1 [.node 3 [], .node 1 []]
def fiveD : Shape := .node 2 [.node 1 [], .node 1 [], .node 1 []]

private theorem five_height {h : ℕ} {s : Shape} (v : Valid 2 true h s)
    (n : s.count = 5) : h = 1 := by
  have b := lower 2 (by decide) h s true v
  have hi : h < 2 := by
    by_contra! h2
    have e : 2^2 ≤ 2^h := Nat.pow_le_pow_right (by decide) h2
    simp at b e
    omega
  by_contra ne
  have hz : h = 0 := by omega
  subst h
  cases s with
  | node keys children =>
    obtain ⟨rfl, hi, _⟩ := v
    simp [count] at n
    omega

/-- Exercise 18.1-3. Enumerate the four legal occupancy patterns.
Their inorder labels are uniquely determined by the sorted keys 1 through 5. -/
theorem five_shapes (s : Shape) (h : ℕ) :
    (Valid 2 true h s ∧ s.count = 5) ↔
      h = 1 ∧ s ∈ [fiveA,fiveB,fiveC,fiveD] := by
  constructor
  · rintro ⟨v,n⟩
    have h := five_height v n
    subst h
    refine ⟨rfl, ?_⟩
    cases s with
    | node keys children =>
      obtain ⟨arity, high, low, ch⟩ := v
      change keys ≤ 3 at high
      change 1 ≤ keys at low
      have leaf (c : Shape) (hc : c ∈ children) :
          ∃ j, c = .node j [] ∧ 1 ≤ j ∧ j ≤ 3 := by
        cases c with
        | node j cs =>
          obtain ⟨e,hi,lo⟩ := ch _ hc
          exact ⟨j, by rw [e],lo,hi⟩
      cases children with
      | nil => simp at arity
      | cons a rest =>
        cases rest with
        | nil => simp at arity; omega
        | cons b rest =>
          obtain ⟨i, rfl,i1,i3⟩ := leaf a (by simp)
          obtain ⟨j, rfl,j1,j3⟩ := leaf b (by simp)
          cases rest with
          | nil =>
            simp at arity
            simp [count] at n
            have k : keys = 1 := by omega
            subst keys
            have casesij : (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 1) := by omega
            rcases casesij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
              simp [fiveA,fiveB,fiveC]
          | cons c rest =>
            obtain ⟨k, rfl,k1,k3⟩ := leaf c (by simp)
            cases rest with
            | nil =>
              simp at arity
              simp [count] at n
              have e : keys = 2 ∧ i = 1 ∧ j = 1 ∧ k = 1 := by omega
              rcases e with ⟨rfl,rfl,rfl,rfl⟩
              simp [fiveD]
            | cons d rest =>
              obtain ⟨m, rfl,m1,m3⟩ := leaf d (by simp)
              rw [count] at n
              simp only [List.map_cons,List.sum_cons] at n
              simp [count] at n
              simp at arity
              omega
  · rintro ⟨rfl, hs⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;>
      simp [fiveA,fiveB,fiveC,fiveD,Valid,count]

end Shape
end CLRS.BTrees.Bounds
