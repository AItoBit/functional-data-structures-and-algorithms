import SearchTrees.TreeSort

namespace CLRS.SearchTrees.EqualKeys

open TreeSort

/-- All records have the natural-number key 0. The stored node labels in the
alternating implementation are direction bits. -/
def rightChain : ℕ → Tree ℕ
  | 0 => .empty
  | n+1 => .node .empty 0 (rightChain n)

theorem rightChain_insert (n : ℕ) :
    Update.insert 0 (rightChain n) = rightChain (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rightChain, Update.insert, ih]

theorem rightChain_cost (n : ℕ) : Update.insertCost 0 (rightChain n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rightChain, Update.insertCost, ih, Nat.add_comm]

theorem equal_build (m n : ℕ) :
    build (List.replicate m 0) (rightChain n) = rightChain (n+m) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    simp [List.replicate_succ, build, rightChain_insert, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem equal_build_cost (n : ℕ) :
    2 * comparisons (List.replicate n 0) + n = n*n := by
  have b : build (List.replicate n 0) (.empty : Tree ℕ) = rightChain n := by simpa [rightChain] using equal_build n 0
  rw [comparisons_path, b]
  clear b
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← rightChain_insert, path_insert, rightChain_cost]
    nlinarith

/-- True means that the next equal record visits the left child. -/
def alternate : Tree Bool → Tree Bool
  | .empty => .node .empty true .empty
  | .node l true r => .node (alternate l) false r
  | .node l false r => .node l true (alternate r)

def alternateCost : Tree Bool → ℕ
  | .empty => 0
  | .node l true _ => 1 + alternateCost l
  | .node _ false r => 1 + alternateCost r

def Alternates : Tree Bool → Prop
  | .empty => True
  | .node l b r => Alternates l ∧ Alternates r ∧
    if b then size l = size r else size l = size r + 1

theorem alternate_size (t : Tree Bool) : size (alternate t) = size t + 1 := by
  induction t with
  | empty => rfl
  | node l x r il ir => cases x <;> simp [alternate, size, il, ir] <;> omega

theorem alternate_valid (t : Tree Bool) (h : Alternates t) : Alternates (alternate t) := by
  induction t with
  | empty => simp [alternate, Alternates, size]
  | node l x r il ir =>
    cases x <;> simp only [Alternates, if_true, if_false, Bool.false_eq_true] at h
    · simp [alternate, Alternates, il, ir, h, alternate_size]
    · simp [alternate, Alternates, il, ir, h, alternate_size]

theorem alternate_height (t : Tree Bool) (h : Alternates t) (k : ℕ)
    (hk : size t + 1 ≤ 2^k) : height t ≤ k := by
  induction t generalizing k with
  | empty => simp [height]
  | node l b r il ir =>
    have balance := h.2.2
    have diff : size l ≤ size r + 1 ∧ size r ≤ size l := by
      cases b <;> simp_all
    cases k with
    | zero => simp [size] at hk
    | succ k =>
      simp only [size, pow_succ] at hk
      have hl := il h.1 k (by omega)
      have hr := ir h.2.1 k (by omega)
      simp [height]
      omega

theorem alternate_path (t : Tree Bool) :
    pathLength (alternate t) = pathLength t + alternateCost t := by
  induction t with
  | empty => rfl
  | node l b r il ir =>
    cases b <;> simp [alternate, alternateCost, pathLength, il, ir, alternate_size] <;> omega

theorem alternate_cost (t : Tree Bool) : alternateCost t ≤ height t := by
  induction t with
  | empty => rfl
  | node l b r hl hr => cases b <;> simp [alternateCost, height] <;> omega

def alternateBuild : ℕ → Tree Bool
  | 0 => .empty
  | n+1 => alternate (alternateBuild n)

theorem alternate_build_spec (n : ℕ) :
    size (alternateBuild n) = n ∧ Alternates (alternateBuild n) := by
  induction n with
  | zero => exact ⟨rfl,trivial⟩
  | succ n ih =>
    exact ⟨by rw [alternateBuild, alternate_size, ih.1], alternate_valid _ ih.2⟩

def alternateTotal : ℕ → ℕ
  | 0 => 0
  | n+1 => alternateTotal n + alternateCost (alternateBuild n)

theorem alternate_total_path (n : ℕ) : alternateTotal n = pathLength (alternateBuild n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [alternateTotal, alternateBuild, alternate_path, ih]

theorem alternate_total_upper (n : ℕ) :
    alternateTotal n ≤ n * Nat.clog 2 (n+1) := by
  obtain ⟨hn, hu⟩ := alternate_build_spec n
  have h := alternate_height _ hu (Nat.clog 2 (n+1)) (by rw [hn]; exact Nat.le_pow_clog (by decide) _)
  rw [alternate_total_path]
  exact (path_upper _).trans (by rw [hn]; exact Nat.mul_le_mul_left _ h)

theorem alternate_total_lower (n : ℕ) :
    Nat.log 2 (n / 2) * (n / 2) ≤ alternateTotal n := by
  by_cases hn : n/2 = 0
  · simp [hn]
  · let k := Nat.log 2 (n / 2)
    let t := alternateBuild n
    have base := depth_lower t k
    have cap := shallow_bound t k
    have sizes : size t = n := (alternate_build_spec n).1
    have p : 2^k ≤ n/2 := Nat.pow_log_le_self _ hn
    have bound : k * shallow t k ≤ k * (n - n/2) := Nat.mul_le_mul_left _ (by omega)
    rw [sizes] at base
    rw [alternate_total_path]
    change k * (n/2) ≤ pathLength t
    have add : k*n = k*(n-n/2) + k*(n/2) := by rw [← Nat.mul_add]; congr 1; omega
    omega

/-- An equal-key record can be attached at the head of the record list. -/
def listAdd (record : α) (bucket : List α) := record :: bucket

def listCost (n : ℕ) := n

theorem listAdd_spec (record : α) (bucket : List α) :
    (listAdd record bucket).length = bucket.length+1 ∧ listCost (bucket.length+1) = listCost bucket.length + 1 := by
  simp [listAdd,listCost]

end CLRS.SearchTrees.EqualKeys
