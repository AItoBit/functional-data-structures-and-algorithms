import SearchTrees.RandomDepth
import Mathlib.Tactic.Linarith

namespace CLRS.SearchTrees

open RandomDepth

theorem height_le_size (t : Tree α) : height t ≤ size t := by
  induction t with
  | empty => rfl
  | node l x r il ir => simp only [height, size]; omega

/-- A deepest branch contributes depths 0 through height minus one. -/
theorem height_path_bound (t : Tree α) : height t ^ 2 ≤ 2 * pathLength t + height t := by
  induction t with
  | empty => rfl
  | node l x r il ir =>
    have hl := height_le_size l
    have hr := height_le_size r
    simp only [height, pathLength]
    rw [max_def]
    split <;> nlinarith

namespace DeepComb

def full : ℕ → Tree Unit
  | 0 => .empty
  | k+1 => .node (full k) () (full k)

def chain : ℕ → Tree Unit
  | 0 => .empty
  | k+1 => .node .empty () (chain k)

theorem full_size (k : ℕ) : size (full k) + 1 = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [full, size, pow_succ]; omega

theorem full_height (k : ℕ) : height (full k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [full, height, ih]

theorem full_path (k : ℕ) : pathLength (full k) + 2 * 2^k = k * 2^k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hs := full_size k
    simp only [full, pathLength, pow_succ]
    nlinarith

theorem chain_size (k : ℕ) : size (chain k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [chain, size, ih]

theorem chain_height (k : ℕ) : height (chain k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [chain, height, ih]

theorem chain_path (k : ℕ) : 2 * pathLength (chain k) + k = k*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [chain, pathLength, size, chain_size]
    nlinarith

def tree (k : ℕ) : Tree Unit := .node (full (2*k)) () (chain (2^k))

theorem tree_size (k : ℕ) : size (tree k) = 2^(2*k) + 2^k := by
  have h := full_size (2*k)
  simp only [tree, size, chain_size]
  omega

theorem tree_height (k : ℕ) : 2^k + 1 ≤ height (tree k) := by
  simp [tree, height, full_height, chain_height]

theorem log_size (k : ℕ) : 2*k ≤ Nat.log 2 (size (tree k)) ∧ Nat.log 2 (size (tree k)) ≤ 2*k + 1 := by
  have h : 2^k ≤ 2^(2*k) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [tree_size]
  constructor
  · exact Nat.le_log_of_pow_le (by decide) (Nat.le_add_right ..)
  · have positive : 0 < 2^(2*k) := Nat.pow_pos (by decide)
    have hlt : 2^(2*k) + 2^k < 2^(2*k+2) := by
      rw [pow_add]
      omega
    have := Nat.log_lt_of_lt_pow (Nat.ne_of_gt (Nat.add_pos_left positive _)) hlt
    omega

/-- The average depth is between k and 2k+2 while the height is at least 2^k. -/
theorem average_bounds (k : ℕ) (hk : 0 < k) :
    k * size (tree k) ≤ pathLength (tree k) ∧
      pathLength (tree k) ≤ (2*k+2) * size (tree k) := by
  have hs := full_size (2*k)
  have hp := full_path (2*k)
  have hc := chain_path (2^k)
  have hle : 2^k ≤ 2^(2*k) := Nat.pow_le_pow_right (by decide) (by omega)
  have hm := Nat.mul_le_mul_left (k-1) hle
  have ee : 2^k * 2^k = 2^(2*k) := by rw [← pow_add]; congr 1; omega
  rw [ee] at hc
  have ksucc : k - 1 + 1 = k := by omega
  have compose (a : ℕ) : (k-1) * a + a = k * a := by
    calc
      _ = (k-1+1) * a := by rw [Nat.add_mul, one_mul]
      _ = _ := congrArg (· * a) ksucc
  have sumP := compose (2^k)
  have sumQ := compose (2^(2*k))
  have biased : k * 2^k + 2^(2*k) ≤ k * 2^(2*k) + 2^k := by omega
  rw [tree_size]
  simp only [tree, pathLength, chain_size]
  constructor
  · nlinarith
  · have hf : pathLength (full (2*k)) ≤ 2*k*2^(2*k) := by
      have positive : 0 < 2^(2*k) := Nat.pow_pos (by decide)
      omega
    have hc' : pathLength (chain (2^k)) ≤ 2^(2*k) := by
      calc
        _ ≤ 2 * pathLength (chain (2^k)) + 2^k :=
          (by simpa using Nat.mul_le_mul_right (pathLength (chain (2^k))) (by decide : 1 ≤ 2) :
            pathLength (chain (2^k)) ≤ 2 * pathLength (chain (2^k))).trans (Nat.le_add_right ..)
        _ = _ := hc
    have hs' : size (full (2*k)) ≤ 2^(2*k) := by omega
    have tail : 2^k ≤ (2*k+2) * 2^k := by
      simpa only [one_mul] using Nat.mul_le_mul_right (2^k) (by omega : 1 ≤ 2*k+2)
    rw [Nat.mul_add, Nat.add_mul]
    omega

def rankLabel (s : ℕ) : Tree α → Tree ℕ
  | .empty => .empty
  | .node l _ r => .node (rankLabel s l) (s + size l) (rankLabel (s + size l + 1) r)

theorem rankLabel_inorder (s : ℕ) (t : Tree α) :
    inorder (rankLabel s t) = List.range' s (size t) := by
  induction t generalizing s with
  | empty => rfl
  | node l x r il ir =>
    simp only [rankLabel, size, inorder, il, ir]
    rw [show size l + size r + 1 = size l + (size r + 1) by omega]
    change List.range' s (size l) ++ List.range' (s + size l) (size r + 1) = _
    exact List.range'_append_1

theorem rankLabel_measures (s : ℕ) (t : Tree α) :
    size (rankLabel s t) = size t ∧ height (rankLabel s t) = height t ∧
      pathLength (rankLabel s t) = pathLength t := by
  induction t generalizing s with
  | empty => exact ⟨rfl,rfl,rfl⟩
  | node l x r il ir =>
    obtain ⟨a,b,c⟩ := il s
    obtain ⟨d,e,f⟩ := ir (s + size l + 1)
    simp [rankLabel, size, height, pathLength, a,b,c,d,e,f]

def bst (k : ℕ) := rankLabel 0 (tree k)

theorem bst_family (k : ℕ) (hk : 0 < k) :
    Valid (bst k) ∧ size (bst k) = 2^(2*k)+2^k ∧ 2^k+1 ≤ height (bst k) ∧
      k * size (bst k) ≤ pathLength (bst k) ∧ pathLength (bst k) ≤ (2*k+2) * size (bst k) := by
  have ⟨a,b,c⟩ := rankLabel_measures 0 (tree k)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (inorder (rankLabel 0 (tree k))).Pairwise (· < ·)
    rw [rankLabel_inorder]
    exact List.pairwise_lt_range'
  · simpa [bst, a] using tree_size k
  · simpa [bst, b] using tree_height k
  · simpa [bst, a,c] using average_bounds k hk

end DeepComb
end CLRS.SearchTrees
