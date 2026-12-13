import Greedy.Huffman

namespace CLRS.Greedy.Huffman

/-- The equal-frequency case in the exchange of two deepest siblings. -/
theorem equal_sibling_frequencies (a b x y : ℕ) (xa : x ≤ a) (ab : a ≤ b)
    (xy : x ≤ y) (yb : y ≤ b) (xb : x = b) : a = b ∧ b = x ∧ x = y := by
  omega

def internalWeights : Tree → List ℕ
  | .leaf _ => []
  | .fork l r => (weight l + weight r) :: (internalWeights l ++ internalWeights r)

/-- Each symbol contributes its frequency once at each internal ancestor. -/
theorem cost_internalWeights (t : Tree) : cost t = (internalWeights t).sum := by
  induction t with
  | leaf w => rfl
  | fork l r il ir =>
    simp only [cost,internalWeights,List.sum_cons,List.sum_append,← il,← ir]
    omega

end CLRS.Greedy.Huffman
