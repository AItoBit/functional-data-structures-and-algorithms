import StringMatching.AutomataTable

namespace CLRS.StringMatching

variable {α : Type} [DecidableEq α]

/-- Decisions actually issued by the descending candidate loop. -/
def suffixTests (p text : List α) : ℕ → ℕ
  | 0 => 0
  | k+1 => if (p.take (k+1)).isSuffixOf text then 1 else suffixTests p text k+1

theorem suffixTests_bound (p text : List α) (k : ℕ) :
    suffixTests p text k ≤ k := by
  induction k with
  | zero => rfl
  | succ k ih => unfold suffixTests; split <;> omega

theorem transition_tests_bound (p : List α) (q : ℕ) (a : α) :
    suffixTests p (p.take q++[a]) (min p.length (p.take q++[a]).length) ≤ p.length :=
  (suffixTests_bound _ _ _).trans (Nat.min_le_left _ _)

/-- Arithmetic ledger: the prefix-table symbol comparisons plus one
    equality test per generated transition. -/
def fastTransitionComparisons {n : ℕ} (p : List (Fin n)) : ℕ :=
  (KMP.prepare (fun i => p.toArray[i]?) p.length).2 + (p.length+1)*n

theorem fastTransitionComparisons_bound {n : ℕ} (p : List (Fin n)) :
    fastTransitionComparisons p ≤ 2*(p.length-1)+(p.length+1)*n := by
  unfold fastTransitionComparisons
  have cost := KMP.prepare_cost p (fun i => p.toArray[i]?) (fun _ => List.getElem?_toArray)
    p.length le_rfl
  omega

private def binaryWord (s : String) : List (Fin 2) :=
  s.toList.map (fun x => if x='a' then 0 else 1)

private def states {n : ℕ} (table : Array (Array ℕ)) : ℕ → List (Fin n) → List ℕ
  | _, [] => []
  | q, a::as =>
    let r := tableStep table q a
    r::states table r as

/-- info: [[1, 0], [2, 0], [2, 3], [4, 0], [2, 5], [1, 0]] -/
#guard_msgs in
#eval ((fastTransitionTable (binaryWord "aabab")).map Array.toList).toList

/-- info: [1, 2, 2, 3, 4, 5, 1, 2, 3, 4, 2, 3, 4, 5, 1, 2, 3] -/
#guard_msgs in
#eval states (fastTransitionTable (binaryWord "aabab")) 0 (binaryWord "aaababaabaababaab")

/-- info: [1, 9] -/
#guard_msgs in
#eval fastFiniteMatch (binaryWord "aabab") (binaryWord "aaababaabaababaab")

/- For Exercise 32.3-2, row q gives the two destinations out of state q. -/
/-- info: [[1, 0], [1, 2], [3, 0], [1, 4], [3, 5], [6, 0], [1, 7], [3, 8], [9, 0], [1, 10], [11, 0], [1, 12], [3, 13],
 [14, 0], [1, 15], [16, 8], [1, 17], [3, 18], [19, 0], [1, 20], [3, 21], [9, 0]] -/
#guard_msgs (whitespace := lax) in
#eval ((fastTransitionTable (binaryWord "ababbabbababbababbabb")).map Array.toList).toList

end CLRS.StringMatching
