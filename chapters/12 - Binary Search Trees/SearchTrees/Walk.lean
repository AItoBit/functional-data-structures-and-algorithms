import SearchTrees.Core

namespace CLRS.SearchTrees

inductive WalkTask (α : Type*) where
  | visit (t : Tree α)
  | output (x : α)

def taskOutput : WalkTask α → List α
  | .visit t => inorder t
  | .output x => [x]

def taskWork : WalkTask α → ℕ
  | .visit t => 3 * size t + 1
  | .output _ => 1

def walkLoop : ℕ → List (WalkTask α) → List α → List α
  | 0, _, out => out.reverse
  | _+1, [], out => out.reverse
  | n+1, .visit .empty :: ts, out => walkLoop n ts out
  | n+1, .visit (.node l x r) :: ts, out => walkLoop n (.visit l :: .output x :: .visit r :: ts) out
  | n+1, .output x :: ts, out => walkLoop n ts (x :: out)

theorem walkLoop_spec (fuel : ℕ) (ts : List (WalkTask α)) (out : List α)
    (budget : (ts.map taskWork).sum ≤ fuel) :
    walkLoop fuel ts out = out.reverse ++ ts.flatMap taskOutput := by
  induction fuel generalizing ts out with
  | zero =>
    cases ts with
    | nil => simp [walkLoop]
    | cons t ts =>
      cases t <;> simp [taskWork] at budget
  | succ n ih =>
    cases ts with
    | nil => simp [walkLoop]
    | cons t ts =>
      cases t with
      | output x =>
        rw [walkLoop, ih]
        · simp [taskOutput, List.append_assoc]
        · simp [taskWork] at budget
          omega
      | visit t =>
        cases t with
        | empty =>
          rw [walkLoop, ih]
          · simp [taskOutput, inorder]
          · simp [taskWork, size] at budget
            omega
        | node l x r =>
          rw [walkLoop, ih]
          · simp [taskOutput, inorder, List.append_assoc]
          · simp [taskWork, size] at *
            omega

def iterativeInorder (t : Tree α) := walkLoop (3 * size t + 1) [.visit t] []

theorem iterativeInorder_correct (t : Tree α) : iterativeInorder t = inorder t := by
  rw [iterativeInorder, walkLoop_spec] <;> simp [taskOutput, taskWork]

def preorder (t : Tree α) (tail : List α) : List α :=
  match t with
  | .empty => tail
  | .node l x r => x :: preorder l (preorder r tail)

def postorder (t : Tree α) (tail : List α) : List α :=
  match t with
  | .empty => tail
  | .node l x r => postorder l (postorder r (x :: tail))

theorem preorder_size (t : Tree α) (tail : List α) :
    (preorder t tail).length = size t + tail.length := by
  induction t generalizing tail with
  | empty => simp [preorder, size]
  | node l x r il ir => simp [preorder, size, il, ir]; omega

theorem postorder_size (t : Tree α) (tail : List α) :
    (postorder t tail).length = size t + tail.length := by
  induction t generalizing tail with
  | empty => simp [postorder, size]
  | node l x r il ir => simp [postorder, size, il, ir]; omega

def traversalCalls : Tree α → ℕ
  | .empty => 1
  | .node l _ r => traversalCalls l + traversalCalls r + 1

theorem traversalCalls_exact (t : Tree α) : traversalCalls t = 2 * size t + 1 := by
  induction t with
  | empty => rfl
  | node l x r il ir => simp [traversalCalls, size, il, ir]; omega

local notation "∅ₜ" => Tree.empty

def exerciseShapes : List (Tree ℕ) :=
  [ .node (.node (.node ∅ₜ 1 ∅ₜ) 4 (.node ∅ₜ 5 ∅ₜ)) 10
        (.node (.node ∅ₜ 16 ∅ₜ) 17 (.node ∅ₜ 21 ∅ₜ)),
    .node (.node (.node ∅ₜ 1 (.node ∅ₜ 4 ∅ₜ)) 5 ∅ₜ) 10
        (.node (.node ∅ₜ 16 ∅ₜ) 17 (.node ∅ₜ 21 ∅ₜ)),
    .node ∅ₜ 1 (.node ∅ₜ 4 (.node (.node ∅ₜ 5 ∅ₜ) 10
        (.node (.node ∅ₜ 16 ∅ₜ) 17 (.node ∅ₜ 21 ∅ₜ)))),
    .node ∅ₜ 1 (.node ∅ₜ 4 (.node ∅ₜ 5 (.node ∅ₜ 10
        (.node (.node ∅ₜ 16 ∅ₜ) 17 (.node ∅ₜ 21 ∅ₜ))))),
    .node ∅ₜ 1 (.node ∅ₜ 4 (.node ∅ₜ 5 (.node ∅ₜ 10
        (.node ∅ₜ 16 (.node ∅ₜ 17 (.node ∅ₜ 21 ∅ₜ)))))) ]

theorem exercise_heights : exerciseShapes.map (fun t => height t - 1) = [2,3,4,5,6] := by decide

theorem exercise_order : exerciseShapes.map inorder = List.replicate 5 [1,4,5,10,16,17,21] := by decide

def Heap [LE α] : Tree α → Prop
  | .empty => True
  | .node l x r => (∀ y ∈ inorder l ++ inorder r, x ≤ y) ∧ Heap l ∧ Heap r

theorem heap_not_sorted : ∃ t : Tree ℕ, Heap t ∧ ¬ Valid t := by
  refine ⟨.node (.node .empty 2 .empty) 1 (.node .empty 3 .empty), ?_, ?_⟩
  · simp [Heap, inorder]
  · change ¬ ([2,1,3] : List Nat).Pairwise (· < ·)
    decide

/-- Compose any verified construction with a comparison-free inorder walk.
The assumed sorting lower bound therefore transfers directly to construction. -/
theorem construction_lower {α : Type*} [LinearOrder α]
    (build : List α → Tree α × ℕ)
    (valid : ∀ xs, (inorder (build xs).1).Pairwise (· ≤ ·))
    (keeps : ∀ xs, (inorder (build xs).1).Perm xs)
    (lower : ℕ → ℕ)
    (sortingLower : ∀ alg : List α → List α × ℕ,
      (∀ xs, (alg xs).1.Pairwise (· ≤ ·) ∧ (alg xs).1.Perm xs) →
      ∀ n, ∃ xs, xs.length = n ∧ lower n ≤ (alg xs).2) :
    ∀ n, ∃ xs, xs.length = n ∧ lower n ≤ (build xs).2 :=
  sortingLower (fun xs => (inorder (build xs).1, (build xs).2)) (fun xs => ⟨valid xs, keeps xs⟩)

end CLRS.SearchTrees
