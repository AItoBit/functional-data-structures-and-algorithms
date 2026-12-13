import SearchTrees.Cursor

namespace CLRS.SearchTrees.Navigation

/-- Positive credits correspond to right edges, negative credits to left edges. -/
def credit : List (Frame α) → ℤ
  | [] => 0
  | .fromLeft _ _ :: p => credit p - 1
  | .fromRight _ _ :: p => credit p + 1

def cursorCredit : Option (Cursor α) → ℤ
  | none => 0
  | some c => credit c.parents

theorem credit_bounds (p : List (Frame α)) : -(p.length : ℤ) ≤ credit p ∧ credit p ≤ p.length := by
  induction p with
  | nil => simp [credit]
  | cons f p ih =>
    cases f <;> simp only [credit, List.length_cons] <;> omega

theorem leftmost_credit (l : Tree α) (x : α) (r : Tree α) (p : List (Frame α)) :
    ((leftmost l x r p).2 : ℤ) + credit (leftmost l x r p).1.parents = credit p := by
  induction l generalizing x r p with
  | empty => simp [leftmost]
  | node l y s ih _ =>
    have h := ih y s (.fromLeft x r :: p)
    simp only [leftmost]
    rw [credit] at h
    omega

theorem ascendNext_credit (t : Tree α) (p : List (Frame α)) :
    ((ascendNext t p).2 : ℤ) + cursorCredit (ascendNext t p).1 ≤ credit p + 2 := by
  induction p generalizing t with
  | nil => simp [ascendNext, cursorCredit, credit]
  | cons f p ih =>
    cases f with
    | fromLeft x r => simp only [ascendNext, credit, cursorCredit]; omega
    | fromRight l x =>
      have h := ih (.node l x t)
      simp only [ascendNext, credit]
      omega

theorem next_credit (c : Cursor α) :
    ((next c).2 : ℤ) + cursorCredit (next c).1 ≤ cursorCredit (some c) + 2 := by
  cases c with
  | mk l x r p =>
    cases r with
    | empty => exact ascendNext_credit (.node l x .empty) p
    | node a y b =>
      have h := leftmost_credit a y b (.fromRight l x :: p)
      simp only [next, cursorCredit]
      rw [credit] at h
      omega

/-- Follow parent links to recover the containing tree. -/
def plug : Tree α → List (Frame α) → Tree α
  | t, [] => t
  | t, .fromLeft x r :: p => plug (.node t x r) p
  | t, .fromRight l x :: p => plug (.node l x t) p

def Cursor.whole (c : Cursor α) := plug (.node c.left c.key c.right) c.parents

theorem leftmost_whole (l : Tree α) (x : α) (r : Tree α) (p : List (Frame α)) :
    (leftmost l x r p).1.whole = plug (.node l x r) p := by
  induction l generalizing x r p with
  | empty => rfl
  | node l y s ih _ => exact ih y s (.fromLeft x r :: p)

theorem ascendNext_whole (t : Tree α) (p : List (Frame α)) (c : Cursor α)
    (h : (ascendNext t p).1 = some c) : c.whole = plug t p := by
  induction p generalizing t with
  | nil => simp [ascendNext] at h
  | cons f p ih =>
    cases f with
    | fromLeft x r =>
      simp only [ascendNext, Option.some.injEq] at h
      subst c
      rfl
    | fromRight l x => exact ih (.node l x t) h

theorem next_whole (b c : Cursor α) (h : (next b).1 = some c) : c.whole = b.whole := by
  cases b with
  | mk l x r p =>
    cases r with
    | empty => exact ascendNext_whole (.node l x .empty) p c h
    | node a y b =>
      simp only [next, Option.some.injEq] at h
      rw [← h]
      exact leftmost_whole a y b (.fromRight l x :: p)

/-- The depth increase is witnessed directly by the reconstructed tree. -/
theorem plug_height (t : Tree α) (p : List (Frame α)) :
    (height t) + p.length ≤ (height (plug t p)) := by
  induction p generalizing t with
  | nil => simp [plug]
  | cons f p ih =>
    cases f with
    | fromLeft x r =>
      have h := ih (.node t x r)
      have hmax := Nat.le_max_left (height t) (height r)
      simp only [plug, height] at *
      simp only [List.length_cons]
      omega
    | fromRight l x =>
      have h := ih (.node l x t)
      have hmax := Nat.le_max_right (height l) (height t)
      simp only [plug, height] at *
      simp only [List.length_cons]
      omega

theorem cursorCredit_bounds (t : Tree α) (c : Option (Cursor α))
    (h : ∀ q, c = some q → q.whole = t) :
    -((height t) : ℤ) ≤ cursorCredit c ∧ cursorCredit c ≤ (height t) := by
  cases c with
  | none => simp [cursorCredit]
  | some c =>
    have bound := plug_height (.node c.left c.key c.right) c.parents
    change _ ≤ (height c.whole) at bound
    rw [h c rfl] at bound
    have H := credit_bounds c.parents
    simp only [cursorCredit]
    omega

def successors : ℕ → Option (Cursor α) → Option (Cursor α) × ℕ
  | 0, c => (c, 0)
  | _ + 1, none => (none, 0)
  | k + 1, some c =>
    let step := next c
    let tail := successors k step.1
    (tail.1, step.2 + tail.2)

theorem successors_whole (k : ℕ) (c : Option (Cursor α)) (t : Tree α)
    (h : ∀ q, c = some q → q.whole = t) :
    ∀ q, (successors k c).1 = some q → q.whole = t := by
  induction k generalizing c with
  | zero => exact h
  | succ k ih =>
    cases c with
    | none => simp [successors]
    | some c =>
      exact ih (next c).1 (fun q hq => (next_whole c q hq).trans (h c rfl))

theorem successors_credit (k : ℕ) (c : Option (Cursor α)) :
    ((successors k c).2 : ℤ) + cursorCredit (successors k c).1 ≤ 2 * k + cursorCredit c := by
  induction k generalizing c with
  | zero => simp [successors]
  | succ k ih =>
    cases c with
    | none => simp [successors, cursorCredit]; omega
    | some c =>
      have h1 := next_credit c
      have h2 := ih (next c).1
      simp only [successors]
      omega

/-- Exercise 12.2-8. Repeated successor calls, counted in traversed edges.
Each call also does bounded local work even when no edge is traversed. -/
theorem successors_bound (k : ℕ) (c : Cursor α) :
    (successors k (some c)).2 ≤ 2 * k + 2 * (height c.whole) := by
  have hc := cursorCredit_bounds c.whole (some c) (by intro q eq; cases eq; rfl)
  have he := cursorCredit_bounds c.whole (successors k (some c)).1
    (successors_whole k (some c) c.whole (by intro q eq; cases eq; rfl))
  have hs := successors_credit k (some c)
  omega

theorem successors_remaining (k : ℕ) (c : Option (Cursor α)) :
    forward (successors k c).1 = (forward c).drop k := by
  induction k generalizing c with
  | zero => simp [successors]
  | succ k ih =>
    cases c with
    | none => simp [successors, forward]
    | some c =>
      change forward (successors k (next c).1).1 = (c.key :: c.after).drop (k + 1)
      rw [ih, next_spec, List.drop_succ_cons]

/-- Initial descent is paid for by negative credit on every left edge. -/
theorem initial_credit (t : Tree α) :
    ((firstNode t).2 : ℤ) + cursorCredit (firstNode t).1 = 0 := by
  cases t with
  | empty => rfl
  | node l x r => exact leftmost_credit l x r []

theorem first_successors_complete (t : Tree α) :
    (successors (inorder t).length (firstNode t).1).1 = none := by
  have h := successors_remaining (inorder t).length (firstNode t).1
  rw [firstNode_spec, List.drop_length] at h
  cases e : (successors (inorder t).length (firstNode t).1).1 with
  | none => rfl
  | some c => simp [e, forward] at h

/-- Exercise 12.2-7. The n nodes are visited by an initial minimum, followed
by n−1 successor calls. Charging even the final exhausted call gives at most
2n traversed edges, in addition to the n output operations. -/
theorem minimum_and_successors_bound (t : Tree α) :
    (firstNode t).2 + (successors (inorder t).length (firstNode t).1).2 ≤ 2 * (inorder t).length := by
  have h1 := initial_credit t
  have h2 := successors_credit (inorder t).length (firstNode t).1
  rw [first_successors_complete] at h2
  change ((successors (inorder t).length (firstNode t).1).2 : ℤ) + 0 ≤
    2 * (inorder t).length + cursorCredit (firstNode t).1 at h2
  omega

end CLRS.SearchTrees.Navigation
