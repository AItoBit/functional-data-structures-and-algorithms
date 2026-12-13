import Mathlib.Data.List.Basic

namespace CLRS.DynamicProgramming.LCS
open scoped List
variable {α : Type*} [DecidableEq α]

def longer (a b : List α) : List α := if a.length ≥ b.length then a else b

omit [DecidableEq α] in
theorem longer_left (a b : List α) : a.length ≤ (longer a b).length := by
  unfold longer
  split <;> omega

omit [DecidableEq α] in
theorem longer_right (a b : List α) : b.length ≤ (longer a b).length := by
  unfold longer
  split <;> omega

/-- Suffix recurrence used to specify the table. -/
def recurrence (xs ys : List α) : List α :=
  match xs, ys with
  | [], _ | _, [] => []
  | x :: xt, y :: yt =>
    if x = y then x :: recurrence xt yt
    else longer (recurrence xt (y :: yt)) (recurrence (x :: xt) yt)
termination_by xs.length + ys.length
decreasing_by all_goals (simp_wf <;> omega)

def Optimal (xs ys out : List α) :=
  out <+ xs ∧ out <+ ys ∧ ∀ z, z <+ xs → z <+ ys → z.length ≤ out.length

theorem recurrence_optimal (xs ys : List α) : Optimal xs ys (recurrence xs ys) := by
  rw [recurrence.eq_def]
  cases xs with
  | nil =>
    cases ys <;> exact ⟨List.Sublist.slnil, List.nil_sublist _, fun z h _ => by simpa using h.length_le⟩
  | cons x xt =>
    cases ys with
    | nil =>
      exact ⟨List.nil_sublist _, List.Sublist.slnil, fun z _ h => by simpa using h.length_le⟩
    | cons y yt =>
      dsimp only
      split
      · rename_i h
        subst y
        obtain ⟨a,b,c⟩ := recurrence_optimal xt yt
        refine ⟨a.cons₂ x, b.cons₂ x, fun z zx zy => ?_⟩
        cases z with
        | nil => simp
        | cons z zs =>
          by_cases e : z = x
          · subst z
            exact Nat.succ_le_succ (c zs (List.cons_sublist_cons.mp zx) (List.cons_sublist_cons.mp zy))
          · have x' : z :: zs <+ xt := by
              rcases List.sublist_cons_iff.mp zx with h | ⟨_,h,_⟩
              · exact h
              · exact (e (List.cons.inj h).1).elim
            have y' : z :: zs <+ yt := by
              rcases List.sublist_cons_iff.mp zy with h | ⟨_,h,_⟩
              · exact h
              · exact (e (List.cons.inj h).1).elim
            exact (c _ x' y').trans (Nat.le_succ _)
      · rename_i ne
        obtain ⟨a,b,c⟩ := recurrence_optimal xt (y::yt)
        obtain ⟨d,e,f⟩ := recurrence_optimal (x::xt) yt
        refine ⟨?_, ?_, fun z zx zy => ?_⟩
        · unfold longer
          split
          · exact a.cons _
          · exact d
        · unfold longer
          split
          · exact b
          · exact e.cons _
        · rcases List.sublist_cons_iff.mp zx with a' | ⟨zs, rfl, ax⟩
          · exact (c _ a' zy).trans (longer_left _ _)
          · rcases List.sublist_cons_iff.mp zy with b' | ⟨zs', h, by'⟩
            · exact (f _ zx b').trans (longer_right _ _)
            · exact (ne (List.cons.inj h).1).elim
termination_by xs.length + ys.length
decreasing_by all_goals (simp_wf <;> omega)

/-- The suffix row counts each witness with the list, avoiding a length scan at every cell. -/
abbrev Witness (α : Type*) := Nat × List α

def witness (xs : List α) : Witness α := (xs.length, xs)

def choose (a b : Witness α) : Witness α := if a.1 ≥ b.1 then a else b

def nextRow (x : α) : List α → List (Witness α) → List (Witness α)
  | [], _ => [(0,[])]
  | y :: ys, p :: q :: ps =>
    let right := nextRow x ys (q :: ps)
    (if x = y then (q.1+1,x :: q.2) else choose p (right.headD (0,[]))) :: right
  | _ :: _, _ => [(0,[])]

def cells (f : List α → Witness α) : List α → List (Witness α)
  | [] => [f []]
  | y :: ys => f (y :: ys) :: cells f ys

omit [DecidableEq α] in
@[simp] theorem cells_head (f : List α → Witness α) (ys : List α) :
    (cells f ys).headD (0,[]) = f ys := by cases ys <;> rfl

theorem recurrence_cons (x y : α) (xs ys : List α) :
    recurrence (x::xs) (y::ys) =
      if x = y then x :: recurrence xs ys else
        longer (recurrence xs (y::ys)) (recurrence (x::xs) ys) := by
  conv_lhs => rw [recurrence.eq_def]

theorem nextRow_cells (x : α) (xs ys : List α) :
    nextRow x ys (cells (witness ∘ recurrence xs) ys) =
      cells (witness ∘ recurrence (x :: xs)) ys := by
  induction ys with
  | nil => simp [nextRow, cells, recurrence.eq_def, witness]
  | cons y ys ih =>
    have step : nextRow x (y::ys) (cells (witness ∘ recurrence xs) (y::ys)) =
        (if x = y then ((recurrence xs ys).length+1,x :: recurrence xs ys)
          else choose (witness (recurrence xs (y::ys)))
            ((nextRow x ys (cells (witness ∘ recurrence xs) ys)).headD (0,[]))) ::
        nextRow x ys (cells (witness ∘ recurrence xs) ys) := by
      cases ys <;> rfl
    rw [step, ih, cells_head, cells]
    simp only [Function.comp_apply, recurrence_cons x y xs ys]
    by_cases h : x = y
    · simp [h, witness]
    · simp [h, witness, choose, longer]
      split <;> rfl

def baseRow (ys : List α) : List (Witness α) := List.replicate (ys.length + 1) (0,[])

def rows (ys : List α) : List α → List (Witness α)
  | [] => baseRow ys
  | x :: xs => nextRow x ys (rows ys xs)

theorem rows_correct (xs ys : List α) : rows ys xs = cells (witness ∘ recurrence xs) ys := by
  induction xs with
  | nil =>
    induction ys with
    | nil => simp [rows, baseRow, cells, recurrence.eq_def, witness]
    | cons y yt ih =>
      change baseRow yt = cells (witness ∘ recurrence []) yt at ih
      rw [rows, cells]
      rw [show baseRow (y :: yt) = (0,[]) :: baseRow yt by simp [baseRow, List.replicate_succ]]
      rw [ih]
      simp [recurrence.eq_def, witness]
  | cons x xt ih => rw [rows, ih, nextRow_cells]

def solve (xs ys : List α) : List α := ((rows ys xs).headD (0,[])).2

theorem solve_spec (xs ys : List α) : Optimal xs ys (solve xs ys) := by
  simpa only [solve, rows_correct, cells_head, Function.comp_apply, witness] using recurrence_optimal xs ys

def rowVisits (ys : List α) : List α → ℕ
  | [] => 0
  | _ :: xs => ys.length + rowVisits ys xs

omit [DecidableEq α] in
theorem rowVisits_exact (xs ys : List α) : rowVisits ys xs = xs.length * ys.length := by
  induction xs with
  | nil => simp [rowVisits]
  | cons x xt ih => simp [rowVisits, ih, Nat.add_mul, Nat.add_comm]

theorem example_binary :
    solve ([1,0,0,1,0,1,0,1] : List Nat) [0,1,0,1,1,0,1,1,0] = [0,1,0,1,0,1] := by decide

end CLRS.DynamicProgramming.LCS
