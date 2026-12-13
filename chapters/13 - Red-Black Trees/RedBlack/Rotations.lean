import RedBlack.Core
import Mathlib.Tactic.Linarith

namespace CLRS.RedBlack

def rightRotate : Tree α → Option (Tree α)
  | .node c (.node d a x b) y e => some (.node d a x (.node c b y e))
  | _ => none

def leftRotate : Tree α → Option (Tree α)
  | .node c a x (.node d b y e) => some (.node d (.node c a x b) y e)
  | _ => none

theorem rotation_inverse {t u : Tree α} (e : rightRotate t = some u) : leftRotate u = some t := by
  cases t with
  | empty => contradiction
  | node c l x r =>
    cases l with
    | empty => contradiction
    | node d a y b => cases e; rfl

inductive RightStep : Tree α → Tree α → Prop where
  | root : RightStep (.node c (.node d a x b) y e) (.node d a x (.node c b y e))
  | left : RightStep t u → RightStep (.node c t x r) (.node c u x r)
  | right : RightStep t u → RightStep (.node c l x t) (.node c l x u)

def records : Tree α → List (Color × α)
  | .empty => []
  | .node c l x r => records l ++ (c,x) :: records r

theorem records_keys (t : Tree α) : (records t).map Prod.snd = inorder t := by
  induction t with
  | empty => rfl
  | node c l x r il ir => simp [records, inorder, il, ir]

theorem step_records {t u : Tree α} (h : RightStep t u) : records t = records u := by
  induction h with
  | root => simp [records, List.append_assoc]
  | left _ ih => simp [records, ih]
  | right _ ih => simp [records, ih]

theorem step_inorder {t u : Tree α} (h : RightStep t u) : inorder t = inorder u := by
  simpa only [records_keys] using congrArg (List.map Prod.snd) (step_records h)

theorem step_size {t u : Tree α} (h : RightStep t u) : size t = size u := by
  simpa only [size_inorder] using congrArg List.length (step_inorder h)

def rotationCount : Tree α → ℕ
  | .empty => 0
  | .node _ l _ r => rotationCount l + rotationCount r +
      (if size l = 0 then 0 else 1) + (if size r = 0 then 0 else 1)

theorem rotation_count (t : Tree α) : rotationCount t = size t - 1 := by
  induction t with
  | empty => rfl
  | node c l x r il ir =>
    simp only [rotationCount, size, il, ir]
    split <;> split <;> omega

/-- All depths in alpha, beta, gamma have offsets (1,2,2) before a
left rotation and (2,2,1) afterward. -/
def depthEntries : Tree α → ℕ → List (α × ℕ)
  | .empty, _ => []
  | .node _ l x r, d => depthEntries l (d+1) ++ (x,d) :: depthEntries r (d+1)

theorem depth_left_rotate (a b e : Tree α) (c d : Color) (x y : α) (off : ℕ) :
    depthEntries (.node c a x (.node d b y e)) off =
      depthEntries a (off+1) ++ (x,off) :: (depthEntries b (off+2) ++
        (y,off+1) :: depthEntries e (off+2)) ∧
    depthEntries (.node d (.node c a x b) y e) off =
      (depthEntries a (off+2) ++ (x,off+1) :: depthEntries b (off+2)) ++
        (y,off) :: depthEntries e (off+1) := ⟨rfl,rfl⟩

inductive Steps (rel : Tree α → Tree α → Prop) : ℕ → Tree α → Tree α → Prop where
  | nil : Steps rel 0 t t
  | cons : rel t u → Steps rel n u v → Steps rel (n+1) t v

theorem steps_trans {rel : Tree α → Tree α → Prop} {a b c : Tree α} {n m : ℕ}
    (h : Steps rel n a b) (g : Steps rel m b c) : Steps rel (n+m) a c := by
  induction h with
  | nil => simpa using g
  | cons e _ ih => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using Steps.cons e (ih g)

def leftMass : Tree α → ℕ
  | .empty => 0
  | .node _ l _ r => leftMass l + leftMass r + size l

theorem step_leftMass {t u : Tree α} (h : RightStep t u) : leftMass u < leftMass t := by
  induction h with
  | root => simp only [leftMass, size]; omega
  | left e ih => simp only [leftMass, step_size e]; omega
  | right e ih => simp only [leftMass]; omega

theorem mass_square (t : Tree α) : leftMass t ≤ size t ^ 2 := by
  induction t with
  | empty => simp [leftMass, size]
  | node c l x r il ir =>
    simp only [leftMass, size]
    nlinarith [Nat.zero_le (size l * size r)]

theorem right_conversion_quadratic {t u : Tree α} {k : ℕ} (h : Steps RightStep k t u) :
    k ≤ size t ^ 2 := by
  have aux {a b : Tree α} {n : ℕ} (p : Steps RightStep n a b) :
      leftMass b + n ≤ leftMass a := by
    induction p with
    | nil => simp
    | cons h _ ih => have := step_leftMass h; omega
  exact (by have := aux h; omega : k ≤ leftMass t).trans (mass_square t)

def vine : List (Color × α) → Tree α
  | [] => .empty
  | (c,x) :: xs => .node c .empty x (vine xs)

def spine : Tree α → ℕ
  | .empty => 0
  | .node _ _ _ r => spine r + 1

theorem spine_le (t : Tree α) : spine t ≤ size t := by
  induction t with
  | empty => rfl
  | node c l x r il ir => simp only [spine, size]; omega

theorem spine_pos {c : Color} {l r : Tree α} {x : α} : 0 < spine (.node c l x r) := by
  simp [spine]

theorem steps_right {l a b : Tree α} {c : Color} {x : α} {k : ℕ} (h : Steps RightStep k a b) :
    Steps RightStep k (.node c l x a) (.node c l x b) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (.right h) ih

theorem to_vine (t : Tree α) : Steps RightStep (size t - spine t) t (vine (records t)) := by
  cases t with
  | empty => exact .nil
  | node c l x r =>
    cases l with
    | empty =>
      have h := to_vine r
      have count : size (.node c .empty x r) - spine (.node c .empty x r) = size r - spine r := by
        simp only [size, spine]; omega
      rw [count]
      exact steps_right h
    | node d a y b =>
      let u := Tree.node d a y (.node c b x r)
      have s : RightStep (.node c (.node d a y b) x r) u := .root
      have e := step_records s
      have sq := step_size s
      have sp : spine u = spine (.node c (.node d a y b) x r) + 1 := rfl
      have ub := spine_le u
      have eq : size (.node c (.node d a y b) x r) - spine (.node c (.node d a y b) x r) =
          (size u - spine u) + 1 := by omega
      rw [eq, e]
      exact .cons s (to_vine u)
termination_by (size t - spine t, size t)
decreasing_by
  · have := spine_le r
    simp only [size, spine]
    apply Prod.Lex.right'
    all_goals omega
  · apply Prod.Lex.left
    change size u - spine u < _
    omega

def EitherStep (a b : Tree α) := RightStep a b ∨ RightStep b a

theorem right_to_either {a b : Tree α} {k : ℕ} (h : Steps RightStep k a b) :
    Steps EitherStep k a b := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (Or.inl h) ih

theorem reverse_to_either {a b : Tree α} {k : ℕ} (h : Steps RightStep k a b) :
    Steps EitherStep k b a := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact steps_trans ih (.cons (Or.inr h) .nil)

theorem linear_conversion {a b : Tree α} (e : records a = records b) :
    ∃ k ≤ 2 * (size a - 1), Steps EitherStep k a b := by
  have ha := to_vine a
  have hb := to_vine b
  rw [← e] at hb
  have sz : size a = size b := by
    simpa [records_keys, size_inorder] using congrArg (fun l => (l.map Prod.snd).length) e
  refine ⟨_, ?_, steps_trans (right_to_either ha) (reverse_to_either hb)⟩
  cases a <;> cases b <;> simp [size, spine] at *
  all_goals omega

def plainShape : Tree α → Tree α
  | .empty => .empty
  | .node _ l x r => .node .black (plainShape l) x (plainShape r)

theorem plain_records (t : Tree α) :
    records (plainShape t) = (inorder t).map (fun x => (.black,x)) := by
  induction t with
  | empty => rfl
  | node c l x r il ir => simp [plainShape, records, inorder, il, ir]

theorem plain_size (t : Tree α) : size (plainShape t) = size t := by
  induction t with
  | empty => rfl
  | node c l x r il ir => simp [plainShape, size, il, ir]

theorem bst_linear_conversion {a b : Tree α} (e : inorder a = inorder b) :
    ∃ k ≤ 2 * (size a - 1), Steps EitherStep k (plainShape a) (plainShape b) := by
  simpa only [plain_size] using
    (linear_conversion (a := plainShape a) (b := plainShape b) (by simp [plain_records, e]))

/-- Enumerate one rotation for each nonempty child edge. -/
def rotations : Tree α → List (Tree α)
  | .empty => []
  | .node c l x r =>
    (rightRotate (.node c l x r)).toList ++ (leftRotate (.node c l x r)).toList ++
      (rotations l).map (fun l' => .node c l' x r) ++
      (rotations r).map (fun r' => .node c l x r')

theorem rotations_length (t : Tree α) : (rotations t).length = size t - 1 := by
  have aux (t : Tree α) : (rotations t).length = rotationCount t := by
    induction t with
    | empty => rfl
    | node c l x r il ir =>
      simp only [rotations, List.length_append, List.length_map, il, ir, rotationCount]
      cases l <;> cases r <;> simp [rightRotate, leftRotate, size]
      all_goals omega
  rw [aux, rotation_count]

theorem right_nonconvertible :
    ¬ ∃ k, Steps RightStep k
      (.node .black .empty (1 : ℕ) (.node .black .empty 2 .empty))
      (.node .black (.node .black .empty 1 .empty) 2 .empty) := by
  rintro ⟨k,h⟩
  have hk := right_conversion_quadratic h
  have mass {a b : Tree ℕ} {n : ℕ} (p : Steps RightStep n a b) : leftMass b ≤ leftMass a := by
    induction p with
    | nil => rfl
    | cons e _ ih => exact ih.trans (Nat.le_of_lt (step_leftMass e))
  have impossible := mass h
  simp [leftMass, size] at impossible

end CLRS.RedBlack
