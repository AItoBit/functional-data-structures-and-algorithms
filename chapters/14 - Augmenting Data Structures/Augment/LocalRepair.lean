import Augment.Cache

namespace CLRS.Augment.LocalRepair

open CLRS.RedBlack (Color)

abbrev View (α β : Type*) := Option (Color × α × β)

/-- General local rule, including the node's color and the two children's
immediate fields. Child views are read without traversing those subtrees. -/
abbrev Rule (α β : Type*) := Color → View α β → α → View α β → β

def view : Tree α β → View α β
  | .empty => none
  | .node c _ x _ v => some (c,x,v)

def Good (rule : Rule α β) : Tree α β → Prop
  | .empty => True
  | .node c l x r v => Good rule l ∧ Good rule r ∧ v = rule c (view l) x (view r)

def make (rule : Rule α β) (c : Color) (l : Tree α β) (x : α) (r : Tree α β) :
    Tree α β :=
  .node c l x r (rule c (view l) x (view r))

theorem make_good (rule : Rule α β) (c : Color) (x : α) {l r : Tree α β}
    (hl : Good rule l) (hr : Good rule r) : Good rule (make rule c l x r) :=
  ⟨hl,hr,rfl⟩

/-- Apply an edit at a known path and recompute only the ancestors on return.
The second component counts local rule evaluations including those in the edit. -/
def repair (rule : Rule α β) (edit : Tree α β → Tree α β × ℕ) :
    List Bool → Tree α β → Tree α β × ℕ
  | [], t => edit t
  | _::_, .empty => (.empty,0)
  | false::ds, .node c l x r _ =>
    let q := repair rule edit ds l
    (make rule c q.1 x r, q.2+1)
  | true::ds, .node c l x r _ =>
    let q := repair rule edit ds r
    (make rule c l x q.1, q.2+1)

theorem repair_good (rule : Rule α β) (edit : Tree α β → Tree α β × ℕ)
    (stable : ∀ t, Good rule t → Good rule (edit t).1)
    (ds : List Bool) (t : Tree α β) (h : Good rule t) :
    Good rule (repair rule edit ds t).1 := by
  induction ds generalizing t with
  | nil => exact stable t h
  | cons d ds ih =>
    cases t with
    | empty => cases d <;> trivial
    | node c l x r v =>
      cases d
      · exact make_good rule c x (ih l h.1) h.2.1
      · exact make_good rule c x h.1 (ih r h.2.1)

theorem repair_cost (rule : Rule α β) (edit : Tree α β → Tree α β × ℕ)
    (limit : ℕ) (bounded : ∀ t, (edit t).2 ≤ limit) (ds : List Bool) (t : Tree α β) :
    (repair rule edit ds t).2 ≤ ds.length + limit := by
  induction ds generalizing t with
  | nil => simpa [repair] using bounded t
  | cons d ds ih =>
    cases t with
    | empty => simp [repair]
    | node c l x r v =>
      cases d
      · have := ih l
        simp [repair]
        omega
      · have := ih r
        simp [repair]
        omega

def reachable : List Bool → Tree α β → Prop
  | [], _ => True
  | _::_, .empty => False
  | false::ds, .node _ l _ _ _ => reachable ds l
  | true::ds, .node _ _ _ r _ => reachable ds r

theorem path_bound (ds : List Bool) (t : Tree α β) (h : reachable ds t) :
    ds.length ≤ RedBlack.height (forget t) := by
  induction ds generalizing t with
  | nil => simp
  | cons d ds ih =>
    cases t with
    | empty => cases d <;> contradiction
    | node c l x r v =>
      cases d
      · exact Nat.succ_le_succ ((ih l h).trans (le_max_left ..))
      · exact Nat.succ_le_succ ((ih r h).trans (le_max_right ..))

def leftRotate (rule : Rule α β) : Tree α β → Tree α β × ℕ
  | .node c a x (.node d b y s _) _ =>
    (make rule d (make rule c a x b) y s,2)
  | t => (t,0)

theorem rotate_good (rule : Rule α β) (t : Tree α β) (h : Good rule t) :
    Good rule (leftRotate rule t).1 := by
  cases t with
  | empty => trivial
  | node c l x r v =>
    cases r with
    | empty => exact h
    | node d b y s w => exact make_good rule d y (make_good rule c x h.1 h.2.1.1) h.2.1.2.1

theorem rotate_cost (rule : Rule α β) (t : Tree α β) : (leftRotate rule t).2 ≤ 2 := by
  cases t with
  | empty => simp [leftRotate]
  | node c l x r v => cases r <;> simp [leftRotate]

theorem rotate_at_path [LT α] (rule : Rule α β) (ds : List Bool) (t : Tree α β)
    (good : Good rule t) (path : reachable ds t) (valid : RedBlack.Valid (forget t)) :
    Good rule (repair rule (leftRotate rule) ds t).1 ∧
    (repair rule (leftRotate rule) ds t).2 ≤
      2 * Nat.log 2 (RedBlack.size (forget t) + 1) + 2 :=
  ⟨repair_good rule _ (rotate_good rule) ds t good,
    (repair_cost rule _ 2 (rotate_cost rule) ds t).trans
      (Nat.add_le_add_right ((path_bound ds t path).trans (RedBlack.height_bound valid)) _)⟩

end CLRS.Augment.LocalRepair
