import RedBlack.Delete
import RedBlack.Insertion

namespace CLRS.RedBlack.Delete

/-- 13.4-1. The root is black even when the last internal node was removed. -/
theorem exercise_root_black [LinearOrder α] (k : α) (t : Tree α) :
    color (erase k t) = .black := blacken_color _

/-- 13.4-2. When the deficient child and its parent are red, absorbing the
extra black at the child restores both equal path counts and red separation. -/
theorem exercise_red_parent {l r : Tree α} {x : α} {h : ℕ}
    (hl : Balanced l h) (lc : color l = .red)
    (hr : Balanced r (h+1)) (rc : color r = .black) :
    Balanced (.node .red (blacken l) x r) (h+1) :=
  .red (blacken_red hl lc) hr (blacken_color l) rc

def exerciseStart : Tree Nat :=
  [41,38,31,12,19,8].foldl (fun t x => Insertion.insert x t) .empty

def eraseTrace [LinearOrder α] (t : Tree α) : List α → List (Tree α)
  | [] => []
  | k :: ks =>
      let next := erase k t
      next :: eraseTrace next ks

def singleton (c : Color) (k : Nat) : Tree Nat := .node c .empty k .empty

/-- 13.4-3. Every intermediate colored tree in the requested deletion order. -/
theorem exercise_trace :
    eraseTrace exerciseStart [8,12,19,31,38,41] =
      [.node .black (.node .red (singleton .black 12) 19 (singleton .black 31))
        38 (singleton .black 41),
       .node .black (.node .black .empty 19 (singleton .red 31)) 38 (singleton .black 41),
       .node .black (singleton .black 31) 38 (singleton .black 41),
       .node .black .empty 38 (singleton .red 41), singleton .black 41, .empty] := by
  rfl

/-- 13.4-4. The extra-black cursor and the tested nephews can be sentinels.
The sibling itself has positive black height and therefore is internal.
Blackening a sentinel at the root leaves it unchanged. -/
theorem exercise_sentinel {s : Tree α} {h : Nat} (hs : Balanced s (h+1)) :
    s ≠ .empty ∧ color (.empty : Tree α) = .black ∧
    redView (.empty : Tree α) = none ∧ blacken (.empty : Tree α) = .empty := by
  refine ⟨?_,rfl,rfl,rfl⟩
  intro he
  subst s
  cases hs

/-- Figure 13.7 skeletons end at the six named arbitrary subtrees. An internal
weight counts the node's color and any extra black held at that node. -/
inductive Skeleton where
  | hole
  | fork (weight : Nat) (left right : Skeleton)

def Skeleton.counts : Skeleton → List Nat
  | .hole => [0]
  | .fork w l r => (l.counts ++ r.counts).map (w + ·)

local notation "•" => Skeleton.hole
local notation:70 l " ◁" w "▷ " r => Skeleton.fork w l r

/-- 13.4-5(a), in order α, β, γ, δ, ε, ζ. -/
theorem figure_case_one :
    ((• ◁2▷ •) ◁1▷ ((• ◁1▷ •) ◁0▷ (• ◁1▷ •))).counts =
      [3,3,2,2,2,2] ∧
    (((• ◁2▷ •) ◁0▷ (• ◁1▷ •)) ◁1▷ (• ◁1▷ •)).counts =
      [3,3,2,2,2,2] := by decide

/-- 13.4-5(b). The extra black moves from the left child to the root. -/
theorem figure_case_two (c : Color) :
    ((• ◁2▷ •) ◁(charge c)▷ ((• ◁1▷ •) ◁1▷ (• ◁1▷ •))).counts =
      [charge c+2,charge c+2,charge c+2,charge c+2,charge c+2,charge c+2] ∧
    ((• ◁1▷ •) ◁(charge c+1)▷ ((• ◁1▷ •) ◁0▷ (• ◁1▷ •))).counts =
      [charge c+2,charge c+2,charge c+2,charge c+2,charge c+2,charge c+2] := by
  cases c <;> decide

/-- 13.4-5(c). The near red nephew becomes the new black sibling. -/
theorem figure_case_three (c : Color) :
    ((• ◁2▷ •) ◁(charge c)▷ ((• ◁0▷ •) ◁1▷ (• ◁1▷ •))).counts =
      [charge c+2,charge c+2,charge c+1,charge c+1,charge c+2,charge c+2] ∧
    ((• ◁2▷ •) ◁(charge c)▷ (• ◁1▷ (• ◁0▷ (• ◁1▷ •)))).counts =
      [charge c+2,charge c+2,charge c+1,charge c+1,charge c+2,charge c+2] := by
  cases c <;> decide

/-- 13.4-5(d). Rotation removes the deficit and saves all six path counts. -/
theorem figure_case_four (c c' : Color) :
    ((• ◁2▷ •) ◁(charge c)▷ ((• ◁(charge c')▷ •) ◁1▷ (• ◁0▷ •))).counts =
      [charge c+2,charge c+2,charge c+1+charge c',charge c+1+charge c',charge c+1,charge c+1] ∧
    (((• ◁1▷ •) ◁1▷ (• ◁(charge c')▷ •)) ◁(charge c)▷ (• ◁1▷ •)).counts =
      [charge c+2,charge c+2,charge c+1+charge c',charge c+1+charge c',charge c+1,charge c+1] := by
  cases c <;> cases c' <;> decide

/-- 13.4-6. Outside the deficit, red separation still holds. In particular,
a red sibling forces its parent to be black. -/
theorem exercise_red_sibling_parent (c : Color) {r : Tree α}
    (noRedRed : c = .red → color r = .black) (redSibling : color r = .red) :
    c = .black := by
  cases c with
  | black => rfl
  | red => rw [redSibling] at noRedRed; cases noRedRed rfl

def undoExample : Tree Nat := .node .black (singleton .red 5) 10 .empty

theorem undoExample_valid : Valid undoExample := by
  refine ⟨?_,rfl,⟨1,.black (.red .empty .empty rfl rfl) .empty⟩⟩
  decide

/-- 13.4-7. Inserting a third key rotates the old root down. Erasing that new
red leaf leaves the changed root in place. -/
theorem exercise_insert_erase_not_identity :
    erase 1 (Insertion.insert 1 undoExample) ≠ undoExample := by
  intro h
  have E := congrArg (fun t : Tree Nat => match t with | .empty => 0 | .node _ _ k _ => k) h
  change 5 = 10 at E
  cases E

end CLRS.RedBlack.Delete
