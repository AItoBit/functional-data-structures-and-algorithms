import Mathlib.Data.List.Basic

/-! Left-child, right-sibling forests and the compressed parent links of
Exercise 10.4-6. All operation counts refer to pointer-cell accesses. -/

namespace CLRS.Elementary.RootedTrees

inductive Forest (ι α : Type*) where
  | empty
  | tree (address : ι) (key : α) (children siblings : Forest ι α)
  deriving Repr

variable {ι α : Type*}

def Forest.first : Forest ι α → Option ι
  | .empty => none
  | .tree x _ _ _ => some x

def size : Forest ι α → ℕ
  | .empty => 0
  | .tree _ _ c s => size c + size s + 1

/-- Child addresses at one level, from left to right. -/
def row : Forest ι α → List ι
  | .empty => []
  | .tree x _ _ s => x :: row s

def streamInto : Forest ι α → List α → List α
  | .empty, acc => acc
  | .tree _ k c s, acc => k :: streamInto c (streamInto s acc)

def preorder (f : Forest ι α) : List α := streamInto f []

theorem streamInto_append (f : Forest ι α) (acc : List α) :
    streamInto f acc = preorder f ++ acc := by
  induction f generalizing acc with
  | empty => rfl
  | tree x k c s hc hs =>
    show k :: streamInto c (streamInto s acc) = (k :: streamInto c (streamInto s [])) ++ acc
    rw [hc, hs, hc]
    simp [preorder, List.append_assoc]

theorem preorder_tree (x : ι) (k : α) (c s : Forest ι α) :
    preorder (.tree x k c s) = k :: (preorder c ++ preorder s) :=
  congrArg (List.cons k) (streamInto_append c (preorder s))

theorem length_preorder (f : Forest ι α) : (preorder f).length = size f := by
  induction f with
  | empty => rfl
  | tree x k c s hc hs =>
    rw [preorder_tree]
    simp [size, hc, hs]

structure Cell (ι α : Type*) where
  key : α
  parent : Option ι
  firstChild : Option ι
  nextSibling : Option ι
  deriving Repr

variable (heap : ι → Cell ι α)

def Encodes (p : Option ι) : Forest ι α → Prop
  | .empty => True
  | .tree x k c s =>
    heap x = ⟨k, p, c.first, s.first⟩ ∧ Encodes (some x) c ∧ Encodes p s

def push (x : Option ι) (s : List ι) : List ι :=
  match x with
  | none => s
  | some a => a :: s

/-- Each iteration reads one cell and schedules at most two nodes. -/
def visit : ℕ → List ι → List α
  | 0, _ | _ + 1, [] => []
  | fuel + 1, x :: todo =>
    let cell := heap x
    cell.key :: visit fuel (push cell.firstChild (push cell.nextSibling todo))

theorem visit_segment (f : Forest ι α) (p : Option ι) (valid : Encodes heap p f)
    (tail : List ι) (extra : ℕ) :
    visit heap (size f + extra) (push f.first tail) =
      preorder f ++ visit heap extra tail := by
  induction f generalizing p tail extra with
  | empty => simp [size, push, Forest.first, preorder, streamInto]
  | tree x k c s hc hs =>
    obtain ⟨cell, ec, es⟩ := valid
    rw [show size (.tree x k c s) + extra = size c + (size s + extra) + 1 by
      simp [size]; omega]
    change visit heap _ (x :: tail) = _
    rw [visit]
    simp only [cell]
    rw [hc (some x) ec, hs p es, preorder_tree]
    simp [List.append_assoc]

def pointerPreorder (root : Option ι) (n : ℕ) : List α :=
  visit heap n (push root [])

theorem pointerPreorder_correct (f : Forest ι α) (valid : Encodes heap none f) :
    pointerPreorder heap f.first (size f) = preorder f := by
  simpa [pointerPreorder, visit] using visit_segment heap f none valid [] 0

/-- Stream preorder with at most one cell read per loop iteration. -/
def visitForM {m : Type → Type} [Monad m] (emit : α → m PUnit) :
    ℕ → List ι → m PUnit
  | 0, _ | _ + 1, [] => pure ⟨⟩
  | fuel + 1, x :: todo => do
    let cell := heap x
    emit cell.key
    visitForM emit fuel (push cell.firstChild (push cell.nextSibling todo))

theorem visitForM_eq {m : Type → Type} [Monad m] (emit : α → m PUnit)
    (fuel : ℕ) (todo : List ι) :
    visitForM heap emit fuel todo = (visit heap fuel todo).forM emit := by
  induction fuel generalizing todo with
  | zero => rfl
  | succ fuel ih =>
    cases todo <;> simp [visitForM, visit, ih]

theorem visitForM_correct {m : Type → Type} [Monad m] (emit : α → m PUnit)
    (f : Forest ι α) (valid : Encodes heap none f) :
    visitForM heap emit (size f) (push f.first []) = (preorder f).forM emit := by
  rw [visitForM_eq]
  exact congrArg (fun keys => keys.forM emit) (pointerPreorder_correct heap f valid)

/-- The second pointer is overloaded. Only the last sibling stores a parent.
The root is a last sibling with an absent parent. -/
structure CompactCell (ι α : Type*) where
  key : α
  firstChild : Option ι
  link : Option ι
  lastSibling : Bool
  deriving Repr

def compact (c : Cell ι α) : CompactCell ι α :=
  match c.nextSibling with
  | none => ⟨c.key, c.firstChild, c.parent, true⟩
  | some y => ⟨c.key, c.firstChild, some y, false⟩

def CompactCell.sibling (c : CompactCell ι α) : Option ι :=
  if c.lastSibling then none else c.link

theorem compact_sibling (c : Cell ι α) : (compact c).sibling = c.nextSibling := by
  cases h : c.nextSibling <;> simp [compact, h, CompactCell.sibling]

variable (packed : ι → CompactCell ι α)

/-- Walk horizontally over sibling links, preserving their order. -/
def rowWalk : ℕ → Option ι → List ι
  | 0, _ | _ + 1, none => []
  | fuel + 1, some x => x :: rowWalk fuel (packed x).sibling

/-- Follow sibling links until the rightmost node reveals the parent. -/
def findParent : ℕ → Option ι → Option ι × ℕ
  | 0, _ | _ + 1, none => (none, 0)
  | fuel + 1, some x =>
    let c := packed x
    if c.lastSibling then (c.link, 1)
    else
      let (parent, reads) := findParent fuel c.link
      (parent, reads + 1)

def children (n : ℕ) (x : ι) : List ι :=
  rowWalk packed n (packed x).firstChild

theorem rowWalk_correct (f : Forest ι α) (p : Option ι) (valid : Encodes heap p f)
    (fuel : ℕ) (enough : (row f).length ≤ fuel) :
    rowWalk (compact ∘ heap) fuel f.first = row f := by
  induction f generalizing fuel with
  | empty => cases fuel <;> rfl
  | tree x k c s hc hs =>
    obtain ⟨cell, ec, es⟩ := valid
    cases fuel with
    | zero => simp [row] at enough
    | succ fuel =>
      change rowWalk (compact ∘ heap) (fuel + 1) (some x) = x :: row s
      rw [rowWalk]
      simp only [Function.comp_apply, compact_sibling, cell]
      rw [hs es fuel]
      simpa [row] using enough

theorem children_correct (p : Option ι) (x : ι) (k : α) (c s : Forest ι α)
    (valid : Encodes heap p (.tree x k c s)) (fuel : ℕ) (enough : (row c).length ≤ fuel) :
    children (compact ∘ heap) fuel x = row c := by
  obtain ⟨cell, ec, es⟩ := valid
  cases sib : s.first <;>
    simpa [children, Function.comp_apply, cell, compact, sib]
      using rowWalk_correct heap c (some x) ec fuel enough

/-- The parent lookup reads exactly the rightward sibling suffix, including
the starting node. Any capacity bound large enough for that suffix works. -/
theorem findParent_correct (p : Option ι) (x : ι) (k : α) (c s : Forest ι α)
    (valid : Encodes heap p (.tree x k c s)) (fuel : ℕ) (enough : (row s).length < fuel) :
    findParent (compact ∘ heap) fuel (some x) = (p, (row s).length + 1) := by
  induction s generalizing x k c fuel with
  | empty =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      rw [findParent]
      simp [Function.comp_apply, valid.1, Forest.first, compact, row]
  | tree y a d t hd ht =>
    obtain ⟨cell, ec, es⟩ := valid
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      rw [findParent]
      simp only [Function.comp_apply, cell, compact, Forest.first, Bool.false_eq_true, if_false]
      have h : (row t).length < fuel := by
        simp [row] at enough
        omega
      rw [ht y a d es fuel h]
      rfl

end CLRS.Elementary.RootedTrees
