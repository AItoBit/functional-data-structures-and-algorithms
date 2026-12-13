import Mathlib.Data.List.Basic

/-! Binary-tree preorder traversals and the parent-pointer implementation of
the constant-space traversal in Exercise 10.4-5. -/

namespace CLRS.Elementary.BinaryTrees

inductive Tree (ι α : Type*) where
  | empty
  | node (address : ι) (key : α) (left right : Tree ι α)
  deriving Repr

variable {ι α : Type*}

def Tree.root : Tree ι α → Option ι
  | .empty => none
  | .node x _ _ _ => some x

def size : Tree ι α → ℕ
  | .empty => 0
  | .node _ _ l r => size l + size r + 1

/-- Preorder written in accumulator form, with one emission per node. -/
def preorderInto : Tree ι α → List α → List α
  | .empty, acc => acc
  | .node _ k l r, acc => k :: preorderInto l (preorderInto r acc)

def preorder (t : Tree ι α) : List α := preorderInto t []

theorem preorderInto_append (t : Tree ι α) (acc : List α) :
    preorderInto t acc = preorder t ++ acc := by
  induction t generalizing acc with
  | empty => rfl
  | node x k l r hl hr =>
    show k :: preorderInto l (preorderInto r acc) =
      (k :: preorderInto l (preorderInto r [])) ++ acc
    rw [hl, hr, hl]
    simp [preorder, List.append_assoc]

theorem preorder_node (x : ι) (k : α) (l r : Tree ι α) :
    preorder (.node x k l r) = k :: (preorder l ++ preorder r) :=
  congrArg (List.cons k) (preorderInto_append l (preorder r))

theorem length_preorder (t : Tree ι α) : (preorder t).length = size t := by
  induction t with
  | empty => rfl
  | node x k l r hl hr =>
    rw [preorder_node]
    simp [hl, hr, size]

/-- Recursive preorder using a sink for output instead of allocating a list. -/
def recursiveForM {m : Type → Type} [Monad m] (emit : α → m PUnit) :
    Tree ι α → m PUnit
  | .empty => pure ⟨⟩
  | .node _ k l r => do
    emit k
    recursiveForM emit l
    recursiveForM emit r

theorem recursiveForM_correct {m : Type → Type} [Monad m] [LawfulMonad m]
    (emit : α → m PUnit) (t : Tree ι α) :
    recursiveForM emit t = (preorder t).forM emit := by
  induction t with
  | empty => rfl
  | node x k l r hl hr =>
    rw [preorder_node]
    simp [recursiveForM, hl, hr]

/-- Push only nonempty children, keeping the left child on top. -/
def pushTree : Tree ι α → List (Tree ι α) → List (Tree ι α)
  | .empty, pending => pending
  | t@(.node _ _ _ _), pending => t :: pending

/-- Each iteration pops a stack cell and emits its key. Fuel bounds the
iteration count and is external to the stack invariant. -/
def stackLoop : ℕ → List (Tree ι α) → List α
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, .empty :: ts => stackLoop fuel ts
  | fuel + 1, .node _ k l r :: ts =>
    k :: stackLoop fuel (pushTree l (pushTree r ts))

def stackWork (ts : List (Tree ι α)) : ℕ := (ts.map size).sum

def stackSpec (ts : List (Tree ι α)) : List α := ts.flatMap preorder

theorem pushWork (t : Tree ι α) (ts : List (Tree ι α)) :
    stackWork (pushTree t ts) = size t + stackWork ts := by
  cases t <;> simp [pushTree, stackWork, size]

theorem pushSpec (t : Tree ι α) (ts : List (Tree ι α)) :
    stackSpec (pushTree t ts) = preorder t ++ stackSpec ts := by
  cases t <;> simp [pushTree, stackSpec, preorder, preorderInto]

theorem stackLoop_correct (fuel : ℕ) (ts : List (Tree ι α))
    (h : stackWork ts ≤ fuel) (live : ∀ t ∈ ts, t.root.isSome = true) :
    stackLoop fuel ts = stackSpec ts := by
  induction fuel generalizing ts with
  | zero =>
    cases ts with
    | nil => rfl
    | cons t ts =>
      cases t with
      | empty => simp [Tree.root] at live
      | node x k l r => simp [stackWork, size] at h
  | succ fuel ih =>
    cases ts with
    | nil => rfl
    | cons t ts =>
      cases t with
      | empty => simp [Tree.root] at live
      | node x k l r =>
        have stillLive (t : Tree ι α) (ys : List (Tree ι α))
            (hy : ∀ u ∈ ys, u.root.isSome = true) :
            ∀ u ∈ pushTree t ys, u.root.isSome = true := by
          cases t <;> simp_all [pushTree, Tree.root]
        have stepWork : stackWork (pushTree l (pushTree r ts)) ≤ fuel := by
          rw [pushWork, pushWork]
          change (size l + size r + 1) + stackWork ts ≤ fuel + 1 at h
          omega
        have htail : ∀ u ∈ ts, u.root.isSome = true := by
          intro u hu
          exact live u (by simp [hu])
        rw [stackLoop, ih _ stepWork (stillLive _ _ (stillLive _ _ htail)), pushSpec, pushSpec]
        simp [stackSpec, preorder_node, List.append_assoc]

def stackPreorder (t : Tree ι α) := stackLoop (size t) (pushTree t [])

theorem stackPreorder_correct (t : Tree ι α) : stackPreorder t = preorder t := by
  unfold stackPreorder
  rw [stackLoop_correct]
  · rw [pushSpec]; simp [stackSpec]
  · rw [pushWork]; simp [stackWork]
  · cases t <;> simp [pushTree, Tree.root]

/-- Output the keys while consuming the pending stack. The sink owns the
output stream, so the procedure retains no list of emitted keys. -/
def stackForM {m : Type → Type} [Monad m] (emit : α → m PUnit) :
    ℕ → List (Tree ι α) → m PUnit
  | 0, _ | _ + 1, [] => pure ⟨⟩
  | n + 1, .empty :: ts => stackForM emit n ts
  | n + 1, .node _ k l r :: ts => do
    emit k
    stackForM emit n (pushTree l (pushTree r ts))

theorem stackForM_eq {m : Type → Type} [Monad m] (emit : α → m PUnit)
    (n : ℕ) (ts : List (Tree ι α)) :
    stackForM emit n ts = (stackLoop n ts).forM emit := by
  induction n generalizing ts with
  | zero => rfl
  | succ n ih =>
    cases ts with
    | nil => rfl
    | cons t ts =>
      cases t <;> simp [stackForM, stackLoop, ih]

theorem stackForM_correct {m : Type → Type} [Monad m] (emit : α → m PUnit)
    (t : Tree ι α) :
    stackForM emit (size t) (pushTree t []) = (preorder t).forM emit := by
  rw [stackForM_eq]
  exact congrArg (fun keys => keys.forM emit) (stackPreorder_correct t)

structure Cell (ι α : Type*) where
  key : α
  parent : Option ι
  left : Option ι
  right : Option ι

variable (heap : ι → Cell ι α)

/-- A logical tree witnessing the links in the read-only input heap. -/
def Encodes (p : Option ι) : Tree ι α → Prop
  | .empty => True
  | .node x k l r =>
    heap x = ⟨k, p, l.root, r.root⟩ ∧
    (∀ y, r.root = some y → l.root ≠ some y) ∧
    Encodes (some x) l ∧ Encodes (some x) r

inductive Phase
  | enter
  | afterLeft
  | afterRight
  deriving DecidableEq, Repr

abbrev Cursor (ι : Type*) := ι × Phase

variable [DecidableEq ι]

/-- After a subtree is finished, resume the parent in the appropriate phase.
The root's absent parent terminates the traversal. -/
def ascend (x : ι) : Option (Cursor ι) :=
  (heap x).parent.map fun p =>
    (p, if (heap p).left = some x then .afterLeft else .afterRight)

def descend (parent : ι) (child : Option ι) (nextPhase : Phase) : Cursor ι :=
  match child with
  | none => (parent, nextPhase)
  | some x => (x, .enter)

/-- Each step uses one cursor, reads at most two cells, and optionally emits a key. -/
def step (s : Cursor ι) : Option α × Option (Cursor ι) :=
  let x := s.1
  let c := heap x
  match s.2 with
  | .enter => (some c.key, some (descend x c.left .afterLeft))
  | .afterLeft => (none, some (descend x c.right .afterRight))
  | .afterRight => (none, ascend heap x)

/-- A single pass issues one optional key per step. The list models the output
stream. It is not part of the cursor storage. -/
def walk : ℕ → Option (Cursor ι) → List α
  | 0, _ => []
  | _ + 1, none => []
  | fuel + 1, some s =>
    let (out, next) := step heap s
    match out with
    | none => walk fuel next
    | some k => k :: walk fuel next

def start (t : Tree ι α) (rest : Option (Cursor ι)) : Option (Cursor ι) :=
  match t.root with
  | none => rest
  | some x => some (x, .enter)

omit [DecidableEq ι] in
theorem descend_start (t : Tree ι α) (x : ι) (p : Phase) :
    some (descend x t.root p) = start t (some (x, p)) := by
  cases t <;> rfl

theorem child_exits {x : ι} {k : α} {l r : Tree ι α} {p : Option ι}
    (encoded : Encodes heap p (.node x k l r)) :
    (∀ y, l.root = some y → ascend heap y = some (x, Phase.afterLeft)) ∧
    (∀ y, r.root = some y → ascend heap y = some (x, Phase.afterRight)) := by
  obtain ⟨cell, distinct, el, er⟩ := encoded
  constructor
  · intro y hy
    cases l with
    | empty => simp [Tree.root] at hy
    | node a b c d =>
      simp only [Tree.root, Option.some.injEq] at hy
      subst a
      simp [ascend, el.1, cell, Tree.root]
  · intro y hy
    cases r with
    | empty => simp [Tree.root] at hy
    | node a b c d =>
      simp only [Tree.root, Option.some.injEq] at hy
      subst a
      simp [ascend, er.1, cell, distinct y rfl]

theorem enter_step {x : ι} {k : α} {l r : Tree ι α} {p : Option ι}
    (encoded : Encodes heap p (.node x k l r)) :
    step heap (x, Phase.enter) = (some k, start l (some (x, Phase.afterLeft))) := by
  simp only [step, encoded.1]
  exact congrArg (Prod.mk (some k)) (descend_start l x .afterLeft)

theorem left_step {x : ι} {k : α} {l r : Tree ι α} {p : Option ι}
    (encoded : Encodes heap p (.node x k l r)) :
    step heap (x, Phase.afterLeft) = (none, start r (some (x, Phase.afterRight))) := by
  simp only [step, encoded.1]
  exact congrArg (Prod.mk none) (descend_start r x .afterRight)

theorem root_stops {t : Tree ι α} (encoded : Encodes heap none t) (x : ι)
    (hx : t.root = some x) : ascend heap x = none := by
  cases t with
  | empty => simp [Tree.root] at hx
  | node a k l r =>
    simp only [Tree.root, Option.some.injEq] at hx
    subst a
    simp [ascend, encoded.1]

def advance : ℕ → Option (Cursor ι) → Option (Cursor ι)
  | 0, position => position
  | _ + 1, none => none
  | n + 1, some position => advance n (step heap position).2

theorem advance_segment (t : Tree ι α) (parent : Option ι) (rest : Option (Cursor ι))
    (encoded : Encodes heap parent t)
    (exit : ∀ x, t.root = some x → ascend heap x = rest) (extra : ℕ) :
    advance heap (3 * size t + extra) (start t rest) = advance heap extra rest := by
  induction t generalizing parent rest extra with
  | empty => simp [size, start, Tree.root]
  | node x k l r hl hr =>
    obtain ⟨xl, xr⟩ := child_exits heap encoded
    rw [show 3 * size (.node x k l r) + extra =
        3 * size l + (3 * size r + (extra + 1) + 1) + 1 by simp [size]; omega]
    change advance heap _ (some (x, Phase.enter)) = _
    rw [advance, enter_step heap encoded]
    change advance heap (3 * size l + (3 * size r + (extra + 1) + 1))
      (start l (some (x, Phase.afterLeft))) = _
    rw [hl (some x) _ encoded.2.2.1 xl, advance, left_step heap encoded]
    change advance heap (3 * size r + (extra + 1))
      (start r (some (x, Phase.afterRight))) = _
    rw [hr (some x) _ encoded.2.2.2 xr, advance]
    simp [step, exit x rfl]

theorem parentWalk_terminates (t : Tree ι α) (encoded : Encodes heap none t) :
    advance heap (3 * size t) (start t none) = none := by
  simpa [advance] using advance_segment heap t none none encoded (root_stops heap encoded) 0

/-- Exactly three cursor transitions per node suffice. The continuation is
independent of the size and shape of the subtree just traversed. -/
theorem walk_segment (t : Tree ι α) (parent : Option ι) (rest : Option (Cursor ι))
    (encoded : Encodes heap parent t)
    (exit : ∀ x, t.root = some x → ascend heap x = rest) (extra : ℕ) :
    walk heap (3 * size t + extra) (start t rest) = preorder t ++ walk heap extra rest := by
  induction t generalizing parent rest extra with
  | empty => simp [size, start, Tree.root, preorder, preorderInto]
  | node x k l r hl hr =>
    obtain ⟨xl, xr⟩ := child_exits heap encoded
    have el := encoded.2.2.1
    have er := encoded.2.2.2
    have advance :
        walk heap (3 * size r + (extra + 1) + 1) (some (x, Phase.afterLeft)) =
          preorder r ++ walk heap extra rest := by
      rw [walk, left_step heap encoded]
      change walk heap (3 * size r + (extra + 1)) (start r (some (x, Phase.afterRight))) = _
      rw [hr (some x) _ er xr]
      rw [walk]
      simp only [step, exit x rfl]
    rw [show 3 * size (.node x k l r) + extra =
        3 * size l + (3 * size r + (extra + 1) + 1) + 1 by simp [size]; omega]
    change walk heap _ (some (x, Phase.enter)) = _
    rw [walk, enter_step heap encoded]
    change k :: walk heap _ (start l (some (x, Phase.afterLeft))) = _
    rw [hl (some x) _ el xl, advance, preorder_node]
    simp [List.append_assoc]

/-- Traversal takes a root pointer and an upper bound on the number of nodes.
Each loop iteration uses a fixed-size cursor and reads the input heap only. -/
def parentPreorder (root : Option ι) (n : ℕ) : List α :=
  walk heap (3 * n) (root.map fun x => (x, .enter))

theorem parentPreorder_correct (t : Tree ι α) (encoded : Encodes heap none t) :
    parentPreorder heap t.root (size t) = preorder t := by
  have entry : t.root.map (fun x => (x, Phase.enter)) = start t none := by
    cases t <;> rfl
  simpa [parentPreorder, entry, walk] using walk_segment heap t none none encoded (root_stops heap encoded) 0

/-- Streaming implementation. The loop retains an address, its phase, and
a counter for the supplied budget. The immutable input and output sink
are shared across iterations. -/
def walkForM {m : Type → Type} [Monad m] (emit : α → m PUnit) :
    ℕ → Option (Cursor ι) → m PUnit
  | 0, _ | _ + 1, none => pure ⟨⟩
  | n + 1, some s =>
    let (out, next) := step heap s
    match out with
    | none => walkForM emit n next
    | some key => do
      emit key
      walkForM emit n next

theorem walkForM_eq {m : Type → Type} [Monad m] (emit : α → m PUnit)
    (n : ℕ) (cursor : Option (Cursor ι)) :
    walkForM heap emit n cursor = (walk heap n cursor).forM emit := by
  induction n generalizing cursor with
  | zero => rfl
  | succ n ih =>
    cases cursor with
    | none => rfl
    | some s =>
      cases h : step heap s with
      | mk out next =>
        cases out <;> simp [walkForM, walk, h, ih]

theorem walkForM_correct {m : Type → Type} [Monad m] (emit : α → m PUnit)
    (t : Tree ι α) (encoded : Encodes heap none t) :
    walkForM heap emit (3 * size t) (t.root.map fun x => (x, .enter)) =
      (preorder t).forM emit := by
  rw [walkForM_eq]
  exact congrArg (fun keys => keys.forM emit) (parentPreorder_correct heap t encoded)


/-- Read a pointer tree up to a supplied depth. This decodes the exercise
example without assuming the unreachable rows represent a tree. -/
def readTree (fuel : ℕ) (p : Option ι) : Tree ι α :=
  match fuel, p with
  | n + 1, some x =>
    let c := heap x
    .node x c.key (readTree n c.left) (readTree n c.right)
  | _, _ => .empty

/-- Array indices and child links from Exercise 10.4-1. Rows 2 and 8 are
unreachable from root 6, so the example does not need global acyclicity. -/
def exerciseCell (i : ℕ) : Cell ℕ ℕ :=
  match i with
  | 1 => ⟨12, some 6, some 7, some 3⟩
  | 2 => ⟨15, some 8, some 8, none⟩
  | 3 => ⟨4, some 1, some 10, none⟩
  | 4 => ⟨10, some 6, some 5, some 9⟩
  | 5 => ⟨2, some 4, none, none⟩
  | 6 => ⟨18, none, some 1, some 4⟩
  | 7 => ⟨7, some 1, none, none⟩
  | 8 => ⟨14, some 2, some 6, some 2⟩
  | 9 => ⟨21, some 4, none, none⟩
  | 10 => ⟨5, some 3, none, none⟩
  | _ => ⟨0, none, none, none⟩

def exerciseTree : Tree ℕ ℕ :=
  .node 6 18
    (.node 1 12 (.node 7 7 .empty .empty)
      (.node 3 4 (.node 10 5 .empty .empty) .empty))
    (.node 4 10 (.node 5 2 .empty .empty) (.node 9 21 .empty .empty))

theorem exercise_decode : readTree exerciseCell 10 (some 6) = exerciseTree := rfl

theorem exercise_encoded : Encodes exerciseCell none exerciseTree := by
  simp [exerciseTree, Encodes, exerciseCell, Tree.root]

theorem exercise_preorder :
    preorder (readTree exerciseCell 10 (some 6)) = [18, 12, 7, 4, 5, 10, 2, 21] := by
  decide

theorem exercise_parent_walk :
    parentPreorder exerciseCell (some 6) 8 = [18, 12, 7, 4, 5, 10, 2, 21] := by
  decide

end CLRS.Elementary.BinaryTrees
