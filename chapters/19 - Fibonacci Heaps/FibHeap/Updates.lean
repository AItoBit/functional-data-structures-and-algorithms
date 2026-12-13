import FibHeap.CoreConsolidate
import FibHeap.Cascade
import Mathlib.Algebra.Order.Group.Multiset

namespace CLRS.FibHeap.Updates

variable {α : Type}

/-- Paths represent handles into a persistent forest. The first index denotes
a root, and subsequent indices are child slots. -/
def replaceAt (xs : List α) (i : ℕ) (replacement : List α) : List α :=
  xs.take i ++ replacement ++ xs.drop (i+1)

theorem replaceAt_zero (x : α) (xs replacement : List α) :
    replaceAt (x::xs) 0 replacement = replacement ++ xs := rfl

structure Edit (α : Type) where
  tree : Tree α
  detached : List (Tree α)
  cutOnReturn : Bool
  cuts : ℕ

/-- After losing a child, an unmarked nonroot is marked; a previously
marked nonroot is cut by its caller. A root stops the cascade. -/
def afterLoss (isRoot marked : Bool) : Bool × Bool :=
  if isRoot then (marked,false) else (true,marked)

theorem afterLoss_root (b : Bool) : afterLoss true b = (b,false) := rfl
theorem afterLoss_first : afterLoss false false = (true,false) := rfl
theorem afterLoss_second : afterLoss false true = (true,true) := rfl

def unmark (t : Tree α) : Tree α := t.withMark false

section Ordered
variable [LinearOrder α]

/-- Decrease a key at a valid path. Return the updated subtree together with
its newly cut roots. The original root is always retained. -/
def decreasePath (key : α) (isRoot : Bool) :
    List ℕ → Tree α → Option (Edit α)
  | [], .node id old m cs =>
    if key ≤ old then some ⟨.node id key m cs,[],false,0⟩ else none
  | i :: path, .node id k m cs =>
    match cs[i]? with
    | none => none
    | some child =>
      match decreasePath key false path child with
      | none => none
      | some edit =>
        if edit.cutOnReturn || decide (edit.tree.key < k) then
          let (mark,cut) := afterLoss isRoot m
          some ⟨.node id k mark (replaceAt cs i []),
            unmark edit.tree :: edit.detached, cut, edit.cuts+1⟩
        else
          some ⟨.node id k m (replaceAt cs i [edit.tree]),edit.detached,false,edit.cuts⟩

theorem decrease_reject_increase (i : ℕ) (old new : α) (m : Bool)
    (cs : List (Tree α)) (root : Bool) (h : old < new) :
    decreasePath new root [] (.node i old m cs) = none := by
  simp [decreasePath, not_le_of_gt h]

theorem decrease_own_key (i : ℕ) (old new : α) (m : Bool)
    (cs : List (Tree α)) (root : Bool) (h : new ≤ old) :
    decreasePath new root [] (.node i old m cs) = some ⟨.node i new m cs,[],false,0⟩ := by
  simp [decreasePath, h]

def decrease (key : α) (root : ℕ) (path : List ℕ)
    (roots : List (Tree α)) : Option (List (Tree α) × ℕ) := do
  let tree ← roots[root]?
  let edit ← decreasePath key true path tree
  some (replaceAt roots root [edit.tree] ++ edit.detached, edit.cuts)

structure Removal (α : Type) where
  retained : Option (Tree α)
  promoted : List (Tree α)
  cutOnReturn : Bool
  cuts : ℕ
  oldKey : α
  removedId : ℕ
  degree : ℕ

/-- Direct deletion of a handle. The selected node disappears and its
children are promoted. Parent loss is handled by the same cascading rule. -/
def removePath (isRoot : Bool) : List ℕ → Tree α → Option (Removal α)
  | [], .node id k _ children => some ⟨none,children,false,0,k,id,children.length⟩
  | i :: path, .node id k m cs =>
    match cs[i]? with
    | none => none
    | some child =>
      match removePath false path child with
      | none => none
      | some edit =>
        match edit.retained with
        | none =>
          let (mark,cut) := afterLoss isRoot m
          some { edit with retained := some (.node id k mark (replaceAt cs i [])), cutOnReturn := cut }
        | some tree =>
          if edit.cutOnReturn then
            let (mark,cut) := afterLoss isRoot m
            some ⟨some (.node id k mark (replaceAt cs i [])), unmark tree :: edit.promoted,
              cut, edit.cuts+1, edit.oldKey, edit.removedId, edit.degree⟩
          else
            some { edit with retained := some (.node id k m (replaceAt cs i [tree])), cutOnReturn := false }

def remove (root : ℕ) (path : List ℕ) (roots : List (Tree α)) :
    Option (List (Tree α) × Removal α) := do
  let tree ← roots[root]?
  let edit ← removePath true path tree
  some (replaceAt roots root edit.retained.toList ++ edit.promoted,edit)

def atPath : List ℕ → Tree α → Option α
  | [], p => some p.key
  | i :: path, .node _ _ _ cs => cs[i]?.bind (atPath path)

inductive KeyChange where
  | same | decrease | increase
  deriving DecidableEq, Repr

/-- Equality is a no-op, decreases use cascading cuts, and increases
delete and reinsert a singleton with the original identity. -/
def change (root : ℕ) (path : List ℕ) (key : α)
    (roots : List (Tree α)) : Option (List (Tree α) × KeyChange) := do
  let tree ← roots[root]?
  let old ← atPath path tree
  if key = old then some (roots,.same)
  else if key < old then
    let (result,_) ← decrease key root path roots
    some (result,.decrease)
  else
    let (rest,edit) ← remove root path roots
    some (.node edit.removedId key false [] :: rest,.increase)

omit [LinearOrder α] in
theorem replaceAt_mem {xs ys : List α} {i : ℕ} {a : α}
    (h : a ∈ replaceAt xs i ys) : a ∈ xs ∨ a ∈ ys := by
  simp only [replaceAt, List.mem_append] at h
  rcases h with (h | h) | h
  · exact .inl ((List.take_sublist i xs).subset h)
  · exact .inr h
  · exact .inl ((List.drop_sublist (i+1) xs).subset h)

theorem decreasePath_ordered (key : α) (root : Bool) (path : List ℕ)
    (t : Tree α) (edit : Edit α) (ord : t.Ordered)
    (h : decreasePath key root path t = some edit) :
    edit.tree.Ordered ∧ ∀ z ∈ edit.detached, z.Ordered := by
  induction path generalizing root t edit with
  | nil =>
    cases ord with
    | @node cs k id m childOrd childBounds =>
      by_cases good : key ≤ k
      · simp only [decreasePath, if_pos good, Option.some.injEq] at h
        subst edit
        exact ⟨.node childOrd (fun c hc => good.trans (childBounds c hc)), by simp⟩
      · simp [decreasePath,good] at h
  | cons i path ih =>
    cases ord with
    | @node cs k id m childOrd childBounds =>
      cases hc : cs[i]? with
      | none => simp [decreasePath,hc] at h
      | some c =>
        cases he : decreasePath key false path c with
        | none => simp [decreasePath,hc,he] at h
        | some e =>
          obtain ⟨eOrd,eDetached⟩ := ih false c e (childOrd c (List.mem_of_getElem? hc)) he
          by_cases b : (e.cutOnReturn || decide (e.tree.key < k)) = true
          · simp only [decreasePath,hc,he,if_pos b,Option.some.injEq] at h
            subst edit
            refine ⟨.node ?_ ?_, ?_⟩
            · intro z hz
              exact childOrd z ((replaceAt_mem hz).resolve_right (by simp))
            · intro z hz
              exact childBounds z ((replaceAt_mem hz).resolve_right (by simp))
            · intro z hz
              rcases List.mem_cons.mp hz with rfl | hz
              · exact Tree.ordered_withMark _ false eOrd
              · exact eDetached _ hz
          · simp only [decreasePath,hc,he,if_neg b,Option.some.injEq] at h
            subst edit
            refine ⟨.node ?_ ?_, eDetached⟩
            · intro z hz
              rcases replaceAt_mem hz with hz | hz
              · exact childOrd _ hz
              · simpa only [List.mem_singleton.mp hz] using eOrd
            · intro z hz
              rcases replaceAt_mem hz with hz | hz
              · exact childBounds _ hz
              · obtain rfl := List.mem_singleton.mp hz
                exact le_of_not_gt (fun less => b (by simp [less]))

end Ordered

def contents (cs : List (Tree α)) : Multiset α := Tree.forestKeys cs

@[simp] theorem contents_nil : contents ([] : List (Tree α)) = 0 := by
  simp [contents,Tree.forestKeys]

@[simp] theorem contents_cons (c : Tree α) (cs : List (Tree α)) :
    contents (c::cs) = (c.keys : Multiset α) + contents cs := by
  simp [contents,Tree.forestKeys]

@[simp] theorem contents_append (cs ds : List (Tree α)) :
    contents (cs ++ ds) = contents cs + contents ds := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [ih,add_assoc]

@[simp] theorem node_keys (id : ℕ) (k : α) (m : Bool) (cs : List (Tree α)) :
    ((Tree.node id k m cs).keys : Multiset α) = {k} + contents cs := by
  rw [Tree.keys]
  rfl

@[simp] theorem unmark_keys (t : Tree α) : (unmark t).keys = t.keys := by
  exact Tree.keys_withMark _ _

theorem replaceAt_contents {cs : List (Tree α)} {i : ℕ} {c : Tree α}
    (h : cs[i]? = some c) (new : List (Tree α)) :
    contents (replaceAt cs i new) + (c.keys : Multiset α) = contents cs + contents new := by
  induction cs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero =>
      have e : x = c := by simpa using h
      subst x
      simp only [replaceAt_zero,contents_append,contents_cons]
      ac_rfl
    | succ i =>
      have e : xs[i]? = some c := by simpa using h
      have ih := ih e
      change contents (x :: replaceAt xs i new) + _ = _
      simp only [contents_cons,add_assoc]
      rw [ih]

/-- Every deletion result accounts for all old keys, with exactly the
reported key removed and with promoted children included in the output. -/
theorem removePath_conserves (path : List ℕ) (root : Bool) (t : Tree α)
    (out : Removal α) (h : removePath root path t = some out) :
    contents out.retained.toList + contents out.promoted + {out.oldKey} = (t.keys : Multiset α) := by
  induction path generalizing root t out with
  | nil =>
    cases t with
    | node id k m cs =>
      simp only [removePath,Option.some.injEq] at h
      subst out
      simp [add_comm]
  | cons i path ih =>
    cases t with
    | node id k m cs =>
      cases hc : cs[i]? with
      | none => simp [removePath,hc] at h
      | some c =>
        cases he : removePath false path c with
        | none => simp [removePath,hc,he] at h
        | some edit =>
          have rec := ih false c edit he
          cases hr : edit.retained with
          | none =>
            have rep := replaceAt_contents hc ([] : List (Tree α))
            simp only [contents_nil,add_zero] at rep
            simp only [removePath,hc,he,Option.bind_some,hr,Option.some.injEq] at h
            subst out
            simp only [Option.toList_some,contents_cons,contents_nil,add_zero,node_keys]
            rw [hr] at rec
            simp only [Option.toList_none, contents_nil, zero_add] at rec
            calc
              _ = {k} + (contents (replaceAt cs i []) + (contents edit.promoted + {edit.oldKey})) :=
                by ac_rfl
              _ = _ := by rw [rec,rep]
          | some tree =>
            rw [hr] at rec
            simp only [Option.toList_some, contents_cons, contents_nil, add_zero] at rec
            by_cases b : edit.cutOnReturn = true
            · have rep := replaceAt_contents hc ([] : List (Tree α))
              simp only [contents_nil,add_zero] at rep
              simp only [removePath,hc,he,Option.bind_some,hr,b,if_true,Option.some.injEq] at h
              subst out
              simp only [Option.toList_some,contents_cons,contents_nil,add_zero,node_keys,unmark_keys]
              calc
                _ = {k} + (contents (replaceAt cs i []) +
                    ((tree.keys : Multiset α) + contents edit.promoted + {edit.oldKey})) := by ac_rfl
                _ = _ := by rw [rec,rep]
            · have rep := replaceAt_contents hc [tree]
              simp only [contents_cons,contents_nil,add_zero] at rep
              simp only [removePath,hc,he,Option.bind_some,hr,b,Bool.false_eq_true,if_false,Option.some.injEq] at h
              subst out
              simp only [Option.toList_some,contents_cons,contents_nil,add_zero,node_keys]
              apply add_left_cancel (a := (tree.keys : Multiset α))
              calc
                _ = {k} + (contents (replaceAt cs i [tree]) +
                    ((tree.keys : Multiset α) + contents edit.promoted + {edit.oldKey})) := by ac_rfl
                _ = _ := by rw [rec,rep]; ac_rfl

theorem decreasePath_contents [LinearOrder α] (path : List ℕ) (root : Bool)
    (t : Tree α) (key : α) (out : Edit α) (old : α)
    (loc : atPath path t = some old) (h : decreasePath key root path t = some out) :
    (out.tree.keys : Multiset α) + contents out.detached + {old} =
      (t.keys : Multiset α) + {key} := by
  induction path generalizing root t out with
  | nil =>
    cases t with
    | node id k m cs =>
      simp only [atPath,Tree.key,Option.some.injEq] at loc
      subst k
      by_cases good : key ≤ old
      · simp only [decreasePath,if_pos good,Option.some.injEq] at h
        subst out
        simp only [contents_nil,add_zero,node_keys]
        ac_rfl
      · simp [decreasePath,good] at h
  | cons i path ih =>
    cases t with
    | node id k m cs =>
      cases hc : cs[i]? with
      | none => simp [decreasePath,hc] at h
      | some c =>
        simp only [atPath,hc,Option.bind] at loc
        cases he : decreasePath key false path c with
        | none => simp [decreasePath,hc,he] at h
        | some edit =>
          have rec := ih false c edit loc he
          by_cases b : (edit.cutOnReturn || decide (edit.tree.key < k)) = true
          · have rep := replaceAt_contents hc ([] : List (Tree α))
            simp only [contents_nil,add_zero] at rep
            simp only [decreasePath,hc,he,if_pos b,Option.some.injEq] at h
            subst out
            simp only [node_keys,contents_cons,unmark_keys]
            calc
              _ = {k} + (contents (replaceAt cs i []) +
                    ((edit.tree.keys : Multiset α) + contents edit.detached + {old})) := by ac_rfl
              _ = _ := by rw [rec, ← add_assoc (contents (replaceAt cs i [])), rep, add_assoc]
          · have rep := replaceAt_contents hc [edit.tree]
            simp only [contents_cons,contents_nil,add_zero] at rep
            simp only [decreasePath,hc,he,if_neg b,Option.some.injEq] at h
            subst out
            simp only [node_keys]
            apply add_left_cancel (a := (edit.tree.keys : Multiset α))
            calc
              _ = {k} + (contents (replaceAt cs i [edit.tree]) +
                    ((edit.tree.keys : Multiset α) + contents edit.detached + {old})) := by ac_rfl
              _ = _ := by rw [rec, ← add_assoc (contents (replaceAt cs i [edit.tree])), rep]; ac_rfl

theorem remove_conserves (roots : List (Tree α)) (root : ℕ) (path : List ℕ)
    (out : List (Tree α)) (edit : Removal α) (h : remove root path roots = some (out,edit)) :
    contents out + {edit.oldKey} = contents roots := by
  cases ht : roots[root]? with
  | none => simp [remove,ht, Option.bind] at h
  | some tree =>
    cases he : removePath true path tree with
    | none => simp [remove,ht,he, Option.bind] at h
    | some e =>
      simp [remove,ht,he, Option.bind] at h
      obtain ⟨rfl,rfl⟩ := h
      have r := replaceAt_contents ht e.retained.toList
      have q := removePath_conserves path true tree e he
      simp only [contents_append]
      apply add_left_cancel (a := contents e.retained.toList)
      calc
        _ = contents (replaceAt roots root e.retained.toList) +
              (contents e.retained.toList + contents e.promoted + {e.oldKey}) := by ac_rfl
        _ = _ := by rw [q,r]; ac_rfl

section Ordered
variable [LinearOrder α]

/-- Cached-min wrappers for the executable reference forest. `pack`
recomputes the minimum after rebuilding the persistent path. -/
def decreaseKey (h : Heap α) (root : ℕ) (path : List ℕ) (key : α) : Option (Heap α) :=
  (decrease key root path h.roots).map fun out => Heap.pack out.1

def deleteKey (h : Heap α) (root : ℕ) (path : List ℕ) : Option (Heap α) :=
  if root = 0 ∧ path = [] then h.extractMin.map Prod.snd
  else (remove root path h.roots).map fun out => Heap.pack out.1

def changeKey (h : Heap α) (root : ℕ) (path : List ℕ) (key : α) : Option (Heap α) :=
  (change root path key h.roots).map fun (out, kind) =>
    match kind with
    | .same => h
    | _ => Heap.pack out

end Ordered

/-- The chapter's standard deletion for integer keys uses an artificial
key strictly smaller than the cached minimum in place of negative infinity. -/
def deleteViaMinimum (h : Heap ℤ) (root : ℕ) (path : List ℕ) : Option (Heap ℤ) := do
  let minimum ← h.minimum
  let lowered ← decreaseKey h root path (minimum.key-1)
  (lowered.extractMin).map Prod.snd

/-- A regression example in which the first loss marks a nonroot and the
second loss cuts it. -/
def cascadeExample : Tree ℕ :=
  .node 0 0 false [.node 1 4 false [.node 2 6 false [], .node 3 8 false []]]

def exampleCuts : Option (ℕ × ℕ) := do
  let (p,first) ← decrease 1 0 [0,0] [cascadeExample]
  let (_,second) ← decrease 2 0 [0,0] p
  some (first,second)

theorem example_cascades : exampleCuts = some (1,2) := by decide

end CLRS.FibHeap.Updates
