import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace CLRS.FibHeap

inductive Tree (α : Type)
  | node (id : ℕ) (key : α) (marked : Bool) (children : List (Tree α))
  deriving Inhabited, Repr

namespace Tree

def id : Tree α → ℕ
  | .node i _ _ _ => i

def key : Tree α → α
  | .node _ k _ _ => k

def marked : Tree α → Bool
  | .node _ _ b _ => b

def children : Tree α → List (Tree α)
  | .node _ _ _ cs => cs

def degree (p : Tree α) : ℕ := p.children.length

def withMark (p : Tree α) (b : Bool) : Tree α :=
  .node p.id p.key b p.children

mutual
  def keys : Tree α → List α
    | .node _ k _ cs => k :: forestKeys cs
  termination_by p => sizeOf p
  decreasing_by simp_wf

  def forestKeys : List (Tree α) → List α
    | [] => []
    | c::cs => keys c ++ forestKeys cs
  termination_by cs => sizeOf cs
  decreasing_by all_goals simp_wf; omega
end

theorem forestKeys_eq (cs : List (Tree α)) : forestKeys cs = cs.flatMap keys := by
  induction cs with
  | nil => simp [forestKeys]
  | cons c cs ih => simp [forestKeys,ih]

mutual
  def marks : Tree α → ℕ
    | .node _ _ b cs => (if b then 1 else 0) + forestMarks cs
  termination_by p => sizeOf p
  decreasing_by simp_wf

  def forestMarks : List (Tree α) → ℕ
    | [] => 0
    | c::cs => marks c + forestMarks cs
  termination_by cs => sizeOf cs
  decreasing_by all_goals simp_wf; omega
end

theorem forestMarks_eq (cs : List (Tree α)) : forestMarks cs = (cs.map marks).sum := by
  induction cs with
  | nil => simp [forestMarks]
  | cons c cs ih => simp [forestMarks,ih]

@[simp] theorem key_withMark (p : Tree α) (b : Bool) : (p.withMark b).key = p.key := rfl
@[simp] theorem keys_withMark (p : Tree α) (b : Bool) : (p.withMark b).keys = p.keys := by
  cases p
  simp [withMark, id, key, children, keys]

theorem marks_unmark_le (p : Tree α) : (p.withMark false).marks ≤ p.marks := by
  cases p with
  | node i k b cs =>
    cases b <;> simp [marks, withMark, id, key, children]

inductive Ordered [LE α] : Tree α → Prop
  | node : (∀ c ∈ cs, Ordered c) → (∀ c ∈ cs, k ≤ c.key) → Ordered (.node i k b cs)

theorem ordered_withMark [LE α] (p : Tree α) (b : Bool) (h : p.Ordered) :
    (p.withMark b).Ordered := by
  cases h with
  | node h hc => exact .node h hc

theorem root_le_key [Preorder α] (p : Tree α) (h : p.Ordered) (k : α) (hk : k ∈ p.keys) :
    p.key ≤ k := by
  cases hp : p with
  | node i y b cs =>
    rw [hp] at h hk
    cases h with
    | node ord comp =>
      simp only [keys, forestKeys_eq, List.mem_cons, List.mem_flatMap] at hk
      rcases hk with rfl | ⟨c,hc,hmem⟩
      · exact le_rfl
      · exact (comp c hc).trans (root_le_key c (ord c hc) k hmem)
termination_by sizeOf p
decreasing_by
  have hc' := List.sizeOf_lt_of_mem hc
  simp_all
  omega

end Tree

/-- Root-list catenation builds a single pair node. Empty operands are
discarded so flattening has linear structural work in the number of roots. -/
inductive Roots (α : Type)
  | empty
  | single (p : Tree α)
  | pair (left right : Roots α)
  deriving Inhabited, Repr

namespace Roots

def flatten : Roots α → List (Tree α)
  | .empty => []
  | .single p => [p]
  | .pair a b => a.flatten ++ b.flatten

/-- Traversal with an accumulator visits each catenation node once. -/
def prepend : Roots α → List (Tree α) → List (Tree α)
  | .empty, acc => acc
  | .single p, acc => p :: acc
  | .pair a b, acc => a.prepend (b.prepend acc)

theorem prepend_eq (r : Roots α) (acc : List (Tree α)) :
    r.prepend acc = r.flatten ++ acc := by
  induction r generalizing acc with
  | empty => rfl
  | single => rfl
  | pair a b ha hb => simp [prepend,flatten,ha,hb,List.append_assoc]

def cat : Roots α → Roots α → Roots α
  | .empty, b => b
  | a, .empty => a
  | a,b => .pair a b

@[simp] theorem flatten_cat (a b : Roots α) :
    (a.cat b).flatten = a.flatten ++ b.flatten := by
  cases a <;> cases b <;> simp [cat,flatten]

end Roots

/-- The selected minimum is stored separately from the other roots. An
empty heap is represented by none. -/
abbrev Heap (α : Type) := Option (Tree α × Roots α)

namespace Heap

def empty : Heap α := none

def minimum : Heap α → Option (Tree α)
  | none => none
  | some (p,_) => some p

def roots : Heap α → List (Tree α)
  | none => []
  | some (p,r) => p :: r.flatten

def keys (h : Heap α) : List α := h.roots.flatMap Tree.keys

def marks (h : Heap α) : ℕ := (h.roots.map Tree.marks).sum

def potential (h : Heap α) : ℕ := h.roots.length + 2*h.marks

def CachedMin [LE α] : Heap α → Prop
  | none => True
  | some (p,r) => ∀ x ∈ r.flatten, p.key ≤ x.key

def Valid [LE α] (h : Heap α) : Prop :=
  h.CachedMin ∧ ∀ x ∈ h.roots, x.Ordered

def singletonTree (p : Tree α) : Heap α := some (p,.empty)

def meld [LinearOrder α] : Heap α → Heap α → Heap α
  | none, b => b
  | a, none => a
  | some (a,as), some (b,bs) =>
    if a.key ≤ b.key then some (a, as.cat ((Roots.single b).cat bs))
    else some (b, bs.cat ((Roots.single a).cat as))

def insert [LinearOrder α] (h : Heap α) (id : ℕ) (k : α) : Heap α :=
  h.meld (singletonTree (.node id k false []))

def pack [LinearOrder α] : List (Tree α) → Heap α
  | [] => empty
  | p :: ps => (singletonTree p).meld (pack ps)

theorem meld_roots [LinearOrder α] (a b : Heap α) :
    (a.meld b).roots.Perm (a.roots ++ b.roots) := by
  cases a with
  | none => simp [meld,roots]
  | some a =>
    rcases a with ⟨p,as⟩
    cases b with
    | none => simp [meld,roots]
    | some b =>
      rcases b with ⟨q,bs⟩
      by_cases h : p.key ≤ q.key
      · simp [meld,h,roots,Roots.flatten]
      · simp only [meld,if_neg h,roots,Roots.flatten_cat,Roots.flatten,List.singleton_append]
        exact List.perm_append_comm (l₁ := q :: bs.flatten) (l₂ := p :: as.flatten)

theorem meld_cached [LinearOrder α] (a b : Heap α)
    (ha : a.CachedMin) (hb : b.CachedMin) : (a.meld b).CachedMin := by
  cases a with
  | none => simpa [meld] using hb
  | some a =>
    rcases a with ⟨p,as⟩
    cases b with
    | none => simpa [meld] using ha
    | some b =>
      rcases b with ⟨q,bs⟩
      by_cases h : p.key ≤ q.key
      · simp only [meld,if_pos h,CachedMin,Roots.flatten_cat,Roots.flatten,List.singleton_append]
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ha x hx
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact h
          · exact h.trans (hb x hx)
      · have le := le_of_lt (lt_of_not_ge h)
        simp only [meld,if_neg h,CachedMin,Roots.flatten_cat,Roots.flatten,List.singleton_append]
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hb x hx
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact le
          · exact le.trans (ha x hx)

theorem meld_valid [LinearOrder α] (a b : Heap α)
    (ha : a.Valid) (hb : b.Valid) : (a.meld b).Valid := by
  refine ⟨meld_cached a b ha.1 hb.1, ?_⟩
  intro x hx
  exact (List.mem_append.mp ((meld_roots a b).mem_iff.mp hx)).elim (ha.2 x) (hb.2 x)

theorem minimum_spec [LinearOrder α] (h : Heap α) (hv : h.Valid) (p : Tree α)
    (hp : h.minimum = some p) : p.key ∈ h.keys ∧ ∀ k ∈ h.keys, p.key ≤ k := by
  cases h with
  | none => simp [minimum] at hp
  | some h =>
    rcases h with ⟨q,r⟩
    simp only [minimum,Option.some.injEq] at hp
    subst q
    constructor
    · apply List.mem_flatMap.mpr
      refine ⟨p, List.mem_cons_self, ?_⟩
      cases p
      simp [Tree.key,Tree.keys]
    · intro k hk
      obtain ⟨x,hx,hk⟩ := List.mem_flatMap.mp hk
      have hx' := x.root_le_key (hv.2 x hx) k hk
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hx'
      · exact (hv.1 x hx).trans hx'

theorem pack_roots [LinearOrder α] (xs : List (Tree α)) : (pack xs).roots.Perm xs := by
  induction xs with
  | nil => exact .nil
  | cons p ps ih => exact (meld_roots _ _).trans (ih.cons p)

theorem pack_cache [LinearOrder α] (xs : List (Tree α)) : (pack xs).CachedMin := by
  induction xs with
  | nil => trivial
  | cons p ps ih => exact meld_cached _ _ (by simp [singletonTree,CachedMin,Roots.flatten]) ih

theorem pack_valid [LinearOrder α] (xs : List (Tree α))
    (h : ∀ t ∈ xs, Tree.Ordered t) : (pack xs).Valid :=
  ⟨pack_cache xs, fun t ht => h t ((pack_roots xs).mem_iff.mp ht)⟩

theorem meld_potential [LinearOrder α] (a b : Heap α) :
    (a.meld b).potential = a.potential + b.potential := by
  have hr := meld_roots a b
  have hl := hr.length_eq
  have hm := (hr.map Tree.marks).sum_eq
  simp only [List.length_append] at hl
  simp only [List.map_append,List.sum_append] at hm
  simp only [potential,marks]
  omega

theorem empty_potential : (empty : Heap α).potential = 0 := rfl

theorem insert_potential [LinearOrder α] (h : Heap α) (i : ℕ) (k : α) :
    (h.insert i k).potential = h.potential + 1 := by
  rw [insert,meld_potential]
  simp [singletonTree,potential,marks,roots,Roots.flatten,Tree.marks,Tree.forestMarks]

end Heap
end CLRS.FibHeap
