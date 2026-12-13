import FibHeap.Core
import Mathlib.Data.Multiset.OrderedMonoid

namespace CLRS.FibHeap.Prune

def afterLoss (root marked : Bool) : Bool × Bool :=
  if root then (marked,false) else (true,marked)

def unmark (p : Tree α) : Tree α := p.withMark false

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

@[simp] theorem unmark_keys (t : Tree α) : (unmark t).keys = t.keys :=
  Tree.keys_withMark _ _


structure LeafEdit (α : Type) where
  kept : Option (Tree α)
  detached : List (Tree α)
  pending : Bool
  cuts : ℕ
  key : α

/-- Descend through first children to choose one leaf. This persistent
reference exposes the structural effects of the linked implementation. -/
def removeLeaf (root : Bool) : Tree α → LeafEdit α
  | .node _ k _ [] => ⟨none,[],false,0,k⟩
  | .node i k m (c::cs) =>
    let e := removeLeaf false c
    match e.kept with
    | none =>
      let (mark,cut) := afterLoss root m
      {e with kept := some (.node i k mark cs), pending := cut}
    | some child =>
      if e.pending then
        let (mark,cut) := afterLoss root m
        ⟨some (.node i k mark cs), unmark child :: e.detached, cut, e.cuts+1, e.key⟩
      else {e with kept := some (.node i k m (child::cs)), pending := false}
termination_by p => sizeOf p
decreasing_by simp_wf; omega

def LeafEdit.forest (e : LeafEdit α) := e.kept.toList ++ e.detached

theorem pending_marked (root : Bool) (p : Tree α)
    (pend : (removeLeaf root p).pending = true) :
    ∃ c, (removeLeaf root p).kept = some c ∧ c.marked = true := by
  cases p with
  | node i k m cs =>
    cases cs with
    | nil => simp [removeLeaf] at pend
    | cons c cs =>
      simp only [removeLeaf] at pend ⊢
      cases h : (removeLeaf false c).kept <;>
      cases b : (removeLeaf false c).pending <;> cases root <;> cases m <;>
      simp_all [afterLoss,Tree.marked]

theorem detached_length (root : Bool) (p : Tree α) :
    (removeLeaf root p).detached.length = (removeLeaf root p).cuts := by
  cases p with
  | node i k m cs =>
    cases cs with
    | nil => simp [removeLeaf]
    | cons c cs =>
      have ih := detached_length false c
      simp only [removeLeaf]
      cases h : (removeLeaf false c).kept <;> cases b : (removeLeaf false c).pending <;>
        simp [afterLoss,ih]
termination_by sizeOf p
decreasing_by simp_wf; omega


theorem remove_conservation (root : Bool) (p : Tree α) :
    contents (removeLeaf root p).forest + {(removeLeaf root p).key} = (p.keys : Multiset α) := by
  cases p with
  | node i k m cs =>
    cases cs with
    | nil => simp [removeLeaf,LeafEdit.forest]
    | cons c cs =>
      have ih := remove_conservation false c
      simp only [LeafEdit.forest,contents_append] at ih
      simp only [removeLeaf,LeafEdit.forest,contents_append]
      cases h : (removeLeaf false c).kept with
      | none =>
        have rec : contents (removeLeaf false c).detached + {(removeLeaf false c).key} =
            (c.keys : Multiset α) := by simpa [h] using ih
        simp only [Option.toList_some,contents_cons,contents_nil,add_zero,node_keys]
        calc
          _ = {k} + (contents (removeLeaf false c).detached + {(removeLeaf false c).key}) +
              contents cs := by ac_rfl
          _ = _ := by rw [rec]; ac_rfl
      | some kept =>
        have rec : (kept.keys : Multiset α) + contents (removeLeaf false c).detached +
            {(removeLeaf false c).key} = (c.keys : Multiset α) := by simpa [h] using ih
        cases b : (removeLeaf false c).pending <;>
          simp only [b,Bool.false_eq_true,if_false,if_true,Option.toList_some,contents_cons,
            contents_nil,add_zero,node_keys,unmark_keys] <;>
          calc
            _ = {k} + ((kept.keys : Multiset α) + contents (removeLeaf false c).detached +
                {(removeLeaf false c).key}) + contents cs := by ac_rfl
            _ = _ := by rw [rec]; ac_rfl
termination_by sizeOf p
decreasing_by simp_wf; omega

def bit (b : Bool) : ℕ := if b then 1 else 0

@[simp] theorem marks_node (i : ℕ) (k : α) (m : Bool) (cs : List (Tree α)) :
    (Tree.node i k m cs).marks = bit m + Tree.forestMarks cs := by
  simp [Tree.marks,bit]

@[simp] theorem forestMarks_nil : Tree.forestMarks ([] : List (Tree α)) = 0 := by
  rw [Tree.forestMarks]

@[simp] theorem forestMarks_cons (p : Tree α) (ps : List (Tree α)) :
    Tree.forestMarks (p::ps) = p.marks + Tree.forestMarks ps := by
  rw [Tree.forestMarks]

@[simp] theorem forestMarks_append (ps qs : List (Tree α)) :
    Tree.forestMarks (ps++qs) = Tree.forestMarks ps + Tree.forestMarks qs := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [ih,Nat.add_assoc]

theorem after_loss_mark_budget (root m : Bool) :
    bit (afterLoss root m).1 + bit (afterLoss root m).2 ≤ bit m + 1 := by
  cases root <;> cases m <;> decide

theorem unmark_marked (p : Tree α) (h : p.marked = true) :
    (unmark p).marks + 1 = p.marks := by
  cases p with
  | node i k m cs =>
    change m = true at h
    subst m
    simp [unmark,Tree.withMark,Tree.marked,Tree.children,Tree.id,Tree.key,bit]
    omega

theorem kept_none (root : Bool) (p : Tree α) (h : (removeLeaf root p).kept = none) :
    (removeLeaf root p).detached = [] ∧ (removeLeaf root p).cuts = 0 := by
  cases p with
  | node i k m cs =>
    cases cs with
    | nil => simp [removeLeaf]
    | cons c cs =>
      simp only [removeLeaf] at h
      cases h' : (removeLeaf false c).kept <;>
      cases b : (removeLeaf false c).pending <;> simp [h',b] at h

/-- A pending cut reserves one mark credit; cutting a marked node clears
that mark when promoting it. A stopping loss spends at most one new mark. -/
theorem remove_marks (root : Bool) (p : Tree α) :
    Tree.forestMarks (removeLeaf root p).forest + (removeLeaf root p).cuts +
      bit (removeLeaf root p).pending ≤ p.marks+1 := by
  cases p with
  | node i k m cs =>
    cases cs with
    | nil => simp [removeLeaf,LeafEdit.forest,bit]
    | cons c cs =>
      have ih := remove_marks false c
      have hb := after_loss_mark_budget root m
      simp only [LeafEdit.forest,forestMarks_append] at ih
      simp only [removeLeaf,LeafEdit.forest,forestMarks_append,marks_node,forestMarks_cons]
      cases he : (removeLeaf false c).kept with
      | none =>
        obtain ⟨de,ct⟩ := kept_none false c he
        simp [de,ct]
        omega
      | some kept =>
        rw [he] at ih
        simp only [Option.toList_some,forestMarks_cons,forestMarks_nil,Nat.add_zero] at ih
        cases e : (removeLeaf false c).pending with
        | false =>
          simp [e,bit] at ih ⊢
          omega
        | true =>
          obtain ⟨q,hq,mq⟩ := pending_marked false c e
          rw [he] at hq
          cases hq
          have clr := unmark_marked kept mq
          simp [e,bit] at ih
          simp only [e,if_true,Option.toList_some,forestMarks_cons,forestMarks_nil,
            Nat.add_zero,marks_node]
          omega
termination_by sizeOf p
decreasing_by simp_wf; omega

theorem remove_width (root : Bool) (p : Tree α) :
    (removeLeaf root p).forest.length ≤ 1 + (removeLeaf root p).cuts := by
  have h : (removeLeaf root p).kept.toList.length ≤ 1 := by
    cases (removeLeaf root p).kept <;> simp
  simp only [LeafEdit.forest,List.length_append,detached_length]
  omega

structure Step (α : Type) where
  forest : List (Tree α)
  removed : α
  cuts : ℕ

/-- The selected minimum is the first root. Choose a leaf below a
different root when one exists. If it is the only root, its own leaf can
be deleted only when it has no children, so that the result is empty. -/
def step : List (Tree α) → Option (Step α)
  | [] => none
  | [min] =>
    let e := removeLeaf true min
    some ⟨e.forest,e.key,e.cuts⟩
  | min :: next :: rest =>
    let e := removeLeaf true next
    some ⟨min :: (e.forest ++ rest),e.key,e.cuts⟩

theorem kept_root (root : Bool) (p c : Tree α) (h : (removeLeaf root p).kept = some c) :
    c.id = p.id ∧ c.key = p.key := by
  cases p with
  | node i k m cs =>
    cases cs with
    | nil => simp [removeLeaf] at h
    | cons hd tl =>
      simp only [removeLeaf] at h
      cases he : (removeLeaf false hd).kept <;>
      cases b : (removeLeaf false hd).pending <;>
        simp only [he,b,Bool.false_eq_true,if_false,if_true,Option.some.injEq] at h <;>
        subst c <;> exact ⟨rfl,rfl⟩

theorem forest_ordered [LE α] (root : Bool) (p : Tree α) (ord : p.Ordered) :
    ∀ q ∈ (removeLeaf root p).forest, q.Ordered := by
  cases ord with
  | @node cs k i m childOrdered keyLe =>
    cases hc : cs with
    | nil => simp [removeLeaf,LeafEdit.forest]
    | cons c cs =>
      rw [hc] at childOrdered keyLe
      have co := childOrdered c (by simp)
      have key := keyLe c (by simp)
      have ih := forest_ordered false c co
      simp only [LeafEdit.forest] at ih
      have tailOrdered : ∀ q ∈ cs, q.Ordered :=
        fun q h => childOrdered q (List.mem_cons_of_mem _ h)
      have tailLe : ∀ q ∈ cs, k ≤ q.key :=
        fun q h => keyLe q (List.mem_cons_of_mem _ h)
      have parentOrdered (m' : Bool) : (Tree.node i k m' cs).Ordered :=
        .node tailOrdered tailLe
      have detached : ∀ q ∈ (removeLeaf false c).detached, q.Ordered :=
        fun q h => ih q (List.mem_append.mpr (.inr h))
      simp only [removeLeaf,LeafEdit.forest]
      cases he : (removeLeaf false c).kept with
      | none =>
        intro q hq
        have hmem : q = .node i k (afterLoss root m).1 cs ∨
            q ∈ (removeLeaf false c).detached := by simpa using hq
        rcases hmem with rfl | h
        · exact parentOrdered _
        · exact detached _ h
      | some kept =>
        have ko := ih kept (List.mem_append.mpr (.inl (by simp [he])))
        have kl : k ≤ kept.key := by rw [(kept_root false c kept he).2]; exact key
        cases b : (removeLeaf false c).pending with
        | false =>
          intro q hq
          have hmem : q = .node i k m (kept::cs) ∨ q ∈ (removeLeaf false c).detached :=
            by simpa [b] using hq
          rcases hmem with rfl | h
          · refine .node (fun q h => ?_) (fun q h => ?_)
            · rcases List.mem_cons.mp h with rfl | h
              · exact ko
              · exact tailOrdered q h
            · rcases List.mem_cons.mp h with rfl | h
              · exact kl
              · exact tailLe q h
          · exact detached _ h
        | true =>
          intro q hq
          have hmem : q = .node i k (afterLoss root m).1 cs ∨
              q = unmark kept ∨ q ∈ (removeLeaf false c).detached := by simpa [b] using hq
          rcases hmem with rfl | rfl | h
          · exact parentOrdered _
          · exact Tree.ordered_withMark kept false ko
          · exact detached _ h
termination_by sizeOf p
decreasing_by simp_wf; rw [hc]; simp_wf; omega

theorem step_ordered [LE α] {ps : List (Tree α)} {s : Step α}
    (ordered : ∀ q ∈ ps, q.Ordered) (h : step ps = some s) :
    ∀ q ∈ s.forest, q.Ordered := by
  cases ps with
  | nil => simp [step] at h
  | cons p ps =>
    cases ps with
    | nil =>
      simp only [step,Option.some.injEq] at h
      subst s
      exact forest_ordered true p (ordered p (by simp))
    | cons p' ps =>
      simp only [step,Option.some.injEq] at h
      subst s
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ordered _ (by simp)
      · rcases List.mem_append.mp hq with hq | hq
        · exact forest_ordered true p' (ordered p' (by simp)) q hq
        · exact ordered q (by simp [hq])

theorem step_keeps_min {p : Tree α} {ps : List (Tree α)} {s : Step α}
    (h : step (p::ps) = some s) :
    s.forest = [] ∨ ∃ q qs, s.forest = q::qs ∧ q.id = p.id ∧ q.key = p.key := by
  cases ps with
  | nil =>
    simp only [step,Option.some.injEq] at h
    subst s
    unfold LeafEdit.forest
    cases e : (removeLeaf true p).kept with
    | none => exact .inl (by simp [e,(kept_none true p e).1])
    | some q =>
      obtain ⟨qi,qk⟩ := kept_root true p q e
      exact .inr ⟨q,(removeLeaf true p).detached,by simp [e],qi,qk⟩
  | cons q qs =>
    simp only [step,Option.some.injEq] at h
    subst s
    exact .inr ⟨p,_,rfl,rfl,rfl⟩

theorem step_conserves (ps : List (Tree α)) (out : Step α) (e : step ps = some out) :
    contents out.forest + {out.removed} = contents ps := by
  cases ps with
  | nil => simp [step] at e
  | cons p ps =>
    cases ps with
    | nil =>
      simp only [step,Option.some.injEq] at e
      subst out
      simpa using remove_conservation true p
    | cons p' ps =>
      simp only [step,Option.some.injEq] at e
      subst out
      simp only [contents_cons,contents_append]
      have h := remove_conservation true p'
      calc
        _ = (p.keys : Multiset α) +
            (contents (removeLeaf true p').forest + {(removeLeaf true p').key}) +
              contents ps := by ac_rfl
        _ = _ := by rw [h]; ac_rfl

/-- Potential for an implementation with a linked index of leaves. Each
primitive includes a fixed budget for updating leaf handles. -/
def potential (ps : List (Tree α)) : ℕ := 4*ps.length + 8*Tree.forestMarks ps

def Step.linkedWork (out : Step α) : ℕ := 4*out.cuts+4

theorem step_credit (ps : List (Tree α)) (out : Step α) (e : step ps = some out) :
    out.linkedWork + potential out.forest ≤ potential ps + 12 := by
  cases ps with
  | nil => simp [step] at e
  | cons p ps =>
    cases ps with
    | nil =>
      simp only [step,Option.some.injEq] at e
      subst out
      have marks := remove_marks true p
      have width := remove_width true p
      simp only [Step.linkedWork,potential,List.length_cons,List.length_nil,
        forestMarks_cons,forestMarks_nil,Nat.add_zero,Step.forest,Step.cuts]
      omega
    | cons p' ps =>
      simp only [step,Option.some.injEq] at e
      subst out
      have marks := remove_marks true p'
      have width := remove_width true p'
      simp only [Step.linkedWork,potential,List.length_cons,List.length_append,
        forestMarks_cons,forestMarks_append,Step.forest,Step.cuts]
      omega

structure Result (α : Type) where
  forest : List (Tree α)
  removed : List α
  linkedWork : ℕ

def run : ℕ → List (Tree α) → Result α
  | 0, ps => ⟨ps,[],0⟩
  | r+1, ps =>
    match step ps with
    | none => ⟨ps,[],0⟩
    | some out =>
      let res := run r out.forest
      ⟨res.forest,out.removed::res.removed,out.linkedWork+res.linkedWork⟩

theorem run_conserves (r : ℕ) (ps : List (Tree α)) :
    contents (run r ps).forest + ((run r ps).removed : Multiset α) = contents ps := by
  induction r generalizing ps with
  | zero => simp [run]
  | succ r ih =>
    cases e : step ps with
    | none => simp [run,e]
    | some out =>
      simp only [run,e]
      have hp := step_conserves ps out e
      have hh := ih out.forest
      change contents (run r out.forest).forest +
        (out.removed ::ₘ ((run r out.forest).removed : Multiset α)) = _
      rw [← Multiset.singleton_add]
      calc
        _ = (contents (run r out.forest).forest + ((run r out.forest).removed : Multiset α)) +
            {out.removed} := by ac_rfl
        _ = _ := by rw [hh,hp]

theorem step_iff_empty (ps : List (Tree α)) : step ps = none ↔ ps = [] := by
  cases ps with
  | nil => simp [step]
  | cons a ps => cases ps <;> simp [step]

theorem run_count (r : ℕ) (ps : List (Tree α)) :
    (run r ps).removed.length = min r (contents ps).card := by
  induction r generalizing ps with
  | zero => simp [run]
  | succ r ih =>
    cases e : step ps with
    | none =>
      rw [step_iff_empty] at e
      subst ps
      simp [run,step]
    | some out =>
      have h := congrArg Multiset.card (step_conserves ps out e)
      simp only [Multiset.card_add,Multiset.card_singleton] at h
      simp only [run,e,List.length_cons]
      rw [ih,← h,Nat.succ_min_succ]

theorem run_work (r : ℕ) (ps : List (Tree α)) :
    (run r ps).linkedWork + potential (run r ps).forest ≤
      potential ps + 12*(run r ps).removed.length := by
  induction r generalizing ps with
  | zero => simp [run]
  | succ r ih =>
    cases e : step ps with
    | none => simp [run,e]
    | some out =>
      have a := step_credit ps out e
      have b := ih out.forest
      simp only [run,e,List.length_cons]
      omega

def MinimumFirst [LE α] : List (Tree α) → Prop
  | [] => True
  | p :: ps => ∀ k ∈ contents (p::ps), p.key ≤ k

theorem step_minimum [LE α] {ps : List (Tree α)} {s : Step α}
    (ordered : MinimumFirst ps) (h : step ps = some s) : MinimumFirst s.forest := by
  cases ps with
  | nil => simp [step] at h
  | cons p ps =>
    have preserve := step_conserves (p::ps) s h
    rcases step_keeps_min h with empty | ⟨q,qs,heads,_,keys⟩
    · simp [empty,MinimumFirst]
    · rw [heads]
      intro k hk
      rw [keys]
      apply ordered
      rw [← preserve,Multiset.mem_add]
      exact .inl (heads ▸ hk)

theorem run_ordered [LE α] (r : ℕ) (ps : List (Tree α))
    (ord : ∀ q ∈ ps, q.Ordered) (min : MinimumFirst ps) :
    (∀ q ∈ (run r ps).forest, q.Ordered) ∧ MinimumFirst (run r ps).forest := by
  induction r generalizing ps with
  | zero => exact ⟨ord,min⟩
  | succ r ih =>
    cases h : step ps with
    | none => simpa [run,h] using And.intro ord min
    | some out =>
      simpa only [run,h] using ih out.forest (step_ordered ord h) (step_minimum min h)

end CLRS.FibHeap.Prune
