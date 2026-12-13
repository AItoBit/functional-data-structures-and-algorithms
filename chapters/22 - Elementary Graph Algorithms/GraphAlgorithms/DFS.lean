import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic

namespace CLRS.GraphAlgorithms.DFS

inductive Tree (α : Type) where
  | node (vertex : α) (children : List (Tree α))
  deriving Repr

abbrev Forest (α : Type) := List (Tree α)

def scan [DecidableEq α] (deepen : List α → Finset α → Finset α × Forest α)
    : List α → Finset α → Finset α × Forest α
  | [], seen => (seen, [])
  | x :: xs, seen =>
    if x ∈ seen then scan deepen xs seen
    else
      -- The argument x selects the adjacency list through deepen.
      let (afterChildren,children) := deepen [x] (insert x seen)
      let (afterRest,rest) := scan deepen xs afterChildren
      (afterRest, .node x children :: rest)

def search [DecidableEq α] (adj : α → List α) : ℕ → List α → Finset α → Finset α × Forest α
  | 0, _, seen => (seen, [])
  | n+1, roots, seen => scan (fun xs s => search adj n (xs.flatMap adj) s) roots seen

/-- A DFS run either skips a seen candidate or visits all its neighbors
before resuming the surrounding scan. -/
inductive Explore [DecidableEq α] (adj : α → List α) :
    List α → Finset α → Finset α → Forest α → Prop
  | nil : Explore adj [] s s []
  | skip : x ∈ s → Explore adj xs s t trees → Explore adj (x :: xs) s t trees
  | visit : x ∉ s → Explore adj (adj x) (insert x s) t children →
      Explore adj xs t r rest → Explore adj (x :: xs) s r (.node x children :: rest)

theorem Explore.monotone [DecidableEq α] {adj : α → List α}
    {xs : List α} {s t : Finset α} {trees : Forest α}
    (e : Explore adj xs s t trees) : s ⊆ t := by
  induction e with
  | nil => exact fun _ h => h
  | skip _ _ ih => exact ih
  | visit _ _ _ a b => exact (Finset.subset_insert _ _).trans (a.trans b)

theorem Explore.candidates [DecidableEq α] {adj : α → List α}
    {xs : List α} {s t : Finset α} {trees : Forest α}
    (e : Explore adj xs s t trees) : ∀ x ∈ xs, x ∈ t := by
  induction e with
  | nil => simp
  | @skip x s xs t trees hx e ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact e.monotone hx
    · exact ih _ hy
  | @visit s x t children xs r rest hx child tail ihc ihr =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact tail.monotone (child.monotone (Finset.mem_insert_self _ _))
    · exact ihr _ hy

theorem search_spec {n : ℕ} (adj : Fin n → List (Fin n)) (fuel : ℕ)
    (xs : List (Fin n)) (seen : Finset (Fin n)) (bound : n ≤ seen.card + fuel) :
    Explore adj xs seen (search adj fuel xs seen).1 (search adj fuel xs seen).2 := by
  induction fuel generalizing xs seen with
  | zero =>
    have eq : seen = Finset.univ := by
      apply Finset.eq_univ_of_card
      have h := Finset.card_le_univ seen
      simpa using Nat.le_antisymm h (by simpa using bound)
    simp only [search, eq]
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .skip (Finset.mem_univ _) ih
  | succ fuel ih =>
    simp only [search]
    induction xs generalizing seen with
    | nil => exact .nil
    | cons x xs rec =>
      by_cases h : x ∈ seen
      · simpa only [scan,if_pos h] using Explore.skip h (rec seen bound)
      · have increased : n ≤ (insert x seen).card + fuel := by
          rw [Finset.card_insert_of_not_mem h]
          omega
        have child := ih (adj x) (insert x seen) increased
        cases e : search adj fuel (adj x) (insert x seen) with
        | mk mid children =>
          rw [e] at child
          dsimp only at child
          have enough : n ≤ mid.card + (fuel+1) := by
            have a := Finset.card_le_card child.monotone
            rw [Finset.card_insert_of_not_mem h] at a
            omega
          have tail := rec mid enough
          have all := Explore.visit h child tail
          simpa only [scan, if_neg h, List.flatMap_cons, List.flatMap_nil, List.append_nil,e] using all

def forest (adj : Fin n → List (Fin n)) (order : List (Fin n)) : Forest (Fin n) :=
  (search adj n order ∅).2

theorem forest_spec (adj : Fin n → List (Fin n)) (order : List (Fin n)) :
    Explore adj order ∅ (search adj n order ∅).1 (forest adj order) :=
  search_spec adj n order ∅ (by simp)


mutual
  def Tree.preorder : Tree α → List α
    | .node v cs => v :: preorder cs
  termination_by t => sizeOf t
  decreasing_by simp_wf

  def preorder : Forest α → List α
    | [] => []
    | t :: ts => t.preorder ++ preorder ts
  termination_by ts => sizeOf ts
  decreasing_by all_goals (simp_wf; omega)
end

@[simp] theorem preorder_nil : preorder ([] : Forest α) = [] := by
  rw [preorder.eq_def]

@[simp] theorem preorder_cons (t : Tree α) (ts : Forest α) :
    preorder (t :: ts) = t.preorder ++ preorder ts := by
  rw [preorder.eq_def]

@[simp] theorem Tree.preorder_node (u : α) (cs : Forest α) :
    (Tree.node u cs).preorder = u :: DFS.preorder cs := by
  rw [Tree.preorder.eq_def]

inductive Event (α : Type)
  | enter (vertex : α) (parent : Option α)
  | leave (vertex : α)
  deriving DecidableEq, Repr

mutual
  def Tree.events (parent : Option α) : Tree α → List (Event α)
    | .node v cs => Event.enter v parent :: events (some v) cs ++ [.leave v]
  termination_by t => sizeOf t
  decreasing_by simp_wf

  def events (parent : Option α) : Forest α → List (Event α)
    | [] => []
    | t :: ts => t.events parent ++ events parent ts
  termination_by ts => sizeOf ts
  decreasing_by all_goals (simp_wf; omega)
end

structure State (α : Type) where
  trace : List (Event α)
  deriving Repr

def run (adj : Fin n → List (Fin n)) (order : List (Fin n)) : State (Fin n) :=
  ⟨events none (forest adj order)⟩

def atEvent [DecidableEq α] (u : α) (enter : Bool) : Event α → Bool
  | .enter v _ => enter && decide (u = v)
  | .leave v => !enter && decide (u = v)

def State.discover [DecidableEq α] (s : State α) (u : α) : Option ℕ :=
  (s.trace.findIdx? (atEvent u true)).map Nat.succ

def State.finish [DecidableEq α] (s : State α) (u : α) : Option ℕ :=
  (s.trace.findIdx? (atEvent u false)).map Nat.succ

def State.parent [DecidableEq α] (s : State α) (u : α) : Option α :=
  s.trace.findSome? (fun e => match e with
    | .enter v p => if u = v then p else none
    | .leave _ => none)

def State.finished (s : State α) : List α :=
  (s.trace.filterMap (fun e => match e with | .leave v => some v | _ => none)).reverse

theorem Explore.mem_iff [DecidableEq α] {adj : α → List α}
    {xs : List α} {s t : Finset α} {trees : Forest α} (e : Explore adj xs s t trees) :
    ∀ x, x ∈ t ↔ x ∈ s ∨ x ∈ preorder trees := by
  induction e with
  | nil => simp [preorder_nil]
  | skip _ _ ih => exact ih
  | visit _ _ _ a b =>
    intro x
    rw [b, a]
    simp only [preorder_cons, Tree.preorder_node, List.mem_append, List.mem_cons, Finset.mem_insert]
    tauto

theorem Explore.fresh [DecidableEq α] {adj : α → List α}
    {xs : List α} {s t : Finset α} {trees : Forest α} (e : Explore adj xs s t trees) :
    ∀ x ∈ preorder trees, x ∉ s := by
  induction e with
  | nil => simp [preorder_nil]
  | skip _ _ ih => exact ih
  | @visit s x t children xs r rest hx child tail ihc ihr =>
    intro y hy ins
    simp only [preorder_cons, Tree.preorder_node, List.mem_append, List.mem_cons] at hy
    rcases hy with (rfl | hy) | hy
    · exact hx ins
    · exact ihc y hy (Finset.mem_insert_of_mem ins)
    · exact ihr y hy (child.monotone (Finset.mem_insert_of_mem ins))

theorem Explore.nodup [DecidableEq α] {adj : α → List α}
    {xs : List α} {s t : Finset α} {trees : Forest α} (e : Explore adj xs s t trees) :
    (preorder trees).Nodup := by
  induction e with
  | nil => simp [preorder_nil]
  | skip _ _ ih => exact ih
  | @visit s x t children xs r rest hx child tail ihc ihr =>
    simp only [preorder_cons, Tree.preorder_node, List.cons_append, List.nodup_cons,
      List.mem_append, not_or, List.nodup_append]
    refine ⟨⟨fun h => child.fresh x h (Finset.mem_insert_self _ _),
      fun h => tail.fresh x h (child.monotone (Finset.mem_insert_self _ _))⟩,
      ihc, ihr, ?_⟩
    exact List.disjoint_left.mpr fun y hy hz => tail.fresh y hz ((child.mem_iff y).2 (.inr hy))

theorem Explore.closed [DecidableEq α] {adj : α → List α}
    {xs : List α} {s t : Finset α} {trees : Forest α} (e : Explore adj xs s t trees) :
    ∀ x ∈ preorder trees, ∀ y ∈ adj x, y ∈ t := by
  induction e with
  | nil => simp [preorder_nil]
  | skip _ _ ih => exact ih
  | @visit s x t children xs r rest hx child tail ihc ihr =>
    intro u hu y hy
    simp only [preorder_cons, Tree.preorder_node, List.mem_append, List.mem_cons] at hu
    rcases hu with (rfl | hu) | hu
    · exact tail.monotone (child.candidates y hy)
    · exact tail.monotone (ihc u hu y hy)
    · exact ihr u hu y hy

/-- A path constrained to vertices white before the relevant visit. -/
inductive WhitePath [DecidableEq α] (adj : α → List α) (seen : Finset α) : α → α → Prop
  | here : x ∉ seen → WhitePath adj seen x x
  | step : x ∉ seen → y ∈ adj x → WhitePath adj seen y z → WhitePath adj seen x z

theorem Explore.white_path [DecidableEq α] {adj : α → List α}
    {xs : List α} {s t : Finset α} {trees : Forest α}
    (e : Explore adj xs s t trees) {x z : α} (path : WhitePath adj s x z)
    (hx : x ∈ t) : z ∈ preorder trees := by
  induction path with
  | here white => exact ((e.mem_iff _).1 hx).resolve_left white
  | step white edge _ ih =>
    exact ih (e.closed _ (((e.mem_iff _).1 hx).resolve_left white) _ edge)

theorem Explore.visit_white_path [DecidableEq α] {adj : α → List α}
    {x z : α} {s t : Finset α} {children : Forest α}
    (e : Explore adj (adj x) (insert x s) t children)
    (path : WhitePath adj s x z) :
    z ∈ (Tree.node x children).preorder := by
  -- Closure holds after adding the root itself back to the preorder.
  have reach {u v} (p : WhitePath adj s u v) (hu : u ∈ t) : v ∈ t ∧ v ∉ s := by
    induction p with
    | here h => exact ⟨hu,h⟩
    | @step a b c white edge p ih =>
      apply ih
      rcases (e.mem_iff a).1 hu with hs | sub
      · rcases Finset.mem_insert.mp hs with rfl | hs
        · exact e.candidates _ edge
        · exact (white hs).elim
      · exact e.closed _ sub _ edge
  obtain ⟨hit,white⟩ := reach path (e.monotone (Finset.mem_insert_self _ _))
  simp only [Tree.preorder_node, List.mem_cons]
  rcases (e.mem_iff _).1 hit with hx | hx
  · exact .inl ((Finset.mem_insert.mp hx).resolve_right white)
  · exact .inr hx

theorem forest_complete (adj : Fin n → List (Fin n)) (order : List (Fin n))
    (all : ∀ x, x ∈ order) : ∀ x, x ∈ preorder (forest adj order) := by
  intro x
  have e := forest_spec adj order
  exact ((e.mem_iff x).1 (e.candidates x (all x))).resolve_left (by simp)

end CLRS.GraphAlgorithms.DFS
