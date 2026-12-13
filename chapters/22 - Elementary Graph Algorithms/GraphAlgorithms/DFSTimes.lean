import GraphAlgorithms.DFS

namespace CLRS.GraphAlgorithms.DFS

@[simp] theorem events_nil {p : Option α} : events p [] = [] := by
  rw [events.eq_def]

@[simp] theorem events_cons (p : Option α) (t : Tree α) (ts : Forest α) :
    events p (t :: ts) = t.events p ++ events p ts := by
  rw [events.eq_def]

@[simp] theorem events_node (p : Option α) (v : α) (cs : Forest α) :
    (Tree.node v cs).events p = Event.enter v p :: events (some v) cs ++ [.leave v] := by
  rw [Tree.events.eq_def]

def width (f : Forest α) := 2 * (preorder f).length

theorem events_length (p : Option α) (f : Forest α) :
    (events p f).length = width f := by
  cases h : f with
  | nil => simp [width]
  | cons t ts =>
    cases t with
    | node v cs =>
      simp only [events_cons,events_node, List.length_append,List.length_cons, List.length_nil]
      have a := events_length (some v) cs
      have b := events_length p ts
      simp only [width, preorder_cons, Tree.preorder_node, List.length_cons,List.length_append] at *
      omega
termination_by sizeOf f
decreasing_by all_goals (simp_all; omega)

/-- An interval in the depth-first forest, measured from starting time k.
The two boundaries are respectively discovery and finish events. -/
inductive Site : Nat → Forest α → α → Nat → Nat → Prop
  | root : Site k (.node x cs :: ts) x k (k+width cs+1)
  | child : Site (k+1) cs u d f → Site k (.node x cs :: ts) u d f
  | sibling : Site (k+width cs+2) ts u d f → Site k (.node x cs :: ts) u d f

theorem Site.bounds {k : ℕ} {ts : Forest α} {u : α} {d f : ℕ} (h : Site k ts u d f) :
    k ≤ d ∧ d < f ∧ f < k + width ts := by
  induction h with
  | root =>
    simp only [width,preorder_cons,Tree.preorder_node,List.length_append,List.length_cons]
    omega
  | child _ ih =>
    simp only [width,preorder_cons,Tree.preorder_node,List.length_append,List.length_cons] at *
    omega
  | sibling _ ih =>
    simp only [width,preorder_cons,Tree.preorder_node,List.length_append,List.length_cons] at *
    omega

theorem Site.mem {k : ℕ} {ts : Forest α} {u : α} {d f : ℕ} (h : Site k ts u d f) :
    u ∈ preorder ts := by
  induction h with
  | root => simp
  | child _ ih => simp [ih]
  | sibling _ ih => simp [ih]

theorem site_exists (k : ℕ) (ts : Forest α) (u : α) (mem : u ∈ preorder ts) :
    ∃ d f, Site k ts u d f := by
  cases h : ts with
  | nil => simp [h] at mem
  | cons t ts =>
    cases t with
    | node x cs =>
      rw [h] at mem
      simp only [preorder_cons, Tree.preorder_node,List.mem_append,List.mem_cons] at mem
      rcases mem with (rfl | mem) | mem
      · exact ⟨_,_,.root⟩
      · obtain ⟨d,f,loc⟩ := site_exists (k+1) cs u mem
        exact ⟨d,f,.child loc⟩
      · obtain ⟨d,f,loc⟩ := site_exists (k+width cs+2) ts u mem
        exact ⟨d,f,.sibling loc⟩
termination_by sizeOf ts
decreasing_by all_goals (simp_all; omega)

theorem Site.parenthesis {k : ℕ} {ts : Forest α} {u v : α} {d f d' f' : ℕ}
    (hu : Site k ts u d f) (hv : Site k ts v d' f') :
    (u = v ∧ d = d' ∧ f = f') ∨ f < d' ∨ f' < d ∨
      (d < d' ∧ f' < f) ∨ (d' < d ∧ f < f') := by
  induction hu generalizing v d' f' with
  | root =>
    cases hv with
    | root => exact .inl ⟨rfl,rfl,rfl⟩
    | child h =>
      have ⟨_,_,_⟩ := h.bounds
      exact .inr (.inr (.inr (.inl ⟨by omega,by omega⟩)))
    | sibling h => exact .inr (.inl (by have := h.bounds.1; omega))
  | child h ih =>
    have ⟨_,_,_⟩ := h.bounds
    cases hv with
    | root => exact .inr (.inr (.inr (.inr ⟨by omega,by omega⟩)))
    | child h' => exact ih h'
    | sibling h' => exact .inr (.inl (by have := h'.bounds.1; omega))
  | sibling h ih =>
    have hb := h.bounds.1
    cases hv with
    | root => exact .inr (.inr (.inl (by omega)))
    | child h' => exact .inr (.inr (.inl (by have := h'.bounds.2.2; omega)))
    | sibling h' => exact ih h'

theorem Explore.edge_no_late_cross [DecidableEq α] {adj : α → List α}
    {xs : List α} {s t : Finset α} {trees : Forest α}
    (e : Explore adj xs s t trees) {u v : α} {k d f d' f' : ℕ}
    (hu : Site k trees u d f) (hv : Site k trees v d' f') (edge : v ∈ adj u) :
    ¬ f < d' := by
  induction e generalizing k d f d' f' with
  | nil => cases hu
  | skip _ _ ih => exact ih hu hv
  | visit _ child tail ihc ihr =>
    cases hu with
    | root =>
      cases hv with
      | root => omega
      | child loc => have := loc.bounds; omega
      | sibling loc => exact False.elim (tail.fresh v loc.mem (child.candidates v edge))
    | child loc =>
      cases hv with
      | root => have := loc.bounds; omega
      | child other => exact ihc loc other
      | sibling other => exact False.elim (tail.fresh v other.mem (child.closed u loc.mem v edge))
    | sibling loc =>
      cases hv with
      | root => have := loc.bounds; omega
      | child other => have a := loc.bounds; have b := other.bounds; omega
      | sibling other => exact ihr loc other


theorem events_missing [DecidableEq α] (p : Option α) (ts : Forest α) (u : α)
    (b : Bool) (h : u ∉ preorder ts) :
    (events p ts).findIdx? (atEvent u b) = none := by
  cases eq : ts with
  | nil => simp
  | cons t ts =>
    cases t with
    | node v cs =>
      rw [eq] at h
      simp only [preorder_cons,Tree.preorder_node,List.mem_append,List.mem_cons,not_or] at h
      have ch := events_missing (some v) cs u b h.1.2
      have ta := events_missing p ts u b h.2
      simp [atEvent,h.1.1,ch,ta]
termination_by sizeOf ts
decreasing_by all_goals (simp_all; omega)

theorem Site.findIdx [DecidableEq α] {ts : Forest α} {k d f : ℕ} {u : α}
    (loc : Site k ts u d f) (distinct : (preorder ts).Nodup) (p : Option α) :
    (events p ts).findIdx? (atEvent u true) = some (d-k) ∧
      (events p ts).findIdx? (atEvent u false) = some (f-k) := by
  induction loc generalizing p with
  | @root k x cs ts =>
    simp only [preorder_cons,Tree.preorder_node,List.cons_append,List.nodup_cons,
      List.mem_append,not_or] at distinct
    have ch := events_missing (some x) cs x false distinct.1.1
    simp [atEvent,ch,events_length]
    omega
  | @child k cs u d f x ts loc ih =>
    simp only [preorder_cons,Tree.preorder_node,List.cons_append,List.nodup_cons,
      List.mem_append,not_or,List.nodup_append] at distinct
    have ne : u ≠ x := fun e => distinct.1.1 (e ▸ loc.mem)
    obtain ⟨de,fi⟩ := ih distinct.2.1 (some x)
    have bd := loc.bounds
    simp [atEvent,ne,de,fi]
    omega
  | @sibling k cs ts u d f x loc ih =>
    simp only [preorder_cons,Tree.preorder_node,List.cons_append,List.nodup_cons,
      List.mem_append,not_or,List.nodup_append] at distinct
    have ne : u ≠ x := fun e => distinct.1.2 (e ▸ loc.mem)
    have miss : u ∉ preorder cs := fun h => (List.disjoint_left.mp distinct.2.2.2) h loc.mem
    have ch₁ := events_missing (some x) cs u true miss
    have ch₂ := events_missing (some x) cs u false miss
    obtain ⟨de,fi⟩ := ih distinct.2.2.1 p
    have bd := loc.bounds
    simp [atEvent,ne,ch₁,ch₂,de,fi,events_length]
    omega

theorem timestamps (adj : Fin n → List (Fin n)) (order : List (Fin n))
    (all : ∀ x, x ∈ order) (u : Fin n) :
    ∃ d f, (run adj order).discover u = some d ∧ (run adj order).finish u = some f ∧
      0 < d ∧ d < f ∧ f ≤ width (forest adj order) := by
  obtain ⟨d,f,h⟩ := site_exists 0 _ u (forest_complete adj order all u)
  have bd := h.bounds
  have spec := h.findIdx (forest_spec adj order).nodup none
  refine ⟨d+1,f+1,?_,?_,by omega,by omega,by omega⟩
  · simp [run,State.discover,spec.1]
  · simp [run,State.finish,spec.2]

inductive EdgeKind
  | tree | back | forward | cross
  deriving DecidableEq, Repr

def classify [DecidableEq α] (s : State α) (u v : α) : EdgeKind :=
  if s.parent v = some u then .tree
  else if (s.discover v).getD 0 ≤ (s.discover u).getD 0 ∧
      (s.finish u).getD 0 ≤ (s.finish v).getD 0 then .back
  else if (s.discover u).getD 0 < (s.discover v).getD 0 ∧
      (s.finish v).getD 0 < (s.finish u).getD 0 then .forward
  else .cross

/-- Figure 22.4, vertices in the order u,v,w,x,y,z. -/
def exampleAdj : Fin 6 → List (Fin 6) := fun x =>
  match x.val with
  | 0 => [1,3]
  | 1 => [4]
  | 2 => [4,5]
  | 3 => [1]
  | 4 => [3]
  | _ => [5]

def exampleRun := run exampleAdj [0,1,2,3,4,5]

def exampleTimes := ([0,1,2,3,4,5] : List (Fin 6)).map
  (fun u => (exampleRun.discover u, exampleRun.finish u))

#eval exampleTimes


theorem parent_missing [DecidableEq α] (p : Option α) (ts : Forest α) (u : α)
    (h : u ∉ preorder ts) : (State.mk (events p ts)).parent u = none := by
  cases eq : ts with
  | nil => simp [State.parent]
  | cons t ts =>
    cases t with
    | node v cs =>
      rw [eq] at h
      simp only [preorder_cons,Tree.preorder_node,List.mem_append,List.mem_cons,not_or] at h
      have ch := parent_missing (some v) cs u h.1.2
      have tail := parent_missing p ts u h.2
      simp only [State.parent] at ch tail
      simp [State.parent,List.findSome?_append,List.findSome?_cons,h.1.1,ch,tail]
termination_by sizeOf ts
decreasing_by all_goals (simp_all; omega)

theorem Site.parent_nested [DecidableEq α] {ts : Forest α} {k d f : ℕ} {u : α}
    (loc : Site k ts u d f) (distinct : (preorder ts).Nodup) (p : Option α) (v : α)
    (par : (State.mk (events p ts)).parent u = some v) :
    p = some v ∨ ∃ e g, Site k ts v e g ∧ e < d ∧ f < g := by
  induction loc generalizing p with
  | @root k x cs ts =>
    simp only [preorder_cons,Tree.preorder_node,List.cons_append,List.nodup_cons,
      List.mem_append,not_or] at distinct
    have ch := parent_missing (some x) cs x distinct.1.1
    have ta := parent_missing p ts x distinct.1.2
    simp only [State.parent] at ch ta
    cases p <;> simp [State.parent,List.findSome?_append,List.findSome?_cons,ch,ta] at par ⊢
    all_goals first | contradiction | exact Or.inl par
  | @child k cs u d f x ts loc ih =>
    simp only [preorder_cons,Tree.preorder_node,List.cons_append,List.nodup_cons,
      List.mem_append,not_or,List.nodup_append] at distinct
    have ne : u ≠ x := fun e => distinct.1.1 (e ▸ loc.mem)
    have miss : u ∉ preorder ts := fun h => (List.disjoint_left.mp distinct.2.2.2) loc.mem h
    have ta := parent_missing p ts u miss
    simp only [State.parent] at ta
    have cpar : (State.mk (events (some x) cs)).parent u = some v := by
      simpa [State.parent,List.findSome?_append,List.findSome?_cons,Option.or_none,ne,ta] using par
    rcases ih distinct.2.1 (some x) cpar with eq | ⟨e,g,q,lt,hg⟩
    · have eq' : x = v := Option.some.inj eq
      subst v
      have b := loc.bounds
      exact .inr ⟨_,_,.root,by omega,by omega⟩
    · exact .inr ⟨e,g,.child q,lt,hg⟩
  | @sibling k cs ts u d f x loc ih =>
    simp only [preorder_cons,Tree.preorder_node,List.cons_append,List.nodup_cons,
      List.mem_append,not_or,List.nodup_append] at distinct
    have ne : u ≠ x := fun e => distinct.1.2 (e ▸ loc.mem)
    have miss : u ∉ preorder cs := fun h => (List.disjoint_left.mp distinct.2.2.2) h loc.mem
    have ch := parent_missing (some x) cs u miss
    simp only [State.parent] at ch
    have tpar : (State.mk (events p ts)).parent u = some v := by
      simpa [State.parent,List.findSome?_append,List.findSome?_cons,ne,ch] using par
    rcases ih distinct.2.2.1 p tpar with eq | ⟨e,g,q,lt,hg⟩
    · exact .inl eq
    · exact .inr ⟨e,g,.sibling q,lt,hg⟩

theorem Site.unique [DecidableEq α] {ts : Forest α} {k d f d' f' : ℕ} {u : α}
    (a : Site k ts u d f) (b : Site k ts u d' f') (distinct : (preorder ts).Nodup) :
    d = d' ∧ f = f' := by
  obtain ⟨da,fa⟩ := a.findIdx distinct none
  obtain ⟨db,fb⟩ := b.findIdx distinct none
  have hd := Option.some.inj (da.symm.trans db)
  have hf := Option.some.inj (fa.symm.trans fb)
  have ba := a.bounds
  have bb := b.bounds
  omega

/-- Exercise 22.3-5. The three interval shapes distinguish the four
directed edge classes, with the recorded parent breaking the nested tie. -/
theorem classify_intervals (adj : Fin n → List (Fin n)) (order : List (Fin n))
    (u v : Fin n) (edge : v ∈ adj u) {du fu dv fv : ℕ}
    (lu : Site 0 (forest adj order) u du fu) (lv : Site 0 (forest adj order) v dv fv) :
    let k := classify (run adj order) u v
    ((k = .tree ∨ k = .forward) ↔ du < dv ∧ fv < fu) ∧
    (k = .back ↔ dv ≤ du ∧ fu ≤ fv) ∧
    (k = .cross ↔ fv < du) := by
  have cert := forest_spec adj order
  have nu := cert.nodup
  obtain ⟨eu,gu⟩ := lu.findIdx nu none
  obtain ⟨ev,gv⟩ := lv.findIdx nu none
  simp only [Nat.sub_zero] at eu gu ev gv
  have b1 := lu.bounds
  have b2 := lv.bounds
  have nc := cert.edge_no_late_cross lu lv edge
  have reg := lu.parenthesis lv
  simp only [classify,State.discover,State.finish,run,eu,ev,gu,gv,Option.map_some,Option.getD_some]
  by_cases par : (State.mk (events none (forest adj order))).parent v = some u
  · have h := lv.parent_nested nu none u par
    rcases h with no | ⟨e,g,lu',lt,lg⟩
    · contradiction
    · obtain ⟨a,b⟩ := lu.unique lu' nu
      simp [par]
      omega
  · by_cases back : dv ≤ du ∧ fu ≤ fv
    · simp [par,back,show dv.succ ≤ du.succ ∧ fu.succ ≤ fv.succ by omega]
      omega
    · by_cases nested : du < dv ∧ fv < fu
      · simp [par,back,nested,show du.succ < dv.succ ∧ fv.succ < fu.succ by omega]
        omega
      · simp [par,back,nested]
        omega

end CLRS.GraphAlgorithms.DFS
