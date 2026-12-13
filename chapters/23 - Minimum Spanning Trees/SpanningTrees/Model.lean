import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Basic

namespace CLRS.SpanningTrees

variable {E V : Type*} [DecidableEq E]

/-- Edges are identified independently of their unordered endpoints.
This representation permits parallel edges. -/
def Joins (ends : E → V × V) (e : E) (x y : V) : Prop :=
  ends e = (x,y) ∨ ends e = (y,x)

omit [DecidableEq E] in
theorem Joins.symm {ends : E → V × V} {e : E} {x y : V} (h : Joins ends e x y) :
    Joins ends e y x := Or.symm h

inductive Walk (ends : E → V × V) (edges : Finset E) : V → List V → V → Prop
  | nil (x : V) : Walk ends edges x [] x
  | cons : e ∈ edges → Joins ends e x y → Walk ends edges y ys z →
      Walk ends edges x (y::ys) z

def Reach (ends : E → V × V) (edges : Finset E) (x y : V) : Prop :=
  ∃ vs, Walk ends edges x vs y

def Connected (ends : E → V × V) (edges : Finset E) : Prop :=
  ∀ x y, Reach ends edges x y

/-- A spanning tree is an edge-minimal connected spanning subgraph. -/
def Tree (ends : E → V × V) (edges : Finset E) : Prop :=
  Connected ends edges ∧ ∀ e ∈ edges, ¬ Connected ends (edges.erase e)

omit [DecidableEq E] in
theorem Walk.mono {ends : E → V × V} {s t : Finset E} {x y : V} {vs : List V}
    (h : Walk ends s x vs y) (sub : s ⊆ t) : Walk ends t x vs y := by
  induction h with
  | nil x => exact .nil x
  | cons e j _ ih => exact .cons (sub e) j ih

omit [DecidableEq E] in
theorem Reach.mono {ends : E → V × V} {s t : Finset E} {x y : V}
    (h : Reach ends s x y) (sub : s ⊆ t) : Reach ends t x y :=
  ⟨_,h.choose_spec.mono sub⟩

omit [DecidableEq E] in
theorem Reach.refl (ends : E → V × V) (s : Finset E) (x : V) :
    Reach ends s x x := ⟨[],.nil x⟩

omit [DecidableEq E] in
theorem Reach.edge {ends : E → V × V} {s : Finset E} {e : E} {x y : V}
    (m : e ∈ s) (j : Joins ends e x y) : Reach ends s x y :=
  ⟨[y],.cons m j (.nil y)⟩

omit [DecidableEq E] in
theorem Walk.append {ends : E → V × V} {s : Finset E} {x y z : V} {vs ws : List V}
    (h : Walk ends s x vs y) (k : Walk ends s y ws z) : Walk ends s x (vs++ws) z := by
  induction h with
  | nil => exact k
  | cons m j _ ih => exact .cons m j (ih k)

omit [DecidableEq E] in
theorem Reach.trans {ends : E → V × V} {s : Finset E} {x y z : V}
    (h : Reach ends s x y) (k : Reach ends s y z) : Reach ends s x z :=
  ⟨_,h.choose_spec.append k.choose_spec⟩

omit [DecidableEq E] in
theorem Reach.symm {ends : E → V × V} {s : Finset E} {x y : V} (h : Reach ends s x y) :
    Reach ends s y x := by
  obtain ⟨vs,h⟩ := h
  induction h with
  | nil x => exact Reach.refl _ _ _
  | cons m j _ ih => exact ih.trans (Reach.edge m j.symm)

omit [DecidableEq E] in
theorem Walk.suffix {ends : E → V × V} {s : Finset E} {x y z : V} {vs : List V}
    (walk : Walk ends s x vs z) (nd : (x::vs).Nodup) (h : y ∈ x::vs) :
    ∃ ys, Walk ends s y ys z ∧ (y::ys).Nodup := by
  induction walk with
  | nil x =>
    have e : y = x := List.mem_singleton.mp h
    subst y
    exact ⟨[],.nil _,nd⟩
  | cons m j w ih =>
    rcases List.mem_cons.mp h with e|e
    · subst y
      exact ⟨_,.cons m j w,nd⟩
    · exact ih nd.tail e

omit [DecidableEq E] in
theorem Reach.simple {ends : E → V × V} {s : Finset E} {x y : V}
    (h : Reach ends s x y) : ∃ vs, Walk ends s x vs y ∧ (x::vs).Nodup := by
  classical
  obtain ⟨vs,h⟩ := h
  induction h with
  | nil x => exact ⟨[],.nil _,by simp⟩
  | @cons e x y ys z m j w ih =>
    obtain ⟨zs,ws,nd⟩ := ih
    by_cases hx : x ∈ y::zs
    · exact ws.suffix nd hx
    · exact ⟨_,.cons m j ws,List.nodup_cons.mpr ⟨hx,nd⟩⟩

theorem Walk.avoid {ends : E → V × V} {s : Finset E} {x y v : V} {vs : List V}
    {f : E} (h : Walk ends s x vs y) (absent : v ∉ x::vs)
    (inc : v = (ends f).1 ∨ v = (ends f).2) : Walk ends (s.erase f) x vs y := by
  induction h with
  | nil x => exact .nil x
  | @cons e x y ys z m j w ih =>
    have ne : e ≠ f := by
      intro he
      subst f
      rcases j with h|h
      · rw [h] at inc
        rcases inc with h|h <;> subst v <;> simp at absent
      · rw [h] at inc
        rcases inc with h|h <;> subst v <;> simp at absent
    exact .cons (Finset.mem_erase.mpr ⟨ne,m⟩) j
      (ih (fun h => absent (List.mem_cons_of_mem _ h)))

/-- Adding an edge can only connect its endpoints' two former components. -/
theorem insert_side {ends : E → V × V} {s : Finset E} {x y a b : V} {f : E}
    (jf : Joins ends f a b) (h : Reach ends (insert f s) x y)
    (hx : Reach ends s x a ∨ Reach ends s x b) : Reach ends s y a ∨ Reach ends s y b := by
  obtain ⟨ys,h⟩ := h
  induction h with
  | nil => exact hx
  | @cons e x y ys z m j w ih =>
    apply ih
    rcases Finset.mem_insert.mp m with h|h
    · subst e
      unfold Joins at j jf
      rcases jf with jf|jf <;> rw [jf] at j
      all_goals rcases j with j|j
      all_goals cases j
      all_goals first | exact .inl (Reach.refl _ _ _) | exact .inr (Reach.refl _ _ _)
    · exact hx.imp (fun q => (Reach.edge h j.symm).trans q)
        (fun q => (Reach.edge h j.symm).trans q)

end CLRS.SpanningTrees
