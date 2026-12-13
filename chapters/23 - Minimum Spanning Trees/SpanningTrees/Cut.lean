import SpanningTrees.Exchange
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Order.Basic

namespace CLRS.SpanningTrees

variable {E V : Type*} [DecidableEq E]

def Crosses (ends : E → V × V) (side : V → Prop) (e : E) : Prop :=
  (side (ends e).1 ∧ ¬ side (ends e).2) ∨ (¬ side (ends e).1 ∧ side (ends e).2)

def Respects (ends : E → V × V) (side : V → Prop) (A : Finset E) : Prop :=
  ∀ e ∈ A, ¬ Crosses ends side e

def Light (ends : E → V × V) (w : E → ℤ) (G : Finset E) (side : V → Prop) (e : E) : Prop :=
  e ∈ G ∧ Crosses ends side e ∧ ∀ f ∈ G, Crosses ends side f → w e ≤ w f

def weight (w : E → ℤ) (t : Finset E) : ℤ := ∑ e ∈ t, w e

def Optimal (ends : E → V × V) (w : E → ℤ) (G t : Finset E) : Prop :=
  t ⊆ G ∧ Tree ends t ∧ ∀ q ⊆ G, Tree ends q → weight w t ≤ weight w q

def Safe (ends : E → V × V) (w : E → ℤ) (G A : Finset E) (e : E) : Prop :=
  ∃ t, Optimal ends w G t ∧ insert e A ⊆ t

omit [DecidableEq E] in
theorem crosses_with {ends : E → V × V} {side : V → Prop} {e : E} {x y : V}
    (j : Joins ends e x y) (hx : side x) (hy : ¬ side y) : Crosses ends side e := by
  rcases j with h|h <;> unfold Crosses <;> rw [h]
  · exact .inl ⟨hx,hy⟩
  · exact .inr ⟨hy,hx⟩

theorem walk_cross {ends : E → V × V} {s : Finset E} {side : V → Prop} {x y : V} {vs : List V}
    (h : Walk ends s x vs y) (nd : (x::vs).Nodup) (hx : side x) (hy : ¬ side y) :
    ∃ f ∈ s, ∃ a b, Joins ends f a b ∧ side a ∧ ¬ side b ∧
      (ends f).1 ∈ x::vs ∧ (ends f).2 ∈ x::vs ∧ Reach ends (s.erase f) x a ∧ Reach ends (s.erase f) y b := by
  classical
  induction h with
  | nil x => exact (hy hx).elim
  | @cons f x z zs y m j h ih =>
    have hh := List.nodup_cons.mp nd
    by_cases hz : side z
    · obtain ⟨e,em,a,b,ej,ha,hb,ea,eb,ep,eq⟩ := ih hh.2 hz hy
      have ne : f ≠ e := by
        intro he
        subst f
        rcases j with j|j <;> rw [j] at ea eb
        · exact hh.1 ea
        · exact hh.1 eb
      exact ⟨e,em,a,b,ej,ha,hb,List.mem_cons_of_mem _ ea,List.mem_cons_of_mem _ eb,
        (Reach.edge (Finset.mem_erase.mpr ⟨ne,m⟩) j).trans ep,eq⟩
    · have a : (ends f).1 ∈ x::z::zs := by
        rcases j with j|j <;> simp [j]
      have b : (ends f).2 ∈ x::z::zs := by
        rcases j with j|j <;> simp [j]
      have inc : x = (ends f).1 ∨ x = (ends f).2 := by
        rcases j with j|j <;> simp [j]
      exact ⟨f,m,x,z,j,hx,hz,a,b,Reach.refl _ _ _, (show Reach ends (s.erase f) z y from
        ⟨_,h.avoid hh.1 inc⟩).symm⟩

theorem cut_exchange {ends : E → V × V} {T : Finset E} {side : V → Prop} {e : E}
    (t : Tree ends T) (he : e ∉ T) (cross : Crosses ends side e) :
    ∃ f ∈ T, Crosses ends side f ∧ Tree ends (insert e (T.erase f)) := by
  have work (x y : V) (j : Joins ends e x y) (hx : side x) (hy : ¬ side y) :
      ∃ f ∈ T, Crosses ends side f ∧ Tree ends (insert e (T.erase f)) := by
    obtain ⟨vs,p,nd⟩ := (t.1 x y).simple
    obtain ⟨f,hf,a,b,jf,ha,hb,_,_,hp,hq⟩ := walk_cross p nd hx hy
    exact ⟨f,hf,crosses_with jf ha hb,swap_tree t hf he j jf hp hq⟩
  rcases cross with ⟨l,r⟩|⟨l,r⟩
  · exact work _ _ (.inl rfl) l r
  · exact work _ _ (.inr rfl) r l

/-- CLRS Theorem 23.1. A light edge crossing a cut that respects the
current partial solution can safely be added to that solution. -/
theorem safe_cut {ends : E → V × V} {w : E → ℤ} {G A T : Finset E} {side : V → Prop}
    {e : E} (opt : Optimal ends w G T) (part : A ⊆ T)
    (respect : Respects ends side A) (light : Light ends w G side e) :
    Safe ends w G A e := by
  obtain ⟨eg,ex,least⟩ := light
  by_cases et : e ∈ T
  · exact ⟨T,opt,Finset.insert_subset_iff.mpr ⟨et,part⟩⟩
  obtain ⟨f,ft,fx,t⟩ := cut_exchange opt.2.1 et ex
  have fw := least f (opt.1 ft) fx
  have sub : insert e (T.erase f) ⊆ G :=
    Finset.insert_subset_iff.mpr ⟨eg,(Finset.erase_subset _ _).trans opt.1⟩
  have en : e ∉ T.erase f := fun h => et (Finset.mem_of_mem_erase h)
  have cost : weight w (insert e (T.erase f)) ≤ weight w T := by
    unfold weight
    rw [Finset.sum_insert en]
    have eq := Finset.sum_erase_add _ w ft
    omega
  refine ⟨_,⟨sub,t,fun q hq htree => cost.trans (opt.2.2 q hq htree)⟩,?_⟩
  apply Finset.insert_subset_iff.mpr
  refine ⟨Finset.mem_insert_self _ _,?_⟩
  intro g ga
  exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
    ⟨fun h => respect g ga (h.symm ▸ fx),part ga⟩)

/-- The cut induced by a component of the partial forest respects every
selected edge. This is the component form of Corollary 23.2. -/
theorem safe_component {ends : E → V × V} {w : E → ℤ} {G A T : Finset E}
    {e : E} (root : V) (opt : Optimal ends w G T) (part : A ⊆ T)
    (light : Light ends w G (Reach ends A root) e) : Safe ends w G A e := by
  apply safe_cut opt part _ light
  intro f hf cross
  have p : Reach ends A (ends f).1 (ends f).2 := Reach.edge hf (.inl rfl)
  rcases cross with ⟨hl,hr⟩|⟨hl,hr⟩
  · exact hr (hl.trans p)
  · exact hl (hr.trans p.symm)

end CLRS.SpanningTrees
