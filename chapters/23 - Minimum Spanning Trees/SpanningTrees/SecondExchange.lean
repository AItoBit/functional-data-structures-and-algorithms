import SpanningTrees.Exchange
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CLRS.SpanningTrees

variable {E V : Type*} [DecidableEq E]

theorem Walk.crossing_bridge {ends : E → V × V} {s : Finset E} {x y : V}
    {vs : List V} (h : Walk ends s x vs y) (nd : (x::vs).Nodup)
    (side : V → Prop) (hx : side x) (hy : ¬side y) :
    ∃ f ∈ s, ∃ a b, Joins ends f a b ∧ side a ∧ ¬side b ∧
      a ∈ x::vs ∧ b ∈ x::vs ∧ Reach ends (s.erase f) x a ∧ Reach ends (s.erase f) b y := by
  classical
  induction h with
  | nil => exact (hy hx).elim
  | @cons e x y ys z mem join tail ih =>
    by_cases h : side y
    · obtain ⟨f,hf,a,b,jf,ha,hb,am,bm,left,right⟩ := ih nd.tail h hy
      have ne : e ≠ f := by
        intro eq
        subst f
        have hxy := (List.nodup_cons.mp nd).1
        unfold Joins at *
        rcases join with j|j <;> rw [j] at jf
        all_goals rcases jf with jf|jf
        all_goals cases jf
        all_goals first | exact hxy am | exact hxy bm
      have step : Reach ends (s.erase f) x y := Reach.edge (Finset.mem_erase.mpr ⟨ne,mem⟩) join
      exact ⟨f,hf,a,b,jf,ha,hb,List.mem_cons_of_mem _ am,List.mem_cons_of_mem _ bm,step.trans left,right⟩
    · have ix : x = (ends e).1 ∨ x = (ends e).2 := by
        rcases join with j|j <;> rw [j] <;> simp
      exact ⟨e,mem,x,y,join,hx,h,by simp,by simp,Reach.refl _ _ _,⟨ys,tail.avoid (List.nodup_cons.mp nd).1 ix⟩⟩

/-- Symmetric exchange specialized to edge-minimal connected trees. -/
theorem symmetric_exchange {ends : E → V × V} {s t : Finset E} {e : E}
    (st : Tree ends s) (tt : Tree ends t) (he : e ∈ s) (ht : e ∉ t) :
    ∃ f ∈ t, f ∉ s ∧ Tree ends (insert e (t.erase f)) ∧ Tree ends (insert f (s.erase e)) := by
  let a := (ends e).1
  let b := (ends e).2
  let side := fun x => Reach ends (s.erase e) x a
  obtain ⟨vs,path,nd⟩ := (tt.1 a b).simple
  have nb : ¬side b := fun h => tree_edge_bridge st he h.symm
  obtain ⟨f,hf,x,y,jf,ha,hy,_,_,left,right⟩ :=
    path.crossing_bridge nd side (Reach.refl _ _ _) nb
  have outside : f ∉ s := by
    intro hin
    have ne : f ≠ e := fun eq => ht (eq ▸ hf)
    exact hy ((Reach.edge (Finset.mem_erase.mpr ⟨ne,hin⟩) jf.symm).trans ha)
  have sides : ∀ z, side z ∨ Reach ends (s.erase e) z b := by
    intro z
    have h := st.1 a z
    rw [← Finset.insert_erase he] at h
    exact insert_side (.inl rfl) h (.inl (Reach.refl _ _ _))
  exact ⟨f,hf,outside,swap_tree tt hf ht (.inl rfl) jf left right.symm,
    swap_tree st he outside jf (.inl rfl) ha ((sides y).resolve_left hy)⟩


private theorem second_subset_eq {ends : E → V × V} {s t : Finset E}
    (sc : Connected ends s) (tt : Tree ends t) (sub : s ⊆ t) : s = t := by
  apply Finset.Subset.antisymm sub
  intro e he
  by_contra hn
  apply tt.2 e he
  intro x y
  exact (sc x y).mono (fun f hf => Finset.mem_erase.mpr ⟨fun eq => hn (eq ▸ hf), sub hf⟩)

theorem exchange_weight {s : Finset E} {e f : E} (he : e ∉ s) (hf : f ∈ s)
    (w : E → ℤ) :
    (insert e (s.erase f)).sum w + w f = s.sum w + w e := by
  have hn : e ∉ s.erase f := fun h => he (Finset.mem_of_mem_erase h)
  rw [Finset.sum_insert hn]
  have h := Finset.sum_erase_add _ w hf
  change (s.erase f).sum w + w f = s.sum w at h
  change w e + (s.erase f).sum w + w f = s.sum w + w e
  rw [add_assoc,h,add_comm]

/-- Distinct weights make a minimum spanning tree strictly lighter than
any other spanning tree. -/
theorem mst_strict {ends : E → V × V} {s t G : Finset E} {w : E → ℤ}
    (st : Tree ends s) (tt : Tree ends t) (sg : s ⊆ G) (tg : t ⊆ G)
    (minimum : ∀ a ⊆ G, Tree ends a → t.sum w ≤ a.sum w)
    (distinct : Function.Injective w) (ne : s ≠ t) :
    t.sum w < s.sum w := by
  classical
  have nonsub : ¬ s ⊆ t := fun hs => ne (second_subset_eq st.1 tt hs)
  obtain ⟨e,he,het⟩ : ∃ e ∈ s, e ∉ t := by simpa [Finset.subset_iff] using nonsub
  obtain ⟨f,hf,hfs,newT,newS⟩ := symmetric_exchange st tt he het
  have part (a b : Finset E) (x y : E) (ha : a ⊆ G) (hb : b ⊆ G) (hx : x ∈ a) :
      insert x (b.erase y) ⊆ G := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ha hx
    · exact hb (Finset.mem_of_mem_erase hz)
  have ex₁ := exchange_weight het hf w
  have ex₂ := exchange_weight hfs he w
  have min₁ := minimum _ (part s t e f sg tg he) newT
  have min₂ := minimum _ (part t s f e tg sg hf) newS
  have neq : w e ≠ w f := fun h => het (distinct h ▸ hf)
  omega

/-- Every second-best tree for distinct weights differs from the minimum
tree by a single edge exchange. -/
theorem second_one_swap {ends : E → V × V} {s t G : Finset E} {w : E → ℤ}
    (st : Tree ends s) (tt : Tree ends t) (sg : s ⊆ G) (tg : t ⊆ G)
    (minimum : ∀ a ⊆ G, Tree ends a → t.sum w ≤ a.sum w)
    (runnerUp : ∀ a ⊆ G, Tree ends a → a ≠ t → s.sum w ≤ a.sum w)
    (distinct : Function.Injective w) (ne : s ≠ t) :
    ∃ e ∈ s, e ∉ t ∧ ∃ f ∈ t, s = insert e (t.erase f) := by
  classical
  have nonsub : ¬ s ⊆ t := fun hs => ne (second_subset_eq st.1 tt hs)
  obtain ⟨e,he,het⟩ : ∃ e ∈ s, e ∉ t := by simpa [Finset.subset_iff] using nonsub
  obtain ⟨f,hf,hfs,newT,newS⟩ := symmetric_exchange st tt he het
  have part (a b : Finset E) (x y : E) (ha : a ⊆ G) (hb : b ⊆ G) (hx : x ∈ a) :
      insert x (b.erase y) ⊆ G := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ha hx
    · exact hb (Finset.mem_of_mem_erase hz)
  have ex₁ := exchange_weight het hf w
  have ex₂ := exchange_weight hfs he w
  have min₁ := minimum _ (part s t e f sg tg he) newT
  have neq : w e ≠ w f := fun h => het (distinct h ▸ hf)
  have eq : insert f (s.erase e) = t := by
    by_contra hn
    have := runnerUp _ (part t s f e tg sg hf) newS hn
    omega
  refine ⟨e,he,het,f,hf,?_⟩
  rw [← eq, Finset.erase_insert (fun h => hfs (Finset.mem_of_mem_erase h)), Finset.insert_erase he]

end CLRS.SpanningTrees
