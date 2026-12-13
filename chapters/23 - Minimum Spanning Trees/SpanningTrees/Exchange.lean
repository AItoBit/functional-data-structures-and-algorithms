import SpanningTrees.Model

namespace CLRS.SpanningTrees

variable {E V : Type*} [DecidableEq E]

omit [DecidableEq E] in
theorem Reach.replace {ends : E → V × V} {s t : Finset E} {x y : V}
    (h : Reach ends s x y)
    (step : ∀ e ∈ s, Reach ends t (ends e).1 (ends e).2) : Reach ends t x y := by
  obtain ⟨vs,h⟩ := h
  induction h with
  | nil x => exact Reach.refl _ _ _
  | @cons e x y ys z m j walk ih =>
    have h := step e m
    unfold Joins at j
    rcases j with h₁|h₁ <;> rw [h₁] at h
    · exact h.trans ih
    · exact h.symm.trans ih

theorem reach_insert_cases {ends : E → V × V} {s : Finset E} {x y a b : V} {e : E}
    (j : Joins ends e a b) (h : Reach ends (insert e s) x y) :
    Reach ends s x y ∨
      (Reach ends s x a ∧ Reach ends s b y) ∨ (Reach ends s x b ∧ Reach ends s a y) := by
  obtain ⟨vs,h⟩ := h
  induction h with
  | nil x => exact .inl (Reach.refl _ _ _)
  | @cons f x y ys z m jf walk ih =>
    rcases Finset.mem_insert.mp m with eq|m
    · subst f
      unfold Joins at j jf
      rcases j with j|j <;> rw [j] at jf
      all_goals rcases jf with jf|jf
      all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj jf
      all_goals rcases ih with h|⟨h₁,h₂⟩|⟨h₁,h₂⟩
      all_goals first
        | exact .inl h₂
        | exact .inr (.inl ⟨Reach.refl _ _ _,h⟩)
        | exact .inr (.inr ⟨Reach.refl _ _ _,h⟩)
        | exact .inr (.inl ⟨Reach.refl _ _ _,h₂⟩)
        | exact .inr (.inr ⟨Reach.refl _ _ _,h₂⟩)
    · have hxy := Reach.edge m jf
      exact ih.elim (fun h => .inl (hxy.trans h))
        (fun h => .inr (h.imp (fun ⟨p,q⟩ => ⟨hxy.trans p,q⟩) (fun ⟨p,q⟩ => ⟨hxy.trans p,q⟩)))

theorem tree_edge_bridge {ends : E → V × V} {t : Finset E} {f : E} (tree : Tree ends t)
    (hf : f ∈ t) : ¬ Reach ends (t.erase f) (ends f).1 (ends f).2 := by
  intro hit
  apply tree.2 f hf
  intro a b
  apply (tree.1 a b).replace
  intro g hg
  by_cases eq : g=f
  · simpa [eq] using hit
  · exact Reach.edge (Finset.mem_erase.mpr ⟨eq,hg⟩) (.inl rfl)

/-- The no-cycle formulation forbids any alternate path around an edge.
This includes loops and length-two cycles of parallel edges. -/
def Acyclic (ends : E → V × V) (s : Finset E) : Prop :=
  ∀ e ∈ s, ¬ Reach ends (s.erase e) (ends e).1 (ends e).2

theorem tree_iff_connected_acyclic {ends : E → V × V} {s : Finset E} :
    Tree ends s ↔ Connected ends s ∧ Acyclic ends s := by
  refine ⟨fun h => ⟨h.1,fun _ m => tree_edge_bridge h m⟩,?_⟩
  rintro ⟨conn,ac⟩
  exact ⟨conn,fun e m c => ac e m (c _ _)⟩

theorem swap_tree {ends : E → V × V} {t : Finset E} {e f : E} {a b x y : V}
    (tree : Tree ends t) (hf : f ∈ t) (he : e ∉ t)
    (je : Joins ends e x y) (jf : Joins ends f a b)
    (ha : Reach ends (t.erase f) x a) (hb : Reach ends (t.erase f) y b) :
    Tree ends (insert e (t.erase f)) := by
  let s := t.erase f
  have sm : s ⊆ insert e s := Finset.subset_insert _ _
  have split : ∀ z, Reach ends s z a ∨ Reach ends s z b := by
    intro z
    have ht : t = insert f s := (Finset.insert_erase hf).symm
    have h := tree.1 a z
    rw [ht] at h
    exact insert_side jf h (.inl (Reach.refl _ _ _))
  have edgeab : Reach ends (insert e s) a b :=
    ((ha.mono sm).symm.trans (Reach.edge (Finset.mem_insert_self _ _) je)).trans (hb.mono sm)
  refine ⟨?_,?_⟩
  · intro p q
    have h (z : V) : Reach ends (insert e s) z a := by
      exact (split z).elim (fun h => h.mono sm) (fun h => (h.mono sm).trans edgeab.symm)
    exact (h p).trans (h q).symm
  · intro g hg c
    have en : e ∉ s := fun h => he (Finset.mem_of_mem_erase h)
    rcases Finset.mem_insert.mp hg with eq|gm
    · subst g
      apply tree.2 f hf
      simpa [Finset.erase_insert en, s] using c
    · have gne : g ≠ e := fun h => en (h ▸ gm)
      have gf := (Finset.mem_erase.mp gm).1
      have gt := (Finset.mem_erase.mp gm).2
      have notab : ¬ Reach ends s a b := by
        intro h
        apply tree_edge_bridge tree hf
        unfold Joins at jf
        rcases jf with jf|jf <;> rw [jf]
        · exact h
        · exact h.symm
      have c' := c a b
      rw [Finset.erase_insert_of_ne (Ne.symm gne)] at c'
      obtain left|⟨left,right⟩|⟨left,right⟩ := reach_insert_cases je c'
      · exact notab (left.mono (Finset.erase_subset _ _))
      · apply tree.2 g gt
        intro p q
        have sub : s.erase g ⊆ t.erase g := by
          intro z hz
          have ⟨ne,m⟩ := Finset.mem_erase.mp hz
          exact Finset.mem_erase.mpr ⟨ne,Finset.mem_of_mem_erase m⟩
        have exy := ((left.mono sub).symm.trans (Reach.edge (Finset.mem_erase.mpr ⟨Ne.symm gf,hf⟩) jf)).trans
            (right.mono sub).symm
        apply (c p q).replace
        intro z hz
        rw [Finset.erase_insert_of_ne (Ne.symm gne)] at hz
        rcases Finset.mem_insert.mp hz with rfl|hz
        · rcases je with je|je <;> rw [je]
          · exact exy
          · exact exy.symm
        · exact Reach.edge (sub hz) (.inl rfl)
      · apply tree.2 g gt
        intro p q
        have sub : s.erase g ⊆ t.erase g := by
          intro z hz
          have ⟨ne,m⟩ := Finset.mem_erase.mp hz
          exact Finset.mem_erase.mpr ⟨ne,Finset.mem_of_mem_erase m⟩
        have eyx := ((left.mono sub).symm.trans (Reach.edge (Finset.mem_erase.mpr ⟨Ne.symm gf,hf⟩) jf)).trans
            (right.mono sub).symm
        apply (c p q).replace
        intro z hz
        rw [Finset.erase_insert_of_ne (Ne.symm gne)] at hz
        rcases Finset.mem_insert.mp hz with rfl|hz
        · rcases je with je|je <;> rw [je]
          · exact eyx.symm
          · exact eyx
        · exact Reach.edge (sub hz) (.inl rfl)

end CLRS.SpanningTrees
