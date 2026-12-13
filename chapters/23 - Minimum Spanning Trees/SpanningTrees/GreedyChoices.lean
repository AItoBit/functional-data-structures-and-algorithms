import SpanningTrees.GreedyReach

namespace CLRS.SpanningTrees

theorem find_light {E : Type*} (w : E → ℤ) (edges : List E) (p : E → Bool) (e : E)
    (hs : edges.Pairwise (fun a b => w a ≤ w b))
    (hf : edges.find? p = some e) :
    p e = true ∧ e ∈ edges ∧ ∀ f ∈ edges, p f = true → w e ≤ w f := by
  obtain ⟨hp,as,bs,rfl,hskip⟩ := List.find?_eq_some_iff_append.mp hf
  refine ⟨hp,by simp,?_⟩
  intro f hm hpf
  rcases List.mem_append.mp hm with ha|hb
  · have := hskip f ha
    simp [hpf] at this
  · rcases List.mem_cons.mp hb with rfl|hb
    · exact le_rfl
    · exact (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 _ hb

section Prim
variable {V E : Type*} [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
theorem crossing_true (ends : E → V × V) (seen : Finset V) (e : E) :
    crossing ends seen e = true ↔
      ((ends e).1 ∈ seen ∧ (ends e).2 ∉ seen) ∨ ((ends e).2 ∈ seen ∧ (ends e).1 ∉ seen) := by
  unfold crossing
  by_cases a : (ends e).1 ∈ seen <;> by_cases b : (ends e).2 ∈ seen <;> simp [a,b]

omit [DecidableEq E] in
theorem crossing_false_iff (ends : E → V × V) (seen : Finset V) (e : E) :
    crossing ends seen e = false ↔ ((ends e).1 ∈ seen ↔ (ends e).2 ∈ seen) := by
  unfold crossing
  by_cases a : (ends e).1 ∈ seen <;> by_cases b : (ends e).2 ∈ seen <;> simp [a,b]

theorem Walk.side {ends : E → V × V} {s : Finset E} {x y : V} {vs : List V}
    (walk : Walk ends s x vs y) (seen : Finset V)
    (internal : ∀ e ∈ s, ((ends e).1 ∈ seen ↔ (ends e).2 ∈ seen)) :
    x ∈ seen ↔ y ∈ seen := by
  have equ := walk.eq_of_edges (fun v => decide (v ∈ seen))
    (fun e he => by
      by_cases h : (ends e).1 ∈ seen
      · simp [h,(internal e he).mp h]
      · have nh : (ends e).2 ∉ seen := fun hr => h ((internal e he).mpr hr)
        simp [h,nh])
  change decide (x ∈ seen) = decide (y ∈ seen) at equ
  constructor
  · intro hx
    apply of_decide_eq_true
    rw [← equ]
    exact decide_eq_true hx
  · intro hy
    apply of_decide_eq_true
    rw [equ]
    exact decide_eq_true hy

theorem prim_noCross_all (ends : E → V × V) (edges : List E) (seen : Finset V) (r : V)
    (hr : r ∈ seen) (hc : Connected ends edges.toFinset)
    (hstop : edges.find? (crossing ends seen) = none) :
    ∀ x, x ∈ seen := by
  intro x
  obtain ⟨vs,w⟩ := hc r x
  apply (w.side seen ?_).mp hr
  intro e he
  apply (crossing_false_iff _ _ _).mp
  have h := List.find?_eq_none.mp hstop e (List.mem_toFinset.mp he)
  exact Bool.eq_false_iff.mpr h

structure PrimInvariant (ends : E → V × V) (root : V) (seen : Finset V)
    (chosen : Finset E) : Prop where
  root_seen : root ∈ seen
  reached : ∀ x ∈ seen, Reach ends chosen root x
  internal : ∀ e ∈ chosen, (ends e).1 ∈ seen ∧ (ends e).2 ∈ seen

omit [DecidableEq V] in
theorem prim_start (ends : E → V × V) (root : V) :
    PrimInvariant ends root {root} ∅ := by
  refine ⟨by simp,?_,by simp⟩
  intro x hx
  obtain rfl := Finset.mem_singleton.mp hx
  exact Reach.refl _ _ _

theorem PrimInvariant.extend {ends : E → V × V} {root : V} {seen : Finset V}
    {chosen : Finset E} {e : E} (inv : PrimInvariant ends root seen chosen)
    (he : crossing ends seen e = true) :
    PrimInvariant ends root (insert (outside ends seen e) seen) (insert e chosen) := by
  have hstep := Reach.edge (Finset.mem_insert_self e chosen) (joins_ends ends e)
  have old {x : V} (h : x ∈ seen) :
      Reach ends (insert e chosen) root x :=
    (inv.reached x h).mono (Finset.subset_insert _ _)
  have endpoints :
      (ends e).1 ∈ insert (outside ends seen e) seen ∧
        (ends e).2 ∈ insert (outside ends seen e) seen ∧
        Reach ends (insert e chosen) root (outside ends seen e) := by
    rcases (crossing_true _ _ _).mp he with ⟨hl,hr⟩|⟨hr,hl⟩
    · rw [outside,if_pos hl]
      exact ⟨Finset.mem_insert_of_mem hl,Finset.mem_insert_self _ _, (old hl).trans hstep⟩
    · rw [outside,if_neg hl]
      exact ⟨Finset.mem_insert_self _ _,Finset.mem_insert_of_mem hr,(old hr).trans hstep.symm⟩
  refine ⟨Finset.mem_insert_of_mem inv.root_seen, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact endpoints.2.2
    · exact old hx
  · intro f hf
    rcases Finset.mem_insert.mp hf with rfl|hf
    · exact ⟨endpoints.1,endpoints.2.1⟩
    · exact (inv.internal f hf).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem

end Prim
end CLRS.SpanningTrees
