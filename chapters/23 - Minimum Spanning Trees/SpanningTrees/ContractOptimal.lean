import SpanningTrees.Contract
import SpanningTrees.AlternativeProof
import SpanningTrees.CutOptimal
import SpanningTrees.SecondExchange

namespace CLRS.SpanningTrees

variable {E V C : Type*} [DecidableEq E]

theorem trees_equal_card {ends : E → V × V} {s t : Finset E}
    (st : Tree ends s) (tt : Tree ends t) : s.card = t.card := by
  classical
  by_cases sub : t ⊆ s
  · rw [tree_subset_eq st tt.1 sub]
  have ex : ∃ e ∈ t, e ∉ s := by simpa [Finset.subset_iff] using sub
  obtain ⟨e,et,es⟩ := ex
  obtain ⟨f,fs,ft,newS,_⟩ := symmetric_exchange tt st et es
  let s' := insert e (s.erase f)
  have measure : t \ s' = (t \ s).erase e := by
    ext x
    by_cases h : x ∈ t
    · have hne : x ≠ f := fun eq => ft (eq ▸ h)
      simp [s',h,hne,and_comm,not_or]
    · simp [h]
  have shrink : (t \ s').card < (t \ s).card := by
    rw [measure]
    exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨et,es⟩)
  have eq := trees_equal_card newS tt
  have hn : e ∉ s.erase f := fun h => es (Finset.mem_of_mem_erase h)
  change s'.card = t.card at eq
  have equality : s'.card = s.card := by
    simp [s',Finset.card_insert_of_not_mem hn,Finset.card_erase_of_mem fs]
    have pos := Finset.card_pos.mpr ⟨f,fs⟩
    omega
  omega
termination_by (t \ s).card
decreasing_by exact shrink

/-- If the accumulated edges lie in an optimum, an optimum on the
contracted multigraph can be lifted by adding those accumulated edges.
Parallel edges retain their original identities in this theorem. -/
theorem contracted_optimum_lifts {ends : E → V × V} {w : E → ℤ}
    {G t low a : Finset E} (rep : V → C)
    (onto : Function.Surjective rep)
    (fibers : ∀ x y, rep x = rep y → Reach ends low x y)
    (constant : ∀ e ∈ low, rep (ends e).1 = rep (ends e).2)
    (op : Optimal ends w G t) (part : low ⊆ t)
    (quotient : Optimal (fun e => (rep (ends e).1,rep (ends e).2)) w (G \ low) a) :
    Optimal ends w G (low ∪ a) := by
  classical
  let mapEnds := fun e => (rep (ends e).1,rep (ends e).2)
  have same := connected_contract_iff (ends:=ends) (T:=low) (A:=t \ low) rep onto fibers constant
  have split : low ∪ (t \ low) = t := by
    ext e
    by_cases h : e ∈ low
    · simp [h,part h]
    · simp [h]
  have projected : Connected mapEnds (t \ low) := same.mp (split.symm ▸ op.2.1.1)
  obtain ⟨b,bt,bTree⟩ := spanning_tree_exists projected
  have oldConnected : Connected ends (low ∪ b) :=
    (connected_contract_iff rep onto fibers constant).mpr bTree.1
  have oldSub : low ∪ b ⊆ t := fun e he =>
    (Finset.mem_union.mp he).elim (fun h => part h) (fun hb => (Finset.mem_sdiff.mp (bt hb)).1)
  have oldEq := tree_subset_eq op.2.1 oldConnected oldSub
  have bg : b ⊆ G \ low := fun e he =>
    let h := Finset.mem_sdiff.mp (bt he)
    Finset.mem_sdiff.mpr ⟨op.1 h.1,h.2⟩
  have aConn : Connected ends (low ∪ a) :=
    (connected_contract_iff rep onto fibers constant).mpr quotient.2.1.1
  obtain ⟨s,sa,sTree⟩ := spanning_tree_exists aConn
  have aDisj : Disjoint low a := Finset.disjoint_left.mpr
    (fun e el ea => (Finset.mem_sdiff.mp (quotient.1 ea)).2 el)
  have bDisj : Disjoint low b := Finset.disjoint_left.mpr
    (fun e el eb => (Finset.mem_sdiff.mp (bt eb)).2 el)
  have card : (low ∪ a).card = t.card := by
    rw [← oldEq, Finset.card_union_of_disjoint aDisj, Finset.card_union_of_disjoint bDisj,
      trees_equal_card quotient.2.1 bTree]
  have exactSub : s = low ∪ a := by
    apply Finset.eq_of_subset_of_card_le sa
    rw [card,trees_equal_card sTree op.2.1]
  have ag : low ∪ a ⊆ G := fun e he =>
    (Finset.mem_union.mp he).elim (fun h => op.1 (part h))
      (fun h => (Finset.mem_sdiff.mp (quotient.1 h)).1)
  have cost : weight w (low ∪ a) ≤ weight w t := by
    rw [← oldEq]
    unfold weight
    rw [Finset.sum_union aDisj,Finset.sum_union bDisj]
    exact add_le_add_left (quotient.2.2 b bg bTree) _
  exact ⟨ag,exactSub ▸ sTree,fun q hq ht => cost.trans (op.2.2 q hq ht)⟩

/-- The scan marks both endpoints of every accumulated edge. Therefore a
still-unmarked vertex has a singleton cut respecting the accumulation. -/
theorem unmarked_light_safe {ends : E → V × V} {w : E → ℤ}
    {G low t : Finset E} {u v : V} {e : E}
    (op : Optimal ends w G t) (part : low ⊆ t) (eg : e ∈ G)
    (join : Joins ends e u v) (une : u ≠ v)
    (unmarked : ∀ f ∈ low, (ends f).1 ≠ u ∧ (ends f).2 ≠ u)
    (least : ∀ f ∈ G, (ends f).1 = u ∨ (ends f).2 = u → w e ≤ w f) :
    Safe ends w G low e := by
  let side := fun x => x = u
  have respect : Respects ends side low := by
    intro f fm cross
    obtain ⟨no₁,no₂⟩ := unmarked f fm
    exact cross.elim (fun h => no₁ h.1) (fun h => no₂ h.2)
  have xc : Crosses ends side e := crosses_with join rfl (Ne.symm une)
  exact safe_cut op part respect ⟨eg,xc,fun f fm h =>
    least f fm (h.elim (fun h => .inl h.1) (fun h => .inr h.2))⟩

/-- The MST-REDUCE lifting claim with light representatives of renamed
parallel edges and self loops discarded. -/
theorem reduced_optimum_lifts {ends : E → V × V} {w : E → ℤ}
    {G t low kept a : Finset E} (rep : V → C)
    (onto : Function.Surjective rep)
    (fibers : ∀ x y, rep x = rep y → Reach ends low x y)
    (constant : ∀ e ∈ low, rep (ends e).1 = rep (ends e).2)
    (op : Optimal ends w G t) (part : low ⊆ t)
    (sub : kept ⊆ G \ low)
    (parallel : ∀ e ∈ G \ low, e ∉ kept →
      rep (ends e).1 = rep (ends e).2 ∨
      ∃ f ∈ kept, Joins (fun e => (rep (ends e).1,rep (ends e).2)) f
        (rep (ends e).1) (rep (ends e).2) ∧ w f ≤ w e)
    (opt : Optimal (fun e => (rep (ends e).1,rep (ends e).2)) w kept a) :
    Optimal ends w G (low ∪ a) :=
  contracted_optimum_lifts rep onto fibers constant op part (parallel_optimum_original opt sub parallel)

end CLRS.SpanningTrees
