import SpanningTrees.AlternativeProof
import SpanningTrees.AlternativeConnectivity

namespace CLRS.SpanningTrees

variable {E V : Type*} [DecidableEq E]

def Bridge (ends : E → V × V) (G : Finset E) (f : E) : Prop :=
  ¬ Reach ends (G.erase f) (ends f).1 (ends f).2

theorem Bridge.mono {ends : E → V × V} {G H : Finset E} {f : E}
    (b : Bridge ends G f) (sub : H ⊆ G) : Bridge ends H f :=
  fun h => b (h.mono (fun _ hx => Finset.mem_erase.mpr
    ⟨(Finset.mem_erase.mp hx).1,sub (Finset.mem_of_mem_erase hx)⟩))

theorem failed_delete_bridge {ends : E → V × V} {G : Finset E} {e : E}
    (c : Connected ends G) (bad : ¬ Connected ends (G.erase e)) :
    Bridge ends G e := by
  intro h
  apply bad
  intro u v
  apply (c u v).replace
  intro f hf
  by_cases eq : f=e
  · simpa [eq] using h
  · exact Reach.edge (Finset.mem_erase.mpr ⟨eq,hf⟩) (.inl rfl)

/-- If e survives in the graph and its endpoints have a bypass, bridges
other than e can be removed from the bypass without breaking reachability. -/
theorem remove_bridge_bypass {ends : E → V × V} {G S : Finset E} {e f : E}
    (ge : e ∈ G) (ne : e ≠ f) (sub : S ⊆ G) (bridge : Bridge ends G f)
    (path : Reach ends S (ends e).1 (ends e).2) :
    Reach ends (S.erase f) (ends e).1 (ends e).2 := by
  by_cases hf : f ∈ S
  · rw [← Finset.insert_erase hf] at path
    have epath : Reach ends (G.erase f) (ends e).1 (ends e).2 :=
      Reach.edge (Finset.mem_erase.mpr ⟨ne,ge⟩) (.inl rfl)
    have subset : S.erase f ⊆ G.erase f := fun x hx =>
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,sub (Finset.mem_of_mem_erase hx)⟩
    rcases reach_insert_cases (ends:=ends) (e:=f) (.inl (Prod.eta _).symm) path with h | ⟨l,r⟩ | ⟨l,r⟩
    · exact h
    · exact (bridge ((l.mono subset).symm.trans (epath.trans (r.mono subset).symm))).elim
    · exact (bridge ((r.mono subset).trans (epath.symm.trans (l.mono subset)))).elim
  · simpa [hf] using path

theorem bypass_avoids_heavier {ends : E → V × V} {w : E → ℤ} {G S : Finset E} {e : E}
    (eg : e ∈ G) (sub : S ⊆ G)
    (heavy : ∀ f ∈ S, w e < w f → Bridge ends G f)
    (path : Reach ends S (ends e).1 (ends e).2) :
    Reach ends (S.filter fun f => w f ≤ w e) (ends e).1 (ends e).2 := by
  classical
  by_cases all : ∀ f ∈ S, w f ≤ w e
  · exact path.mono (fun f hf => Finset.mem_filter.mpr ⟨hf,all f hf⟩)
  · obtain ⟨f,fs,big⟩ : ∃ f ∈ S, w e < w f := by
      by_contra! h
      exact all h
    have ne : e ≠ f := fun h => by subst f; exact (lt_irrefl (w e)) big
    have sn : S.erase f ⊆ S := Finset.erase_subset _ _
    have p := remove_bridge_bypass eg ne sub (heavy f fs big) path
    have decrease := Finset.card_erase_lt_of_mem fs
    have rec := bypass_avoids_heavier eg (sn.trans sub)
      (fun a ha => heavy a (sn ha)) p
    exact rec.mono (fun a ha => Finset.mem_filter.mpr
      ⟨sn (Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩)
termination_by S.card
decreasing_by exact decrease

/-- Abstract reverse-delete. The relation uses the exact connectivity
test, and the accompanying reference implements that test by labelling. -/
inductive ReverseRun (ends : E → V × V) : List E → Finset E → Finset E → Prop
  | nil {G : Finset E} : ReverseRun ends [] G G
  | absent {e : E} {G : Finset E} {es : List E} {T : Finset E} : e ∉ G → ReverseRun ends es G T → ReverseRun ends (e::es) G T
  | keep {e : E} {G : Finset E} {es : List E} {T : Finset E} : e ∈ G → ¬ Connected ends (G.erase e) →
      ReverseRun ends es G T → ReverseRun ends (e::es) G T
  | drop {e : E} {G : Finset E} {es : List E} {T : Finset E} : e ∈ G → Connected ends (G.erase e) →
      ReverseRun ends es (G.erase e) T → ReverseRun ends (e::es) G T

theorem reverseDelete_optimal {ends : E → V × V} {w : E → ℤ}
    {G out t : Finset E} {schedule : List E}
    (run : ReverseRun ends schedule G out)
    (order : schedule.Pairwise fun a b => w b ≤ w a)
    (processed : ∀ e ∈ G, e ∉ schedule → Bridge ends G e)
    (op : Optimal ends w G t) :
    Optimal ends w G out := by
  induction run generalizing t with
  | @nil r =>
    have tree : Tree ends r := ⟨fun x y => (op.2.1.1 x y).mono op.1,fun e hm h =>
      (processed e hm (by simp)) (h _ _)⟩
    have eq := tree_subset_eq tree op.2.1.1 op.1
    exact eq ▸ op
  | @absent e G es T absent rest ih =>
    exact ih order.tail (fun f fm h => processed f fm
      (fun he => (List.mem_cons.mp he).elim (fun eq => absent (eq ▸ fm)) h)) op
  | @keep e G es T em bad rest ih =>
    exact ih order.tail (fun f fm h => by
      by_cases eq : f = e
      · subst f
        exact failed_delete_bridge (fun x y => (op.2.1.1 x y).mono op.1) bad
      · exact processed f fm (by simp [eq,h])) op
  | @drop e G es T em yes rest ih =>
    have heavy (f : E) (fm : f ∈ G.erase e) (big : w e < w f) : Bridge ends G f := by
      apply processed f (Finset.mem_of_mem_erase fm)
      intro mem
      rcases List.mem_cons.mp mem with eq | tail
      · subst f
        exact (lt_irrefl _) big
      · exact (not_lt_of_ge ((List.pairwise_cons.mp order).1 _ tail)) big
    have path := bypass_avoids_heavier em (Finset.erase_subset _ _) heavy (yes _ _)
    obtain ⟨s,os,eqs⟩ := remove_heavy_optimal op path
    have ro := ih order.tail (fun f fm h =>
      ((processed f (Finset.mem_of_mem_erase fm) (by simp [(Finset.mem_erase.mp fm).1,h]))).mono
        (Finset.erase_subset _ _)) os
    have lo := ro.2.2 s os.1 os.2.1
    rw [eqs] at lo
    exact ⟨ro.1.trans (Finset.erase_subset _ _),ro.2.1,
      fun a ag atree => lo.trans (op.2.2 a ag atree)⟩


namespace Problems

def fit (n x : ℕ) : Fin (n+1) := if h : x < n+1 then ⟨x,h⟩ else 0
def endsOf (n : ℕ) (e : Edge) : Fin (n+1) × Fin (n+1) := (fit n e.src, fit n e.dst)

theorem fit_val (n : ℕ) (u : Fin (n+1)) : fit n u.val = u := by
  simp [fit,u.isLt]

theorem reference_connectivity (n : ℕ) (es : List Edge) (bd : Bounded (n+1) es) :
    connected (n+1) es = true ↔ Connected (endsOf n) es.toFinset := by
  rw [connected_spec _ _ bd]
  constructor
  · intro connect u v
    have h := connect u v
    induction h with
    | refl => exact Reach.refl _ _ _
    | @edge a b e hm hs hd =>
      exact Reach.edge (List.mem_toFinset.mpr hm) (.inl (by simp [endsOf,hs,hd,fit_val]))
    | symm _ ih => exact Reach.symm ih
    | trans _ _ left right => exact Reach.trans left right
  · intro connect u v
    obtain ⟨_,h⟩ := connect u v
    induction h with
    | nil => exact Problems.Walk.refl _
    | @cons e x y xs z em j tail ih =>
      have m := List.mem_toFinset.mp em
      have bounds := bd e m
      have value (a : ℕ) (h : a < n+1) : (fit n a).val = a := by simp [fit,h]
      have hxy : Problems.Walk es x y := by
        rcases j with j|j
        · exact .edge e m ((value e.src bounds.1).symm.trans (congrArg (fun p => p.1.val) j))
            ((value e.dst bounds.2).symm.trans (congrArg (fun p => p.2.val) j))
        · exact (Problems.Walk.edge e m ((value e.src bounds.1).symm.trans (congrArg (fun p => p.1.val) j))
            ((value e.dst bounds.2).symm.trans (congrArg (fun p => p.2.val) j))).symm
      exact hxy.trans ih

theorem erase_to_finset {es : List Edge} {e : Edge} (nd : es.Nodup) :
    (es.erase e).toFinset = es.toFinset.erase e := by
  ext f
  simp [List.Nodup.mem_erase_iff nd]

def reverseStep (n : ℕ) (es : List Edge) (e : Edge) : List Edge :=
  if connected n (es.erase e) then es.erase e else es

theorem fold_refines (n : ℕ) (sched es : List Edge) (nd : es.Nodup)
    (bounds : Bounded (n+1) es) :
    ReverseRun (endsOf n) sched es.toFinset (sched.foldl (reverseStep (n+1)) es).toFinset := by
  induction sched generalizing es with
  | nil => exact .nil
  | cons e rest ih =>
    rw [List.foldl_cons]
    by_cases mem : e ∈ es
    · have bounded' : Bounded (n+1) (es.erase e) := fun x hx => bounds x (List.mem_of_mem_erase hx)
      by_cases good : connected (n+1) (es.erase e) = true
      · have c := (reference_connectivity n _ bounded').mp good
        rw [erase_to_finset nd] at c
        have r := ih (es.erase e) (nd.erase e) bounded'
        rw [erase_to_finset nd] at r
        simpa [reverseStep,good] using ReverseRun.drop (List.mem_toFinset.mpr mem) c r
      · have c : ¬ Connected (endsOf n) (es.toFinset.erase e) := by
          intro h
          apply good
          apply (reference_connectivity n _ bounded').mpr
          rwa [erase_to_finset nd]
        simpa [reverseStep,good] using ReverseRun.keep (List.mem_toFinset.mpr mem) c (ih es nd bounds)
    · have eq : es.erase e = es := List.erase_of_not_mem mem
      simpa [reverseStep,eq] using ReverseRun.absent (fun h => mem (List.mem_toFinset.mp h)) (ih es nd bounds)

/-- Full correctness of the executable reverse-delete reference. -/
theorem reverseDelete_correct (n : ℕ) (es : List Edge) (nd : es.Nodup)
    (bounds : Bounded (n+1) es) (conn : connected (n+1) es = true) :
    Optimal (endsOf n) Edge.weight es.toFinset (reverseDelete (n+1) es).toFinset := by
  let sched := es.mergeSort fun a b => b.weight ≤ a.weight
  have p : sched.Perm es := List.mergeSort_perm _ _
  have ordered : sched.Pairwise (fun a b => b.weight ≤ a.weight) := by
    simpa only [sched,decide_eq_true_eq] using List.sorted_mergeSort
      (le := fun (a b : Edge) => decide (b.weight ≤ a.weight))
      (fun a b c h₁ h₂ => by simpa using
        (of_decide_eq_true h₂).trans (of_decide_eq_true h₁))
      (fun a b => by simpa using le_total b.weight a.weight) es
  obtain ⟨t,op⟩ := optimal_exists (w:=Edge.weight) ((reference_connectivity n es bounds).mp conn)
  exact reverseDelete_optimal (fold_refines n sched es nd bounds) ordered
    (fun e h g => (g (p.mem_iff.mpr (List.mem_toFinset.mp h))).elim) op

end Problems
end CLRS.SpanningTrees
