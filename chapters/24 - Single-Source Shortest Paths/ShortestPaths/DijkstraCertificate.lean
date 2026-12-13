import ShortestPaths.Dijkstra

namespace CLRS.ShortestPaths.Dijkstra

/-- A certificate supplies the claimed predecessor and a topological
rank for every finite predecessor chain. -/
structure Certificate (n : ℕ) where
  dist : Distance n
  parent : Fin n → Option (Fin n)
  rank : Fin n → ℕ

def Triangle (g : Adj n) (p : Certificate n) : Prop :=
  ∀ x y w, (y,w) ∈ g x → p.dist y ≤ p.dist x + (w : WithTop ℤ)

def Tight (p : Certificate n) (x y : Fin n) (w : ℤ) : Prop :=
  p.parent y = some x ∧ p.rank x < p.rank y ∧
    p.dist y = p.dist x + (w : WithTop ℤ)

structure ValidCertificate (g : Adj n) (s : Fin n) (p : Certificate n) : Prop where
  source : p.dist s = 0
  root : p.parent s = none
  unreachable : ∀ v, p.dist v = ⊤ → p.parent v = none
  triangle : Triangle g p
  parentEdge : ∀ v, v ≠ s → p.dist v ≠ ⊤ → ∃ x w, (v,w) ∈ g x ∧ Tight p x v w

inductive ParentWalk (g : Adj n) (s : Fin n) (p : Certificate n) : Fin n → ℤ → Prop
  | start : ParentWalk g s p s 0
  | step {u v : Fin n} {c w : ℤ} :
      ParentWalk g s p u c → (v,w) ∈ g u → Tight p u v w → ParentWalk g s p v (c+w)

theorem ParentWalk.walk {g : Adj n} {s : Fin n} {p : Certificate n} {v : Fin n} {c : ℤ}
    (h : ParentWalk g s p v c) : Walk g s v c := by
  induction h with
  | start => exact .start
  | step _ he _ ih => exact .step ih he

theorem certificate_lower {g : Adj n} {s : Fin n} {p : Certificate n}
    (h : ValidCertificate g s p) {v : Fin n} {c : ℤ} (w : Walk g s v c) :
    p.dist v ≤ (c : WithTop ℤ) := by
  induction w with
  | start => rw [h.source]; rfl
  | @step u v c w _ he ih =>
    rw [WithTop.coe_add]
    exact (h.triangle _ _ _ he).trans (add_le_add_right ih _)

theorem certified_parent_walk {g : Adj n} {s : Fin n} {p : Certificate n}
    (h : ValidCertificate g s p) (v : Fin n) (c : ℤ) (hv : p.dist v = (c : WithTop ℤ)) :
    ParentWalk g s p v c := by
  by_cases e : v=s
  · subst v
    rw [h.source] at hv
    have hc : c = 0 := WithTop.coe_inj.mp hv.symm
    subst c
    exact .start
  · obtain ⟨x,w,he,t⟩ := h.parentEdge v e (by simp [hv])
    obtain ⟨k,hk,hc⟩ := finite_add (t.2.2.symm.trans hv)
    subst c
    exact .step (certified_parent_walk h x k hk) he t
termination_by p.rank v
decreasing_by exact t.2.1

def acceptEdge (p : Certificate n) (x : Fin n)
    (edge : Fin n × ℤ) : Bool :=
  decide (p.dist edge.1 ≤ p.dist x + (edge.2 : WithTop ℤ))

def tightEdge (p : Certificate n) (x : Fin n)
    (edge : Fin n × ℤ) : Bool :=
  haveI : Decidable (Tight p x edge.1 edge.2) := by unfold Tight; infer_instance
  decide (Tight p x edge.1 edge.2)

def markTight (p : Certificate n) (x : Fin n)
    (flags : Vector Bool n) (edge : Fin n × ℤ) : Vector Bool n :=
  if tightEdge p x edge then flags.set edge.1 true edge.1.isLt else flags

def markRow (g : Adj n) (p : Certificate n) (flags : Vector Bool n) (x : Fin n) :
    Vector Bool n := (g x).foldl (markTight p x) flags

def tightFlags (g : Adj n) (p : Certificate n) : Vector Bool n :=
  (List.finRange n).foldl (markRow g p) (Vector.replicate n false)

/-- Two linear edge passes and two linear vertex passes; all mark updates
are indexed Boolean writes. Ranks permit a local test of acyclicity. -/
def checkCertificate (g : Adj n) (s : Fin n) (p : Certificate n) : Bool :=
  decide (p.dist s = 0) && decide (p.parent s = none) &&
  ((List.finRange n).all fun x => (g x).all (acceptEdge p x)) &&
  (let flags := tightFlags g p
   (List.finRange n).all fun v =>
     if p.dist v = ⊤ then decide (p.parent v = none)
     else if v = s then true else flags.get v)

theorem markTight_spec (p : Certificate n) (x y : Fin n)
    (flags : Vector Bool n) (edge : Fin n × ℤ) :
    (markTight p x flags edge).get y = true ↔
      flags.get y = true ∨ y = edge.1 ∧ Tight p x edge.1 edge.2 := by
  by_cases t : Tight p x edge.1 edge.2
  · by_cases eq : y = edge.1
    · subst y
      simp [markTight,tightEdge,t,Vector.get]
    · have ne : y.val ≠ edge.1.val := fun e => eq (Fin.ext e)
      simp [markTight,tightEdge,t,eq,Vector.get,ne,Ne.symm ne]
  · simp [markTight,tightEdge,t]

theorem markEdges_spec (p : Certificate n) (x y : Fin n) (flags : Vector Bool n)
    (edges : List (Fin n × ℤ)) :
    (edges.foldl (markTight p x) flags).get y = true ↔
      flags.get y = true ∨ ∃ w, (y,w) ∈ edges ∧ Tight p x y w := by
  induction edges generalizing flags with
  | nil => simp
  | cons edge edges ih =>
    rw [List.foldl_cons,ih,markTight_spec]
    obtain ⟨v,c⟩ := edge
    constructor
    · rintro ((h | ⟨rfl,t⟩) | ⟨w,he,ht⟩)
      · exact .inl h
      · exact .inr ⟨c,by simp,t⟩
      · exact .inr ⟨w,List.mem_cons_of_mem _ he,ht⟩
    · rintro (h | ⟨w,he,ht⟩)
      · exact .inl (.inl h)
      · rcases List.mem_cons.mp he with he | he
        · exact .inl (.inr ⟨congrArg Prod.fst he,by cases he; exact ht⟩)
        · exact .inr ⟨w,he,ht⟩

theorem markRows_spec (g : Adj n) (p : Certificate n) (y : Fin n)
    (flags : Vector Bool n) (rows : List (Fin n)) :
    (rows.foldl (markRow g p) flags).get y = true ↔
      flags.get y = true ∨ ∃ x ∈ rows, ∃ w, (y,w) ∈ g x ∧ Tight p x y w := by
  induction rows generalizing flags with
  | nil => simp
  | cons x rows ih =>
    rw [List.foldl_cons,ih,markRow,markEdges_spec]
    constructor
    · rintro ((h | ⟨w,he,ht⟩) | ⟨v,hv,w,he,ht⟩)
      · exact .inl h
      · exact .inr ⟨x,by simp,w,he,ht⟩
      · exact .inr ⟨v,List.mem_cons_of_mem _ hv,w,he,ht⟩
    · rintro (h | ⟨v,hv,w,he,ht⟩)
      · exact .inl (.inl h)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact .inl (.inr ⟨w,he,ht⟩)
        · exact .inr ⟨v,hv,w,he,ht⟩

theorem tightFlags_spec (g : Adj n) (p : Certificate n) (v : Fin n) :
    (tightFlags g p).get v = true ↔ ∃ x w, (v,w) ∈ g x ∧ Tight p x v w := by
  rw [tightFlags,markRows_spec]
  simp [Vector.get]

theorem checkCertificate_iff (g : Adj n) (s : Fin n) (p : Certificate n) :
    checkCertificate g s p = true ↔ ValidCertificate g s p := by
  unfold checkCertificate
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,true_imp_iff]
  constructor
  · rintro ⟨⟨⟨src,root⟩,alloc⟩,nodes⟩
    refine ⟨src,root,fun v inf => ?_,fun x y w edge => ?_,fun v ne finite => ?_⟩
    · simpa [inf] using nodes v
    · exact of_decide_eq_true (alloc x (y,w) edge)
    · apply (tightFlags_spec g p v).mp
      simpa [finite,ne] using nodes v
  · intro cert
    refine ⟨⟨⟨cert.source,cert.root⟩,?_⟩,?_⟩
    · intro x e he
      exact decide_eq_true (cert.triangle x e.1 e.2 he)
    · intro v
      by_cases top : p.dist v = ⊤
      · simp [top,cert.unreachable v top]
      · by_cases e : v = s
        · subst v; simp [cert.source]
        · simpa [top,e] using (tightFlags_spec g p v).mpr (cert.parentEdge v e top)

theorem checkCertificate_correct (g : Adj n) (s : Fin n) (p : Certificate n)
    (ok : checkCertificate g s p = true) :
    (∀ v c, Walk g s v c → p.dist v ≤ (c : WithTop ℤ)) ∧
      ∀ (v : Fin n) (c : ℤ), p.dist v = (c : WithTop ℤ) → ParentWalk g s p v c := by
  have h := (checkCertificate_iff g s p).mp ok
  exact ⟨fun _ _ => certificate_lower h,certified_parent_walk h⟩

end CLRS.ShortestPaths.Dijkstra
