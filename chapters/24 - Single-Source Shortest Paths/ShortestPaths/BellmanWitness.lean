import ShortestPaths.BellmanAffected

namespace CLRS.ShortestPaths.Bellman

theorem Trail.end_mem {es : List (Arc n)} {x y : Fin n} {vs : List (Fin n)} {c : ℤ}
    (t : Trail es x y vs c) : y ∈ vs := by
  induction t with
  | zero x => simp
  | step mem t ih => exact List.mem_cons_of_mem _ ih

theorem Trail.starts {es : List (Arc n)} {x y : Fin n} {vs : List (Fin n)} {c : ℤ}
    (t : Trail es x y vs c) : ∃ tail, vs = x::tail := by
  cases t <;> exact ⟨_,rfl⟩

theorem simple_closed_cost {es : List (Arc n)} {x : Fin n} {vs : List (Fin n)} {c : ℤ}
    (t : Trail es x x vs c) (nd : vs.Nodup) : c = 0 := by
  cases t with
  | zero => rfl
  | step _ tail =>
    exact ((List.nodup_cons.mp nd).1 tail.end_mem).elim

/-- A reachable negative closed walk can be certified by a reachable
negative cycle of at most n arcs. -/
def ShortCertificate (es : List (Arc n)) (s : Fin n) : Prop :=
  ∃ x, Reach es s x ∧ ∃ c k, Walk es x x c k ∧ c < 0 ∧ k ≤ n

theorem Trail.simplify_or_certificate {es : List (Arc n)} {s x y : Fin n}
    {vs : List (Fin n)} {c : ℤ} (t : Trail es x y vs c) (reach : Reach es s x) :
    (∃ zs d, Trail es x y zs d ∧ zs.Nodup ∧ d ≤ c) ∨ ShortCertificate es s := by
  induction t with
  | zero x => exact .inl ⟨_,_,.zero _,by simp,le_rfl⟩
  | @step e y vs c mem tail ih =>
    have reachesDst : Reach es s e.dst := by
      obtain ⟨a,k,p⟩ := reach
      exact ⟨_,_,.step mem p⟩
    rcases ih reachesDst with ⟨zs,d,q,nd,dc⟩ | cert
    · by_cases inZ : e.src ∈ zs
      · obtain ⟨pre,suf,a,b,ids,cost,left,right⟩ := q.split inZ
        by_cases neg : e.weight+a < 0
        · have len := simple_bound zs nd
          have pos := right.length_pos
          have cyc : Trail es e.src e.src (e.src::(pre++[e.src])) (e.weight+a) :=
            .step mem left
          simp [ids] at len
          have k : (e.src::(pre++[e.src])).length-1 ≤ n := by simp; omega
          exact .inr ⟨e.src,reach,_,_,cyc.walk,neg,k⟩
        · rw [ids] at nd
          exact .inl ⟨suf,b,right,(List.nodup_append.mp nd).2.1,by omega⟩
      · exact .inl ⟨e.src::zs,e.weight+d,.step mem q,List.nodup_cons.mpr ⟨inZ,nd⟩,by omega⟩
    · exact .inr cert

theorem failure_short (es : List (Arc n)) (s : Fin n) :
    (run es s).2 = false ↔ ShortCertificate es s := by
  constructor
  · intro h
    obtain ⟨x,reach,c,k,w,neg⟩ := (failure_iff es s).mp h
    obtain ⟨vs,t⟩ := w.trail
    rcases t.simplify_or_certificate reach with ⟨zs,d,q,nd,le⟩ | cert
    · have eq := simple_closed_cost q nd
      omega
    · exact cert
  · rintro ⟨x,reach,c,k,w,neg,_⟩
    exact (failure_iff es s).mpr ⟨x,reach,c,k,w,neg⟩

structure Enumerated (n : ℕ) where
  finish : Fin n
  vertices : List (Fin n)
  cost : ℤ
  deriving Repr

def allTrails (es : List (Arc n)) (s : Fin n) : ℕ → List (Enumerated n)
  | 0 => [⟨s,[s],0⟩]
  | k+1 => ⟨s,[s],0⟩ :: (es.filter fun e => e.src == s).flatMap fun e =>
    (allTrails es e.dst k).map fun w => ⟨w.finish,s::w.vertices,e.weight+w.cost⟩

theorem allTrails_sound (es : List (Arc n)) (s : Fin n) (k : ℕ) (q : Enumerated n)
    (h : q ∈ allTrails es s k) : Trail es s q.finish q.vertices q.cost := by
  induction k generalizing s q with
  | zero =>
    simp [allTrails] at h
    subst q
    exact .zero _
  | succ k ih =>
    simp only [allTrails, List.mem_cons,List.mem_flatMap,List.mem_filter,List.mem_map] at h
    rcases h with rfl | ⟨e,⟨em,eq⟩,w,wm,rfl⟩
    · exact .zero _
    · have ex : e.src = s := by simpa using eq
      exact ex ▸ Trail.step em (ih e.dst w wm)

theorem allTrails_complete {es : List (Arc n)} {s t : Fin n} {vs : List (Fin n)} {a : ℤ}
    (p : Trail es s t vs a) (k : ℕ) (bound : vs.length-1 ≤ k) :
    (⟨t,vs,a⟩ : Enumerated n) ∈ allTrails es s k := by
  induction p generalizing k with
  | zero =>
    cases k <;> simp [allTrails]
  | @step e y vs c mem tail ih =>
    have pos := tail.length_pos
    cases k with
    | zero =>
      change vs.length + 1 - 1 ≤ 0 at bound
      omega
    | succ k =>
      have wt := ih k (by change vs.length + 1 - 1 ≤ k+1 at bound; omega)
      simp only [allTrails,List.mem_cons,List.mem_flatMap,List.mem_filter,List.mem_map]
      exact .inr ⟨e,⟨mem,by simp⟩,_,wt,rfl⟩

/-- A finite certificate finder. This enumerates short trails and does not
claim the predecessor-chain implementation's complexity. -/
def negativeCycleWitness (es : List (Arc n)) (s : Fin n) : Option (Enumerated n) :=
  let d := labels es s (n-1)
  (List.finRange n).findSome? fun x =>
    if (d x).isSome then
      (allTrails es x n).find? fun q => q.finish == x && decide (q.cost < 0)
    else none

theorem Walk.trail_length {es : List (Arc n)} {s t : Fin n} {a : ℤ} {k : ℕ}
    (p : Walk es s t a k) : ∃ vs, Trail es s t vs a ∧ vs.length = k+1 := by
  induction p with
  | zero => exact ⟨[s],.zero _,rfl⟩
  | step mem _ ih =>
    obtain ⟨vs,z,sz⟩ := ih
    exact ⟨_,z.snoc mem rfl,by simp [sz]⟩

theorem finite_label_of_reach {es : List (Arc n)} {s x : Fin n} (p : Reach es s x) :
    (labels es s (n-1) x).isSome = true := by
  obtain ⟨a,k,w⟩ := p
  obtain ⟨vs,t⟩ := w.trail
  obtain ⟨zs,d,q,nd⟩ := t.simple_reach
  have b := simple_bound zs nd
  obtain ⟨x,xe,_⟩ := bounded_walk_upper q.walk (n-1) (by omega)
  simp [xe]

theorem negativeCycleWitness_complete (es : List (Arc n)) (s : Fin n)
    (h : (run es s).2 = false) : (negativeCycleWitness es s).isSome = true := by
  obtain ⟨x,rx,c,k,w,neg,bound⟩ := (failure_short es s).mp h
  obtain ⟨vs,t,len⟩ := w.trail_length
  have mem := allTrails_complete t n (by omega)
  unfold negativeCycleWitness
  rw [List.findSome?_isSome_iff]
  refine ⟨x,List.mem_finRange x,?_⟩
  rw [if_pos (finite_label_of_reach rx),List.find?_isSome]
  exact ⟨⟨x,vs,c⟩,mem,by simp [neg]⟩

theorem negativeCycleWitness_sound (es : List (Arc n)) (s : Fin n) (q : Enumerated n)
    (h : negativeCycleWitness es s = some q) :
    Reach es s q.finish ∧ q.cost < 0 ∧ Trail es q.finish q.finish q.vertices q.cost := by
  obtain ⟨x,_,e⟩ := List.exists_of_findSome?_eq_some h
  split at e
  · rename_i hx
    have mem := List.mem_of_find?_eq_some e
    have pred := List.find?_some e
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at pred
    obtain ⟨eq,neg⟩ := pred
    have rc : Reach es s x := by
      cases z : labels es s (n-1) x with
      | none => simp [z] at hx
      | some a =>
        obtain ⟨k,p⟩ := labels_sound es s (n-1) x a z
        exact ⟨a,k,p⟩
    exact ⟨eq.symm ▸ rc,neg,eq.symm ▸ allTrails_sound es x n q mem⟩
  · contradiction

end CLRS.ShortestPaths.Bellman
