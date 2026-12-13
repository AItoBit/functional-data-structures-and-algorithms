import AllPairs.JohnsonCore
import ShortestPaths.BellmanCycles
import ShortestPaths.Dijkstra

namespace CLRS.AllPairs.Johnson

open CLRS.ShortestPaths

abbrev Arc := Bellman.Arc

def edgeList (es : List (Arc n)) : Graph (Fin n) ℤ :=
  fun u v c => ∃ a ∈ es, a.src = u ∧ a.dst = v ∧ a.weight = c

theorem bellman_walk_iff (es : List (Arc n)) (s v : Fin n) (c : ℤ) (k : ℕ) :
    Bellman.Walk es s v c k ↔ Walk (edgeList es) s v c k := by
  constructor
  · intro p
    induction p with
    | zero => exact .start
    | @step a d n mem _ ih => exact .step ih ⟨a,mem,rfl,rfl,rfl⟩
  · intro p
    induction p with
    | start => exact .zero
    | step _ e ih =>
      obtain ⟨a,mem,rfl,rfl,rfl⟩ := e
      exact .step mem ih

def embedArc (a : Arc n) : Arc (n+1) :=
  ⟨a.src.castSucc,a.dst.castSucc,a.weight⟩

def zeroArc (v : Fin n) : Arc (n+1) := ⟨Fin.last n,v.castSucc,0⟩

def augment (es : List (Arc n)) : List (Arc (n+1)) :=
  es.map embedArc ++ (List.finRange n).map zeroArc

theorem augment_embed_mem {a : Arc n} {es : List (Arc n)} (mem : a ∈ es) :
    embedArc a ∈ augment es :=
  List.mem_append_left _ (List.mem_map_of_mem mem)

theorem augment_zero_mem (es : List (Arc n)) (v : Fin n) :
    zeroArc v ∈ augment es := List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange v))

theorem augment_reaches (es : List (Arc n)) (v : Fin n) :
    Bellman.Walk (augment es) (Fin.last n) v.castSucc 0 1 := by
  simpa [zeroArc] using Bellman.Walk.step (augment_zero_mem es v)
    (Bellman.Walk.zero (es := augment es) (s := Fin.last n))

theorem augment_old_walk {es : List (Arc n)} {s t : Fin n} {c : ℤ} {k : ℕ}
    (p : Bellman.Walk es s t c k) :
    Bellman.Walk (augment es) s.castSucc t.castSucc c k := by
  induction p with
  | zero => exact .zero
  | step mem _ ih => exact .step (augment_embed_mem mem) ih

theorem augment_arc_cases {es : List (Arc n)} {a : Arc (n+1)} (mem : a ∈ augment es) :
    (∃ e ∈ es, a = embedArc e) ∨ ∃ v, a = zeroArc v := by
  rcases List.mem_append.mp mem with old | new
  · obtain ⟨e,em,rfl⟩ := List.mem_map.mp old
    exact .inl ⟨e,em,rfl⟩
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp new
    exact .inr ⟨v,rfl⟩

theorem augment_old_walk_back {es : List (Arc n)} {s : Fin n} {t : Fin (n+1)} {c : ℤ} {k : ℕ}
    (p : Bellman.Walk (augment es) s.castSucc t c k) :
    ∃ v, t = v.castSucc ∧ Bellman.Walk es s v c k := by
  induction p with
  | zero => exact ⟨s,rfl,.zero⟩
  | @step a d l mem prev ih =>
    obtain ⟨z,eq,trail⟩ := ih
    rcases augment_arc_cases mem with ⟨e,em,rfl⟩ | ⟨v,rfl⟩
    · change e.src.castSucc = z.castSucc at eq
      have ez : e.src = z := Fin.castSucc_injective _ eq
      exact ⟨e.dst,rfl,.step em (ez.symm ▸ trail)⟩
    · exact (Fin.castSucc_ne_last z eq.symm).elim

theorem augment_arc_dest {es : List (Arc n)} {a : Arc (n+1)} (mem : a ∈ augment es) :
    ∃ v : Fin n, a.dst = v.castSucc := by
  rcases augment_arc_cases mem with ⟨e,_,rfl⟩ | ⟨v,rfl⟩
  · exact ⟨e.dst,rfl⟩
  · exact ⟨v,rfl⟩

def Negative (es : List (Arc n)) : Prop :=
  ∃ v c k, Bellman.Walk es v v c k ∧ c < 0

theorem augment_failure_iff (es : List (Arc n)) :
    (Bellman.run (augment es) (Fin.last n)).2 = false ↔ Negative es := by
  rw [Bellman.failure_iff]
  constructor
  · rintro ⟨v,_,c,k,cycle,negative⟩
    have old : ∃ t : Fin n, v = t.castSucc := by
      cases cycle with
      | zero => exact (lt_irrefl _ negative).elim
      | step mem _ => exact augment_arc_dest mem
    obtain ⟨u,rfl⟩ := old
    obtain ⟨t,eq,trail⟩ := augment_old_walk_back cycle
    have ut : u = t := Fin.castSucc_injective _ eq
    exact ⟨u,c,k,ut.symm ▸ trail,negative⟩
  · rintro ⟨v,c,k,cycle,negative⟩
    exact ⟨v.castSucc,⟨0,1,augment_reaches es v⟩,c,k,augment_old_walk cycle,negative⟩

def potential (es : List (Arc n)) (v : Fin n) : ℤ :=
  ((Bellman.run (augment es) (Fin.last n)).1 v.castSucc).getD 0

theorem potential_exact (es : List (Arc n)) (ok : (Bellman.run (augment es) (Fin.last n)).2 = true)
    (v : Fin n) :
    (Bellman.run (augment es) (Fin.last n)).1 v.castSucc = some (potential es v) := by
  cases h : (Bellman.run (augment es) (Fin.last n)).1 v.castSucc with
  | none => exact (((Bellman.success_exact _ _ _ ok).2.1 h) ⟨0,1,augment_reaches es v⟩).elim
  | some d => simp [potential,h]

theorem potential_feasible (es : List (Arc n)) (ok : (Bellman.run (augment es) (Fin.last n)).2 = true) :
    Feasible (edgeList es) (potential es) := by
  rintro u v c ⟨a,mem,rfl,rfl,rfl⟩
  let d := (Bellman.run (augment es) (Fin.last n)).1
  have stable : Bellman.Stable (augment es) d := Bellman.check_stable _ _ ok
  have b := stable (embedArc a) (augment_embed_mem mem) (potential es a.src)
    (show Bellman.Upper (d a.src.castSucc) (potential es a.src) from
      ⟨_,potential_exact es ok _,le_rfl⟩)
  change Bellman.Upper (d a.dst.castSucc) _ at b
  rw [show d a.dst.castSucc = some (potential es a.dst) from potential_exact es ok _] at b
  exact (Bellman.upper_some _ _).mp b

def reweightedAdj (es : List (Arc n)) (h : Fin n → ℤ) : Dijkstra.Adj n :=
  fun u => (es.filter fun e => e.src == u).map fun e => (e.dst,e.weight+h u-h e.dst)

def adjRelation (a : Dijkstra.Adj n) : Graph (Fin n) ℤ :=
  fun u v c => (v,c) ∈ a u

theorem reweightedAdj_relation (es : List (Arc n)) (h : Fin n → ℤ) :
    adjRelation (reweightedAdj es h) = reweight (edgeList es) h := by
  funext u v c
  apply propext
  constructor
  · intro m
    obtain ⟨a,mem,e⟩ := List.mem_map.mp m
    obtain ⟨am,src⟩ := List.mem_filter.mp mem
    have dv : a.dst = v := congrArg Prod.fst e
    exact ⟨a.weight,⟨a,am,beq_iff_eq.mp src,dv,rfl⟩,by simpa [dv] using (congrArg Prod.snd e).symm⟩
  · rintro ⟨old,⟨a,am,src,dst,w⟩,rfl⟩
    apply List.mem_map.mpr
    exact ⟨a,List.mem_filter.mpr ⟨am,beq_iff_eq.mpr src⟩,by simp [dst,w]⟩

theorem dijkstra_walk_iff (a : Dijkstra.Adj n) (s t : Fin n) (c : ℤ) :
    Dijkstra.Walk a s t c ↔ ∃ k, Walk (adjRelation a) s t c k := by
  constructor
  · intro p
    induction p with
    | start => exact ⟨0,.start⟩
    | step _ e ih =>
      obtain ⟨k,p⟩ := ih
      exact ⟨k+1,.step p e⟩
  · rintro ⟨k,p⟩
    induction p with
    | start => exact .start
    | step _ e ih => exact .step ih e

def dijkstraOption (a : Dijkstra.Adj n) (s t : Fin n) : Option ℤ :=
  (Dijkstra.dijkstra a s t).recTopCoe none some

theorem dijkstra_exact (a : Dijkstra.Adj n) (pos : Nonnegative (adjRelation a)) (s t : Fin n) :
    Exact (adjRelation a) s t (dijkstraOption a s t) := by
  have nonneg : Dijkstra.Nonnegative a := pos
  obtain ⟨sound,lower⟩ := Dijkstra.dijkstra_correct a s nonneg
  cases h : Dijkstra.dijkstra a s t using WithTop.recTopCoe with
  | top =>
    rw [dijkstraOption,h]
    change ¬ (∃ c k, Walk (adjRelation a) s t c k)
    rintro ⟨c,k,p⟩
    exact ((Dijkstra.dijkstra_infinite_iff a s t nonneg).1 h) ⟨c,(dijkstra_walk_iff _ _ _ _).2 ⟨k,p⟩⟩
  | coe d =>
    simp only [dijkstraOption,h,WithTop.recTopCoe_coe,Exact]
    refine ⟨(dijkstra_walk_iff _ _ _ _).1 (sound t d h),fun c k p => ?_⟩
    have b := lower t c ((dijkstra_walk_iff _ _ _ _).2 ⟨k,p⟩)
    rw [h] at b
    simpa using b

abbrev Matrix (n : ℕ) := Fin n → Fin n → Option ℤ

/-- Bellman–Ford on the augmented graph, followed by one invocation of
the repository's Dijkstra implementation per source. -/
def run (es : List (Arc n)) : Option (Matrix n) :=
  if (Bellman.run (augment es) (Fin.last n)).2 then
    let h := potential es
    let a := reweightedAdj es h
    some (fun u v => (dijkstraOption a u v).map fun d => d+h v-h u)
  else none

theorem run_failure (es : List (Arc n)) : run es = none ↔ Negative es := by
  rw [← augment_failure_iff]
  cases h : (Bellman.run (augment es) (Fin.last n)).2 <;> simp [run,h]

theorem run_correct (es : List (Arc n)) (d : Matrix n) (success : run es = some d) :
    ∀ u v, Exact (edgeList es) u v (d u v) := by
  unfold run at success
  split at success
  · rename_i ok
    cases success
    intro u v
    let h := potential es
    have nn := (feasible_iff_nonnegative _ _).1 (potential_feasible es ok)
    have p := dijkstra_exact (reweightedAdj es h)
      (by rw [reweightedAdj_relation]; exact nn) u v
    rw [reweightedAdj_relation] at p
    exact exact_unweight h p
  · contradiction

end CLRS.AllPairs.Johnson
