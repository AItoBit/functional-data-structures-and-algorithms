import SpanningTrees.Kruskal
import DisjointSets.ForestArrayCost

/-! Indexed disjoint-set implementation of Kruskal, using the rank and
path-compression implementation from Chapter 21. -/

namespace CLRS.SpanningTrees

open CLRS.DisjointSets.Forest
namespace KruskalIndexed

variable {E : Type*} [DecidableEq E] {n : ℕ}

structure State (n : ℕ) (E : Type*) where
  forest : ArrayState n
  selected : Finset E

def start (n : ℕ) : State n E := ⟨ArrayState.make n,∅⟩

/-- Two FINDs determine whether an edge joins distinct components. We
charge one final LINK test even if the roots coincide. -/
def step (ends : E → Fin n × Fin n) (s : State n E) (e : E) :
    Option (State n E × ℕ) :=
  match s.forest.find (ends e).1 with
  | none => none
  | some (t,a,c₁) =>
    match t.find (ends e).2 with
    | none => none
    | some (u,b,c₂) =>
      some (⟨u.link a b, if a = b then s.selected else insert e s.selected⟩,c₁+c₂+1)

def scan (ends : E → Fin n × Fin n) : List E → State n E → Option (State n E × ℕ)
  | [], s => some (s,0)
  | e::es, s => do
    let (t,c) ← step ends s e
    let (u,d) ← scan ends es t
    some (u,c+d)

def run (ends : E → Fin n × Fin n) (w : E → ℤ) (edges : List E) : Option (Finset E × ℕ) :=
  (scan ends (sortedEdges w edges) (start n)).map fun (s,c) => (s.selected,c)

def Same (s : CLRS.DisjointSets.Forest.State n) (x y : Fin n) : Prop :=
  ∃ a, CLRS.DisjointSets.Forest.Reach s.parent x a ∧ CLRS.DisjointSets.Forest.Reach s.parent y a

def Agrees (s : State n E) (t : KruskalState (Fin n) E) : Prop :=
  s.selected = t.selected ∧ ∀ x y, t.labels x = t.labels y ↔ Same s.forest.view x y

theorem reach_unique {s : CLRS.DisjointSets.Forest.State n} {x a b : Fin n}
    (ha : CLRS.DisjointSets.Forest.Reach s.parent x a)
    (hb : CLRS.DisjointSets.Forest.Reach s.parent x b) : a = b := by
  obtain ⟨pa,wa⟩ := ha
  obtain ⟨pb,wb⟩ := hb
  exact wa.unique wb

theorem roots_compute_same {s : CLRS.DisjointSets.Forest.State n} {x y a b : Fin n}
    (ha : CLRS.DisjointSets.Forest.Reach s.parent x a)
    (hb : CLRS.DisjointSets.Forest.Reach s.parent y b) :
    Same s x y ↔ a=b := by
  constructor
  · rintro ⟨c,hc,hd⟩
    exact (reach_unique ha hc).trans (reach_unique hd hb)
  · rintro rfl
    exact ⟨a,ha,hb⟩

omit [DecidableEq E] in
theorem start_agrees (n : ℕ) :
    Agrees (start (E:=E) n) (KruskalState.start (V:=Fin n)) := by
  refine ⟨rfl,?_⟩
  intro x y
  change x = y ↔ Same (ArrayState.make n).view x y
  rw [ArrayState.make_view]
  apply (roots_compute_same (a:=x) (b:=y) ?_ ?_).symm
  · exact ⟨[], .root rfl⟩
  · exact ⟨[], .root rfl⟩

theorem merged_eq {s : CLRS.DisjointSets.Forest.State n} (a b c d : Fin n) :
    mergedLabel s a b c = mergedLabel s a b d ↔
      c=d ∨ (c=a ∧ d=b) ∨ (c=b ∧ d=a) := by
  by_cases ha : a = b
  · subst b
    simp [mergedLabel,CLRS.DisjointSets.Forest.State.winner]
    by_cases hc : c = a <;> by_cases hd : d = a <;> simp [hc,hd]
  · have hb := Ne.symm ha
    by_cases h : s.rank b < s.rank a
    · have eq : ∀ z, mergedLabel s a b z = mergeLabels id b a z := by
        intro z
        by_cases h₁ : z = a <;> by_cases h₂ : z = b <;>
          simp [mergedLabel,CLRS.DisjointSets.Forest.State.winner,h,h₁,h₂,mergeLabels]
      rw [eq,eq,mergeLabels_eq]
      simp only [id_eq]
      rw [or_comm (a := c=b ∧ d=a)]
    · have eq : ∀ z, mergedLabel s a b z = mergeLabels id a b z := by
        intro z
        by_cases h₁ : z = a <;> by_cases h₂ : z = b <;>
          simp [mergedLabel,CLRS.DisjointSets.Forest.State.winner,h,h₁,h₂,mergeLabels]
      simpa only [eq,id_eq] using mergeLabels_eq id a b c d

theorem find_total (s : ArrayState n) (valid : s.view.Valid) (x : Fin n) :
    ∃ t a c, s.find x = some (t,a,c) ∧ s.view.find x = some (t.view,a,c) := by
  have eq := s.find_view x
  cases h : s.find x with
  | none =>
    obtain ⟨t,a,c,d⟩ := CLRS.DisjointSets.Forest.find_total s.view valid x
    simp [h,d] at eq
  | some out =>
    obtain ⟨t,a,c⟩ := out
    exact ⟨t,a,c,rfl,by simpa [h] using eq.symm⟩

theorem step_refines (ends : E → Fin n × Fin n) (s : State n E) (e : E) :
    (step ends s e).map (fun (t,c) => (t.forest.view,c)) =
      s.forest.view.union (ends e).1 (ends e).2 := by
  have a := s.forest.find_view (ends e).1
  cases h : s.forest.find (ends e).1 with
  | none => simp [h] at a; simp [step,CLRS.DisjointSets.Forest.State.union,h,← a,Option.bind]
  | some out =>
    obtain ⟨t,x,c₁⟩ := out
    rw [h] at a
    have b := t.find_view (ends e).2
    cases j : t.find (ends e).2 with
    | none => simp [j] at b; simp [step,CLRS.DisjointSets.Forest.State.union,h,j,← a,← b,Option.bind]
    | some out =>
      obtain ⟨u,y,c₂⟩ := out
      rw [j] at b
      simp [step,CLRS.DisjointSets.Forest.State.union,h,j,← a,← b,Option.bind,ArrayState.link_view]

theorem step_correct (ends : E → Fin n × Fin n) (s : State n E)
    (t : KruskalState (Fin n) E) (e : E) (valid : s.forest.view.Valid)
    (agree : Agrees s t) :
    ∃ u c, step ends s e = some (u,c) ∧ u.forest.view.Valid ∧
      Agrees u (kruskalStep ends t e) := by
  let x := (ends e).1
  let y := (ends e).2
  obtain ⟨p,a,c₁,fa,va⟩ := find_total s.forest valid x
  obtain ⟨vp,ra,_,_,relp⟩ := find_spec valid va
  obtain ⟨q,b,c₂,fb,vb⟩ := find_total p vp y
  obtain ⟨vq,rb',_,_,_⟩ := find_spec vp vb
  have rb := (relp y b).mp rb'
  let u : State n E := ⟨q.link a b,if a=b then s.selected else insert e s.selected⟩
  have exec : step ends s e = some (u,c₁+c₂+1) := by
    simp [step,show (ends e).1=x from rfl,show (ends e).2=y from rfl,fa,fb,Option.bind,u]
  have refines := step_refines ends s e
  rw [exec] at refines
  obtain ⟨vu,A,B,rA,rB,spec⟩ := union_spec valid refines.symm
  obtain rfl := reach_unique ra rA
  obtain rfl := reach_unique rb rB
  have hab : t.labels x = t.labels y ↔ a=b :=
    (agree.2 x y).trans (roots_compute_same ra rb)
  refine ⟨u,c₁+c₂+1,exec,vu,?_⟩
  by_cases same : a=b
  · have same' := hab.mpr same
    have ks : kruskalStep ends t e = t := by simp [kruskalStep,show (ends e).1=x from rfl,show (ends e).2=y from rfl,same']
    rw [ks]
    refine ⟨by simpa [u,same] using agree.1, ?_⟩
    intro z₁ z₂
    rw [agree.2]
    have eq : ∀ r, mergedLabel s.forest.view a b r = r := by
      intro r
      subst b
      by_cases h : r = a <;> simp [mergedLabel,CLRS.DisjointSets.Forest.State.winner,h]
    unfold Same
    simp [spec,eq]
  · have sep : t.labels x ≠ t.labels y := fun h => same (hab.mp h)
    have ks : kruskalStep ends t e = ⟨mergeLabels t.labels x y,insert e t.selected⟩ := by
      simp [kruskalStep,show (ends e).1=x from rfl,show (ends e).2=y from rfl,sep]
    rw [ks]
    refine ⟨by simp [u,same,agree.1], ?_⟩
    intro z₁ z₂
    rw [mergeLabels_eq]
    obtain ⟨a₁,ls₁,find₁⟩ := follow_total valid z₁ (s.forest.view.cap+1) (by omega)
    obtain ⟨a₂,ls₂,find₂⟩ := follow_total valid z₂ (s.forest.view.cap+1) (by omega)
    have r₁ := show CLRS.DisjointSets.Forest.Reach s.forest.view.parent z₁ a₁ from ⟨ls₁,follow_sound find₁⟩
    have r₂ := show CLRS.DisjointSets.Forest.Reach s.forest.view.parent z₂ a₂ from ⟨ls₂,follow_sound find₂⟩
    have spec₁ := (spec z₁ (mergedLabel s.forest.view a b a₁)).mpr ⟨a₁,r₁,rfl⟩
    have spec₂ := (spec z₂ (mergedLabel s.forest.view a b a₂)).mpr ⟨a₂,r₂,rfl⟩
    rw [roots_compute_same spec₁ spec₂, merged_eq]
    simp only [agree.2,roots_compute_same r₁ r₂,roots_compute_same r₁ ra,roots_compute_same r₂ rb,
      roots_compute_same r₁ rb,roots_compute_same r₂ ra]

theorem scan_correct (ends : E → Fin n × Fin n) (edges : List E) (s : State n E)
    (t : KruskalState (Fin n) E) (valid : s.forest.view.Valid) (agree : Agrees s t) :
    ∃ u c, scan ends edges s = some (u,c) ∧ u.forest.view.Valid ∧
      Agrees u (kruskalScan ends edges t) := by
  induction edges generalizing s t with
  | nil => exact ⟨s,0,rfl,valid,agree⟩
  | cons e edges ih =>
    obtain ⟨u,c,h,uv,ua⟩ := step_correct ends s t e valid agree
    obtain ⟨v,d,j,vv,va⟩ := ih u _ uv ua
    exact ⟨v,c+d,by simp [scan,h,j,Option.bind],vv,va⟩

open CLRS.DisjointSets.Ackermann in
theorem scan_cost_refines (ends : E → Fin n × Fin n) (edges : List E) (s : State n E) :
    (scan ends edges s).map (fun (t,c) => (t.forest.view,c)) =
      runOps s.forest.view (edges.map fun e => Op.union (ends e).1 (ends e).2) := by
  induction edges generalizing s with
  | nil => rfl
  | cons e edges ih =>
    have h := step_refines ends s e
    cases j : step ends s e with
    | none => simp [scan,runOps,CLRS.DisjointSets.Ackermann.step,j,← h,Option.bind]
    | some out =>
      obtain ⟨t,c⟩ := out
      rw [j] at h
      rw [List.map_cons, runOps, CLRS.DisjointSets.Ackermann.step,← h]
      have h' := ih t
      cases k : scan ends edges t with
      | none => simp [scan,j,k,← h',Option.bind]
      | some o =>
        obtain ⟨u,d⟩ := o
        simp [scan,j,k,← h',Option.bind]

open CLRS.DisjointSets.Ackermann in
/-- The concrete indexed union-find scan returns the proved-optimal result
and satisfies the inherited inverse-Ackermann charge. The edge sort
is outside this bound. -/
theorem run_optimal_cost (ends : E → Fin n × Fin n) (w : E → ℤ) (edges : List E)
    (connected : Connected ends edges.toFinset) :
    ∃ t c, run ends w edges = some (t,c) ∧ Optimal ends w edges.toFinset t ∧
      n+c ≤ (n+edges.length)*(3*alpha n+5) := by
  have valid : (start (E:=E) n).forest.view.Valid := by
    simpa [start,ArrayState.make_view] using make_valid n
  obtain ⟨u,c,h,_,agrees⟩ := scan_correct ends (sortedEdges w edges) (start n)
      KruskalState.start valid (start_agrees n)
  have spent := scan_cost_refines ends (sortedEdges w edges) (start n)
  rw [h] at spent
  have spent' : runOps (CLRS.DisjointSets.Forest.make n)
      ((sortedEdges w edges).map fun e => Op.union (ends e).1 (ends e).2) =
      some (u.forest.view,c) := by simpa [start,ArrayState.make_view] using spent.symm
  have cost := disjoint_set_sequence_bound spent'
  rw [List.length_map,(sortedEdges_perm w edges).length_eq] at cost
  exact ⟨u.selected,c,by simp [run,h],agrees.1.symm ▸ kruskal_optimal ends w edges connected,cost⟩

end KruskalIndexed
end CLRS.SpanningTrees
