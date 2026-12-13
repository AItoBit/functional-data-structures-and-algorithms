import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

namespace CLRS.ShortestPaths.Constraints

/-- An edge `u → v` with bound `b` represents `x v - x u ≤ b`. -/
structure Constraint (V : Type) where
  src : V
  dst : V
  bound : ℤ
  deriving DecidableEq, Repr

def Feasible (cs : List (Constraint V)) (x : V → ℤ) : Prop :=
  ∀ c ∈ cs, x c.dst ≤ x c.src + c.bound

theorem translate_iff (cs : List (Constraint V)) (x : V → ℤ) (d : ℤ) :
    Feasible cs (fun v => x v+d) ↔ Feasible cs x := by
  constructor <;> intro hf c hc <;> have h := hf c hc <;> dsimp at * <;> omega

inductive Walk (cs : List (Constraint V)) : V → V → List V → ℤ → Prop
  | nil (u) : Walk cs u u [] 0
  | cons {c u v t vs w} :
      c ∈ cs → c.src = u → c.dst = v → Walk cs v t vs w →
      Walk cs u t (v::vs) (c.bound + w)

def NoNegativeClosedWalk (cs : List (Constraint V)) : Prop :=
  ∀ u vs w, Walk cs u u vs w → 0 ≤ w

theorem walk_bound {cs : List (Constraint V)} {x : V → ℤ} (h : Feasible cs x)
    {u v vs w} (p : Walk cs u v vs w) : x v ≤ x u+w := by
  induction p with
  | nil => simp
  | cons hc hu hv _ ih =>
    have e := h _ hc
    rw [hu,hv] at e
    omega

theorem feasible_closed_walk {cs : List (Constraint V)} {x : V → ℤ} (h : Feasible cs x) :
    NoNegativeClosedWalk cs := by
  intro u vs w p
  have e := walk_bound h p
  omega

theorem Walk.split {cs : List (Constraint V)} {u v vs w} (p : Walk cs u v vs w)
    (a : V) (atA : a ∈ u::vs) :
    ∃ (ps qs : List V) (b c : ℤ), Walk cs u a ps b ∧ Walk cs a v qs c ∧
      vs = ps++qs ∧ w = b+c := by
  induction p with
  | nil u =>
    simp at atA
    subst a
    exact ⟨[],[],0,0,.nil _,.nil _,rfl,rfl⟩
  | @cons c u z t vs w hc hu hz tail ih =>
    rcases List.mem_cons.mp atA with rfl | hm
    · exact ⟨[],_,0,_,.nil _,.cons hc hu hz tail,rfl,by simp⟩
    · obtain ⟨ps,qs,b,d,p,q,e,f⟩ := ih hm
      exact ⟨z::ps,qs,c.bound+b,d,.cons hc hu hz p,q,by simp [e],by omega⟩

theorem Walk.simple [DecidableEq V] {cs : List (Constraint V)}
    (nonneg : NoNegativeClosedWalk cs) {u v vs w} (p : Walk cs u v vs w) :
    ∃ ts k, Walk cs u v ts k ∧ (u::ts).Nodup ∧ k ≤ w := by
  induction p with
  | nil u => exact ⟨[],0,.nil _,by simp,le_rfl⟩
  | @cons c u z t vs w hc hu hz tail ih =>
    obtain ⟨ts,k,p,nd,hk⟩ := ih
    by_cases dup : u ∈ z::ts
    · obtain ⟨ps,qs,b,d,p₁,p₂,e,f⟩ := p.split u dup
      have cp : Walk cs u u (z::ps) (c.bound+b) := .cons hc hu hz p₁
      have h := nonneg _ _ _ cp
      have fresh : (u::qs).Nodup := by
        cases ps with
        | nil =>
          have eq : z = u := by cases p₁; rfl
          simpa [e,eq] using nd
        | cons a ps =>
          have append : (z::a::ps ++ qs).Nodup := by
            simpa only [e,List.cons_append] using nd
          have last_mem : u ∈ a::ps := by
            have aux {x y xs l} (path : Walk cs x y (l::xs) b) : y ∈ l::xs := by
              have general {x y xs z} (q : Walk cs x y xs z) : y ∈ x::xs := by
                induction q with
                | nil => simp
                | cons _ _ _ _ ih => exact List.mem_cons_of_mem _ ih
              cases path with
              | cons _ _ _ tail => exact general tail
            exact aux p₁
          have pref : (z::a::ps).Nodup ∧ qs.Nodup ∧ List.Disjoint (z::a::ps) qs :=
            List.nodup_append.mp append
          exact List.nodup_cons.mpr ⟨fun hm =>
            (List.disjoint_left.mp pref.2.2 (List.mem_cons_of_mem _ last_mem) hm),pref.2.1⟩
      exact ⟨qs,d,p₂,fresh,by omega⟩
    · exact ⟨z::ts,c.bound+k,.cons hc hu hz p,List.nodup_cons.mpr ⟨dup,nd⟩,by omega⟩


theorem Walk.extend {cs : List (Constraint V)} {u v vs w} (p : Walk cs u v vs w)
    {e : Constraint V} (he : e ∈ cs) (ev : e.src = v) :
    Walk cs u e.dst (vs++[e.dst]) (w+e.bound) := by
  induction p with
  | nil u => simpa using Walk.cons he ev rfl (.nil e.dst)
  | cons hc hu hz tail ih =>
    rw [Int.add_assoc]
    exact .cons hc hu hz (ih ev)

theorem Walk.lastStep {cs : List (Constraint V)} {u v vs w}
    (p : Walk cs u v vs w) (hne : vs ≠ []) :
    ∃ (e : Constraint V) (qs : List V) (q : ℤ),
      e ∈ cs ∧ e.dst = v ∧ Walk cs u e.src qs q ∧
        vs = qs++[v] ∧ w = q+e.bound := by
  induction p with
  | nil => contradiction
  | @cons c u z t vs w hc hu hz tail ih =>
    by_cases empty : vs = []
    · subst vs
      cases tail
      exact ⟨c,[],0,hc,hz,.nil u |> (hu.symm ▸ ·),rfl,by omega⟩
    · obtain ⟨e,qs,q,he,hv,p,hqs,hw⟩ := ih empty
      exact ⟨e,z::qs,c.bound+q,he,hv,.cons hc hu hz p,by simp [hqs],by omega⟩

/-- One synchronous Bellman–Ford pass. Zero initialization is equivalent to
taking all zero-weight exits from an implicit super-source in advance. -/
def pass [DecidableEq V] (cs : List (Constraint V)) (d : V → ℤ) (v : V) : ℤ :=
  cs.foldl (fun best e => if e.dst = v then min best (d e.src+e.bound) else best) (d v)

def labels [DecidableEq V] (cs : List (Constraint V)) : ℕ → V → ℤ
  | 0 => fun _ => 0
  | n+1 => pass cs (labels cs n)

theorem fold_le_base [DecidableEq V] (cs : List (Constraint V)) (d : V → ℤ) (v : V) (a : ℤ) :
    cs.foldl (fun best e => if e.dst = v then min best (d e.src+e.bound) else best) a ≤ a := by
  induction cs generalizing a with
  | nil => exact le_rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    split
    · exact (ih _).trans (min_le_left _ _)
    · exact ih _

theorem pass_le_base [DecidableEq V] (cs : List (Constraint V)) (d : V → ℤ) (v : V) :
    pass cs d v ≤ d v := fold_le_base cs d v (d v)

theorem fold_le_edge [DecidableEq V] (cs : List (Constraint V)) (d : V → ℤ)
    (e : Constraint V) (he : e ∈ cs) (a : ℤ) :
    cs.foldl (fun best q => if q.dst = e.dst then min best (d q.src+q.bound) else best) a ≤
      d e.src+e.bound := by
  induction cs generalizing a with
  | nil => simp at he
  | cons q qs ih =>
    rcases List.mem_cons.mp he with rfl | hm
    · simp only [List.foldl_cons,if_pos rfl]
      exact (fold_le_base qs d e.dst _).trans (min_le_right _ _)
    · exact ih hm _

theorem pass_le_edge [DecidableEq V] (cs : List (Constraint V)) (d : V → ℤ)
    (e : Constraint V) (he : e ∈ cs) :
    pass cs d e.dst ≤ d e.src+e.bound := fold_le_edge cs d e he _

theorem fold_witness [DecidableEq V] (cs : List (Constraint V)) (d : V → ℤ) (v : V) (a : ℤ) :
    let b := cs.foldl (fun best e => if e.dst = v then min best (d e.src+e.bound) else best) a
    b = a ∨ ∃ e ∈ cs, e.dst = v ∧ b = d e.src+e.bound := by
  induction cs generalizing a with
  | nil => exact .inl rfl
  | cons e es ih =>
    dsimp only [List.foldl_cons]
    let b := if e.dst = v then min a (d e.src+e.bound) else a
    rcases ih b with h | ⟨f,hf,eq,h⟩
    · change _ at h
      rw [h]
      by_cases ev : e.dst = v
      · simp only [b,if_pos ev]
        rcases min_choice a (d e.src+e.bound) with h | h
        · exact .inl h
        · exact .inr ⟨e,by simp,ev,h⟩
      · exact .inl (if_neg ev)
    · exact .inr ⟨f,List.mem_cons_of_mem _ hf,eq,h⟩

theorem labels_le_zero [DecidableEq V] (cs : List (Constraint V)) (k : ℕ) (v : V) :
    labels cs k v ≤ 0 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (pass_le_base cs (labels cs k) v).trans ih

theorem labels_witness [DecidableEq V] (cs : List (Constraint V)) (k : ℕ) (v : V) :
    ∃ u vs, Walk cs u v vs (labels cs k v) ∧ vs.length ≤ k := by
  induction k generalizing v with
  | zero => exact ⟨v,[],.nil _,le_rfl⟩
  | succ k ih =>
    rcases fold_witness cs (labels cs k) v (labels cs k v) with h | ⟨e,hm,ev,h⟩
    · obtain ⟨u,vs,p,len⟩ := ih v
      exact ⟨u,vs,by simpa only [labels,pass,h] using p,by omega⟩
    · obtain ⟨u,vs,p,len⟩ := ih e.src
      refine ⟨u,vs++[v],?_,by simp; omega⟩
      simp only [labels,pass,h]
      simpa only [ev] using p.extend hm rfl

theorem labels_lower [DecidableEq V] (cs : List (Constraint V)) (k : ℕ)
    {u v vs w} (p : Walk cs u v vs w) (len : vs.length ≤ k) :
    labels cs k v ≤ w := by
  induction k generalizing u v vs w with
  | zero =>
    have e : vs = [] := List.length_eq_zero_iff.mp (by omega)
    subst vs
    cases p
    exact le_rfl
  | succ k ih =>
    by_cases empty : vs = []
    · subst vs
      cases p
      exact labels_le_zero cs _ _
    · obtain ⟨e,qs,q,he,ev,p',eq,ew⟩ := p.lastStep empty
      have len' : qs.length ≤ k := by rw [eq] at len; simp at len; omega
      have h := ih p' len'
      rw [← ev,ew]
      exact (pass_le_edge cs (labels cs k) e he).trans (Int.add_le_add_right h _)

theorem labels_feasible_of_nonnegative [DecidableEq V] [Fintype V] (cs : List (Constraint V))
    (h : NoNegativeClosedWalk cs) : Feasible cs (labels cs (Fintype.card V)) := by
  intro e he
  obtain ⟨u,vs,p,_⟩ := labels_witness cs (Fintype.card V) e.src
  obtain ⟨ts,k,p',simple,less⟩ := (p.extend he rfl).simple h
  have bound : ts.length ≤ Fintype.card V := by
    have card := List.toFinset_card_of_nodup simple
    have ub := Finset.card_le_univ (u::ts).toFinset
    rw [card] at ub
    simp only [List.length_cons] at ub
    omega
  exact (labels_lower cs _ p' bound).trans less

def feasibleCheck [DecidableEq V] (cs : List (Constraint V)) (d : V → ℤ) : Bool :=
  cs.all (fun e => decide (d e.dst ≤ d e.src+e.bound))

theorem check_spec [DecidableEq V] (cs : List (Constraint V)) (d : V → ℤ) :
    feasibleCheck cs d = true ↔ Feasible cs d := by simp [feasibleCheck,Feasible,List.all_eq_true]

/-- Difference-constraints solver. The output is a genuine function on vertices.
The final pass checks all inequalities, and failure certifies infeasibility. -/
def solve [DecidableEq V] [Fintype V] (cs : List (Constraint V)) : Option (V → ℤ) :=
  let d := labels cs (Fintype.card V)
  if feasibleCheck cs d then some d else none

theorem solve_exact [DecidableEq V] [Fintype V] (cs : List (Constraint V)) :
    (∃ d, solve cs = some d) ↔ (∃ d, Feasible cs d) := by
  constructor
  · intro ⟨d,h⟩
    unfold solve at h
    dsimp only at h
    split at h
    · rename_i yes
      cases h
      exact ⟨_,(check_spec _ _).mp yes⟩
    · contradiction
  · intro ⟨x,h⟩
    have check := (check_spec _ _).mpr (labels_feasible_of_nonnegative cs (feasible_closed_walk h))
    exact ⟨labels cs (Fintype.card V),by simp [solve,check]⟩

theorem feasible_iff_no_negative_closed_walk [DecidableEq V] [Fintype V] (cs : List (Constraint V)) :
    (∃ d, Feasible cs d) ↔ NoNegativeClosedWalk cs :=
  ⟨fun ⟨_,h⟩ => feasible_closed_walk h,fun h => ⟨_,labels_feasible_of_nonnegative cs h⟩⟩

/-- A feasible potential subject to `x ≤ 0` is bounded above pointwise
by the solver's labels. -/
theorem labels_greatest [DecidableEq V] (cs : List (Constraint V)) (k : ℕ)
    (x : V → ℤ) (hf : Feasible cs x) (h₀ : ∀ v, x v ≤ 0) (v : V) :
    x v ≤ labels cs k v := by
  obtain ⟨u,vs,p,_⟩ := labels_witness cs k v
  have h := walk_bound hf p
  have e := h₀ u
  omega

end CLRS.ShortestPaths.Constraints
