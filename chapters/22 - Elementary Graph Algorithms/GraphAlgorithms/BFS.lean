import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Dedup
import Mathlib.Data.Nat.Find

namespace CLRS.GraphAlgorithms.BFS

abbrev Adj (n : ℕ) := Fin n → List (Fin n)

def Edge (g : Adj n) (x y : Fin n) : Prop := y ∈ g x

/-- A directed walk with the stated number of edges. -/
inductive Walk (g : Adj n) (s : Fin n) : Fin n → ℕ → Prop
  | start : Walk g s s 0
  | step {x y k} : Walk g s x k → Edge g x y → Walk g s y (k+1)

def Within (g : Adj n) (s v : Fin n) (k : ℕ) : Prop :=
  ∃ d ≤ k, Walk g s v d

theorem within_succ (g : Adj n) (s v : Fin n) (k : ℕ) :
    Within g s v (k+1) ↔ Within g s v k ∨ ∃ u, Within g s u k ∧ Edge g u v := by
  constructor
  · rintro ⟨d,h,w⟩
    cases w with
    | start => exact Or.inl ⟨0, Nat.zero_le _, .start⟩
    | step w e =>
      exact Or.inr ⟨_, ⟨_, Nat.le_of_succ_le_succ h, w⟩, e⟩
  · rintro (⟨d,h,w⟩ | ⟨u,⟨d,h,w⟩,e⟩)
    · exact ⟨d,by omega,w⟩
    · exact ⟨d+1,by omega,w.step e⟩

def expand (g : Adj n) (xs : List (Fin n)) : List (Fin n) := xs.flatMap g

@[simp] theorem mem_expand (g : Adj n) (vs : List (Fin n)) (x : Fin n) :
    x ∈ expand g vs ↔ ∃ u ∈ vs, Edge g u x := by simp [expand,Edge]

structure State (n : ℕ) where
  seen : List (Fin n)
  active : List (Fin n)

def begin (s : Fin n) : State n := ⟨[s],[s]⟩

def State.nextLayer (g : Adj n) (t : State n) : List (Fin n) :=
  (((expand g t.active).filter fun x => x ∉ t.seen).reverse.dedup).reverse

def State.advance (g : Adj n) (t : State n) : State n :=
  let ns := t.nextLayer g
  ⟨t.seen ++ ns, ns⟩

@[simp] theorem mem_nextLayer (g : Adj n) (t : State n) (v : Fin n) :
    v ∈ t.nextLayer g ↔ (∃ u ∈ t.active, Edge g u v) ∧ v ∉ t.seen := by
  simp [State.nextLayer]

def stage (g : Adj n) (s : Fin n) : ℕ → State n
  | 0 => begin s
  | k+1 => (stage g s k).advance g

theorem active_subset (g : Adj n) (s v : Fin n) (k : ℕ) :
    v ∈ (stage g s k).active → v ∈ (stage g s k).seen := by
  cases k with
  | zero => exact id
  | succ k => exact fun h => List.mem_append_right _ h

theorem stage_monotone (g : Adj n) (s v : Fin n) (k : ℕ) :
    v ∈ (stage g s k).seen → v ∈ (stage g s (k+1)).seen :=
  List.mem_append_left _

/-- The next frontier is disjoint from the visited prefix, and those are
all vertices first seen in that round. -/
theorem first_seen (g : Adj n) (s v : Fin n) (k : ℕ) :
    v ∈ (stage g s (k+1)).active ↔
      v ∈ (stage g s (k+1)).seen ∧ v ∉ (stage g s k).seen := by
  change v ∈ (stage g s k).nextLayer g ↔
    v ∈ (stage g s k).seen ++ (stage g s k).nextLayer g ∧ v ∉ (stage g s k).seen
  rw [List.mem_append]
  constructor
  · intro h
    exact ⟨.inr h, ((mem_nextLayer g _ _).mp h).2⟩
  · rintro ⟨h,no⟩
    exact h.resolve_left no

theorem allEdgesSeen (g : Adj n) (s u v : Fin n) (k : ℕ)
    (hu : u ∈ (stage g s k).seen) (e : Edge g u v) :
    v ∈ (stage g s (k+1)).seen := by
  induction k with
  | zero =>
    change u ∈ [s] at hu
    change v ∈ [s] ++ (begin s).nextLayer g
    by_cases h : v ∈ ([s] : List (Fin n))
    · exact List.mem_append_left _ h
    · apply List.mem_append_right
      exact (mem_nextLayer g _ _).mpr ⟨⟨u,hu,e⟩,h⟩
  | succ k ih =>
    by_cases h : u ∈ (stage g s k).seen
    · exact stage_monotone g s v _ (ih h)
    · have act := (first_seen g s u k).mpr ⟨hu,h⟩
      change v ∈ (stage g s (k+1)).seen ++ (stage g s (k+1)).nextLayer g
      by_cases h' : v ∈ (stage g s (k+1)).seen
      · exact List.mem_append_left _ h'
      · exact List.mem_append_right _ ((mem_nextLayer g _ _).mpr ⟨⟨u,act,e⟩,h'⟩)

theorem visited_iff (g : Adj n) (s v : Fin n) (k : ℕ) :
    v ∈ (stage g s k).seen ↔ Within g s v k := by
  induction k generalizing v with
  | zero =>
    change v ∈ [s] ↔ _
    constructor
    · intro eq
      rw [List.mem_singleton] at eq
      subst v
      exact ⟨0,le_rfl,.start⟩
    · rintro ⟨d,h,w⟩
      have hd : d = 0 := by omega
      subst d
      cases w
      exact List.mem_singleton.mpr rfl
  | succ k ih =>
    rw [within_succ]
    change v ∈ (stage g s k).seen ++ (stage g s k).nextLayer g ↔ _
    constructor
    · intro h
      rcases List.mem_append.mp h with old | new
      · exact Or.inl ((ih v).mp old)
      · obtain ⟨⟨u,hu,e⟩,_⟩ := (mem_nextLayer g _ _).mp new
        exact Or.inr ⟨u,(ih u).mp (active_subset g s u k hu),e⟩
    · rintro (old | ⟨u,hu,e⟩)
      · exact stage_monotone g s v k ((ih v).mpr old)
      · exact allEdgesSeen g s u v k ((ih u).mpr hu) e

/-- Consecutive stages classify vertices into equal-distance layers. -/
theorem active_iff (g : Adj n) (s v : Fin n) (k : ℕ) :
    v ∈ (stage g s k).active ↔ Walk g s v k ∧ ∀ d < k, ¬Walk g s v d := by
  cases k with
  | zero =>
    change v ∈ [s] ↔ _
    constructor
    · intro h
      rw [List.mem_singleton] at h
      subst v
      exact ⟨.start, fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
    · rintro ⟨h,_⟩
      cases h
      exact List.mem_singleton.mpr rfl
  | succ k =>
    rw [first_seen,visited_iff,visited_iff]
    constructor
    · rintro ⟨⟨d,h,w⟩,no⟩
      have eq : d = k+1 := by
        by_contra he
        exact no ⟨d,by omega,w⟩
      subst d
      exact ⟨w,fun d lt hd => no ⟨d,by omega,hd⟩⟩
    · rintro ⟨w,only⟩
      exact ⟨⟨k+1,le_rfl,w⟩,fun ⟨d,h,hd⟩ => only d (by omega) hd⟩


theorem nodup_seen (g : Adj n) (s : Fin n) (k : ℕ) :
    (stage g s k).seen.Nodup := by
  induction k with
  | zero => simp [stage,begin]
  | succ k ih =>
    rw [stage,State.advance,List.nodup_append]
    refine ⟨ih,by exact List.nodup_reverse.mpr (List.nodup_dedup _),?_⟩
    intro x h hn
    exact ((mem_nextLayer g _ _).mp hn).2 h

theorem seen_length_le (g : Adj n) (s : Fin n) (k : ℕ) :
    (stage g s k).seen.length ≤ n := by
  simpa using (nodup_seen g s k).length_le_card

theorem grow (g : Adj n) (s : Fin n) (k : ℕ) (h : (stage g s k).active ≠ []) :
    k+1 ≤ (stage g s k).seen.length := by
  induction k with
  | zero => simp [stage,begin]
  | succ k ih =>
    have prev : (stage g s k).active ≠ [] := by
      intro no
      apply h
      simp [stage,State.advance,State.nextLayer,expand,no]
    have hn : 0 < ((stage g s k).nextLayer g).length :=
      List.length_pos_iff.mpr h
    change k+1+1 ≤ ((stage g s k).seen ++ (stage g s k).nextLayer g).length
    rw [List.length_append]
    have hp := ih prev
    omega

theorem empty_frontier (g : Adj n) (s : Fin n) : (stage g s n).active = [] := by
  by_contra h
  have a := grow g s n h
  have b := seen_length_le g s n
  omega

theorem stable_of_empty (g : Adj n) (s : Fin n) (k j : ℕ)
    (h : (stage g s k).active = []) : stage g s (k+j) = stage g s k := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (stage g s (k+j)).advance g = _
    rw [ih]
    cases ht : stage g s k with
    | mk seen active =>
      simp only [ht] at h
      simp [State.advance,State.nextLayer,expand,h]

theorem reached_iff (g : Adj n) (s v : Fin n) :
    v ∈ (stage g s n).seen ↔ ∃ k, Walk g s v k := by
  constructor
  · intro h
    obtain ⟨k,_,w⟩ := (visited_iff g s v n).mp h
    exact ⟨k,w⟩
  · rintro ⟨k,w⟩
    by_cases h : k ≤ n
    · exact (visited_iff g s v n).mpr ⟨k,h,w⟩
    · have h' : n + (k-n) = k := by omega
      have stable := stable_of_empty g s n (k-n) (empty_frontier g s)
      rw [h'] at stable
      rw [← stable]
      exact (visited_iff g s v k).mpr ⟨k,le_rfl,w⟩

/-- All frontier lists, starting at `t`, including empty terminal layers. -/
def layers (g : Adj n) : ℕ → State n → List (List (Fin n))
  | 0, _ => []
  | k+1, t => t.active :: layers g k (t.advance g)

def frontiers (g : Adj n) (s : Fin n) : List (List (Fin n)) := layers g n (begin s)

def locate (v : Fin n) : List (List (Fin n)) → Option ℕ
  | [] => none
  | layer::rest => if v ∈ layer then some 0 else (locate v rest).map Nat.succ

def distance (g : Adj n) (s v : Fin n) : Option ℕ := locate v (frontiers g s)

theorem layer_get (g : Adj n) (s : Fin n) (k j fuel : ℕ) (h : j < fuel) :
    (layers g fuel (stage g s k))[j]? = some (stage g s (k+j)).active := by
  induction fuel generalizing k j with
  | zero => omega
  | succ fuel ih =>
    cases j with
    | zero => simp [layers]
    | succ j =>
      simp only [layers,List.getElem?_cons_succ]
      change (layers g fuel (stage g s (k+1)))[j]? = _
      rw [ih (k+1) j (by omega),show k+1+j = k+(j+1) by omega]

theorem locate_sound (v : Fin n) (ls : List (List (Fin n))) (d : ℕ)
    (e : locate v ls = some d) : ∃ layer, ls[d]? = some layer ∧ v ∈ layer := by
  induction ls generalizing d with
  | nil => simp [locate] at e
  | cons layer ls ih =>
    by_cases h : v ∈ layer
    · simp [locate,h] at e
      subst d
      exact ⟨layer,rfl,h⟩
    · cases e' : locate v ls with
      | none => simp [locate,h,e'] at e
      | some r =>
        simp [locate,h,e'] at e
        subst d
        obtain ⟨next,h₁,h₂⟩ := ih r e'
        exact ⟨next,h₁,h₂⟩

theorem locate_complete (v : Fin n) (ls : List (List (Fin n))) (d : ℕ)
    (hd : ∃ layer, ls[d]? = some layer ∧ v ∈ layer) :
    ∃ k, k ≤ d ∧ locate v ls = some k := by
  induction ls generalizing d with
  | nil => rcases hd with ⟨layer,e,_⟩; simp at e
  | cons layer ls ih =>
    by_cases h : v ∈ layer
    · exact ⟨0,Nat.zero_le _,by simp [locate,h]⟩
    · cases d with
      | zero =>
        obtain ⟨next,e,mem⟩ := hd
        simp at e
        exact (h (e.symm ▸ mem)).elim
      | succ d =>
        obtain ⟨k,h₁,h₂⟩ := ih d hd
        exact ⟨k+1,by omega,by simp [locate,h,h₂]⟩

@[simp] theorem layers_length (g : Adj n) (k : ℕ) (t : State n) :
    (layers g k t).length = k := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => simp [layers,ih]

theorem distance_sound (g : Adj n) (s v : Fin n) (d : ℕ)
    (e : distance g s v = some d) : Walk g s v d ∧ ∀ j < d, ¬Walk g s v j := by
  obtain ⟨layer,e',h⟩ := locate_sound v _ d e
  have hd : d < n := by
    have := (List.getElem?_eq_some_iff.mp e').choose
    simpa [frontiers] using this
  have eq := layer_get g s 0 d n hd
  change (frontiers g s)[d]? = _ at eq
  rw [e',Option.some.injEq,Nat.zero_add] at eq
  exact (active_iff g s v d).mp (eq ▸ h)

theorem distance_complete (g : Adj n) (s v : Fin n) (d : ℕ)
    (w : Walk g s v d) : ∃ k ≤ d, distance g s v = some k := by
  have reach := (reached_iff g s v).mpr ⟨d,w⟩
  obtain ⟨r,rr,wr⟩ := (visited_iff g s v n).mp reach
  obtain ⟨k,hk,hmin⟩ : ∃ k, Walk g s v k ∧ ∀ j < k, ¬Walk g s v j := by
    classical
    let has : ∃ k, Walk g s v k := ⟨d,w⟩
    exact ⟨Nat.find has,Nat.find_spec has,fun _ lt => Nat.find_min has lt⟩
  have kn : k < n := by
    by_cases h : k = n
    · subst k
      have mem := (active_iff g s v n).mpr ⟨hk,hmin⟩
      simp [empty_frontier g s] at mem
    · by_contra! h'
      exact hmin r (by omega) wr
  have kd : k ≤ d := by
    by_contra! nd
    exact hmin d nd w
  have eq := layer_get g s 0 k n kn
  rw [Nat.zero_add] at eq
  have mem := (active_iff g s v k).mpr ⟨hk,hmin⟩
  obtain ⟨j,hj,e⟩ := locate_complete v (frontiers g s) k ⟨_,eq,mem⟩
  exact ⟨j,hj.trans kd,e⟩

theorem distance_iff (g : Adj n) (s v : Fin n) (d : ℕ) :
    distance g s v = some d ↔ Walk g s v d ∧ ∀ j < d, ¬Walk g s v j := by
  refine ⟨distance_sound g s v d,?_⟩
  rintro ⟨w,no⟩
  obtain ⟨k,kle,e⟩ := distance_complete g s v d w
  have eq : k = d := by
    by_contra ne
    exact no k (by omega) (distance_sound g s v k e).1
  simpa [eq] using e

theorem distance_none_iff (g : Adj n) (s v : Fin n) :
    distance g s v = none ↔ ¬∃ k, Walk g s v k := by
  constructor
  · rintro h ⟨k,w⟩
    obtain ⟨j,_,e⟩ := distance_complete g s v k w
    rw [h] at e
    contradiction
  · intro unreachable
    cases e : distance g s v with
    | none => rfl
    | some j => exact (unreachable ⟨j,(distance_sound g s v j e).1⟩).elim

end CLRS.GraphAlgorithms.BFS
