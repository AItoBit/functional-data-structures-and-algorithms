import ShortestPaths.BellmanIndexed
import Mathlib.Data.List.FinRange

namespace CLRS.ShortestPaths.Bellman

def OrBefore (a b : Option ℤ) := ∀ c, Upper a c → Upper b c

theorem upper_antisymm {a b : Option ℤ} (h : OrBefore a b) (h' : OrBefore b a) :
    a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exact (upper_none _ (h' b (by simp))).elim
  | some a =>
    cases b with
    | none => exact (upper_none _ (h a (by simp))).elim
    | some b =>
      have l := (upper_some _ _).mp (h a (by simp))
      have r := (upper_some _ _).mp (h' b (by simp))
      exact congrArg some (Int.le_antisymm r l)

theorem relax_of_stable {d : Labels n} {e : Arc n}
    (h : ∀ c, Upper (d e.src) c → Upper (d e.dst) (c+e.weight)) :
    relax d e = d := by
  funext x
  by_cases eq : x = e.dst
  · subst x
    apply upper_antisymm
    · intro c ha
      rw [relax,if_pos rfl,upper_best] at ha
      rcases ha with ha | hb
      · exact ha
      · cases z : d e.src with
        | none => simp [extend,z] at hb
        | some a =>
          have bound : a + e.weight ≤ c := by simpa [extend,z] using hb
          obtain ⟨b,be,le⟩ := h a (by simp [z])
          exact ⟨b,be,le.trans bound⟩
    · exact fun _ => relax_upper d e e.dst _
  · rw [relax,if_neg eq]

theorem pass_of_stable {es : List (Arc n)} {d : Labels n}
    (h : Stable es d) : pass es d = d := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change pass es (relax d e) = d
    rw [relax_of_stable (h e (by simp))]
    exact ih (fun a z => h a (by simp [z]))

/-- Every walk has a no-heavier bounded representative. This is equivalent
to the exercise's condition once finite distances are attained. -/
def HopBudget (es : List (Arc n)) (s : Fin n) (m : ℕ) : Prop :=
  ∀ v c k, Walk es s v c k → ∃ d j, Walk es s v d j ∧ j ≤ m ∧ d ≤ c

theorem labels_stable_of_budget (es : List (Arc n)) (s : Fin n) (m : ℕ)
    (h : HopBudget es s m) : Stable es (labels es s m) := by
  intro e mem a hu
  obtain ⟨b,eq,le⟩ := hu
  obtain ⟨k,p⟩ := labels_sound es s m _ _ eq
  obtain ⟨d,j,w,hj,hd⟩ := h e.dst _ _ (.step mem p)
  obtain ⟨c,ce,cd⟩ := bounded_walk_upper w m hj
  exact ⟨c,ce,by omega⟩

theorem no_change_after_budget (es : List (Arc n)) (s : Fin n) (m : ℕ)
    (h : HopBudget es s m) : pass es (labels es s m) = labels es s m :=
  pass_of_stable (labels_stable_of_budget es s m h)

/-- Relaxations with a flag indicating that any label strictly improved. -/
def watchedPass (es : List (Arc n)) (d : Labels n) : Labels n × Bool :=
  es.foldl (fun (l,b) e => (relax l e, b || improves l e)) (d,false)

theorem watched_pass_first (es : List (Arc n)) (d : Labels n) (b : Bool) :
    (es.foldl (fun (l,b) e => (relax l e, b || improves l e)) (d,b)).1 = pass es d := by
  induction es generalizing d b with
  | nil => rfl
  | cons e es ih => exact ih _ _

theorem stable_watched (es : List (Arc n)) (d : Labels n) (b : Bool)
    (h : Stable es d) :
    es.foldl (fun (l,b) e => (relax l e, b || improves l e)) (d,b) = (d,b) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have same := relax_of_stable (h e (by simp))
    have no : improves d e = false := by simp [improves,same]
    simp only [List.foldl_cons, same, no, Bool.or_false]
    exact ih (fun a z => h a (by simp [z]))

def early (es : List (Arc n)) : ℕ → Labels n → Labels n × ℕ
  | 0, d => (d,0)
  | fuel+1, d =>
    let (a,t) := watchedPass es d
    if t then
      let (out,k) := early es fuel a
      (out,k+1)
    else (a,1)

theorem early_budget_from (es : List (Arc n)) (d : Labels n) (m fuel : ℕ)
    (stableAt : Stable es ((List.replicate m ()).foldl (fun x _ => pass es x) d)) :
    (early es fuel d).2 ≤ m+1 := by
  -- Induct on the number of passes until a stable state is known.
  induction m generalizing fuel d with
  | zero =>
    cases fuel with
    | zero => simp [early]
    | succ f =>
      have st : watchedPass es d = (d,false) := stable_watched es d false stableAt
      simp [early,st]
  | succ m ih =>
    cases fuel with
    | zero => simp [early]
    | succ f =>
      have eq := watched_pass_first es d false
      change (watchedPass es d).1 = pass es d at eq
      have st' : Stable es ((List.replicate m ()).foldl (fun x _ => pass es x) (pass es d)) := by
        simpa [List.replicate_succ] using stableAt
      have bound := ih (pass es d) f st'
      cases z : watchedPass es d with
      | mk a changed =>
        rw [z] at eq
        simp at eq
        subst a
        cases changed <;> simp [early,z]
        omega

theorem accumulated_labels (es : List (Arc n)) (s : Fin n) (k m : ℕ) :
    (List.replicate m ()).foldl (fun x _ => pass es x) (labels es s k) =
      labels es s (k+m) := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ,List.foldl_cons]
    change (List.replicate m ()).foldl (fun x _ => pass es x) (labels es s (k+1)) = _
    rw [ih]
    rw [show k+1+m = k+(m+1) by omega]

theorem early_budget (es : List (Arc n)) (s : Fin n) (m fuel : ℕ)
    (h : HopBudget es s m) : (early es fuel (initial s)).2 ≤ m+1 := by
  apply early_budget_from es (initial s) m fuel
  change Stable es ((List.replicate m ()).foldl _ (labels es s 0))
  rw [accumulated_labels,Nat.zero_add]
  exact labels_stable_of_budget es s m h

def WithParents (n : ℕ) := Labels n × (Fin n → Option (Fin n))

def parentRelax (d : WithParents n) (e : Arc n) : WithParents n :=
  (relax d.1 e, fun v =>
    if v = e.dst && improves d.1 e then some e.src else d.2 v)

def parentSteps (es : List (Arc n)) : ℕ → WithParents n → List (List (Option ℤ × Option (Fin n)))
  | 0, _ => []
  | k+1, s =>
    let q := es.foldl parentRelax s
    ((List.finRange n).map fun v => (q.1 v,q.2 v)) :: parentSteps es k q

/-- Figure 24.4 uses s,t,x,y,z = 0,1,2,3,4 in the printed relaxation order. -/
def fig24_4 (lastWeight : ℤ := 7) : List (Arc 5) :=
  [⟨1,2,5⟩,⟨1,3,8⟩,⟨1,4,-4⟩,⟨2,1,-2⟩,⟨3,2,-3⟩,⟨3,4,9⟩,
    ⟨4,2,lastWeight⟩,⟨4,0,2⟩,⟨0,1,6⟩,⟨0,3,7⟩]

def figFromZ := parentSteps (fig24_4 7) 4 (initial 4,fun _ => none)
def figModifiedFromS := parentSteps (fig24_4 4) 4 (initial 0,fun _ => none)

#eval figFromZ
#eval figModifiedFromS

end CLRS.ShortestPaths.Bellman
