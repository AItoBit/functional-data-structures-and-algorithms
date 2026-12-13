import ShortestPaths.DAG

namespace CLRS.ShortestPaths.DAG

structure Label (n : ℕ) where
  distance : ℤ
  predecessor : Option (Fin n × ℤ)
  deriving Repr

abbrev Labels (n : ℕ) := Vector (Option (Label n)) n

def scores (a : Labels n) : Scores n := a.map (Option.map Label.distance)

@[simp] theorem scores_get (a : Labels n) (v : Fin n) :
    (scores a).get v = (a.get v).map Label.distance := by
  simp [scores,Vector.get]

theorem label_set (a : Labels n) (v x : Fin n) (d : Option (Label n)) :
    (a.set v d v.isLt).get x = if x = v then d else a.get x := by
  simp only [Vector.get, Vector.getElem_set]
  by_cases h : x = v
  · simp [h]
  · have ne : v.val ≠ x.val := fun e => h (Fin.ext e.symm)
    simp [h,ne]

theorem scores_set (a : Labels n) (v : Fin n) (d : Option (Label n)) :
    scores (a.set v d v.isLt) = (scores a).set v (d.map Label.distance) v.isLt := by
  apply Vector.ext
  intro i hi
  let x : Fin n := ⟨i,hi⟩
  change (scores (a.set v d v.isLt)).get x = ((scores a).set v (d.map Label.distance) v.isLt).get x
  rw [scores_get,label_set,get_set,scores_get]
  split <;> rfl

def relaxLabels (u : Fin n) (a : Labels n) (e : Fin n × ℤ) : Labels n :=
  match a.get u with
  | none => a
  | some l =>
    let d := l.distance + e.2
    let cmd := a.set e.1 (some ⟨d,some (u,e.2)⟩) e.1.isLt
    match a.get e.1 with
    | none => cmd
    | some old => if d < old.distance then cmd else a

theorem relax_scores (a : Labels n) (u : Fin n) (e : Fin n × ℤ) :
    scores (relaxLabels u a e) = relax u (scores a) e := by
  cases h : a.get u with
  | none => simp [relaxLabels,relax,h]
  | some l =>
    cases he : a.get e.1 with
    | none => simp [relaxLabels,relax,put,h,he,scores_set]
    | some old =>
      by_cases lt : l.distance + e.2 < old.distance <;>
        simp [relaxLabels,relax,put,h,he,lt,scores_set]

def startLabels (source : Fin n) : Labels n :=
  (Vector.replicate n none).set source (some ⟨0,none⟩) source.isLt

def scanLabels (g : Adj n) (a : Labels n) (u : Fin n) : Labels n :=
  (g u).foldl (relaxLabels u) a

def predecessorRun (g : Adj n) (s : Fin n) : Labels n :=
  (List.finRange n).foldl (scanLabels g) (startLabels s)

theorem fold_scores (u : Fin n) (a : Labels n) (es : List (Fin n × ℤ)) :
    scores (es.foldl (relaxLabels u) a) = es.foldl (relax u) (scores a) := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih => simp only [List.foldl_cons,ih,relax_scores]

theorem scan_scores (g : Adj n) (a : Labels n) (u : Fin n) :
    scores (scanLabels g a u) = scan g (scores a) u :=
  fold_scores u a (g u)

theorem sequence_scores (g : Adj n) (a : Labels n) (vertices : List (Fin n)) :
    scores (vertices.foldl (scanLabels g) a) = vertices.foldl (scan g) (scores a) := by
  induction vertices generalizing a with
  | nil => rfl
  | cons v vs ih => simp only [List.foldl_cons,ih,scan_scores]

theorem scores_initial (s : Fin n) : scores (startLabels s) = initial s := by
  rw [startLabels,scores_set,initial]
  have z : scores (Vector.replicate n none : Labels n) = Vector.replicate n none := by
    apply Vector.ext
    intro i hi
    let v : Fin n := ⟨i,hi⟩
    change (scores (Vector.replicate n none : Labels n)).get v =
      (Vector.replicate n (none : Option ℤ)).get v
    rw [scores_get]
    simp [Vector.get]
  rw [z]
  rfl

theorem predecessor_scores (g : Adj n) (s : Fin n) :
    scores (predecessorRun g s) = run g s := by
  exact (sequence_scores g _ _).trans (congrArg (fun a => (List.finRange n).foldl (scan g) a)
    (scores_initial s))

/-- Each predecessor edge is actual, goes forward, and exactly accounts
for the stored distance. Only the source has a null predecessor. -/
def Coherent (g : Adj n) (s : Fin n) (a : Labels n) : Prop :=
  ∀ x l, a.get x = some l →
    match l.predecessor with
    | none => x = s ∧ l.distance = 0
    | some (p,w) => (x,w) ∈ g p ∧ p < x ∧
        ∃ parent, a.get p = some parent ∧ parent.distance + w = l.distance

def Prior (a : Labels n) (u : Fin n) : Prop :=
  ∀ x l p w, a.get x = some l → l.predecessor = some (p,w) → p ≤ u

theorem label_replace {g : Adj n} {s : Fin n} {a : Labels n}
    (valid : Coherent g s a) {u v : Fin n} {l : Label n} {w : ℤ}
    (hv : (v,w) ∈ g u) (fwd : Forward g) (prior : Prior a u) (parent : a.get u = some l) :
    let b := a.set v (some ⟨l.distance+w,some (u,w)⟩) v.isLt
    Coherent g s b ∧ Prior b u := by
  let b := a.set v (some ⟨l.distance+w,some (u,w)⟩) v.isLt
  have uv := fwd u v w hv
  constructor
  · intro x xLabel h
    change b.get x = some xLabel at h
    by_cases e : x = v
    · subst x
      simp [b,label_set] at h
      subst xLabel
      refine ⟨hv,uv,l,?_,rfl⟩
      simp [b,label_set,ne_of_lt uv,parent]
    · have old : a.get x = some xLabel := by simpa [b,label_set,e] using h
      have c := valid x xLabel old
      cases p : xLabel.predecessor with
      | none => simpa [p] using c
      | some q =>
        obtain ⟨parent,pw⟩ := q
        simp only [p] at c ⊢
        obtain ⟨edge,lt,parentLabel,present,arith⟩ := c
        have pu := prior x xLabel parent pw old p
        refine ⟨edge,lt,parentLabel,?_,arith⟩
        simp [b,label_set,ne_of_lt (pu.trans_lt uv),present]
  · intro x xLabel p w h pred
    change b.get x = some xLabel at h
    by_cases eq : x = v
    · simp [b,label_set,eq] at h
      subst xLabel
      have eu : u = p := by simpa using congrArg (fun a => a.map Prod.fst) pred
      exact eu.symm.le
    · exact prior x xLabel p w (by simpa [b,label_set,eq] using h) pred

theorem relax_coherent {g : Adj n} {s : Fin n} {a : Labels n}
    (fwd : Forward g) (valid : Coherent g s a) {u : Fin n} (prior : Prior a u)
    (e : Fin n × ℤ) (edge : e ∈ g u) :
    Coherent g s (relaxLabels u a e) ∧ Prior (relaxLabels u a e) u := by
  unfold relaxLabels
  cases h : a.get u with
  | none => exact ⟨valid,prior⟩
  | some l =>
    simp only [h]
    have new := label_replace valid edge fwd prior h
    cases t : a.get e.1 with
    | none => exact new
    | some old =>
      simp only [t]
      split
      · exact new
      · exact ⟨valid,prior⟩

theorem row_coherent {g : Adj n} {s : Fin n} {a : Labels n}
    (fwd : Forward g) (valid : Coherent g s a) {u : Fin n} (prior : Prior a u)
    (es : List (Fin n × ℤ)) (edges : ∀ e ∈ es, e ∈ g u) :
    Coherent g s (es.foldl (relaxLabels u) a) ∧ Prior (es.foldl (relaxLabels u) a) u := by
  induction es generalizing a with
  | nil => exact ⟨valid,prior⟩
  | cons e es ih =>
    have step := relax_coherent fwd valid prior e (edges e (by simp))
    exact ih step.1 step.2 (fun p hp => edges p (List.mem_cons_of_mem _ hp))

theorem sequence_coherent {g : Adj n} {s : Fin n} {a : Labels n}
    (fwd : Forward g) (valid : Coherent g s a)
    (vertices : List (Fin n)) (increasing : vertices.Pairwise (· ≤ ·))
    (prior : ∀ u ∈ vertices, Prior a u) :
    Coherent g s (vertices.foldl (scanLabels g) a) := by
  induction vertices generalizing a with
  | nil => exact valid
  | cons u us ih =>
    have r := row_coherent fwd valid (prior u (by simp)) (g u) (fun _ x => x)
    refine ih r.1 increasing.tail ?_
    intro v hv x label p w actual pointed
    exact (r.2 x label p w actual pointed).trans ((List.pairwise_cons.mp increasing).1 _ hv)

theorem start_coherent (g : Adj n) (s : Fin n) : Coherent g s (startLabels s) := by
  intro x label h
  by_cases e : x = s
  · subst x
    simp [startLabels,label_set] at h
    subst label
    exact ⟨rfl,rfl⟩
  · rw [startLabels,label_set,if_neg e] at h
    simp [Vector.get] at h

theorem start_prior (s u : Fin n) : Prior (startLabels s) u := by
  intro x label p w h eq
  by_cases e : x = s
  · subst x
    simp [startLabels,label_set] at h
    subst label
    contradiction
  · rw [startLabels,label_set,if_neg e] at h
    simp [Vector.get] at h

theorem predecessor_coherent {g : Adj n} (fwd : Forward g) (s : Fin n) :
    Coherent g s (predecessorRun g s) :=
  sequence_coherent fwd (start_coherent g s) _ (List.pairwise_le_finRange n)
    (fun u _ => start_prior s u)

/-- The returned list is stored in target-to-source order. Each step
uses the actual final predecessor entry rather than a new search. -/
def follow (a : Labels n) : ℕ → Fin n → Option (List (Fin n))
  | 0, _ => none
  | fuel+1, x =>
    match a.get x with
    | none => none
    | some label => match label.predecessor with
      | none => some [x]
      | some (p,_) => (follow a fuel p).map (x :: ·)

inductive PredTrace (g : Adj n) (s : Fin n) (a : Labels n) :
    Fin n → ℤ → List (Fin n) → Prop
  | root : a.get s = some ⟨0,none⟩ → PredTrace g s a s 0 [s]
  | step : a.get x = some ⟨d+w, some (p,w)⟩ → (x,w) ∈ g p →
      PredTrace g s a p d trace → PredTrace g s a x (d+w) (x::trace)

theorem PredTrace.walk {g : Adj n} {s : Fin n} {a : Labels n}
    {x : Fin n} {d : ℤ} {trace : List (Fin n)} (h : PredTrace g s a x d trace) :
    Walk g s x d := by
  induction h with
  | root => exact .start
  | step _ e _ ih => exact .step ih e

theorem follow_correct {g : Adj n} {s : Fin n} {a : Labels n} (valid : Coherent g s a)
    (fuel : ℕ) (x : Fin n) (h : x.val < fuel) {label : Label n} (e : a.get x = some label) :
    ∃ trace, follow a fuel x = some trace ∧ PredTrace g s a x label.distance trace := by
  induction fuel generalizing x label with
  | zero => omega
  | succ k ih =>
    obtain ⟨d,p⟩ := label
    have c := valid x ⟨d,p⟩ e
    cases p with
    | none =>
      obtain ⟨rfl,rfl⟩ := c
      exact ⟨[_],by simp [follow,e],.root e⟩
    | some edge =>
      obtain ⟨parent,w⟩ := edge
      obtain ⟨ed,lt,l,el,arith⟩ := c
      have hh : parent.val < k := by
        change parent.val < x.val at lt
        omega
      obtain ⟨trace,found,t⟩ := ih parent hh el
      exact ⟨x::trace,by simp [follow,e,found],arith ▸ PredTrace.step (arith.symm ▸ e) ed t⟩

/-- Each reachable vertex has an executable predecessor chain witnessing
its optimal distance. Coherence makes this a rooted shortest-paths tree
over the reachable vertices, with predecessors strictly before children. -/
theorem predecessor_tree {g : Adj n} (fwd : Forward g) (s v : Fin n) {label : Label n}
    (h : (predecessorRun g s).get v = some label) :
    ∃ trace, follow (predecessorRun g s) n v = some trace ∧
      PredTrace g s (predecessorRun g s) v label.distance trace ∧
      ∀ d, Walk g s v d → label.distance ≤ d := by
  obtain ⟨tr,res,cert⟩ := follow_correct (predecessor_coherent fwd s) n v v.isLt h
  have eq : (run g s).get v = some label.distance := by
    rw [← predecessor_scores g s,scores_get,h]
    rfl
  have opt := shortest_paths fwd s v
  rw [eq] at opt
  exact ⟨tr,res,cert,opt.2⟩

end CLRS.ShortestPaths.DAG
