import Mathlib.Data.List.FinRange
import Mathlib.Data.Int.Basic
import Mathlib.Order.Fin.Basic

/-! Vertices are indexed by their position in a topological ordering.
Each outgoing adjacency entry supplies its own weight, permitting parallel arcs. -/
namespace CLRS.ShortestPaths.DAG

abbrev Adj (n : ℕ) := Fin n → List (Fin n × ℤ)
abbrev Scores (n : ℕ) := Vector (Option ℤ) n

def Forward (g : Adj n) : Prop := ∀ u v w, (v,w) ∈ g u → u < v

inductive Walk (g : Adj n) (source : Fin n) : Fin n → ℤ → Prop
  | start : Walk g source source 0
  | step : Walk g source u d → (v,w) ∈ g u → Walk g source v (d+w)

def AtMost (a : Option ℤ) (x : ℤ) : Prop := ∃ d, a = some d ∧ d ≤ x

def put (a : Scores n) (v : Fin n) (d : ℤ) : Scores n :=
  match a.get v with
  | none => a.set v (some d) v.isLt
  | some old => if d < old then a.set v (some d) v.isLt else a

def relax (u : Fin n) (a : Scores n) (edge : Fin n × ℤ) : Scores n :=
  match a.get u with
  | none => a
  | some d => put a edge.1 (d + edge.2)

def scan (g : Adj n) (a : Scores n) (u : Fin n) : Scores n :=
  (g u).foldl (relax u) a

def initial (source : Fin n) : Scores n :=
  (Vector.replicate n none).set source (some 0) source.isLt

def run (g : Adj n) (source : Fin n) : Scores n :=
  (List.finRange n).foldl (scan g) (initial source)

theorem get_set (a : Scores n) (v x : Fin n) (d : Option ℤ) :
    (a.set v d v.isLt).get x = if x = v then d else a.get x := by
  simp only [Vector.get, Vector.getElem_set]
  by_cases h : x = v
  · simp [h]
  · have ne : v.val ≠ x.val := fun e => h (Fin.ext e.symm)
    simp [h,ne]

theorem put_other (a : Scores n) (v x : Fin n) (d : ℤ) (h : x ≠ v) :
    (put a v d).get x = a.get x := by
  unfold put
  split
  · simp [get_set,h]
  · split <;> simp [get_set,h]

theorem put_here (a : Scores n) (v : Fin n) (d : ℤ) :
    AtMost (put a v d |>.get v) d := by
  unfold put
  split
  · exact ⟨d,by simp [get_set],le_rfl⟩
  · rename_i old h
    split
    · exact ⟨d,by simp [get_set],le_rfl⟩
    · rename_i hd
      exact ⟨old,h,le_of_not_gt hd⟩

theorem put_mono (a : Scores n) (v x : Fin n) (d z : ℤ) (h : AtMost (a.get x) z) :
    AtMost ((put a v d).get x) z := by
  by_cases hx : x = v
  · subst x
    obtain ⟨p,hp,le⟩ := h
    simp only [put,hp]
    split
    · rename_i lt
      exact ⟨d,by simp [get_set],lt.le.trans le⟩
    · exact ⟨p,hp,le⟩
  · rwa [put_other _ _ _ _ hx]

theorem relax_mono (u : Fin n) (a : Scores n) (edge : Fin n × ℤ) (x : Fin n) (z : ℤ)
    (h : AtMost (a.get x) z) : AtMost ((relax u a edge).get x) z := by
  unfold relax
  split
  · exact h
  · exact put_mono _ _ _ _ _ h

theorem fold_mono (u : Fin n) (a : Scores n) (es : List (Fin n × ℤ))
    (x : Fin n) (z : ℤ) (h : AtMost (a.get x) z) :
    AtMost ((es.foldl (relax u) a).get x) z := by
  induction es generalizing a with
  | nil => exact h
  | cons e es ih => exact ih _ (relax_mono _ _ _ _ _ h)

theorem scan_mono (g : Adj n) (a : Scores n) (u x : Fin n) (z : ℤ)
    (h : AtMost (a.get x) z) : AtMost ((scan g a u).get x) z :=
  fold_mono u a (g u) x z h

theorem run_mono (g : Adj n) (a : Scores n) (order : List (Fin n)) (x : Fin n) (z : ℤ)
    (h : AtMost (a.get x) z) :
    AtMost ((order.foldl (scan g) a).get x) z := by
  induction order generalizing a with
  | nil => exact h
  | cons u us ih => exact ih _ (scan_mono _ _ _ _ _ h)

theorem relax_other (a : Scores n) (u : Fin n) (e : Fin n × ℤ) (x : Fin n)
    (hx : x ≠ e.1) : (relax u a e).get x = a.get x := by
  unfold relax
  split
  · rfl
  · exact put_other _ _ _ _ hx

theorem fold_other (a : Scores n) (u x : Fin n) (es : List (Fin n × ℤ))
    (h : ∀ e ∈ es, x ≠ e.1) : (es.foldl (relax u) a).get x = a.get x := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons,ih _ (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    exact relax_other a u e x (h e (by simp))

theorem scan_other {g : Adj n} (fwd : Forward g) (a : Scores n) (u x : Fin n)
    (h : x ≤ u) : (scan g a u).get x = a.get x := by
  apply fold_other
  intro e he eq
  exact (not_lt_of_ge h) (eq.symm ▸ fwd u e.1 e.2 he)

theorem run_other {g : Adj n} (fwd : Forward g) (a : Scores n)
    (order : List (Fin n)) (x : Fin n) (h : ∀ u ∈ order, x ≤ u) :
    (order.foldl (scan g) a).get x = a.get x := by
  induction order generalizing a with
  | nil => rfl
  | cons u us ih =>
    rw [List.foldl_cons, ih _ (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    exact scan_other fwd _ _ _ (h u (by simp))

theorem scan_edge (a : Scores n) (u v : Fin n) (w d : ℤ) (es : List (Fin n × ℤ))
    (hne : ∀ e ∈ es, u ≠ e.1) (hm : (v,w) ∈ es) (hu : a.get u = some d) :
    AtMost ((es.foldl (relax u) a).get v) (d+w) := by
  induction es generalizing a with
  | nil => simp at hm
  | cons e es ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hm with he | hm
    · subst e
      apply fold_mono
      simpa only [relax,hu] using put_here a v (d+w)
    · apply ih _ (fun p hp => hne p (List.mem_cons_of_mem _ hp)) hm
      rw [relax_other _ _ _ _ (hne e (by simp)),hu]

theorem run_edge {g : Adj n} (fwd : Forward g)
    (a : Scores n) (order : List (Fin n)) (ord : order.Pairwise (· ≤ ·))
    (u : Fin n) (hu : u ∈ order) (v : Fin n) (w d : ℤ) (edge : (v,w) ∈ g u)
    (h : (order.foldl (scan g) a).get u = some d) :
    AtMost ((order.foldl (scan g) a).get v) (d+w) := by
  induction order generalizing a with
  | nil => simp at hu
  | cons x xs ih =>
    rw [List.foldl_cons] at h ⊢
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp hu with eq | hu
    · subst x
      rw [run_other fwd _ _ _ first, scan_other fwd _ _ _ le_rfl] at h
      exact run_mono _ _ _ _ _ (scan_edge a u v w d (g u)
        (fun e he => ne_of_lt (fwd u e.1 e.2 he)) edge h)
    · exact ih _ tail hu h

def Sound (g : Adj n) (s : Fin n) (a : Scores n) : Prop :=
  ∀ v d, a.get v = some d → Walk g s v d

theorem relax_sound {g : Adj n} {s : Fin n} {a : Scores n} (h : Sound g s a)
    (u : Fin n) (e : Fin n × ℤ) (he : e ∈ g u) : Sound g s (relax u a e) := by
  intro v d hd
  unfold relax at hd
  split at hd
  · exact h _ _ hd
  · rename_i du hu
    have path := Walk.step (h u du hu) he
    have update (q : ℤ) (hq : q = du+e.2)
        (out : (a.set e.1 (some q) e.1.isLt).get v = some d) : Walk g s v d := by
      by_cases exists_eq : v = e.1
      · subst v
        have eq : q = d := by simpa [get_set] using out
        rw [← eq,hq]
        exact path
      · exact h v d (by simpa [get_set, exists_eq] using out)
    unfold put at hd
    split at hd
    · exact update _ rfl hd
    · split at hd
      · exact update _ rfl hd
      · exact h _ _ hd

theorem fold_sound {g : Adj n} {s : Fin n} {a : Scores n} (h : Sound g s a)
    (u : Fin n) (es : List (Fin n × ℤ)) (sub : ∀ e ∈ es, e ∈ g u) :
    Sound g s (es.foldl (relax u) a) := by
  induction es generalizing a with
  | nil => exact h
  | cons e es ih =>
    exact ih (relax_sound h u e (sub e (by simp))) (fun p hp => sub p (List.mem_cons_of_mem _ hp))

theorem scans_sound {g : Adj n} {s : Fin n} {a : Scores n} (h : Sound g s a)
    (order : List (Fin n)) : Sound g s (order.foldl (scan g) a) := by
  induction order generalizing a with
  | nil => exact h
  | cons u us ih => exact ih (fold_sound h u (g u) (fun _ x => x))

theorem initial_sound (g : Adj n) (s : Fin n) : Sound g s (initial s) := by
  intro v d h
  by_cases eq : v = s
  · subst v
    have e : d = 0 := by simpa [initial,get_set,eq_comm] using h
    subst d
    exact .start
  · rw [initial,get_set,if_neg eq] at h
    simp [Vector.get] at h

theorem run_sound (g : Adj n) (s : Fin n) : Sound g s (run g s) :=
  scans_sound (initial_sound g s) _

theorem covers_walk {g : Adj n} (fwd : Forward g) {s v : Fin n} {d : ℤ}
    (path : Walk g s v d) : AtMost ((run g s).get v) d := by
  induction path with
  | start =>
    exact run_mono _ _ _ _ _ ⟨0,by simp [initial,get_set],le_rfl⟩
  | @step u d v w p e ih =>
    obtain ⟨best,best_at,le⟩ := ih
    obtain ⟨cost,out,bound⟩ := run_edge fwd (initial s) (List.finRange n)
      (List.pairwise_le_finRange n) u (List.mem_finRange u) v w best e best_at
    exact ⟨cost,out,(bound.trans (Int.add_le_add_right le w))⟩

/-- Finite answers are attained by walks and are no larger than every
walk weight. Missing answers are exactly the unreachable vertices. -/
theorem shortest_paths {g : Adj n} (fwd : Forward g) (s v : Fin n) :
    match (run g s).get v with
    | none => ∀ d, ¬ Walk g s v d
    | some d => Walk g s v d ∧ ∀ x, Walk g s v x → d ≤ x := by
  cases h : (run g s).get v with
  | none =>
    intro d walk
    obtain ⟨x,e,_⟩ := covers_walk fwd walk
    simp [h] at e
  | some d =>
    refine ⟨run_sound g s v d h,?_⟩
    intro x walk
    obtain ⟨y,e,le⟩ := covers_walk fwd walk
    have eq : d = y := by simpa [h] using e
    simpa [eq] using le

def scanBudget (g : Adj n) (order : List (Fin n)) : ℕ :=
  order.length + (order.map fun u => (g u).length).sum

theorem scan_work (g : Adj n) :
    scanBudget g (List.finRange n) = n + ((List.finRange n).flatMap g).length := by
  simp [scanBudget,List.length_flatMap]

def figure245 : Adj 6 := fun u =>
  match u.val with
  | 0 => [(1,5),(2,3)]
  | 1 => [(2,2),(3,6)]
  | 2 => [(3,7),(4,4),(5,2)]
  | 3 => [(4,-1),(5,1)]
  | 4 => [(5,-2)]
  | _ => []

theorem figure245_source_r : (run figure245 0).toArray = #[some 0,some 5,some 3,some 10,some 7,some 5] :=
  by decide

end CLRS.ShortestPaths.DAG
