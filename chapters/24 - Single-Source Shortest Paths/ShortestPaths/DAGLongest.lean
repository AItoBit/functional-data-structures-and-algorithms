import ShortestPaths.DAG
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace CLRS.ShortestPaths.DAG

def negate (g : Adj n) : Adj n := fun u => (g u).map fun (v,w) => (v,-w)

theorem negate_forward {g : Adj n} (fwd : Forward g) : Forward (negate g) := by
  intro u v w h
  obtain ⟨⟨a,b⟩,m,e⟩ := List.mem_map.mp h
  cases e
  exact fwd _ _ _ m

theorem negate_twice (g : Adj n) : negate (negate g) = g := by
  funext u
  simp [negate,List.map_map,Function.comp_def]

theorem walk_negate {g : Adj n} {s v : Fin n} {d : ℤ} (walk : Walk g s v d) :
    Walk (negate g) s v (-d) := by
  induction walk with
  | start => simp only [Int.neg_zero]; exact .start
  | @step u d v w old e ih =>
    rw [Int.neg_add]
    exact .step ih (List.mem_map.mpr ⟨(v,w),e,rfl⟩)

theorem walk_unnegate {g : Adj n} {s v : Fin n} {d : ℤ} (p : Walk (negate g) s v d) :
    Walk g s v (-d) := by
  simpa only [negate_twice] using walk_negate p

/-- Longest paths are computed by reversing the signs of edge weights. -/
def longest (g : Adj n) (source target : Fin n) : Option ℤ :=
  ((run (negate g) source).get target).map Int.neg

theorem longest_paths {g : Adj n} (fwd : Forward g) (s v : Fin n) :
    match longest g s v with
    | none => ∀ d, ¬ Walk g s v d
    | some d => Walk g s v d ∧ ∀ x, Walk g s v x → x ≤ d := by
  have h := shortest_paths (negate_forward fwd) s v
  unfold longest
  cases e : (run (negate g) s).get v with
  | none =>
    rw [e] at h
    intro x p
    exact h (-x) (walk_negate p)
  | some d =>
    rw [e] at h
    refine ⟨walk_unnegate h.1,?_⟩
    intro x p
    have le := h.2 (-x) (walk_negate p)
    change x ≤ -d
    omega

/-- Shift the vertex-duration model to the duration of a job on each
incoming edge, and separately account for the source duration. -/
def incomingDurations (adj : Fin n → List (Fin n)) (duration : Fin n → ℤ) : Adj n :=
  fun u => (adj u).map fun v => (v,duration v)

def vertexLongest (adj : Fin n → List (Fin n)) (duration : Fin n → ℤ)
    (source target : Fin n) : Option ℤ :=
  (longest (incomingDurations adj duration) source target).map (duration source + ·)

inductive JobChain (adj : Fin n → List (Fin n)) (duration : Fin n → ℤ) (source : Fin n) :
    Fin n → ℤ → Prop
  | start : JobChain adj duration source source (duration source)
  | step : JobChain adj duration source u d → v ∈ adj u →
      JobChain adj duration source v (d+duration v)

theorem jobChain_iff {adj : Fin n → List (Fin n)} {duration : Fin n → ℤ} {s v : Fin n} {d : ℤ} :
    JobChain adj duration s v d ↔
      ∃ w, Walk (incomingDurations adj duration) s v w ∧ d = duration s + w := by
  constructor
  · intro j
    induction j with
    | start => exact ⟨0,.start,by simp⟩
    | @step u d v j h ih =>
      obtain ⟨w,p,rfl⟩ := ih
      exact ⟨w+duration v,.step p (List.mem_map.mpr ⟨v,h,rfl⟩),by omega⟩
  · rintro ⟨w,p,rfl⟩
    induction p with
    | start => simpa using JobChain.start (adj:=adj) (duration:=duration) (source:=s)
    | @step u w v w' p edge ih =>
      obtain ⟨b,hm,eq⟩ := List.mem_map.mp edge
      change (b,duration b) = (v,w') at eq
      cases eq
      simpa only [Int.add_assoc] using JobChain.step ih hm

theorem vertexLongest_correct (adj : Fin n → List (Fin n)) (duration : Fin n → ℤ)
    (ordered : ∀ u v, v ∈ adj u → u < v) (s v : Fin n) :
    match vertexLongest adj duration s v with
    | none => ∀ d, ¬ JobChain adj duration s v d
    | some d => JobChain adj duration s v d ∧ ∀ x, JobChain adj duration s v x → x ≤ d := by
  have fwd : Forward (incomingDurations adj duration) := by
    intro u v w edge
    obtain ⟨b,h,e⟩ := List.mem_map.mp edge
    cases e
    exact ordered _ _ h
  have h := longest_paths fwd s v
  unfold vertexLongest
  cases e : longest (incomingDurations adj duration) s v with
  | none =>
    rw [e] at h
    intro d ch
    obtain ⟨w,p,_⟩ := jobChain_iff.mp ch
    exact h w p
  | some d =>
    rw [e] at h
    refine ⟨jobChain_iff.mpr ⟨d,h.1,rfl⟩,?_⟩
    intro x c
    obtain ⟨w,p,rfl⟩ := jobChain_iff.mp c
    exact Int.add_le_add_left (h.2 w p) _

/-- A feasible event-time assignment bounds every chain from below:
a job cannot finish before any prerequisite chain has finished. -/
theorem critical_lower_bound {g : Adj n} {s v : Fin n} {d : ℤ}
    (times : Fin n → ℤ) (constraints : ∀ u v w, (v,w) ∈ g u → times u + w ≤ times v)
    (p : Walk g s v d) :
    times s+d ≤ times v := by
  induction p with
  | start => simp
  | @step u d v w p e ih =>
    have step := constraints u v w e
    omega

theorem earliest_schedule {g : Adj n} (fwd : Forward g) (s : Fin n)
    (total : ∀ v, ∃ d, Walk g s v d) :
    ∃ time : Fin n → ℤ,
      (∀ u v w, (v,w) ∈ g u → time u+w ≤ time v) ∧
      (∀ v x, Walk g s v x → x ≤ time v) ∧
      (∀ v, Walk g s v (time v)) := by
  let time : Fin n → ℤ := fun v => (longest g s v).getD 0
  have best (v : Fin n) : Walk g s v (time v) ∧ ∀ x, Walk g s v x → x ≤ time v := by
    have h := longest_paths fwd s v
    cases e : longest g s v with
    | none =>
      rw [e] at h
      obtain ⟨d,p⟩ := total v
      exact (h d p).elim
    | some d =>
      rw [e] at h
      simpa [time,e] using h
  exact ⟨time,fun u v w he => (best v).2 _ (.step (best u).1 he),
    fun v => (best v).2,fun v => (best v).1⟩

 /-- The last topological vertex has no outgoing edges, so its scan is redundant. -/
 theorem skip_last {g : Adj (n+1)} (fwd : Forward g) (s : Fin (n+1)) :
     run g s = ((List.finRange n).map Fin.castSucc).foldl (scan g) (initial s) := by
   unfold run
   rw [List.finRange_succ_last,List.foldl_append]
   have empty : g (Fin.last n) = [] := by
     cases he : g (Fin.last n) with
     | nil => rfl
     | cons e es =>
       have lt := fwd (Fin.last n) e.1 e.2 (by simp [he])
       have bound := e.1.isLt
       change n < e.1.val at lt
       omega
   simp [scan,empty]
end CLRS.ShortestPaths.DAG
