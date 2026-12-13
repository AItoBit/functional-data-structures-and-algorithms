import GraphAlgorithms.TopoExamples
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace CLRS.GraphAlgorithms.Topo

/-- Count paths by the first edge, stopping at the target. For a graph
in topological order, depth `n` suffices for every simple path. -/
def pathCount (adj : Fin n → List (Fin n)) (target : Fin n) :
    ℕ → Fin n → ℕ
  | 0, x => if x = target then 1 else 0
  | k+1, x =>
    if x = target then 1
    else ((adj x).map (pathCount adj target k)).sum

def paths (adj : Fin n → List (Fin n)) (target : Fin n) :
    ℕ → Fin n → List (List (Fin n))
  | 0, x => if x = target then [[x]] else []
  | k+1, x =>
    if x = target then [[x]]
    else (adj x).flatMap fun y => (paths adj target k y).map (x :: ·)

theorem pathCount_correct (adj : Fin n → List (Fin n)) (target : Fin n) (k : ℕ) (x : Fin n) :
    pathCount adj target k x = (paths adj target k x).length := by
  induction k generalizing x with
  | zero => by_cases h : x=target <;> simp [pathCount,paths,h]
  | succ k ih =>
    by_cases h : x = target
    · simp [pathCount,paths,h]
    · simp [pathCount,paths,h,List.length_flatMap,Function.comp_def]
      congr
      exact funext ih

/-- Finiteness of increasing paths gives a fuel bound directly. -/
theorem increasing_path_length {n : ℕ} (p : List (Fin n))
    (h : p.Pairwise fun a b => a.val < b.val) : p.length ≤ n := by
  have bound (p : List (Fin n)) (lo : ℕ) (h : p.Pairwise fun a b => a.val < b.val)
      (base : lo ≤ n) (min : ∀ a ∈ p, lo ≤ a.val) : lo+p.length ≤ n := by
    induction p generalizing lo with
    | nil => simpa
    | cons a p ih =>
      have rec := ih (a.val+1) (List.pairwise_cons.mp h).2 a.isLt
        (fun b hb => (List.pairwise_cons.mp h).1 _ hb)
      have := min a List.mem_cons_self
      simp only [List.length_cons]
      omega
  have p := bound p 0 h (Nat.zero_le _) (fun _ _ => Nat.zero_le _)
  simpa using p

/-- A reusable table of exact path counts for all sources. Each iteration
uses only the previous row, so no complete paths need to be constructed. -/
def countRow (adj : Fin n → List (Fin n)) (target : Fin n) :
    ℕ → Vector ℕ n
  | 0 => Vector.ofFn fun x => if x = target then 1 else 0
  | k+1 =>
    let previous := countRow adj target k
    Vector.ofFn fun x =>
      if x = target then 1 else ((adj x).map fun y => previous[y.val]).sum

theorem countRow_correct (adj : Fin n → List (Fin n)) (target : Fin n) (k : ℕ) (x : Fin n) :
    (countRow adj target k)[x.val] = pathCount adj target k x := by
  induction k generalizing x with
  | zero => simp [countRow,pathCount]
  | succ k ih => simp [countRow,pathCount,ih]

def Forward (adj : Fin n → List (Fin n)) : Prop :=
  ∀ x y, y ∈ adj x → x.val < y.val

theorem pathCount_stable (adj : Fin n → List (Fin n)) (target : Fin n) (sorted : Forward adj)
    (x : Fin n) (k l : ℕ) (hk : n-x.val ≤ k) (hl : n-x.val ≤ l) :
    pathCount adj target k x = pathCount adj target l x := by
  cases k with
  | zero => have := x.isLt; omega
  | succ k =>
    cases l with
    | zero => have := x.isLt; omega
    | succ l =>
      by_cases h : x=target
      · simp [pathCount,h]
      · simp only [pathCount,if_neg h]
        congr 1
        apply List.map_congr_left
        intro y hy
        have lt := sorted x y hy
        exact pathCount_stable adj target sorted y k l (by omega) (by omega)
termination_by n-x.val
decreasing_by have := x.isLt; have := y.isLt; omega

/-- Fill the count table from the last vertex of a topologically indexed
graph to the first, using a single adjacency-list scan per vertex. -/
def pathTable (adj : Fin n → List (Fin n)) (target : Fin n) :
    ℕ → Vector ℕ n
  | 0 => Vector.replicate n 0
  | k+1 =>
    let tbl := pathTable adj target k
    if h : n-(k+1) < n then
      let x : Fin n := ⟨n-(k+1), h⟩
      tbl.set x.val (if x=target then 1 else ((adj x).map fun y => tbl[y.val]).sum)
    else tbl

theorem pathTable_correct (adj : Fin n → List (Fin n)) (target : Fin n) (sorted : Forward adj)
    (k : ℕ) (le : k ≤ n) (x : Fin n) (hit : n-k ≤ x.val) :
    (pathTable adj target k)[x.val] = pathCount adj target n x := by
  induction k generalizing x with
  | zero =>
    simp only [Nat.sub_zero] at hit
    exact (Nat.not_lt_of_ge hit x.isLt).elim
  | succ k ih =>
    have bound : n-(k+1) < n := by omega
    let atX : Fin n := ⟨n-(k+1), bound⟩
    rw [pathTable, dif_pos bound, Vector.getElem_set]
    by_cases h : atX.val = x.val
    · have eq : atX = x := Fin.ext h
      by_cases t : x = target
      · subst target
        cases n with
        | zero => exact Fin.elim0 x
        | succ n => simp [pathCount,eq,show n + 1 - (k + 1) = x.val from h]
      · have go : ∀ y ∈ adj x, (pathTable adj target k)[y.val] = pathCount adj target k y := by
          intro y hy
          have lt := sorted x y hy
          change n-(k+1) = x.val at h
          rw [ih (by omega) y (by omega)]
          exact pathCount_stable adj target sorted y n k (by omega) (by omega)
        have g := List.map_congr_left go
        change (if atX.val = x.val then _ else _) = _
        rw [if_pos h,show (⟨n-(k+1),bound⟩ : Fin n) = x from eq,if_neg t,g]
        calc
          _ = pathCount adj target (k+1) x := by simp [pathCount,t]
          _ = _ := pathCount_stable adj target sorted x (k+1) n (by omega) (by omega)
    · have eq : n-(k+1) ≠ x.val := h
      rw [if_neg eq]
      exact ih (by omega) x (by omega)

theorem pathTable_all (adj : Fin n → List (Fin n)) (target : Fin n) (sorted : Forward adj)
    (x : Fin n) : (pathTable adj target n)[x.val] = (paths adj target n x).length :=
  (pathTable_correct adj target sorted n (Nat.le_refl _) x (by simp)).trans
    (pathCount_correct adj target n x)

/-- The modeled sweep charges one row update and at most one addition per
outgoing edge. It processes the vertices in reverse topological order. -/
def pathTableBudget (adj : Fin n → List (Fin n)) : ℕ :=
  (List.finRange n).reverse.foldl (fun c x => c + (adj x).length + 1) 0

theorem pathTableBudget_exact (adj : Fin n → List (Fin n)) :
    pathTableBudget adj = n+((List.finRange n).flatMap adj).length := by
  have work (xs : List (Fin n)) (c : ℕ) :
      xs.foldl (fun c x => c + (adj x).length + 1) c =
        c + xs.length + (xs.flatMap adj).length := by
    induction xs generalizing c with
    | nil => simp
    | cons x xs ih => simp only [List.foldl_cons,ih,List.length_cons,List.flatMap_cons,List.length_append]; omega
  rw [pathTableBudget,work]
  simp [List.length_flatMap,List.map_reverse, (List.reverse_perm _).sum_eq]

/-- A directed path starts at the displayed source, ends at the target, and
has no interior occurrence of the target. -/
inductive DirectedPath (adj : Fin n → List (Fin n)) (target : Fin n) :
    Fin n → List (Fin n) → Prop
  | endHere : DirectedPath adj target target [target]
  | step : x ≠ target → y ∈ adj x → DirectedPath adj target y p →
      DirectedPath adj target x (x :: p)

theorem path_vertices_increase {adj : Fin n → List (Fin n)} (sorted : Forward adj)
    {t x : Fin n} {p : List (Fin n)} (h : DirectedPath adj t x p) :
    p.Pairwise (fun a b => a.val < b.val) ∧ ∀ z ∈ p, x.val ≤ z.val := by
  induction h with
  | endHere => simp
  | @step x y p xt xy tail ih =>
    have lt := sorted x y xy
    refine ⟨List.pairwise_cons.mpr ⟨fun z hz => lt.trans_le (ih.2 _ hz), ih.1⟩, ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Nat.le_refl _
    · exact lt.le.trans (ih.2 _ hz)

theorem paths_include {adj : Fin n → List (Fin n)} {t x : Fin n} {p : List (Fin n)}
    (h : DirectedPath adj t x p) (k : ℕ) (bound : p.length ≤ k+1) :
    p ∈ paths adj t k x := by
  induction h generalizing k with
  | endHere => cases k <;> simp [paths]
  | @step x y p xt xy tail ih =>
    cases k with
    | zero =>
      cases tail <;> simp at bound
    | succ k =>
      simp only [paths,if_neg xt,List.mem_flatMap,List.mem_map]
      exact ⟨y,xy,p,ih k (by simp only [List.length_cons] at bound; omega),rfl⟩

theorem paths_sound (adj : Fin n → List (Fin n)) (target : Fin n) (k : ℕ)
    (x : Fin n) (p : List (Fin n)) (h : p ∈ paths adj target k x) :
    DirectedPath adj target x p := by
  induction k generalizing x p with
  | zero =>
    by_cases q : x=target
    · subst x
      simp [paths] at h
      subst p
      exact .endHere
    · simp [paths,q] at h
  | succ k ih =>
    by_cases q : x=target
    · subst x
      simp [paths] at h
      subst p
      exact .endHere
    · simp only [paths,if_neg q,List.mem_flatMap,List.mem_map] at h
      obtain ⟨y,xy,ys,hy,rfl⟩ := h
      exact .step q xy (ih y ys hy)

theorem table_enumerates_all {adj : Fin n → List (Fin n)} {t x : Fin n}
    (sorted : Forward adj) (p : List (Fin n)) :
    p ∈ paths adj t n x ↔ DirectedPath adj t x p := by
  exact ⟨paths_sound adj t n x p, fun h =>
    paths_include h n ((increasing_path_length p (path_vertices_increase sorted h).1).trans (Nat.le_succ _))⟩

theorem figure228_paths : pathCount figure228 9 14 3 = 4 := by decide

end CLRS.GraphAlgorithms.Topo
