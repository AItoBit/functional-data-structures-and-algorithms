import GraphAlgorithms.DFSTimes
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace CLRS.GraphAlgorithms.DFS

/-- Count calls that inspect a candidate, once at each iteration of the
outer loop or a visited vertex's adjacency loop. -/
inductive Scans [DecidableEq α] (adj : α → List α) :
    List α → Finset α → Finset α → Forest α → ℕ → Prop
  | nil : Scans adj [] s s [] 0
  | skip : x ∈ s → Scans adj xs s t trees w → Scans adj (x :: xs) s t trees (w+1)
  | visit : x ∉ s → Scans adj (adj x) (insert x s) t children a →
      Scans adj xs t r rest b → Scans adj (x :: xs) s r (.node x children :: rest) (a+b+1)

theorem Explore.scans [DecidableEq α] {adj : α → List α}
    {xs : List α} {s t : Finset α} {trees : Forest α} (e : Explore adj xs s t trees) :
    ∃ work, Scans adj xs s t trees work := by
  induction e with
  | nil => exact ⟨0,.nil⟩
  | skip h _ ih => obtain ⟨w,hw⟩ := ih; exact ⟨_,.skip h hw⟩
  | visit h _ _ ia ib =>
    obtain ⟨a,ha⟩ := ia
    obtain ⟨b,hb⟩ := ib
    exact ⟨_,.visit h ha hb⟩

theorem Scans.exact_count [DecidableEq α] {adj : α → List α} {xs : List α}
    {s t : Finset α} {trees : Forest α} {work : ℕ} (e : Scans adj xs s t trees work) :
    work = xs.length + ((preorder trees).map fun v => (adj v).length).sum := by
  induction e with
  | nil => simp
  | skip _ _ ih => simp only [List.length_cons]; omega
  | visit _ _ _ a b =>
    simp only [preorder_cons,Tree.preorder_node,List.cons_append,List.map_cons,List.map_append,
      List.sum_cons,List.sum_append,List.length_cons]
    omega

theorem traversal_perm (adj : Fin n → List (Fin n)) (order : List (Fin n))
    (cover : ∀ u, u ∈ order) : (preorder (forest adj order)).Perm (List.finRange n) := by
  apply (List.perm_ext_iff_of_nodup (forest_spec adj order).nodup (List.nodup_finRange n)).mpr
  intro u
  exact iff_of_true (forest_complete adj order cover _) (List.mem_finRange _)

theorem clock_end (adj : Fin n → List (Fin n)) (order : List (Fin n))
    (cover : ∀ u, u ∈ order) : (run adj order).trace.length = 2*n := by
  rw [run,events_length,width,(traversal_perm adj order cover).length_eq,List.length_finRange]

/-- Every vertex and directed adjacency slot is inspected exactly once,
under constant-time color tests and indexed adjacency access. This
charge does not count the cost of the functional Finset implementation
or timestamp lookups by scanning the returned trace. -/
theorem scan_bound (adj : Fin n → List (Fin n)) :
    ∃ work,
      Scans adj (List.finRange n) ∅ (search adj n (List.finRange n) ∅).1
        (forest adj (List.finRange n)) work ∧
      work = n + ((List.finRange n).map fun v => (adj v).length).sum := by
  obtain ⟨w,trace⟩ := (forest_spec adj (List.finRange n)).scans
  refine ⟨w,trace,?_⟩
  rw [trace.exact_count,List.length_finRange]
  congr 1
  exact ((traversal_perm adj (List.finRange n) List.mem_finRange).map _).sum_eq

end CLRS.GraphAlgorithms.DFS
