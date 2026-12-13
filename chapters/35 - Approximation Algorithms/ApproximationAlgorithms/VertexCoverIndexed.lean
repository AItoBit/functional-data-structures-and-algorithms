import ApproximationAlgorithms.VertexCover
import Init.Data.Vector.Lemmas
import Mathlib.Data.Fintype.Basic

namespace CLRS.ApproximationAlgorithms.VertexCover

structure IndexedState (n : ℕ) where
  marks : Vector Bool n
  picked : List (Edge (Fin n))

def IndexedState.start (n : ℕ) : IndexedState n := ⟨Vector.replicate n false,[]⟩

def IndexedState.step (s : IndexedState n) (e : Edge (Fin n)) : IndexedState n :=
  if s.marks[e.1.val] || s.marks[e.2.val] then s else
  ⟨(s.marks.set e.1.val true).set e.2.val true,e :: s.picked⟩

def IndexedState.view (s : IndexedState n) : State (Fin n) :=
  ⟨Finset.univ.filter (fun v => s.marks[v.val]),s.picked⟩

@[simp] theorem indexed_view_mark (s : IndexedState n) (v : Fin n) :
    v ∈ s.view.cover ↔ s.marks[v.val] = true := by simp [IndexedState.view]

@[simp] theorem indexed_start_view (n : ℕ) : (IndexedState.start n).view=empty := by
  simp [IndexedState.start,IndexedState.view,empty]

theorem indexed_step_view (s : IndexedState n) (e : Edge (Fin n)) :
    (s.step e).view = addEdge s.view e := by
  unfold IndexedState.step addEdge
  have eq : (s.marks[e.1.val] || s.marks[e.2.val]) = true ↔
      e.1 ∈ s.view.cover ∨ e.2 ∈ s.view.cover := by simp
  by_cases h : (s.marks[e.1.val] || s.marks[e.2.val]) = true
  · rw [if_pos h,if_pos (eq.mp h)]
  · rw [if_neg h,if_neg (fun m => h (eq.mpr m))]
    suffices F : Finset.univ.filter (fun v : Fin n => ((s.marks.set e.1.val true).set e.2.val true)[v.val]) =
        insert e.1 (insert e.2 s.view.cover) by simp [IndexedState.view,F]
    ext v
    by_cases uv : e.1 = v
    · subst v
      by_cases vv : e.2 = e.1
      · simp [vv]
      · have val : e.2.val ≠ e.1.val := fun h => vv (Fin.ext h)
        simp [Vector.getElem_set_ne _ _ val]
    · by_cases vv : e.2 = v
      · subst v
        simp
      · have uval : e.1.val ≠ v.val := fun h => uv (Fin.ext h)
        have vval : e.2.val ≠ v.val := fun h => vv (Fin.ext h)
        simp [Vector.getElem_set_ne _ _ uval,Vector.getElem_set_ne _ _ vval,Ne.symm uv,Ne.symm vv]

theorem indexed_fold_view (E : List (Edge (Fin n))) (s : IndexedState n) :
    (E.foldl IndexedState.step s).view = E.foldl addEdge s.view := by
  induction E generalizing s with
  | nil => rfl
  | cons e E ih => rw [List.foldl_cons,ih,indexed_step_view,List.foldl_cons]

def computeIndexed (E : List (Edge (Fin n))) : IndexedState n :=
  E.foldl IndexedState.step (IndexedState.start n)

theorem computeIndexed_view (E : List (Edge (Fin n))) :
    (computeIndexed E).view = compute E := by
  rw [computeIndexed,indexed_fold_view,indexed_start_view,compute]

theorem indexed_two_approx (E : List (Edge (Fin n))) (simple : ∀ e ∈ E, e.1 ≠ e.2)
    (C : Finset (Fin n)) (c : Covers C E) :
    Covers (computeIndexed E).view.cover E ∧
      (computeIndexed E).view.cover.card ≤ 2*C.card := by
  rw [computeIndexed_view]
  exact two_approx E simple C c

/-- Count a mark-vector initialization, two reads and at most two updates
per input edge, and one mark read per vertex to read out the cover. -/
def indexedBudget (n : ℕ) (E : List (Edge (Fin n))) : ℕ :=
  2*n+4*E.length

end CLRS.ApproximationAlgorithms.VertexCover
