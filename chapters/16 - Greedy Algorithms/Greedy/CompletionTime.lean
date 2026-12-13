import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Sort

namespace CLRS.Greedy.CompletionTime

/-- Total completion time of a back-to-back schedule starting at zero. -/
def total : List ℕ → ℕ
  | [] => 0
  | p :: ps => (ps.length+1)*p + total ps

def shortestProcessingTime (ps : List ℕ) : List ℕ :=
  ps.mergeSort (fun a b => decide (a ≤ b))

theorem shortest_sorted (ps : List ℕ) :
    (shortestProcessingTime ps).Pairwise (· ≤ ·) := by
  simpa [shortestProcessingTime] using
    (List.sorted_mergeSort
      (le := fun (a b : ℕ) => decide (a ≤ b))
      (fun a b c e f => decide_eq_true ((of_decide_eq_true e).trans (of_decide_eq_true f)))
      (fun a b => by simpa using le_total a b) ps)

theorem swap_total (a b : ℕ) (ps : List ℕ) (h : a ≤ b) :
    total (a :: b :: ps) ≤ total (b :: a :: ps) := by
  simp only [total,List.length_cons,Nat.add_mul,one_mul]
  omega

theorem cons_total (a : ℕ) {ps qs : List ℕ} (h : ps.Perm qs)
    (bound : total ps ≤ total qs) : total (a :: ps) ≤ total (a :: qs) := by
  simpa only [total,h.length_eq,Nat.add_le_add_iff_left] using bound

theorem move_shortest (a : ℕ) (pre post : List ℕ) (h : ∀ b ∈ pre, a ≤ b) :
    total (a :: pre ++ post) ≤ total (pre ++ a :: post) := by
  induction pre with
  | nil => simp
  | cons b pre ih =>
    have step := swap_total a b (pre ++ post) (h b (by simp))
    have perm : (a :: pre ++ post).Perm (pre ++ a :: post) := List.perm_middle.symm
    exact step.trans (cons_total b perm (ih (fun c hc => h c (by simp [hc]))))

theorem sorted_optimal (ps qs : List ℕ) (sorted : ps.Pairwise (· ≤ ·)) (perm : ps.Perm qs) :
    total ps ≤ total qs := by
  induction ps generalizing qs with
  | nil => simp [total]
  | cons a ps ih =>
    have mem : a ∈ qs := perm.mem_iff.mp (by simp)
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem mem
    have move : (a :: pre ++ post).Perm (pre ++ a :: post) := List.perm_middle.symm
    have tail := List.Perm.cons_inv (perm.trans move.symm)
    have first := cons_total a tail (ih _ sorted.tail tail)
    exact first.trans (move_shortest a pre post (fun b hb => by
      have m : b ∈ a :: ps := perm.mem_iff.mpr (List.mem_append_left _ hb)
      rcases List.mem_cons.mp m with rfl | m
      · exact le_rfl
      · exact (List.pairwise_cons.mp sorted).1 b m))

theorem shortest_optimal (ps : List ℕ) :
    (shortestProcessingTime ps).Perm ps ∧
    ∀ qs, qs.Perm ps → total (shortestProcessingTime ps) ≤ total qs := by
  have perm : (shortestProcessingTime ps).Perm ps := List.mergeSort_perm _ _
  exact ⟨perm, fun qs h => sorted_optimal _ _ (shortest_sorted _) (perm.trans h.symm)⟩

/-- The extra delay before each job models an arbitrary nonpreemptive schedule. -/
def finishWithGaps (start : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (delay,p) :: rest =>
    let finish := start + delay + p
    finish :: finishWithGaps finish rest

theorem total_le_gaps (start : ℕ) (jobs : List (ℕ × ℕ)) :
    total (jobs.map Prod.snd) + start * jobs.length ≤ (finishWithGaps start jobs).sum := by
  induction jobs generalizing start with
  | nil => simp [total,finishWithGaps]
  | cons j jobs ih =>
    obtain ⟨d,p⟩ := j
    simp only [List.map_cons,total,List.sum_cons,List.length_cons,Prod.snd,
      finishWithGaps,Nat.mul_add,Nat.mul_one,Nat.add_mul,one_mul]
    have step := ih (start+d+p)
    simp only [Nat.add_mul] at step
    rw [List.length_map,Nat.mul_comm jobs.length p]
    omega

theorem shortest_optimal_with_gaps (ps : List ℕ) (jobs : List (ℕ × ℕ))
    (h : (jobs.map Prod.snd).Perm ps) :
    total (shortestProcessingTime ps) ≤ (finishWithGaps 0 jobs).sum :=
  ((shortest_optimal ps).2 _ h).trans (by simpa using total_le_gaps 0 jobs)

end CLRS.Greedy.CompletionTime
