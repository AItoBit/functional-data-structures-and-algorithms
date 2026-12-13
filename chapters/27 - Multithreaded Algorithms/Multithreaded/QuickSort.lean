import Multithreaded.ParallelMerge
import Multithreaded.Dynamics

namespace CLRS.Multithreaded.QuickSort
open ParallelMerge Dynamics

/-- A pivot stream indexed by the recursion tree makes every choice explicit.
The same recursion returns its unit-cost fork–join plan. -/
def run [LinearOrder α] (pick : List Bool → ℕ) (path : List Bool) (xs : List α) :
    List α × Plan :=
  match h : cut (pick path % xs.length) xs with
  | none => (xs,.empty)
  | some (l,p,r) =>
    let rest := l++r
    let a := rest.filter (fun x => decide (x < p))
    let b := rest.filter (fun x => !decide (x < p))
    let (a',pa) := run pick (false::path) a
    let (b',pb) := run pick (true::path) b
    (a'++p::b',.seq (.serial rest.length) (.fork pa pb))
termination_by xs.length
decreasing_by
  all_goals
    have length := congrArg List.length (cut_spec h).1
    simp only [List.length_append,List.length_cons] at length
    first
    | have bound := List.length_filter_le (p := fun x => decide (x < p)) (l ++ r)
      rw [List.length_append] at bound
      omega
    | have bound := List.length_filter_le (p := fun x => !decide (x < p)) (l ++ r)
      rw [List.length_append] at bound
      omega

theorem correct [LinearOrder α] (pick : List Bool → ℕ) (path : List Bool) (xs : List α) :
    (run pick path xs).1.Perm xs ∧ (run pick path xs).1.Pairwise (· ≤ ·) := by
  rw [run]
  split
  · rename_i h
    cases xs with
    | nil => simp
    | cons x xs =>
      have present : ∀ (k : ℕ) (ys : List α), k < ys.length → (cut k ys).isSome := by
        intro k
        induction k with
        | zero =>
          intro ys size
          cases ys <;> simp_all [cut]
        | succ k ih =>
          intro ys size
          cases ys with
          | nil => simp at size
          | cons y ys =>
            have ok := ih ys (by simpa using size)
            simpa [cut] using ok
      have q := present (pick path % (x::xs).length) (x::xs)
        (Nat.mod_lt _ (by simp))
      rw [h] at q
      contradiction
  · rename_i l p r h
    let a := (l++r).filter (fun x => decide (x < p))
    let b := (l++r).filter (fun x => !decide (x < p))
    let u := (run pick (false::path) a).1
    let v := (run pick (true::path) b).1
    change (u++p::v).Perm xs ∧ (u++p::v).Pairwise (· ≤ ·)
    obtain ⟨eq,_⟩ := cut_spec h
    have length := congrArg List.length eq
    simp only [List.length_append,List.length_cons] at length
    have h₁ : a.length < xs.length := by
      have q := List.length_filter_le (fun x => decide (x < p)) (l++r)
      simp only [List.length_append] at q
      dsimp [a]
      omega
    have h₂ : b.length < xs.length := by
      have q := List.length_filter_le (fun x => !decide (x < p)) (l++r)
      simp only [List.length_append] at q
      dsimp [b]
      omega
    obtain ⟨pa,sa⟩ := correct pick (false::path) a
    obtain ⟨pb,sb⟩ := correct pick (true::path) b
    change u.Perm a at pa
    change v.Perm b at pb
    change u.Pairwise (· ≤ ·) at sa
    change v.Pairwise (· ≤ ·) at sb
    have below : ∀ x ∈ u, x ≤ p := fun x hx =>
      le_of_lt (of_decide_eq_true (List.mem_filter.mp (pa.mem_iff.mp hx)).2)
    have above : ∀ x ∈ v, p ≤ x := by
      intro x hx
      have no : ¬ x < p := by simpa using (List.mem_filter.mp (pb.mem_iff.mp hx)).2
      exact le_of_not_gt no
    constructor
    · have join : (a++b).Perm (l++r) := List.filter_append_perm _ _
      have first : (a++p::b).Perm (p::(l++r)) :=
        (List.perm_middle (a:=p) (l₁:=a) (l₂:=b)).trans (join.cons p)
      rw [eq]
      exact ((pa.append (pb.cons p)).trans first).trans (List.perm_middle (a:=p) (l₁:=l) (l₂:=r)).symm
    · rw [List.pairwise_append,List.pairwise_cons]
      refine ⟨sa,⟨above,sb⟩,?_⟩
      intro x hx y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact below x hx
      · exact (below x hx).trans (above y hy)
termination_by xs.length
decreasing_by all_goals first | exact h₁ | exact h₂

end CLRS.Multithreaded.QuickSort
