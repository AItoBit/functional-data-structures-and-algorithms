import ApproximationAlgorithms.TSP

namespace CLRS.ApproximationAlgorithms.TSP

variable {V : Type}

def UsesOnly (edge : V → V → Bool) (u v : V) : List V → Prop
  | [] => edge u v = true
  | x :: xs => edge u x = true ∧ UsesOnly edge x v xs

def gapCost (edge : V → V → Bool) (penalty : ℕ) (u v : V) : ℕ :=
  if edge u v then 1 else penalty

theorem gap_yes_cost (edge : V → V → Bool) (penalty : ℕ) (u v : V) (xs : List V)
    (allowed : UsesOnly edge u v xs) :
    via (gapCost edge penalty) u v xs = xs.length+1 := by
  induction xs generalizing u with
  | nil => simp_all [UsesOnly,via,gapCost]
  | cons x xs ih =>
    simp only [UsesOnly] at allowed
    rw [via,gapCost,if_pos allowed.1,ih _ allowed.2]
    simp only [List.length_cons]
    omega

theorem gap_min_cost (edge : V → V → Bool) (penalty : ℕ) (hp : 1 ≤ penalty)
    (u v : V) (xs : List V) : xs.length+1 ≤ via (gapCost edge penalty) u v xs := by
  induction xs generalizing u with
  | nil => simp only [via,gapCost,List.length_nil,zero_add]; split <;> omega
  | cons x xs ih =>
    have lower := ih x
    simp only [via,gapCost,List.length_cons]
    split <;> omega

theorem gap_no_cost (edge : V → V → Bool) (penalty : ℕ) (hp : 1 ≤ penalty)
    (u v : V) (xs : List V) (forbidden : ¬ UsesOnly edge u v xs) :
    penalty + xs.length ≤ via (gapCost edge penalty) u v xs := by
  induction xs generalizing u with
  | nil =>
    simp only [UsesOnly] at forbidden
    simp [via,gapCost,if_neg forbidden]
  | cons x xs ih =>
    by_cases h : edge u x = true
    · have h' : ¬ UsesOnly edge x v xs := fun b => forbidden ⟨h,b⟩
      have tail := ih x h'
      simp only [via,gapCost,if_pos h,List.length_cons]
      omega
    · have tail := gap_min_cost edge penalty hp x v xs
      simp only [via,gapCost,if_neg h,List.length_cons]
      omega

def HasHamiltonianCycle (edge : V → V → Bool) (n : ℕ) : Prop :=
  ∃ r : V, ∃ xs : List V, Tour r xs ∧ xs.length+1=n ∧ UsesOnly edge r r xs

/-- A multiplicative approximation algorithm on these cost matrices provides
a Hamiltonian-cycle decision procedure by testing the returned tour's cost.
This theorem is about the gap; the computation model for polynomial time
can be supplied separately. -/
theorem hamiltonian_gap (edge : V → V → Bool) (ratio n : ℕ) (r : V) (xs : List V)
    (candidate : Tour r xs) (size : xs.length+1=n)
    (approx : ∀ (s : V) (ys : List V), Tour s ys → ys.length+1=n →
      via (gapCost edge (ratio*n+1)) r r xs ≤
        ratio * via (gapCost edge (ratio*n+1)) s s ys) :
    HasHamiltonianCycle edge n ↔ via (gapCost edge (ratio*n+1)) r r xs ≤ ratio*n := by
  constructor
  · rintro ⟨s,ys,ht,hsize,he⟩
    simpa [gap_yes_cost _ _ _ _ _ he,hsize] using approx s ys ht hsize
  · intro h
    refine ⟨r,xs,candidate,size,?_⟩
    by_contra no
    have low := gap_no_cost edge (ratio*n+1) (by omega) r r xs no
    omega

end CLRS.ApproximationAlgorithms.TSP
