import ShortestPaths.BoxesChains

namespace CLRS.ShortestPaths.Boxes

theorem prepared_index {xs : List (List ℤ)} {x : List ℤ} (h : x ∈ xs) :
    ∃ i : Fin (prepare xs).length, ((prepare xs).get i).input = x := by
  have hm : prepareOne x ∈ prepare xs :=
    (prepare_perm xs).mem_iff.mpr (List.mem_map.mpr ⟨x,h,rfl⟩)
  obtain ⟨i,it⟩ := List.get_of_mem hm
  exact ⟨i,congrArg Prepared.input it⟩

theorem list_lifts (xs ys : List (List ℤ)) (sub : ∀ y ∈ ys, y ∈ xs) :
    ∃ is : List (Fin (prepare xs).length),
      is.map (fun i => ((prepare xs).get i).input) = ys := by
  induction ys with
  | nil => exact ⟨[],rfl⟩
  | cons y ys ih =>
    obtain ⟨i, eq⟩ := prepared_index (sub y (by simp))
    obtain ⟨is, tail⟩ := ih (fun q h => sub q (List.mem_cons_of_mem _ h))
    exact ⟨i::is,by rw [List.map_cons,eq,tail]⟩

/-- The output is longest among all nesting orders using the given boxes. -/
theorem longestBoxes_globally_optimal (xs : List (List ℤ))
    (nonempty : ∀ x ∈ xs, x ≠ []) (answer : List (List ℤ))
    (valid : AnswerValid xs answer) :
    answer.length ≤ (longestBoxes xs).length := by
  obtain ⟨is, eq⟩ := list_lifts xs answer valid.1
  cases is with
  | nil => rw [← eq]; simp
  | cons i is =>
    have opt := longestBoxes_optimal xs nonempty i is (eq.symm ▸ valid.2)
    rw [← eq,List.length_map,List.length_cons]
    exact opt

/-- The algorithm precomputes each coordinate sorting and scans all box
pairs. The budget counts up to `d` comparisons per pair, plus at most one
arc relaxation per pair and a constant number of passes over the boxes. -/
def pairBudget (n d : ℕ) : ℕ :=
  n*n*d + n*n + 3*n

theorem pairBudget_quadratic (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    pairBudget n d ≤ 5*(n*n*d) := by
  have h1 : n ≤ n*n := by
    have := Nat.mul_le_mul_left n (show 1 ≤ n by omega)
    simpa using this
  have h2 : n*n ≤ n*n*d := by
    have := Nat.mul_le_mul_left (n*n) (show 1 ≤ d by omega)
    simpa using this
  unfold pairBudget
  omega

end CLRS.ShortestPaths.Boxes
