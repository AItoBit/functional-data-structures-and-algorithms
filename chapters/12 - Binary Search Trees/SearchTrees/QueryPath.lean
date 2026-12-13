import SearchTrees.Query

namespace CLRS.SearchTrees.Query

/-- The inspected keys, in comparison order. -/
def trace [LinearOrder α] (k : α) : Tree α → List α
  | .empty => []
  | .node l x r =>
    x :: if k = x then [] else if k < x then trace k l else trace k r

theorem mem_trace [LinearOrder α] (k : α) (t : Tree α) :
    ∀ a ∈ trace k t, a ∈ inorder t := by
  induction t with
  | empty => simp [trace]
  | node l x r ihl ihr =>
    intro a ha
    simp only [trace, List.mem_cons] at ha
    rcases ha with rfl | ha
    · simp [inorder]
    · by_cases eq : k = x
      · simp [eq] at ha
      · by_cases less : k < x
        · exact List.mem_append_left _ (ihl a (by simpa [eq, less] using ha))
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (ihr a (by simpa [eq, less] using ha)))

/-- All keys farther down the path must be in the chosen subtree. -/
def validTrace [LinearOrder α] (k : α) : List α → Bool
  | [] => true
  | x :: xs =>
    if k = x then xs.isEmpty
    else
      (xs.all (fun a => if k < x then decide (a < x) else decide (x < a))) &&
        validTrace k xs

theorem trace_valid [LinearOrder α] (k : α) (t : Tree α) (ht : Valid t) :
    validTrace k (trace k t) = true := by
  induction t with
  | empty => rfl
  | node l x r ihl ihr =>
    obtain ⟨hl, hr, left, right⟩ := (valid_node l x r).mp ht
    by_cases eq : k = x
    · simp [trace, validTrace, eq]
    · by_cases less : k < x
      · simp only [trace, eq, less, if_false, if_true, validTrace, ihl hl, Bool.and_true,
          List.all_eq_true, decide_eq_true_eq]
        exact fun a ha => left a (mem_trace k l a ha)
      · simp only [trace, eq, less, if_false, validTrace, ihr hr, Bool.and_true,
          List.all_eq_true, decide_eq_true_eq]
        exact fun a ha => right a (mem_trace k r a ha)

/-- For a concrete candidate path, attach no off-path nodes. -/
def pathTree [LinearOrder α] (k : α) : List α → Tree α
  | [] => .empty
  | x :: xs =>
    if k < x then .node (pathTree k xs) x .empty else .node .empty x (pathTree k xs)

def pathA : List ℕ := [2,252,401,398,330,344,397,363]
def pathB : List ℕ := [924,220,911,244,898,258,362,363]
def pathC : List ℕ := [925,202,911,240,912,245,363]
def pathD : List ℕ := [2,399,387,219,266,382,381,278,363]
def pathE : List ℕ := [935,278,347,621,299,392,358,363]

theorem exercise_path_valid :
    ∀ p ∈ [pathA,pathB,pathD], Valid (pathTree 363 p) ∧ trace 363 (pathTree 363 p) = p := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> unfold Valid <;> decide

theorem exercise_path_impossible (t : Tree ℕ) (h : Valid t) :
    trace 363 t ≠ pathC ∧ trace 363 t ≠ pathE := by
  have v := trace_valid 363 t h
  have hc : validTrace 363 pathC = false := by decide
  have he : validTrace 363 pathE = false := by decide
  exact ⟨fun eq => by rw [eq, hc] at v; contradiction,
    fun eq => by rw [eq, he] at v; contradiction⟩

end CLRS.SearchTrees.Query
