import SearchTrees.Cursor

namespace CLRS.SearchTrees

namespace Query

open Navigation

/-- Searches by comparing the query to the current node and taking one child. -/
def search [LinearOrder α] (k : α) : Tree α → List (Frame α) → Option (Cursor α) × ℕ
  | .empty, _ => (none, 0)
  | .node l x r, p =>
    if k = x then (some ⟨l,x,r,p⟩, 1)
    else
      let ans := if k < x then search k l (.fromLeft x r :: p)
        else search k r (.fromRight l x :: p)
      (ans.1, ans.2 + 1)

def searchLoop [LinearOrder α] (k : α) : ℕ → Tree α → List (Frame α) → ℕ → Option (Cursor α) × ℕ
  | 0, _, _, cost => (none, cost)
  | _ + 1, .empty, _, cost => (none, cost)
  | n + 1, .node l x r, p, cost =>
    if k = x then (some ⟨l,x,r,p⟩, cost + 1)
    else if k < x then searchLoop k n l (.fromLeft x r :: p) (cost+1)
    else searchLoop k n r (.fromRight l x :: p) (cost+1)

theorem searchLoop_eq [LinearOrder α] (k : α) (t : Tree α) (p : List (Frame α))
    (fuel cost : ℕ) (h : height t ≤ fuel) :
    searchLoop k fuel t p cost = ((search k t p).1, cost + (search k t p).2) := by
  induction t generalizing p fuel cost with
  | empty => cases fuel <;> simp [searchLoop, search]
  | node l x r ihl ihr =>
    cases fuel with
    | zero => simp [height] at h
    | succ fuel =>
      have hl := Nat.le_max_left (height l) (height r)
      have hr := Nat.le_max_right (height l) (height r)
      simp only [height] at h
      by_cases eq : k = x
      · simp [searchLoop, search, eq]
      · by_cases less : k < x
        · simp only [searchLoop, search, if_neg eq, if_pos less]
          rw [ihl _ _ _ (by omega)]
          simp only [Nat.succ_eq_add_one, Nat.add_right_comm, Nat.add_assoc, Nat.add_comm,
            Nat.add_left_comm]
        · simp only [searchLoop, search, if_neg eq, if_neg less]
          rw [ihr _ _ _ (by omega)]
          simp only [Nat.succ_eq_add_one, Nat.add_right_comm, Nat.add_assoc, Nat.add_comm,
            Nat.add_left_comm]

theorem search_key [LinearOrder α] (k : α) (t : Tree α) (p : List (Frame α))
    (h : Valid t) : (search k t p).1.map Cursor.key = if k ∈ inorder t then some k else none := by
  induction t generalizing p with
  | empty => rfl
  | node l x r ihl ihr =>
    obtain ⟨vl, vr, hl, hr⟩ := (valid_node l x r).mp h
    by_cases eq : k = x
    · simp [search, eq, inorder]
    · by_cases less : k < x
      · have nr : k ∉ inorder r := fun m => (not_lt_of_ge (le_of_lt less)) (hr k m)
        simp [search, eq, less, inorder, ihl _ vl, nr]
      · have nl : k ∉ inorder l := fun m => less (hl k m)
        simp [search, eq, less, inorder, ihr _ vr, nl]

theorem search_cost [LinearOrder α] (k : α) (t : Tree α) (p : List (Frame α)) :
    (search k t p).2 ≤ height t := by
  induction t generalizing p with
  | empty => exact Nat.le_refl _
  | node l x r ihl ihr =>
    by_cases eq : k = x
    · simp [search, eq, height]
    · by_cases less : k < x
      · simp only [search, if_neg eq, if_pos less, height]
        exact Nat.add_le_add_right ((ihl _).trans (Nat.le_max_left _ _)) _
      · simp only [search, if_neg eq, if_neg less, height]
        exact Nat.add_le_add_right ((ihr _).trans (Nat.le_max_right _ _)) _

theorem leftmost_cost (l : Tree α) (x : α) (r : Tree α) (p : List (Frame α)) :
    (leftmost l x r p).2 ≤ height l := by
  induction l generalizing x r p with
  | empty => exact Nat.le_refl _
  | node a y b ih _ =>
    exact Nat.add_le_add_right ((ih y b (.fromLeft x r :: p)).trans (Nat.le_max_left _ _)) _

theorem rightmost_cost (l : Tree α) (x : α) (r : Tree α) (p : List (Frame α)) :
    (rightmost l x r p).2 ≤ height r := by
  induction r generalizing l x p with
  | empty => exact Nat.le_refl _
  | node a y b _ ih =>
    exact Nat.add_le_add_right ((ih a y (.fromRight l x :: p)).trans (Nat.le_max_right _ _)) _

theorem ascendNext_cost (t : Tree α) (p : List (Frame α)) :
    (ascendNext t p).2 ≤ p.length := by
  induction p generalizing t with
  | nil => exact Nat.le_refl _
  | cons f p ih =>
    cases f with
    | fromLeft x r => simp [ascendNext]
    | fromRight l x => exact Nat.add_le_add_right (ih (.node l x t)) _

theorem ascendPrev_cost (t : Tree α) (p : List (Frame α)) :
    (ascendPrev t p).2 ≤ p.length := by
  induction p generalizing t with
  | nil => exact Nat.le_refl _
  | cons f p ih =>
    cases f with
    | fromLeft x r => exact Nat.add_le_add_right (ih (.node t x r)) _
    | fromRight l x => simp [ascendPrev]

theorem next_cost (c : Cursor α) :
    (next c).2 ≤ max c.parents.length (height (.node c.left c.key c.right)) := by
  cases c with
  | mk l x r p =>
    cases r with
    | empty => exact (ascendNext_cost (.node l x .empty) p).trans (Nat.le_max_left _ _)
    | node a y b =>
      apply Nat.le_trans _ (Nat.le_max_right _ _)
      have h := leftmost_cost a y b (.fromRight l x :: p)
      have hab := Nat.le_max_left (height a) (height b)
      have hroot := Nat.le_max_right (height l) (height (.node a y b))
      simp only [next, height] at *
      omega

theorem prev_cost (c : Cursor α) :
    (prev c).2 ≤ max c.parents.length (height (.node c.left c.key c.right)) := by
  cases c with
  | mk l x r p =>
    cases l with
    | empty => exact (ascendPrev_cost (.node .empty x r) p).trans (Nat.le_max_left _ _)
    | node a y b =>
      apply Nat.le_trans _ (Nat.le_max_right _ _)
      have h := rightmost_cost a y b (.fromLeft x r :: p)
      have hab := Nat.le_max_right (height a) (height b)
      have hroot := Nat.le_max_left (height (.node a y b)) (height r)
      simp only [prev, height] at *
      omega

theorem minimum [LinearOrder α] (t : Tree α) (c : Cursor α)
    (ht : Valid t) (h : (firstNode t).1 = some c) :
    c.key ∈ inorder t ∧ ∀ x ∈ inorder t, c.key ≤ x := by
  have e := firstNode_spec t
  rw [h] at e
  change c.key :: c.after = inorder t at e
  unfold Valid at ht
  rw [← e] at ht ⊢
  refine ⟨by simp, ?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact le_rfl
  · exact ((List.pairwise_cons.mp ht).1 x hx).le

theorem maximum [LinearOrder α] (t : Tree α) (c : Cursor α)
    (ht : Valid t) (h : (lastNode t).1 = some c) :
    c.key ∈ inorder t ∧ ∀ x ∈ inorder t, x ≤ c.key := by
  have e := lastNode_spec t
  rw [h] at e
  change c.key :: c.before = (inorder t).reverse at e
  have sorted : (c.key :: c.before).Pairwise (fun a b => b < a) := by
    rw [e, List.pairwise_reverse]
    exact ht
  refine ⟨List.mem_reverse.mp (e ▸ List.mem_cons_self), ?_⟩
  intro x hx
  have hr : x ∈ c.key :: c.before := e.symm ▸ List.mem_reverse.mpr hx
  rcases List.mem_cons.mp hr with rfl | hx
  · exact le_rfl
  · exact ((List.pairwise_cons.mp sorted).1 x hx).le

end Query
end CLRS.SearchTrees
