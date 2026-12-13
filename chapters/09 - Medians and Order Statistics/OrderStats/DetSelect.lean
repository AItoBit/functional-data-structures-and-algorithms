import OrderStats.DetRank

/-! # Median-of-medians selection

Public ranks are zero-based. The middle of an even-sized group is its
lower median. The work counter charges group sorting and partition scans
in the usual comparison-and-movement model.
-/
namespace CLRS.OrderStats.Det

variable {α : Type*} [LinearOrder α]

/-- Every recursive call strictly decreases the length. The insertion-sort
fallback also handles small inputs and degenerate group sizes. -/
def run (k : ℕ) (xs : List α) (rank : ℕ) : Option α × ℕ :=
  if _hk : 0 < k ∧ 140 ≤ xs.length then
    let m := medians k xs
    if _hm : m.length < xs.length then
      let p := run k m ((m.length-1)/2)
      match _he : p.1 with
      | none => ((xs.insertionSort (· ≤ ·))[rank]?, p.2 + xs.length^2)
      | some x =>
        if _hx : x ∈ xs then
          let b := if rank < countLT x xs then run k (low x xs) rank
                   else if countLE x xs ≤ rank then run k (high x xs) (rank-countLE x xs)
                   else (some x,0)
          (b.1, p.2 + b.2 + (k+3)*xs.length)
        else ((xs.insertionSort (· ≤ ·))[rank]?, p.2 + xs.length^2)
    else ((xs.insertionSort (· ≤ ·))[rank]?, xs.length^2)
  else ((xs.insertionSort (· ≤ ·))[rank]?, xs.length^2)
termination_by xs.length
decreasing_by
  · exact _hm
  · exact low_shrinks _hx
  · exact high_shrinks _hx

def select (k : ℕ) (xs : List α) (rank : ℕ) : Option α := (run k xs rank).1

theorem fallback_correct (xs : List α) {rank : ℕ} (h : rank < xs.length) :
    ∃ x, (xs.insertionSort (· ≤ ·))[rank]? = some x ∧ IsRank xs rank x := by
  have E : rank < (xs.insertionSort (· ≤ ·)).length := by
    rwa [(List.perm_insertionSort (· ≤ ·) _).length_eq]
  have e : (xs.insertionSort (· ≤ ·))[rank]? = some ((xs.insertionSort (· ≤ ·))[rank]) :=
    List.getElem?_eq_getElem E
  exact ⟨_,e,sorted_get_rank xs e⟩

theorem select_correct (k : ℕ) (xs : List α) {rank : ℕ} (h : rank < xs.length) :
    ∃ x, select k xs rank = some x ∧ IsRank xs rank x := by
  unfold select
  rw [run]
  split <;> try exact fallback_correct xs h
  rename_i H
  generalize he : medians k xs = m
  dsimp only
  split <;> try exact fallback_correct xs h
  rename_i hm
  split <;> try exact fallback_correct xs h
  rename_i x _
  split <;> try exact fallback_correct xs h
  rename_i hx
  dsimp only
  split
  · rename_i r
    have rr : rank < (low x xs).length := by rwa [countLT_eq] at r
    obtain ⟨y,e,hy⟩ := select_correct k (low x xs) rr
    exact ⟨y,e,low_rank hy⟩
  · rename_i r
    split
    · rename_i R
      have rr : rank-countLE x xs < (high x xs).length := by
        have := split_length x xs
        omega
      obtain ⟨y,e,hy⟩ := select_correct k (high x xs) rr
      exact ⟨y,e,high_rank R hy⟩
    · exact ⟨x,rfl,by unfold IsRank; omega⟩
termination_by xs.length
decreasing_by
  all_goals first | exact low_shrinks (by assumption) | exact high_shrinks (by assumption)

theorem medians_pos (k : ℕ) (hk : 0 < k) {xs : List α} (hx : 0 < xs.length) :
    0 < (medians k xs).length := by
  rw [medians_length,groups_length k hk]
  exact (Nat.le_div_iff_mul_le hk).mpr (by simp; omega)

theorem medians_shrinks (k : ℕ) (hk : 2 ≤ k) {xs : List α} (hx : 2 ≤ xs.length) :
    (medians k xs).length < xs.length := by
  rw [medians_length,groups_length k (by omega)]
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).2
  have E := Nat.mul_le_mul_right (xs.length-1) hk
  have F : xs.length*k = k + (k*(xs.length-1)) := by
    rw [show xs.length = 1+(xs.length-1) by omega, Nat.add_mul, Nat.one_mul, Nat.mul_comm (xs.length-1) k]
    congr 2; omega
  rw [F]
  rw [Nat.two_mul] at E
  omega

end CLRS.OrderStats.Det
