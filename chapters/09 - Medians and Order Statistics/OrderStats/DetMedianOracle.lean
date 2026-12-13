import OrderStats.DetCost

/-! # Exercise 9.3-5. Selection with a median oracle -/
namespace CLRS.OrderStats.Det

variable {α : Type*} [LinearOrder α]

structure MedianOracle (α : Type*) [LinearOrder α] where
  median : List α → Option α
  work : List α → ℕ
  linear : ℕ
  bound : ∀ xs, work xs ≤ linear*xs.length
  correct : ∀ xs, 0 < xs.length → ∃ p, median xs = some p ∧ IsRank xs ((xs.length-1)/2) p

def fromMedian (M : MedianOracle α) (xs : List α) (i : ℕ) : Option α × ℕ :=
  match M.median xs with
  | none => (none, M.work xs)
  | some p =>
    if _hp : p ∈ xs then
      let r := if i < countLT p xs then fromMedian M (low p xs) i
        else if countLE p xs ≤ i then fromMedian M (high p xs) (i-countLE p xs)
        else (some p,0)
      (r.1, r.2 + M.work xs + xs.length)
    else (none, M.work xs)
termination_by xs.length
decreasing_by
  · exact low_shrinks _hp
  · exact high_shrinks _hp

theorem median_sides {xs : List α} {p : α} (hp : IsRank xs ((xs.length-1)/2) p) :
    2*(low p xs).length ≤ xs.length ∧ 2*(high p xs).length ≤ xs.length := by
  obtain ⟨hl,hh⟩ := hp
  rw [countLT_eq] at hl
  have E := split_length p xs
  omega

theorem fromMedian_correct (M : MedianOracle α) (xs : List α) {i : ℕ} (hi : i < xs.length) :
    ∃ p, (fromMedian M xs i).1 = some p ∧ IsRank xs i p := by
  obtain ⟨p,e,hp⟩ := M.correct xs (by omega)
  have hmem := rank_mem hp
  rw [fromMedian,e]
  simp only [dif_pos hmem]
  split
  · rename_i h
    have H : i < (low p xs).length := by rwa [countLT_eq] at h
    obtain ⟨p',e',h'⟩ := fromMedian_correct M (low p xs) H
    exact ⟨p',e',low_rank h'⟩
  · rename_i h
    split
    · rename_i H
      have hh := split_length p xs
      obtain ⟨p',e',h'⟩ := fromMedian_correct M (high p xs)
        (i:=i-countLE p xs) (by omega)
      exact ⟨p',e',high_rank H h'⟩
    · exact ⟨p,rfl,by unfold IsRank; omega⟩
termination_by xs.length
decreasing_by
  all_goals first | exact low_shrinks (rank_mem hp) | exact high_shrinks (rank_mem hp)

theorem fromMedian_cost (M : MedianOracle α) (xs : List α) (i : ℕ) :
    (fromMedian M xs i).2 ≤ 2*(M.linear+1)*xs.length := by
  by_cases hx : 0 < xs.length
  · obtain ⟨p,e,hp⟩ := M.correct xs hx
    have hmem := rank_mem hp
    obtain ⟨hl,hr⟩ := median_sides hp
    have hw := M.bound xs
    rw [fromMedian,e]
    simp only [dif_pos hmem]
    split
    · have R := fromMedian_cost M (low p xs) i
      have H := Nat.mul_le_mul_left (M.linear+1) hl
      rw [← Nat.mul_assoc,Nat.mul_comm (M.linear+1) 2,Nat.add_mul,Nat.one_mul] at H
      rw [Nat.mul_assoc,Nat.two_mul,Nat.add_mul,Nat.one_mul]
      omega
    · split
      · have R := fromMedian_cost M (high p xs) (i-countLE p xs)
        have H := Nat.mul_le_mul_left (M.linear+1) hr
        rw [← Nat.mul_assoc,Nat.mul_comm (M.linear+1) 2,Nat.add_mul,Nat.one_mul] at H
        rw [Nat.mul_assoc,Nat.two_mul,Nat.add_mul,Nat.one_mul]
        omega
      · rw [Nat.mul_assoc,Nat.two_mul,Nat.add_mul,Nat.one_mul]
        omega
  · have e : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    have hw := M.bound ([] : List α)
    rw [fromMedian]
    cases he : M.median ([] : List α)
    · simpa only [List.length_nil,Nat.mul_zero] using hw
    · simp only [List.not_mem_nil,dif_neg]
      simpa only [List.length_nil,Nat.mul_zero] using hw
termination_by xs.length
decreasing_by
  all_goals first | exact low_shrinks (rank_mem hp) | exact high_shrinks (rank_mem hp)

/-- Instantiate the oracle with the already verified groups-of-five selector. -/
def medianOracleFive : MedianOracle α where
  median xs := select 5 xs ((xs.length-1)/2)
  work xs := (run 5 xs ((xs.length-1)/2)).2
  linear := 200
  bound xs := run_linear _ (Or.inl rfl) _ _
  correct xs h := select_correct _ _ (by omega)

end CLRS.OrderStats.Det
