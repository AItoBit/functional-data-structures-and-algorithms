import Heap.TableauSort

namespace CLRS.Heap.Tableau

variable {α : Type*} [LinearOrder α]

/-- At every recursive step exactly one of the two remaining dimensions
drops by one. The final examination costs one. -/
theorem repair_steps {m n} (A : Grid α) (p : Cell) (hp : Inside m n p) :
    (repair m n A p).2 + 1 ≤ budget m n p := by
  have pos : 2 ≤ budget m n p := by obtain ⟨h₁,h₂⟩ := hp; unfold budget; omega
  rw [repair]
  split
  · exact pos
  · next q e =>
    split
    · have h := repair_steps (swap A p q) q (next_inside e).1
      have g := next_decrease e
      dsimp only
      omega
    · exact pos
termination_by budget m n p
decreasing_by have := next_decrease (by assumption : next m n A p = some _); omega

theorem row_walk [OrderTop α] (n c : ℕ) (hc : c < n) (A : Grid α)
    (hole : A (0,c) = ⊤)
    (finite : ∀ j, c < j → j < n → A (0,j) < ⊤) :
    (repair 1 n A (0,c)).2 = n-c := by
  rw [repair]
  have nd : ¬ Inside 1 n (down (0,c)) := by simp [Inside,down]
  by_cases hs : c+1 < n
  · have hnext : next 1 n A (0,c) = some (0,c+1) := by
      unfold next
      rw [if_neg nd,if_pos (show Inside 1 n (right (0,c)) from ⟨by simp [right],hs⟩)]
      rfl
    rw [hnext]
    dsimp only
    have hlt : A (0,c+1) < A (0,c) := by rw [hole]; exact finite _ (by omega) hs
    rw [if_pos hlt]
    have he := row_walk n (c+1) hs (swap A (0,c) (0,c+1))
      (by unfold swap put; rw [if_pos rfl,hole])
      (by
        intro j hj hjn
        have h₁ : (0,j) ≠ ((0,c+1) : Cell) := by intro e; have t := congrArg Prod.snd e; simp at t; omega
        have h₂ : (0,j) ≠ ((0,c) : Cell) := by intro e; have t := congrArg Prod.snd e; simp at t; omega
        simpa [swap,put,h₁,h₂] using finite j (by omega) hjn)
    dsimp only
    rw [he]; omega
  · have hnext : next 1 n A (0,c) = none := by
      unfold next
      rw [if_neg nd,if_neg (show ¬ Inside 1 n (right (0,c)) from fun h => hs h.2)]
    rw [hnext]
    dsimp only
    omega
termination_by n-c
decreasing_by omega

def work (p : ℕ) : ℕ := p-1

theorem recurrence (p : ℕ) (h : 2 ≤ p) : work (p+1) = work p + 1 := by
  unfold work
  omega

theorem work_two : work 2 = 1 := rfl

/-- The worst-case local step count over nonempty inputs and all positive
dimensions with sum p is exactly p−1. A one-row tableau attains it. -/
theorem worst (p : ℕ) (hp : 2 ≤ p) :
    IsGreatest {k : ℕ | ∃ (m n : ℕ) (A : Grid (WithTop ℕ)),
      0 < m ∧ 0 < n ∧ m+n = p ∧ Valid m n A ∧ A (0,0) ≠ ⊤ ∧ (extract m n A).2.2 = k}
      (work p) := by
  constructor
  · let A : Grid (WithTop ℕ) := fun _ => 0
    refine ⟨1,p-1,A,by omega,by omega,by omega,fun _ _ _ _ => le_rfl,by simp [A],?_⟩
    unfold extract
    exact (row_walk (p-1) 0 (by omega) (put A (0,0) ⊤)
      (by unfold put; rw [if_pos rfl])
      (by
        intro j hj _
        unfold put
        rw [if_neg (show (0,j) ≠ ((0,0) : Cell) by intro e; have t := congrArg Prod.snd e; simp at t; omega)]
        simp [A])).trans (Nat.sub_zero _)
  · rintro k ⟨m,n,A,hm,hn,hp',_,_,rfl⟩
    have e := repair_steps (put A (0,0) ⊤) (0,0) (m:=m) (n:=n) ⟨hm,hn⟩
    unfold extract work
    simp only [budget,Nat.sub_zero] at e ⊢
    omega

end CLRS.Heap.Tableau
