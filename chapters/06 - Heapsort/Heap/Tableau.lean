import Mathlib.Order.WithBot
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Basic
import Mathlib.Tactic.IntervalCases

/-! Young tableaux have increasing rows and columns. Infinite cells are
represented by the top element of `WithTop`. Coordinates are zero-based. -/
namespace CLRS.Heap.Tableau

abbrev Cell := ℕ × ℕ
abbrev Grid (α : Type*) := Cell → α
def Inside (m n : ℕ) (p : Cell) : Prop := p.1 < m ∧ p.2 < n
def Before (p q : Cell) : Prop := p.1 ≤ q.1 ∧ p.2 ≤ q.2
def Valid [LE α] (m n : ℕ) (A : Grid α) : Prop :=
  ∀ p q, Inside m n q → Before p q → A p ≤ A q

theorem empty_of_first [PartialOrder α] [OrderTop α] {m n} {A : Grid α}
    (h : Valid m n A) (e : A (0,0) = ⊤) :
    ∀ q, Inside m n q → A q = ⊤ := by
  intro q hq
  have t := h (0,0) q hq ⟨Nat.zero_le _,Nat.zero_le _⟩
  rw [e] at t
  exact top_unique t

theorem full_of_last [LinearOrder α] [OrderTop α] {m n} {A : Grid α}
    (h : Valid m n A) (hm : 0 < m) (hn : 0 < n) (e : A (m-1,n-1) < ⊤) :
    ∀ q, Inside m n q → A q < ⊤ := by
  intro q hq
  obtain ⟨a,b⟩ := hq
  exact (h q (m-1,n-1) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩).trans_lt e

def sample : Grid (WithTop ℕ) := fun
  | (0,0) => 2 | (0,1) => 3 | (0,2) => 9 | (0,3) => 14
  | (1,0) => 4 | (1,1) => 8 | (1,2) => 12 | (1,3) => 16
  | (2,0) => 5 | _ => ⊤

theorem sample_valid : Valid 4 4 sample := by
  intro p q hq hp
  have p1 : p.1 < 4 := lt_of_le_of_lt hp.1 hq.1
  have p2 : p.2 < 4 := lt_of_le_of_lt hp.2 hq.2
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  simp only [Inside, Before, Prod.fst, Prod.snd] at *
  obtain ⟨hl,hr⟩ := hq
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    first | omega | exact (by decide)

theorem sample_entries :
    [sample (0,0),sample (0,1),sample (0,2),sample (0,3),sample (1,0),
      sample (1,1),sample (1,2),sample (1,3),sample (2,0)] =
    [2,3,9,14,4,8,12,16,5] := rfl

/-- Search unexamined rows starting at r and columns strictly below c.
Each unsuccessful probe drops one row or column. -/
def search [LinearOrder α] (A : Grid α) (x : α) (m r c : ℕ) : Bool × ℕ :=
  if r < m ∧ 0 < c then
    let a := A (r,c-1)
    if a = x then (true,1)
    else
      let z := if a < x then search A x m (r+1) c else search A x m r (c-1)
      (z.1,z.2+1)
  else (false,0)
termination_by m-r+c
decreasing_by all_goals omega

theorem search_spec [LinearOrder α] {A : Grid α} {x : α} {m n : ℕ}
    (hA : Valid m n A) (r c : ℕ) (hc : c ≤ n) :
    ((search A x m r c).1 = true ↔
      ∃ i j : ℕ, r ≤ i ∧ i < m ∧ j < c ∧ A (i,j) = x) ∧
    (search A x m r c).2 ≤ m-r+c := by
  rw [search]
  split
  · next h =>
    obtain ⟨hr,hp⟩ := h
    dsimp only
    split
    · next eq => exact ⟨⟨fun _ => ⟨r,c-1,le_rfl,hr,by omega,eq⟩,fun _ => rfl⟩,by simp; omega⟩
    split
    · next lt =>
      obtain ⟨he,hb⟩ := search_spec hA (r+1) c hc (x:=x)
      refine ⟨he.trans ⟨?_,?_⟩,by simp; omega⟩
      · rintro ⟨i,j,hi,hm,hj,e⟩
        exact ⟨i,j,by omega,hm,hj,e⟩
      · rintro ⟨i,j,hi,hm,hj,e⟩
        have hn : i ≠ r := by
          intro h
          subst i
          have b := hA (r,j) (r,c-1) ⟨hr,by omega⟩ ⟨le_rfl,by omega⟩
          rw [e] at b
          exact (not_le_of_gt lt) b
        exact ⟨i,j,by omega,hm,hj,e⟩
    · next lt =>
      obtain ⟨he,hb⟩ := search_spec hA r (c-1) (by omega) (x:=x)
      refine ⟨he.trans ⟨?_,?_⟩,by simp; omega⟩
      · rintro ⟨i,j,hi,hm,hj,e⟩
        exact ⟨i,j,hi,hm,by omega,e⟩
      · rintro ⟨i,j,hi,hm,hj,e⟩
        have hn : j ≠ c-1 := by
          intro h
          subst j
          have b := hA (r,c-1) (i,c-1) ⟨hm,by omega⟩ ⟨hi,le_rfl⟩
          rw [e] at b
          exact (by assumption : A (r,c-1) ≠ x) (le_antisymm b (le_of_not_gt lt))
        exact ⟨i,j,hi,hm,by omega,e⟩
  · next h =>
    refine ⟨⟨by simp,?_⟩,by simp⟩
    rintro ⟨i,j,a,b,d,e⟩
    exact (h ⟨by omega,by omega⟩).elim
termination_by m-r+c
decreasing_by all_goals omega

theorem membership [LinearOrder α] {A : Grid α} {x : α} {m n : ℕ}
    (hA : Valid m n A) :
    ((search A x m 0 n).1 = true ↔ ∃ p, Inside m n p ∧ A p = x) ∧
    (search A x m 0 n).2 ≤ m+n := by
  simpa [Inside, Prod.exists, and_assoc] using search_spec (x:=x) hA 0 n le_rfl

end CLRS.Heap.Tableau
