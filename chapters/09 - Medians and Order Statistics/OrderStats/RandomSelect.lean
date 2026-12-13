import Quick.CoreSort
import Mathlib.Tactic.Linarith

/-! # Randomized selection via Lomuto partition -/

namespace CLRS.OrderStats.RandomSelect

open CLRS.Quick.Core
variable {α : Type*} [LinearOrder α]

/-- At the target position, the key separates all keys on either side.
The weak inequalities retain the interpretation for duplicate keys. -/
def Selected (p t r : ℕ) (A : Arr α) :=
  (∀ i, p ≤ i → i < t → A i ≤ A t) ∧
  ∀ i, t < i → i ≤ r → A t ≤ A i

/-- Selection keeps the target's absolute position throughout.
`t = p + i - 1` when the requested rank is one-based. The first
component exposes the final arrangement for the permutation proof. The
second component counts comparisons. -/
def run (choose : Strategy (α:=α)) (p t r : ℕ) (A : Arr α) : Arr α × ℕ :=
  if h : 0 < p ∧ p < r then
    let z := randomPartition p r A (select choose p r A h.2.le)
    have _bounds := (randomPartition_spec p r A h.2.le (select choose p r A h.2.le)).1
    if t < z.1 then
      let g := run choose p t (z.1-1) z.2
      (g.1, r-p+g.2)
    else if z.1 < t then
      let g := run choose (z.1+1) t r z.2
      (g.1, r-p+g.2)
    else (z.2,r-p)
  else (A,0)
termination_by r+1-p
decreasing_by all_goals have := _bounds.1; have := _bounds.2.1; omega

def selectKey (choose : Strategy (α:=α)) (p r i : ℕ) (A : Arr α) : α :=
  let t := p+i-1
  (run choose p t r A).1 t

/-- At each recursive branch the child contains the absolute target.
Consequently no recursive subarray has length zero. -/
theorem child_nonempty {p t q r : ℕ} (ht : p ≤ t ∧ t ≤ r)
    (pq : p ≤ q) (qr : q ≤ r) :
    (t < q → p ≤ t ∧ t ≤ q-1 ∧ 0 < q-p) ∧
    (q < t → q+1 ≤ t ∧ t ≤ r ∧ 0 < r-q) := by omega

theorem left_lift {p q t r : ℕ} {A B : Arr α} (hq : Parted p q r A)
    (pt : p ≤ t) (tq : t < q)
    (h : Permutes p (q-1) A B) (s : Selected p t (q-1) B) :
    Selected p t r B := by
  refine ⟨s.1,?_⟩
  intro i ti ir
  by_cases iq : i < q
  · exact s.2 i ti (by omega)
  · obtain ⟨a,ap,aq,eq⟩ := h.image pt (by omega : t ≤ q-1)
    have b : B t ≤ A q := by rw [eq]; exact hq.2.2.1 a ap (by omega)
    rw [h.fixed (Or.inr (by omega : q-1 < i))]
    rcases (Nat.le_of_not_gt iq).eq_or_lt with eq|lt
    · simpa only [← eq] using b
    · exact b.trans (hq.2.2.2 i lt ir).le

theorem right_lift {p q t r : ℕ} {A B : Arr α} (hq : Parted p q r A)
    (qt : q < t) (tr : t ≤ r)
    (h : Permutes (q+1) r A B) (s : Selected (q+1) t r B) :
    Selected p t r B := by
  refine ⟨?_,s.2⟩
  intro i pi it
  by_cases qi : q < i
  · exact s.1 i (by omega) it
  · obtain ⟨a,aq,ar,eq⟩ := h.image (by omega : q+1 ≤ t) tr
    have b : A q ≤ B t := by rw [eq]; exact (hq.2.2.2 a (by omega) ar).le
    rw [h.fixed (Or.inl (by omega : i < q+1))]
    rcases (Nat.le_of_not_gt qi).eq_or_lt with e|lt
    · simpa only [e] using b
    · exact (hq.2.2.1 i pi lt).trans b

theorem run_correct (choose : Strategy (α:=α)) (p t r : ℕ) (A : Arr α)
    (hp : 0 < p) (pt : p ≤ t) (tr : t ≤ r) :
    Permutes p r A (run choose p t r A).1 ∧ Selected p t r (run choose p t r A).1 := by
  rw [run]
  split
  · rename_i h
    let z := randomPartition p r A (select choose p r A h.2.le)
    obtain ⟨hz,_,perm⟩ := randomPartition_spec p r A h.2.le (select choose p r A h.2.le)
    change Parted p z.1 r z.2 at hz
    have pq := hz.1
    have qr := hz.2.1
    let answer := if t < z.1 then
      let g := run choose p t (z.1-1) z.2
      (g.1,r-p+g.2)
      else if z.1 < t then
        let g := run choose (z.1+1) t r z.2
        (g.1,r-p+g.2)
      else (z.2,r-p)
    change Permutes p r A answer.1 ∧ Selected p t r answer.1
    dsimp only [answer]
    by_cases tl : t < z.1
    · rw [if_pos tl]
      have h₁ := run_correct choose p t (z.1-1) z.2 hp pt (by omega)
      exact ⟨perm.trans (h₁.1.mono le_rfl (by omega)),left_lift hz pt tl h₁.1 h₁.2⟩
    · rw [if_neg tl]
      by_cases tg : z.1 < t
      · rw [if_pos tg]
        have h₁ := run_correct choose (z.1+1) t r z.2 (by omega) (by omega) tr
        exact ⟨perm.trans (h₁.1.mono (by omega) le_rfl),right_lift hz tg tr h₁.1 h₁.2⟩
      · rw [if_neg tg]
        have e : t = z.1 := by omega
        exact ⟨perm, by rw [e]; exact ⟨hz.2.2.1, fun i h b => (hz.2.2.2 i h b).le⟩⟩
  · rename_i h
    exact ⟨Permutes.refl _ _ _, fun i a b => by omega,fun i a b => by omega⟩
termination_by r+1-p
decreasing_by all_goals dsimp [z] at *; omega

theorem selectKey_correct (choose : Strategy (α:=α)) (p r i : ℕ) (A : Arr α)
    (hp : 0 < p) (hi : 1 ≤ i) (hr : i ≤ r+1-p) :
    ∃ B, Permutes p r A B ∧ Selected p (p+i-1) r B ∧ B (p+i-1) = selectKey choose p r i A := by
  refine ⟨(run choose p (p+i-1) r A).1, ?_⟩
  obtain ⟨h,s⟩ := run_correct choose p (p+i-1) r A hp (by omega) (by omega)
  exact ⟨h,s,rfl⟩

end CLRS.OrderStats.RandomSelect
