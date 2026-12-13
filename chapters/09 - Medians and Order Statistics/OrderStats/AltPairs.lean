import Quick.ExpectTrace

/-! # The pair indicator for randomized selection

Ranks start at zero. Fix a uniformly random priority permutation once.
The least-priority rank in each retained subproblem is its pivot.
-/
namespace CLRS.OrderStats.Alt
open Finset CLRS.Quick.Expect
variable {n : ℕ}

def tested (p : Order n) (k i j : Fin n) (S : Finset (Fin n)) : Prop :=
  if _hi : i ∈ S then if j ∈ S ∧ k ∈ S then
    let x := pivot p S ⟨i,_hi⟩
    if i = x ∨ j = x then True
    else if i < x ∧ j < x ∧ k < x then tested p k i j (S.filter (· < x))
    else if x < i ∧ x < j ∧ x < k then tested p k i j (S.filter (x < ·))
    else False
  else False else False
termination_by S.card
decreasing_by
  · exact (side_smaller (pivot_mem p S ⟨i,_hi⟩)).1
  · exact (side_smaller (pivot_mem p S ⟨i,_hi⟩)).2

def enclosing (k i j : Fin n) := Icc (min k i) (max k j)

theorem tested_iff (p : Order n) (k i j : Fin n) (hij : i < j)
    (S : Finset (Fin n)) :
    tested p k i j S ↔ i ∈ S ∧ j ∈ S ∧ k ∈ S ∧
      ((∀ a ∈ S ∩ enclosing k i j, p i ≤ p a) ∨
       (∀ a ∈ S ∩ enclosing k i j, p j ≤ p a)) := by
  rw [tested]
  by_cases hi : i ∈ S
  · rw [dif_pos hi]
    by_cases hjk : j ∈ S ∧ k ∈ S
    · obtain ⟨hj,hk⟩ := hjk
      rw [if_pos ⟨hj,hk⟩]
      simp only [hi,hj,hk,true_and]
      let x := pivot p S ⟨i,hi⟩
      change (if i = x ∨ j = x then True else
        if i < x ∧ j < x ∧ k < x then tested p k i j (S.filter (· < x)) else
        if x < i ∧ x < j ∧ x < k then tested p k i j (S.filter (x < ·)) else False) ↔ _
      have hx := pivot_mem p S ⟨i,hi⟩
      have hm (a : Fin n) (ha : a ∈ S) : p x ≤ p a := pivot_min p S ⟨i,hi⟩ ha
      by_cases endp : i = x ∨ j = x
      · rw [if_pos endp, true_iff]
        rcases endp with e|e
        · exact Or.inl (fun a ha => e ▸ hm a (mem_inter.mp ha).1)
        · exact Or.inr (fun a ha => e ▸ hm a (mem_inter.mp ha).1)
      rw [if_neg endp]
      by_cases hlt : max k j < x
      · have hkx := (le_max_left k j).trans_lt hlt
        have hjx := (le_max_right k j).trans_lt hlt
        have hix := hij.trans hjx
        rw [if_pos ⟨hix,hjx,hkx⟩,tested_iff p k i j hij (S.filter (· < x))]
        simp only [mem_filter,hi,hj,hk,hix,hjx,hkx,and_self,true_and]
        have eq : S.filter (· < x) ∩ enclosing k i j = S ∩ enclosing k i j := by
          ext a
          simp only [mem_inter,mem_filter,and_assoc]
          exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(mem_Icc.mp h.2).2.trans_lt hlt,h.2⟩⟩
        rw [eq]
      rw [if_neg (fun H => hlt (max_lt H.2.2 H.2.1))]
      by_cases hgt : x < min k i
      · have hxk := hgt.trans_le (min_le_left k i)
        have hxi := hgt.trans_le (min_le_right k i)
        have hxj := hxi.trans hij
        rw [if_pos ⟨hxi,hxj,hxk⟩,tested_iff p k i j hij (S.filter (x < ·))]
        simp only [mem_filter,hi,hj,hk,hxi,hxj,hxk,and_self,true_and]
        have eq : S.filter (x < ·) ∩ enclosing k i j = S ∩ enclosing k i j := by
          ext a
          simp only [mem_inter,mem_filter,and_assoc]
          exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hgt.trans_le (mem_Icc.mp h.2).1,h.2⟩⟩
        rw [eq]
      rw [if_neg (fun H => hgt (lt_min H.2.2 H.1)),false_iff]
      have hxm : x ∈ S ∩ enclosing k i j :=
        mem_inter.mpr ⟨hx,mem_Icc.mpr ⟨le_of_not_gt hgt,le_of_not_gt hlt⟩⟩
      rintro (a|a)
      · exact endp (Or.inl (p.injective ((a x hxm).antisymm (hm i hi))))
      · exact endp (Or.inr (p.injective ((a x hxm).antisymm (hm j hj))))
    · rw [if_neg hjk]
      exact ⟨False.elim,fun h => hjk ⟨h.2.1,h.2.2.1⟩⟩
  · simp [hi]
termination_by S.card
decreasing_by
  · exact (side_smaller (pivot_mem p S ⟨i,hi⟩)).1
  · exact (side_smaller (pivot_mem p S ⟨i,hi⟩)).2

noncomputable section

def X {n : ℕ} (k i j : Fin n) (p : Order n) : ℝ := by
  classical
  exact if i < j ∧ Alt.tested p k i j univ then 1 else 0

theorem span_mem {n : ℕ} (k i j : Fin n) (hij : i < j) :
    i ∈ enclosing k i j ∧ j ∈ enclosing k i j := by
  exact ⟨mem_Icc.mpr ⟨min_le_right _ _,hij.le.trans (le_max_right _ _)⟩,
    mem_Icc.mpr ⟨(min_le_right _ _).trans hij.le,le_max_right _ _⟩⟩

theorem X_first (k i j : Fin n) (hij : i < j) (p : Order n) :
    X k i j p = first (enclosing k i j) i p + first (enclosing k i j) j p := by
  classical
  have E := Alt.tested_iff p k i j hij univ
  simp only [univ_inter,mem_univ,true_and] at E
  obtain ⟨hi,hj⟩ := span_mem k i j hij
  unfold X first
  by_cases h : ∀ a ∈ enclosing k i j, p i ≤ p a
  · have h' : ¬ ∀ a ∈ enclosing k i j, p j ≤ p a := fun g =>
      hij.ne (p.injective ((h j hj).antisymm (g i hi)))
    simp only [if_pos (show i < j ∧ Alt.tested p k i j univ from ⟨hij,E.mpr (Or.inl h)⟩),if_pos h,if_neg h',add_zero]
  · by_cases h' : ∀ a ∈ enclosing k i j, p j ≤ p a
    · simp only [if_pos (show i < j ∧ Alt.tested p k i j univ from ⟨hij,E.mpr (Or.inr h')⟩),if_neg h,if_pos h',zero_add]
    · have H : ¬ (i < j ∧ Alt.tested p k i j univ) := fun z => (not_or.mpr ⟨h,h'⟩) (E.mp z.2)
      simp only [if_neg H,if_neg h,if_neg h',zero_add]

def spanLength (k i j : Fin n) := (max k j).val - (min k i).val + 1

/-- 9-4(a). The endpoint pivot must be the first member of the span of
both endpoints and the target. -/
theorem mean_indicator (k i j : Fin n) (hij : i < j) :
    mean (X k i j) = 2 / spanLength k i j := by
  obtain ⟨hi,hj⟩ := span_mem k i j hij
  have H := first_probability hi
  have K := first_probability hj
  have E : (enclosing k i j).card = spanLength k i j := by
    unfold enclosing spanLength
    rw [Fin.card_Icc]
    have e : (min k i).val ≤ (max k j).val := (min_le_right k i).trans (hij.le.trans (le_max_right k j))
    omega
  unfold mean at *
  simp_rw [X_first k i j hij, sum_add_distrib, add_div, H,K,E]
  ring

end
end CLRS.OrderStats.Alt
