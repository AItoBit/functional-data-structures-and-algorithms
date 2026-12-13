import OrderStats.AltBridge

/-! # Count actual comparisons along the priority-driven rank path -/
namespace CLRS.OrderStats.Alt
open Finset CLRS.Quick.Expect
variable {n : ℕ}

def child (S : Finset (Fin n)) (k x : Fin n) : Finset (Fin n) :=
  if k < x then S.filter (· < x) else if x < k then S.filter (x < ·) else ∅

theorem child_subset (S : Finset (Fin n)) (k x : Fin n) : child S k x ⊆ S := by
  unfold child
  split_ifs
  · exact filter_subset _ _
  · exact filter_subset _ _
  · exact empty_subset _

theorem child_pivot_out (S : Finset (Fin n)) (k x : Fin n) : x ∉ child S k x := by
  unfold child
  split_ifs <;> simp

theorem child_lt {S : Finset (Fin n)} {k x : Fin n} (hx : x ∈ S) :
    (child S k x).card < S.card := by
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  exact ⟨child_subset S k x,fun E => child_pivot_out S k x (E.symm ▸ hx)⟩

/-- All current comparisons, recorded as an increasing pair. -/
def star (S : Finset (Fin n)) (x : Fin n) : Finset (Fin n × Fin n) :=
  (S ×ˢ S).filter fun z => z.1 < z.2 ∧ (z.1 = x ∨ z.2 = x)

theorem star_card {S : Finset (Fin n)} {x : Fin n} (hx : x ∈ S) :
    (star S x).card = S.card - 1 := by
  classical
  let pair (i : Fin n) := (min x i,max x i)
  have E : (S.erase x).image pair = star S x := by
    ext ⟨i,j⟩
    constructor
    · intro h
      obtain ⟨a,ha,e⟩ := mem_image.mp h
      have ⟨ne,as⟩ := mem_erase.mp ha
      rcases lt_or_gt_of_ne ne with H|H
      · simp [pair,min_eq_right H.le,max_eq_left H.le] at e
        obtain ⟨rfl,rfl⟩ := e
        simp [star,as,hx,H]
      · simp [pair,min_eq_left H.le,max_eq_right H.le] at e
        obtain ⟨rfl,rfl⟩ := e
        simp [star,as,hx,H]
    · intro h
      have ⟨hs,he⟩ := mem_filter.mp h
      have ⟨hi,hj⟩ := mem_product.mp hs
      rcases he.2 with rfl|rfl
      · exact mem_image.mpr ⟨j,mem_erase.mpr ⟨he.1.ne',hj⟩,by simp [pair,min_eq_left he.1.le,max_eq_right he.1.le]⟩
      · exact mem_image.mpr ⟨i,mem_erase.mpr ⟨he.1.ne,hi⟩,by simp [pair,min_eq_right he.1.le,max_eq_left he.1.le]⟩
  have I : Function.Injective pair := by
    intro i j e
    have H := congrArg Prod.fst e
    have K := congrArg Prod.snd e
    unfold pair at H K
    rcases le_total i x with a|a <;> rcases le_total j x with b|b <;>
      simp only [min_eq_right a,min_eq_right b,max_eq_left a,max_eq_left b,
        min_eq_left a,min_eq_left b,max_eq_right a,max_eq_right b] at H K
    · exact H
    · exact H.trans K
    · exact K.trans H
    · exact K
  rw [← E,card_image_of_injective _ I,card_erase_of_mem hx]

def trace (p : Order n) (k : Fin n) (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  if h : k ∈ S then
    let x := pivot p S ⟨k,h⟩
    star S x ∪ Alt.trace p k (child S k x)
  else ∅
termination_by S.card
decreasing_by exact child_lt (pivot_mem p S ⟨k,h⟩)

theorem tested_in {p : Order n} {k i j : Fin n} {S : Finset (Fin n)}
    (h : i < j) : Alt.tested p k i j S → i ∈ S ∧ j ∈ S ∧ k ∈ S := by
  intro H
  exact ⟨((tested_iff p k i j h S).mp H).1,((tested_iff p k i j h S).mp H).2.1,
    ((tested_iff p k i j h S).mp H).2.2.1⟩

theorem trace_iff (p : Order n) (k i j : Fin n) (S : Finset (Fin n)) :
    (i,j) ∈ Alt.trace p k S ↔ i < j ∧ Alt.tested p k i j S := by
  rw [Alt.trace]
  by_cases hk : k ∈ S
  · rw [dif_pos hk]
    let x := pivot p S ⟨k,hk⟩
    have hx : x ∈ S := pivot_mem p S ⟨k,hk⟩
    change (i,j) ∈ star S x ∪ Alt.trace p k (child S k x) ↔ _
    rw [mem_union, trace_iff p k i j (child S k x)]
    have starEq : (i,j) ∈ star S x ↔ i ∈ S ∧ j ∈ S ∧ i < j ∧ (i = x ∨ j = x) := by
      simp only [star,mem_filter,mem_product,and_assoc]
    rw [starEq]
    constructor
    · rintro (⟨hi,hj,hlt,ep⟩|⟨hlt,ht⟩)
      · exact ⟨hlt,by rw [Alt.tested,dif_pos hi,if_pos ⟨hj,hk⟩]; exact if_pos ep ▸ trivial⟩
      · obtain ⟨hi,hj,hk'⟩ := tested_in hlt ht
        have hI := child_subset S k x hi
        have hJ := child_subset S k x hj
        refine ⟨hlt,?_⟩
        rw [Alt.tested,dif_pos hI,if_pos ⟨hJ,hk⟩]
        change (if i = x ∨ j = x then True else
          if i < x ∧ j < x ∧ k < x then Alt.tested p k i j (S.filter (· < x)) else
          if x < i ∧ x < j ∧ x < k then Alt.tested p k i j (S.filter (x < ·)) else False)
        by_cases h : k < x
        · rw [child,if_pos h] at hi hj ht
          have a := (mem_filter.mp hi).2
          have b := (mem_filter.mp hj).2
          rwa [if_neg (not_or.mpr ⟨a.ne,b.ne⟩),if_pos ⟨a,b,h⟩]
        · by_cases h' : x < k
          · rw [child,if_neg h,if_pos h'] at hi hj ht
            have a := (mem_filter.mp hi).2
            have b := (mem_filter.mp hj).2
            rwa [if_neg (not_or.mpr ⟨a.ne',b.ne'⟩),
              if_neg (fun H => h H.2.2),if_pos ⟨a,b,h'⟩]
          · simp [child,h,h'] at hi
    · rintro ⟨hlt,ht⟩
      obtain ⟨hi,hj,_⟩ := tested_in hlt ht
      rw [Alt.tested,dif_pos hi,if_pos ⟨hj,hk⟩] at ht
      change (if i = x ∨ j = x then True else
        if i < x ∧ j < x ∧ k < x then Alt.tested p k i j (S.filter (· < x)) else
        if x < i ∧ x < j ∧ x < k then Alt.tested p k i j (S.filter (x < ·)) else False) at ht
      split at ht
      · next h => exact Or.inl ⟨hi,hj,hlt,h⟩
      · split at ht
        · next h => exact Or.inr ⟨hlt,by rwa [child,if_pos h.2.2]⟩
        · split at ht
          · next h => exact Or.inr ⟨hlt,by rwa [child,if_neg h.2.2.asymm,if_pos h.2.2]⟩
          · exact ht.elim
  · simp only [dif_neg hk, not_mem_empty, false_iff]
    exact fun h => hk (tested_in h.1 h.2).2.2
termination_by S.card
decreasing_by exact child_lt (pivot_mem p S ⟨k,hk⟩)

def comparisonsWork (p : Order n) (k : Fin n) (S : Finset (Fin n)) : ℕ :=
  if h : k ∈ S then
    let x := pivot p S ⟨k,h⟩
    S.card - 1 + comparisonsWork p k (child S k x)
  else 0
termination_by S.card
decreasing_by exact child_lt (pivot_mem p S ⟨k,h⟩)

theorem work_card (p : Order n) (k : Fin n) (S : Finset (Fin n)) :
    comparisonsWork p k S = (Alt.trace p k S).card := by
  rw [comparisonsWork,Alt.trace]
  by_cases hk : k ∈ S
  · rw [dif_pos hk,dif_pos hk]
    let x := pivot p S ⟨k,hk⟩
    have hx : x ∈ S := pivot_mem p S ⟨k,hk⟩
    have H : Disjoint (star S x) (Alt.trace p k (child S k x)) := by
      apply disjoint_left.mpr
      intro z ha hb
      obtain ⟨a,b⟩ := tested_in ((trace_iff p k z.1 z.2 _).mp hb).1 ((trace_iff p k z.1 z.2 _).mp hb).2
      rcases (mem_filter.mp ha).2.2 with e|e
      · exact child_pivot_out S k x (e ▸ a)
      · exact child_pivot_out S k x (e ▸ b.1)
    change S.card - 1 + comparisonsWork p k (child S k x) = #(star S x ∪ Alt.trace p k (child S k x))
    rw [card_union_of_disjoint H,star_card hx,work_card p k (child S k x)]
  · simp [hk]
termination_by S.card
decreasing_by exact child_lt (pivot_mem p S ⟨k,hk⟩)

theorem work_indicators (p : Order n) (k : Fin n) :
    (comparisonsWork p k univ : ℝ) = totalX k p := by
  classical
  have E : Alt.trace p k univ = univ.filter (fun z => z.1 < z.2 ∧ Alt.tested p k z.1 z.2 univ) := by
    ext ⟨i,j⟩
    simpa using trace_iff p k i j univ
  simp only [work_card,E,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    Fintype.sum_prod_type,totalX,X]

end CLRS.OrderStats.Alt
