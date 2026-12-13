import Quick.ExpectRecurrence
import Mathlib.Data.Finset.Max

/-! # The recursive comparison trace

Each call receives a finite set of ranks. It chooses the least priority pivot,
compares it with every other rank, and recurses on the two strict sides.
-/
namespace CLRS.Quick.Expect
open Finset
variable {n : ℕ}

def pivot (p : Order n) (S : Finset (Fin n)) (h : S.Nonempty) : Fin n :=
  p.symm ((S.image p).min' (h.image p))

theorem pivot_mem (p : Order n) (S : Finset (Fin n)) (h : S.Nonempty) :
    pivot p S h ∈ S := by
  obtain ⟨i,hi,he⟩ := mem_image.mp (min'_mem _ (h.image p))
  have e := congrArg p.symm he
  simp only [Equiv.symm_apply_apply] at e
  unfold pivot
  rw [← e]
  exact hi

theorem pivot_min (p : Order n) (S : Finset (Fin n)) (h : S.Nonempty) {i : Fin n} (hi : i ∈ S) :
    p (pivot p S h) ≤ p i := by
  unfold pivot
  rw [Equiv.apply_symm_apply]
  exact min'_le _ _ (mem_image_of_mem _ hi)

theorem side_smaller {S : Finset (Fin n)} {x : Fin n} (h : x ∈ S) :
    #(S.filter (· < x)) < #S ∧ #(S.filter (x < ·)) < #S := by
  constructor
  · apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
    intro e
    have hx : x ∈ S.filter (· < x) := e.symm ▸ h
    exact (lt_irrefl x) (mem_filter.mp hx).2
  · apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
    intro e
    have hx : x ∈ S.filter (x < ·) := e.symm ▸ h
    exact (lt_irrefl x) (mem_filter.mp hx).2

def tested (p : Order n) (i j : Fin n) (S : Finset (Fin n)) : Prop :=
  if _hi : i ∈ S then if _hj : j ∈ S then
    let x := pivot p S ⟨i,_hi⟩
    if i = x ∨ j = x then True
    else if i < x ∧ j < x then tested p i j (S.filter (· < x))
    else if x < i ∧ x < j then tested p i j (S.filter (x < ·))
    else False
  else False else False
termination_by S.card
decreasing_by
  · exact (side_smaller (pivot_mem p S ⟨i,_hi⟩)).1
  · exact (side_smaller (pivot_mem p S ⟨i,_hi⟩)).2

/-- Only pivots inside the rank interval can decide whether the two
ranks are compared. The first such pivot has the least priority there. -/
theorem tested_iff (p : Order n) (i j : Fin n) (hij : i < j)
    (S : Finset (Fin n)) :
    tested p i j S ↔ i ∈ S ∧ j ∈ S ∧
      ((∀ k ∈ S, i ≤ k → k ≤ j → p i ≤ p k) ∨
       (∀ k ∈ S, i ≤ k → k ≤ j → p j ≤ p k)) := by
  rw [tested]
  by_cases hi : i ∈ S
  · rw [dif_pos hi]
    by_cases hj : j ∈ S
    · rw [dif_pos hj]
      simp only [hi,hj,true_and]
      let x := pivot p S ⟨i,hi⟩
      change (if i = x ∨ j = x then True else
        if i < x ∧ j < x then tested p i j (S.filter (· < x)) else
        if x < i ∧ x < j then tested p i j (S.filter (x < ·)) else False) ↔ _
      have hx := pivot_mem p S ⟨i,hi⟩
      have hm (k : Fin n) (hk : k ∈ S) : p x ≤ p k := pivot_min p S ⟨i,hi⟩ hk
      by_cases endp : i = x ∨ j = x
      · rw [if_pos endp, true_iff]
        rcases endp with e|e
        · exact Or.inl (fun k hk _ _ => e ▸ hm k hk)
        · exact Or.inr (fun k hk _ _ => e ▸ hm k hk)
      rw [if_neg endp]
      by_cases hlt : j < x
      · have hb := hij.trans hlt
        rw [if_pos ⟨hb,hlt⟩,tested_iff p i j hij (S.filter (· < x))]
        simp only [mem_filter,hi,hj,hb,hlt,and_self,true_and]
        have eq (a : Fin n) : (∀ k, k ∈ S ∧ k < x → i ≤ k → k ≤ j → p a ≤ p k) ↔
            ∀ k ∈ S, i ≤ k → k ≤ j → p a ≤ p k :=
          ⟨fun f k hk ia ka => f k ⟨hk,ka.trans_lt hlt⟩ ia ka,fun f k hk => f k hk.1⟩
        rw [eq,eq]
      have hnl : ¬ (i < x ∧ j < x) := fun h => hlt h.2
      rw [if_neg hnl]
      by_cases hgt : x < i
      · have hb := hgt.trans hij
        rw [if_pos ⟨hgt,hb⟩,tested_iff p i j hij (S.filter (x < ·))]
        simp only [mem_filter,hi,hj,hgt,hb,and_self,true_and]
        have eq (a : Fin n) : (∀ k, k ∈ S ∧ x < k → i ≤ k → k ≤ j → p a ≤ p k) ↔
            ∀ k ∈ S, i ≤ k → k ≤ j → p a ≤ p k :=
          ⟨fun f k hk ia ka => f k ⟨hk,hgt.trans_le ia⟩ ia ka,fun f k hk => f k hk.1⟩
        rw [eq,eq]
      have hnr : ¬ (x < i ∧ x < j) := fun h => hgt h.1
      rw [if_neg hnr, false_iff]
      intro h
      have ili := le_of_not_gt hgt
      have jli := le_of_not_gt hlt
      rcases h with a|b
      · exact endp (Or.inl (p.injective ((a x hx ili jli).antisymm (hm i hi))))
      · exact endp (Or.inr (p.injective ((b x hx ili jli).antisymm (hm j hj))))
    · simp [hj]
  · simp [hi]
termination_by S.card
decreasing_by
  · exact (side_smaller (pivot_mem p S ⟨i,hi⟩)).1
  · exact (side_smaller (pivot_mem p S ⟨i,hi⟩)).2

open scoped Classical in
theorem comparison_tested (p : Order n) (i j : Fin n) (hij : i < j) :
    comparison i j p = if tested p i j univ then 1 else 0 := by
  classical
  rw [comparison_indicator hij, tested_iff p i j hij]
  congr 1
  simp [mem_Icc, and_imp]

/-- Record each comparison as an increasing pair of distinct ranks.
This follows the two recursive calls as well as the comparisons at the pivot. -/
def trace (p : Order n) (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  if h : S.Nonempty then
    let x := pivot p S h
    let l := S.filter (· < x)
    let r := S.filter (x < ·)
    (l.image (fun i => (i,x))) ∪ (r.image (fun j => (x,j))) ∪ trace p l ∪ trace p r
  else ∅
termination_by S.card
decreasing_by
  · exact (side_smaller (pivot_mem p S h)).1
  · exact (side_smaller (pivot_mem p S h)).2

theorem tested_members {p : Order n} {i j : Fin n} {S : Finset (Fin n)}
    (h : tested p i j S) : i ∈ S ∧ j ∈ S := by
  by_contra! e
  rw [tested] at h
  by_cases hi : i ∈ S
  · have hj : j ∉ S := e hi
    simp [hi,hj] at h
  · simp [hi] at h

theorem trace_iff (p : Order n) (S : Finset (Fin n)) (i j : Fin n) :
    (i,j) ∈ trace p S ↔ i < j ∧ tested p i j S := by
  rw [trace]
  by_cases h : S.Nonempty
  · rw [dif_pos h]
    let x := pivot p S h
    let l := S.filter (· < x)
    let r := S.filter (x < ·)
    have hx : x ∈ S := pivot_mem p S h
    change (i,j) ∈ ((l.image (fun i => (i,x))) ∪ (r.image (fun j => (x,j))) ∪
      trace p l ∪ trace p r) ↔ _
    rw [mem_union,mem_union,mem_union,trace_iff p l i j,trace_iff p r i j]
    have left : ((i,j) ∈ l.image (fun a => (a,x))) ↔ i ∈ l ∧ j = x := by simp [mem_image,eq_comm]
    have right : ((i,j) ∈ r.image (fun a => (x,a))) ↔ j ∈ r ∧ i = x := by simp [mem_image,and_comm,eq_comm]
    rw [left,right]
    constructor
    · rintro (((⟨il,rfl⟩|⟨jr,rfl⟩)|⟨lt,ltst⟩)|⟨lt,rtst⟩)
      · obtain ⟨il,hlt⟩ := mem_filter.mp il
        exact ⟨hlt,by rw [tested,dif_pos il,dif_pos hx]; simp [x]⟩
      · obtain ⟨jr,hlt⟩ := mem_filter.mp jr
        exact ⟨hlt,by rw [tested,dif_pos hx,dif_pos jr]; simp [x]⟩
      · obtain ⟨⟨hi,ix⟩,⟨hj,jx⟩⟩ := And.imp mem_filter.mp mem_filter.mp (tested_members ltst)
        refine ⟨lt,?_⟩
        rw [tested,dif_pos hi,dif_pos hj]
        change (if i = x ∨ j = x then True else
          if i < x ∧ j < x then tested p i j l else
          if x < i ∧ x < j then tested p i j r else False)
        rw [if_neg (not_or.mpr ⟨ix.ne,jx.ne⟩),if_pos (show i < x ∧ j < x from ⟨ix,jx⟩)]
        exact ltst
      · obtain ⟨⟨hi,ix⟩,⟨hj,jx⟩⟩ := And.imp mem_filter.mp mem_filter.mp (tested_members rtst)
        refine ⟨lt,?_⟩
        rw [tested,dif_pos hi,dif_pos hj]
        change (if i = x ∨ j = x then True else
          if i < x ∧ j < x then tested p i j l else
          if x < i ∧ x < j then tested p i j r else False)
        rw [if_neg (not_or.mpr ⟨ix.ne',jx.ne'⟩),
          if_neg (show ¬ (i < x ∧ j < x) from fun e => ix.asymm e.1),
          if_pos (show x < i ∧ x < j from ⟨ix,jx⟩)]
        exact rtst
    · rintro ⟨hlt,ht⟩
      obtain ⟨hi,hj⟩ := tested_members ht
      rw [tested,dif_pos hi,dif_pos hj] at ht
      change (if i = x ∨ j = x then True else
        if i < x ∧ j < x then tested p i j l else
        if x < i ∧ x < j then tested p i j r else False) at ht
      split at ht
      · next h =>
        rcases h with rfl|rfl
        · exact Or.inl (Or.inl (Or.inr ⟨mem_filter.mpr ⟨hj,hlt⟩,rfl⟩))
        · exact Or.inl (Or.inl (Or.inl ⟨mem_filter.mpr ⟨hi,hlt⟩,rfl⟩))
      · split at ht
        · exact Or.inl (Or.inr ⟨hlt,ht⟩)
        · split at ht
          · exact Or.inr ⟨hlt,ht⟩
          · exact ht.elim
  · rw [dif_neg h]
    have hs : S = ∅ := not_nonempty_iff_eq_empty.mp h
    simp [hs,tested]
termination_by S.card
decreasing_by
  · exact (side_smaller (pivot_mem p S h)).1
  · exact (side_smaller (pivot_mem p S h)).2

open scoped Classical in
theorem trace_count (p : Order n) : ((trace p univ).card : ℝ) = comparisons p := by
  have E : trace p univ = univ.filter (fun ij => ij.1 < ij.2 ∧ tested p ij.1 ij.2 univ) := by
    ext ⟨i,j⟩
    simpa using trace_iff p univ i j
  rw [E,card_filter,Nat.cast_sum,Fintype.sum_prod_type]
  unfold comparisons
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : i < j
  · rw [comparison_tested p i j h]
    simp [h]
  · simp [h,comparison]

theorem trace_mean (n : ℕ) :
    mean (fun p : Order n => ((trace p univ).card:ℝ)) = cost n := by
  simp_rw [trace_count,cost]


/-- Count tests in every partition, without deduplicating the trace. -/
def work (p : Order n) (S : Finset (Fin n)) : ℕ :=
  if h : S.Nonempty then
    let x := pivot p S h
    let l := S.filter (· < x)
    let r := S.filter (x < ·)
    l.card + r.card + work p l + work p r
  else 0
termination_by S.card
decreasing_by
  · exact (side_smaller (pivot_mem p S h)).1
  · exact (side_smaller (pivot_mem p S h)).2

theorem work_eq (p : Order n) (S : Finset (Fin n)) :
    work p S = (trace p S).card := by
  rw [work,trace]
  by_cases h : S.Nonempty
  · rw [dif_pos h,dif_pos h]
    let x := pivot p S h
    let l := S.filter (· < x)
    let r := S.filter (x < ·)
    let a := l.image (fun i => (i,x))
    let b := r.image (fun j => (x,j))
    change l.card + r.card + work p l + work p r = #(a ∪ b ∪ trace p l ∪ trace p r)
    have la {ij} (ht : ij ∈ a) : ij.1 < x ∧ ij.2 = x := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      exact ⟨(mem_filter.mp hi).2,rfl⟩
    have rb {ij} (ht : ij ∈ b) : x < ij.2 ∧ ij.1 = x := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      exact ⟨(mem_filter.mp hi).2,rfl⟩
    have ll {ij : Fin n × Fin n} (ht : ij ∈ trace p l) : ij.1 < x ∧ ij.2 < x := by
      obtain ⟨v,w⟩ := tested_members ((trace_iff p l ij.1 ij.2).mp ht).2
      exact ⟨(mem_filter.mp v).2,(mem_filter.mp w).2⟩
    have rr {ij : Fin n × Fin n} (ht : ij ∈ trace p r) : x < ij.1 ∧ x < ij.2 := by
      obtain ⟨v,w⟩ := tested_members ((trace_iff p r ij.1 ij.2).mp ht).2
      exact ⟨(mem_filter.mp v).2,(mem_filter.mp w).2⟩
    have d1 : Disjoint a b := disjoint_left.mpr fun _ ha hb => (la ha).1.ne (rb hb).2
    have d2 : Disjoint (a ∪ b) (trace p l) := by
      refine disjoint_left.mpr fun ij hs hl => ?_
      rcases mem_union.mp hs with ha|hb
      · exact (ll hl).2.ne (la ha).2
      · exact (ll hl).1.ne (rb hb).2
    have d3 : Disjoint (a ∪ b ∪ trace p l) (trace p r) := by
      refine disjoint_left.mpr fun ij hs hl => ?_
      rcases mem_union.mp hs with hv|hc
      · rcases mem_union.mp hv with ha|hb
        · exact (rr hl).2.ne' (la ha).2
        · exact (rr hl).1.ne' (rb hb).2
      · exact (rr hl).1.asymm (ll hc).1
    rw [card_union_of_disjoint d3,card_union_of_disjoint d2,card_union_of_disjoint d1,
      work_eq p l,work_eq p r]
    have ac : a.card = l.card := card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
    have bc : b.card = r.card := card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
    rw [ac,bc]
  · simp [h]
termination_by S.card
decreasing_by
  · exact (side_smaller (pivot_mem p S h)).1
  · exact (side_smaller (pivot_mem p S h)).2

noncomputable section
open Filter Real Asymptotics
theorem work_mean (n : ℕ) :
    mean (fun p : Order n => (work p univ:ℝ)) = cost n := by
  simpa only [work_eq] using trace_mean n

theorem work_theta :
    (fun n => mean (fun p : Order n => (work p univ:ℝ))) =Θ[atTop]
      (fun n : ℕ => (n:ℝ)*log n) := by
  simp_rw [work_mean]
  exact cost_theta

end


end CLRS.Quick.Expect
