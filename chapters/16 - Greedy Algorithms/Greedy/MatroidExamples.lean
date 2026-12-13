import Greedy.MatroidGreedy
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

namespace CLRS.Greedy.FiniteMatroid

open Finset
open scoped BigOperators

variable [DecidableEq E]

def uniform (k : ℕ) : System E where
  Indep A := A.card ≤ k
  empty := by simp
  mono h hi := (card_le_card h).trans hi
  exchange {A B} ha hb lt := by
    obtain ⟨x,hxB,hxA⟩ := exists_mem_not_mem_of_card_lt_card lt
    exact ⟨x,hxB,hxA,by rw [card_insert_of_not_mem hxA]; omega⟩

def partition [DecidableEq F] (group : E → F) : System E where
  Indep A := Set.InjOn group A
  empty := by simp
  mono h hi := hi.mono h
  exchange {A B} ha hb lt := by
    have le : (A.image group).card < (B.image group).card := by
      rwa [card_image_of_injOn ha, card_image_of_injOn hb]
    obtain ⟨y,hyB,hyA⟩ := exists_mem_not_mem_of_card_lt_card le
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hyB
    have fresh : ∀ a ∈ A, group x ≠ group a := fun a hm e => hyA (mem_image.mpr ⟨a,hm,e.symm⟩)
    refine ⟨x,hx,fun h => fresh x h rfl,?_⟩
    intro u hu v hv eq
    rcases mem_insert.mp hu with ux | hu <;> rcases mem_insert.mp hv with vx | hv
    · exact ux.trans vx.symm
    · exact (fresh v hv (ux ▸ eq)).elim
    · exact (fresh u hu (vx ▸ eq.symm)).elim
    · exact ha hu hv eq

section Vector

variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  [Module.Finite K V]

omit [DecidableEq E] [Module.Finite K V] in
theorem span_image_rank (v : E → V) (A : Finset E)
    (h : LinearIndepOn K v (A : Set E)) :
    Module.finrank K (Submodule.span K (v '' (A : Set E))) = A.card := by
  have eq : Set.range (fun a : A => v a.val) = v '' (A : Set E) := by
    ext x; constructor
    · rintro ⟨⟨a,ha⟩,rfl⟩
      exact ⟨a,ha,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨a,ha⟩,rfl⟩
  have f : LinearIndependent K (fun a : A => v a.val) := h
  calc
    _ = _ := congrArg (fun s : Set V => Module.finrank K (Submodule.span K s)) eq.symm
    _ = _ := (finrank_span_eq_card f).trans (Fintype.card_coe A)

def linear (v : E → V) : System E where
  Indep A := LinearIndepOn K v (A : Set E)
  empty := by simp [linearIndepOn_empty]
  mono h hi := hi.mono h
  exchange {A B} ha hb lt := by
    have witness : ∃ e ∈ B, v e ∉ Submodule.span K (v '' (A : Set E)) := by
      by_contra! h
      have sub : Submodule.span K (v '' (B : Set E)) ≤ Submodule.span K (v '' (A : Set E)) :=
        Submodule.span_le.mpr (by rintro _ ⟨e,he,rfl⟩; exact h e he)
      have := Submodule.finrank_mono sub
      rw [span_image_rank K v _ hb, span_image_rank K v _ ha] at this
      omega
    obtain ⟨e,he,out⟩ := witness
    have notA : e ∉ A := fun hin => out (Submodule.subset_span ⟨e,hin,rfl⟩)
    refine ⟨e,he,notA,?_⟩
    change LinearIndepOn K v (↑(insert e A) : Set E)
    rw [coe_insert, linearIndepOn_insert (by simpa using notA)]
    exact ⟨ha,out⟩

end Vector

def BasisOn (M : System E) (S B : Finset E) :=
  B ⊆ S ∧ M.Indep B ∧ ∀ x ∈ S, x ∉ B → ¬ M.Indep (insert x B)

theorem basis_max_card (M : System E) {S B A : Finset E} (hb : BasisOn M S B)
    (ha : M.Indep A) (sub : A ⊆ S) : A.card ≤ B.card := by
  by_contra! h
  obtain ⟨x,hx,ne,h⟩ := M.exchange hb.2.1 ha h
  exact hb.2.2 x (sub hx) ne h

theorem basis_eq_card (M : System E) {S A B : Finset E} (ha : BasisOn M S A)
    (hb : BasisOn M S B) : A.card = B.card :=
  le_antisymm (basis_max_card M hb ha.2.1 ha.1) (basis_max_card M ha hb.2.1 hb.1)

theorem extend_basis (M : System E) {S A : Finset E} (ha : M.Indep A) (sub : A ⊆ S) :
    ∃ B, A ⊆ B ∧ BasisOn M S B := by
  classical
  let B := scan M S.toList A
  refine ⟨B,scan_contains M _ _, ?_,scan_indep M _ _ ha,?_⟩
  · have hh := scan_inside M S.toList A
    simpa [B,union_eq_right.mpr sub] using hh
  · intro x hx ne h
    exact ne (scan_maximal M _ _ x (by simpa using hx) h)

def Dual (M : System E) (S A : Finset E) :=
  A ⊆ S ∧ ∃ B, BasisOn M S B ∧ Disjoint A B

theorem dual_exchange (M : System E) (S A C : Finset E) (ha : Dual M S A)
    (hc : Dual M S C) (lt : A.card < C.card) :
    ∃ x ∈ C, x ∉ A ∧ Dual M S (insert x A) := by
  classical
  obtain ⟨as,B,hb,ab⟩ := ha
  obtain ⟨cs,D,hd,cd⟩ := hc
  by_contra! impossible
  have sub : D \ A ⊆ S \ A := by intro x hx; exact mem_sdiff.mpr ⟨hd.1 (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have indep : M.Indep (D \ A) := M.mono sdiff_subset hd.2.1
  obtain ⟨Q,dq,hq⟩ := extend_basis M indep sub
  have bsub : B ⊆ S \ A := by
    intro x hx
    exact mem_sdiff.mpr ⟨hb.1 hx,fun ha => (Finset.disjoint_left.mp ab) ha hx⟩
  have qs : Q ⊆ S := hq.1.trans sdiff_subset
  have bq := basis_max_card M hq hb.2.1 bsub
  have qb := basis_max_card M hb hq.2.1 qs
  have full : BasisOn M S Q := by
    refine ⟨qs,hq.2.1,fun x hx ne ok => ?_⟩
    have size := basis_max_card M hb ok (insert_subset hx qs)
    rw [card_insert_of_not_mem ne] at size
    omega
  have forced : C \ A ⊆ Q := by
    intro x hx
    obtain ⟨xc,notA⟩ := mem_sdiff.mp hx
    by_contra xq
    apply impossible x xc notA
    refine ⟨insert_subset (cs xc) as,Q,full,Finset.disjoint_left.mpr ?_⟩
    intro y hy zy
    rcases mem_insert.mp hy with rfl | hy
    · exact xq zy
    · exact (mem_sdiff.mp (hq.1 zy)).2 hy
  have dis : Disjoint (C \ A) (D \ A) := Finset.disjoint_left.mpr (fun x h₁ h₂ =>
    (Finset.disjoint_left.mp cd) (mem_sdiff.mp h₁).1 (mem_sdiff.mp h₂).1)
  have bound := card_le_card (union_subset forced dq)
  rw [card_union_of_disjoint dis] at bound
  have lost : D ∩ A ⊆ A \ C := by
    intro x hx
    obtain ⟨xd,xa⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨xa,fun xc => (Finset.disjoint_left.mp cd) xc xd⟩
  have l := card_le_card lost
  have e := basis_eq_card M hb hd
  have sumD := card_sdiff_add_card_inter D A
  have sumA := card_sdiff_add_card_inter A C
  have sumC := card_sdiff_add_card_inter C A
  rw [inter_comm C A] at sumC
  omega

def dual (M : System E) (S : Finset E) : System E where
  Indep := Dual M S
  empty := by
    obtain ⟨B,_,hB⟩ := extend_basis M M.empty (empty_subset S)
    exact ⟨empty_subset _,B,hB,by simp⟩
  mono h hi := ⟨h.trans hi.1,hi.2.imp (fun _ hx => ⟨hx.1,disjoint_of_subset_left h hx.2⟩)⟩
  exchange {A B} := dual_exchange M S A B

theorem dual_bases (M : System E) (S A : Finset E) :
    BasisOn (dual M S) S A ↔ ∃ B, BasisOn M S B ∧ A = S \ B := by
  classical
  constructor
  · rintro ⟨as,⟨_,B,bh,dis⟩,max⟩
    have sub : A ⊆ S \ B := by
      intro x hx
      exact mem_sdiff.mpr ⟨as hx,fun xb => (Finset.disjoint_left.mp dis) hx xb⟩
    refine ⟨B,bh,subset_antisymm sub ?_⟩
    intro x hx
    by_contra ne
    obtain ⟨xs,xb⟩ := mem_sdiff.mp hx
    exact max x xs ne ⟨insert_subset xs as,B,bh,Finset.disjoint_left.mpr (by
      intro y hy yb
      rcases mem_insert.mp hy with rfl | ha
      · exact xb yb
      · exact (Finset.disjoint_left.mp dis) ha yb)⟩
  · rintro ⟨B,bh,rfl⟩
    refine ⟨sdiff_subset,⟨sdiff_subset,B,bh,disjoint_sdiff_self_left⟩,?_⟩
    intro x xs nx h
    obtain ⟨_,C,ch,dis⟩ := h
    have sub : C ⊆ B := by
      intro y yc
      by_contra nb
      exact (Finset.disjoint_left.mp dis) (mem_insert_of_mem (mem_sdiff.mpr ⟨ch.1 yc,nb⟩)) yc
    have eq := eq_of_subset_of_card_le sub (basis_eq_card M bh ch).le
    subst C
    have xB : x ∈ B := by simpa [xs] using nx
    exact (Finset.disjoint_left.mp dis) (mem_insert_self _ _) xB

omit [DecidableEq E] in
theorem invert_weights (S A B : Finset E) (w : E → ℕ) (C : ℕ)
    (aS : A ⊆ S) (bS : B ⊆ S) (same : A.card = B.card) (hi : ∀ x ∈ S, w x ≤ C) :
    (∑ x ∈ A, w x) ≤ (∑ x ∈ B, w x) ↔
      B.sum (fun x => C - w x) ≤ A.sum (fun x => C - w x) := by
  have e (U : Finset E) (h : U ⊆ S) :
      U.sum (fun x => C - w x) + (∑ x ∈ U, w x) = U.card*C := by
    calc
      _ = U.sum (fun x => (C - w x) + w x) := sum_add_distrib.symm
      _ = U.sum (fun _ => C) := sum_congr rfl fun x hx => Nat.sub_add_cancel (hi x (h hx))
      _ = _ := by simp [nsmul_eq_mul]
  have u := e A aS
  have v := e B bS
  rw [same] at u
  omega

end CLRS.Greedy.FiniteMatroid
