import DynamicProgramming.EditDistance

namespace CLRS.DynamicProgramming.EditDistance

open Bellman

/-- No double-space column is representable. -/
inductive Column (α : Type*) where
  | alignment (left right : α)
  | leftGap (right : α)
  | rightGap (left : α)
  deriving Repr

def Column.left : Column α → Option α
  | .alignment a _ | .rightGap a => some a
  | .leftGap _ => none

def Column.right : Column α → Option α
  | .alignment _ b | .leftGap b => some b
  | .rightGap _ => none

def Column.score [DecidableEq α] : Column α → ℤ
  | .alignment a b => if a = b then 1 else -1
  | _ => -2

def source (z : List (Column α)) := z.filterMap Column.left
def target (z : List (Column α)) := z.filterMap Column.right
def score [DecidableEq α] (z : List (Column α)) := (z.map Column.score).sum

def alignmentPrices : Prices := ⟨-1,1,2,2,none,none⟩

theorem alignment_to_edit [DecidableEq α] (z : List (Column α)) :
    ∃ script, Edit alignmentPrices (source z) (target z) ⟨-score z, script⟩ := by
  induction z with
  | nil => exact ⟨[], .done⟩
  | cons a z ih =>
    obtain ⟨p,hp⟩ := ih
    cases a with
    | alignment a b =>
      by_cases eq : a = b
      · subst b
        refine ⟨.copy :: p, ?_⟩
        simpa [source,target,Column.left,Column.right,score,Column.score,prepend,alignmentPrices,Int.neg_add,Int.add_comm] using Edit.copy (a := a) hp
      · refine ⟨.replace b :: p, ?_⟩
        simpa [source,target,Column.left,Column.right,score,Column.score,eq,prepend,alignmentPrices,Int.neg_add,Int.add_comm] using Edit.replace eq hp
    | leftGap b =>
      refine ⟨.insert b :: p, ?_⟩
      simpa [source,target,Column.left,Column.right,score,Column.score,prepend,alignmentPrices,Int.neg_add,Int.add_comm] using Edit.insert (b := b) hp
    | rightGap a =>
      refine ⟨.delete :: p, ?_⟩
      simpa [source,target,Column.left,Column.right,score,Column.score,prepend,alignmentPrices,Int.neg_add,Int.add_comm] using Edit.delete (a := a) hp

/-- Interpret the script by retaining the original symbols in consumed positions
and inserting a gap for one-sided operations. -/
def render : List (Op α) → List α → Option (List (Column α))
  | [], [] => some []
  | .copy::ops, a::xs => (render ops xs).map (.alignment a a :: ·)
  | .replace b::ops, a::xs => (render ops xs).map (.alignment a b :: ·)
  | .delete::ops, a::xs => (render ops xs).map (.rightGap a :: ·)
  | .insert b::ops, xs => (render ops xs).map (.leftGap b :: ·)
  | _, _ => none

theorem edit_to_alignment [DecidableEq α] {xs ys : List α} {p}
    (h : Edit alignmentPrices xs ys p) :
    ∃ z, render p.script xs = some z ∧ source z = xs ∧ target z = ys ∧ score z = -p.cost := by
  induction h with
  | done => exact ⟨[],rfl,rfl,rfl,rfl⟩
  | kill h => simp [alignmentPrices] at h
  | twiddle h _ _ => simp [alignmentPrices] at h
  | @copy a xs ys p h ih =>
    obtain ⟨z,hr,hs,ht,hc⟩ := ih
    refine ⟨.alignment a a :: z, ?_⟩
    simp [render,prepend,alignmentPrices,hr,source,target,Column.left,Column.right,score,Column.score] at *
    simp [hs,ht,hc,Int.neg_add,Int.add_comm]
  | @replace a b xs ys p ne h ih =>
    obtain ⟨z,hr,hs,ht,hc⟩ := ih
    refine ⟨.alignment a b :: z, ?_⟩
    simp [render,prepend,alignmentPrices,hr,source,target,Column.left,Column.right,score,Column.score,ne] at *
    simp [hs,ht,hc,Int.neg_add,Int.add_comm]
  | @delete a xs ys p h ih =>
    obtain ⟨z,hr,hs,ht,hc⟩ := ih
    refine ⟨.rightGap a :: z, ?_⟩
    simp [render,prepend,alignmentPrices,hr,source,target,Column.left,Column.right,score,Column.score] at *
    simp [hs,ht,hc,Int.neg_add,Int.add_comm]
  | @insert b xs ys p h ih =>
    obtain ⟨z,hr,hs,ht,hc⟩ := ih
    refine ⟨.leftGap b :: z, ?_⟩
    simp [render,prepend,alignmentPrices,hr,source,target,Column.left,Column.right,score,Column.score] at *
    simp [hs,ht,hc,Int.neg_add,Int.add_comm]

def align [DecidableEq α] (x y : Array α) : Option (List (Column α)) :=
  (distance alignmentPrices x y).bind fun p => render p.script x.toList

theorem align_optimal [DecidableEq α] (x y : Array α) :
    ∃ z, align x y = some z ∧ source z = x.toList ∧ target z = y.toList ∧
      ∀ z', source z' = x.toList → target z' = y.toList → score z' ≤ score z := by
  let fallback := x.toList.map Column.rightGap ++ y.toList.map Column.leftGap
  have fs : source fallback = x.toList := by
    simp [fallback,source,List.filterMap_map,Function.comp_def,Column.left]
  have ft : target fallback = y.toList := by
    simp [fallback,target,List.filterMap_map,Function.comp_def,Column.right]
  obtain ⟨p,hp⟩ := alignment_to_edit fallback
  rw [fs,ft] at hp
  have best := distance_correct alignmentPrices x y
  obtain ⟨d,hd,_⟩ := best.2 _ hp
  obtain ⟨z,hz,hs,ht,hc⟩ := edit_to_alignment (best.1 d hd)
  refine ⟨z,by simp [align,hd,hz],hs,ht,?_⟩
  intro z' hs' ht'
  obtain ⟨q,hq⟩ := alignment_to_edit z'
  rw [hs',ht'] at hq
  obtain ⟨e,he,hcost⟩ := best.2 _ hq
  rw [hd] at he
  cases he
  simp at hcost
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem example_optimal_score :
    (align "GATCGGCAT".toList.toArray "CAATGTGAATC".toList.toArray).map score = some (-3) := by
  decide

end CLRS.DynamicProgramming.EditDistance
