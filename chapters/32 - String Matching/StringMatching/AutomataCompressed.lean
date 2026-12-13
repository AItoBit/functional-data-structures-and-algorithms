import StringMatching.AutomataExercises
import Mathlib.Order.Interval.Finset.Nat

namespace CLRS.StringMatching

variable {α : Type} [DecidableEq α]

/-- View the two-pattern machine as storing only its longest matched prefix. -/
def combinedState (p p' text : List α) : List α :=
  let q := suffixLength p text
  let q' := suffixLength p' text
  if q' ≤ q then p.take q else p'.take q'

theorem combinedState_recovers (p p' text : List α) :
    suffixLength p (combinedState p p' text) = suffixLength p text ∧
      suffixLength p' (combinedState p p' text) = suffixLength p' text := by
  unfold combinedState
  dsimp only
  split
  · rename_i h
    exact ⟨(shorter_state_determined p p text le_rfl).symm,
      (shorter_state_determined p p' text h).symm⟩
  · rename_i h
    exact ⟨(shorter_state_determined p' p text (by omega)).symm,
      (shorter_state_determined p' p' text le_rfl).symm⟩

def compressedStep (p p' state : List α) (a : α) : List α :=
  combinedState p p' (state++[a])

theorem combinedState_snoc (p p' text : List α) (a : α) :
    combinedState p p' (text++[a]) = compressedStep p p' (combinedState p p' text) a := by
  have recover := combinedState_recovers p p' text
  have first : suffixLength p (combinedState p p' text++[a]) =
      suffixLength p (text++[a]) := by
    rw [suffixLength_recursion p (combinedState p p' text),suffixLength_recursion p text,recover.1]
  have second : suffixLength p' (combinedState p p' text++[a]) =
      suffixLength p' (text++[a]) := by
    rw [suffixLength_recursion p' (combinedState p p' text),suffixLength_recursion p' text,recover.2]
  unfold compressedStep
  unfold combinedState
  change (if suffixLength p' (text++[a]) ≤ suffixLength p (text++[a]) then
      p.take (suffixLength p (text++[a])) else p'.take (suffixLength p' (text++[a]))) = _
  rw [← first,← second]
  rfl

theorem compressed_fold (p p' text : List α) :
    text.foldl (compressedStep p p') [] = combinedState p p' text := by
  induction text using List.reverseRecOn with
  | nil => simp [combinedState,suffixLength_empty]
  | append_singleton text a ih =>
    rw [List.foldl_append,ih,combinedState_snoc]
    rfl

theorem compressed_accepts (p p' text : List α) :
    (p <:+ text.foldl (compressedStep p p') [] ↔ p <:+ text) ∧
    (p' <:+ text.foldl (compressedStep p p') [] ↔ p' <:+ text) := by
  rw [compressed_fold]
  have h := combinedState_recovers p p' text
  exact ⟨(suffixLength_full p _).symm.trans (h.1 ▸ (suffixLength_full p text)),
    (suffixLength_full p' _).symm.trans (h.2 ▸ (suffixLength_full p' text))⟩

/-- Only distinct nonempty prefixes and the common empty prefix are states. -/
def compressedStates (p p' : List α) : Finset (List α) :=
  insert [] (((Finset.Icc 1 p.length).image (fun i => p.take i)) ∪
    ((Finset.Icc 1 p'.length).image (fun i => p'.take i)))

theorem combinedState_mem (p p' text : List α) :
    combinedState p p' text ∈ compressedStates p p' := by
  have prefix_mem (p q : List α) (i : ℕ) (b : i ≤ p.length) :
      p.take i ∈ compressedStates p q := by
    by_cases h : i=0
    · simp [compressedStates,h]
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _
        (Finset.mem_Icc.mpr ⟨by omega,b⟩)))
  have sym : compressedStates p p' = compressedStates p' p := by
    rw [compressedStates,compressedStates,Finset.union_comm]
  unfold combinedState
  dsimp only
  split
  · exact prefix_mem p p' _ (suffixLength_spec p text).1
  · rw [sym]
    exact prefix_mem p' p _ (suffixLength_spec p' text).1

theorem compressedStates_card (p p' : List α) :
    (compressedStates p p').card ≤ p.length+p'.length+1 := by
  have left : ((Finset.Icc 1 p.length).image (fun i => p.take i)).card ≤ p.length := by
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using
      Finset.card_image_le (s:=Finset.Icc 1 p.length) (f:=fun i => p.take i)
  have right : ((Finset.Icc 1 p'.length).image (fun i => p'.take i)).card ≤ p'.length := by
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using
      Finset.card_image_le (s:=Finset.Icc 1 p'.length) (f:=fun i => p'.take i)
  unfold compressedStates
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_union_le _ _ |>.trans
    (Nat.add_le_add left right)))

end CLRS.StringMatching
