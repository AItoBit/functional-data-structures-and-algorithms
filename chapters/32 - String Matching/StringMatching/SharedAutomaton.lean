import StringMatching.AutomataCompressed

namespace CLRS.StringMatching.SharedAutomaton

variable {α : Type} [DecidableEq α]

def scan (p q : List α) : List α → ℕ → List α → List ℕ × List ℕ
  | _,_,[] => ([],[])
  | current,i,a::as =>
    let next := compressedStep p q current a
    let tails := scan p q next (i+1) as
    ((if suffixLength p next = p.length then (i+1)::tails.1 else tails.1),
     (if suffixLength q next = q.length then (i+1)::tails.2 else tails.2))

theorem scan_refines (p q text remaining : List α) :
    scan p q (combinedState p q text) text.length remaining =
      pairEndsFrom p q (suffixLength p text) (suffixLength q text) text.length remaining := by
  induction remaining generalizing text with
  | nil => rfl
  | cons a as ih =>
    rw [scan, pairEndsFrom,← combinedState_snoc]
    have len : (text++[a]).length = text.length+1 := by simp
    have ep : transition p (suffixLength p text) a = suffixLength p (text++[a]) :=
      (suffixLength_recursion _ _ _).symm
    have eq : transition q (suffixLength q text) a = suffixLength q (text++[a]) :=
      (suffixLength_recursion _ _ _).symm
    simp only [ep,eq,(combinedState_recovers p q (text++[a])).1,(combinedState_recovers p q (text++[a])).2]
    simpa only [len] using congrArg (fun tails : List ℕ × List ℕ =>
      ((if suffixLength p (text++[a]) = p.length then (text.length+1)::tails.1 else tails.1),
       (if suffixLength q (text++[a]) = q.length then (text.length+1)::tails.2 else tails.2)))
      (ih (text++[a]))

def matchBoth (p q text : List α) : List ℕ × List ℕ :=
  let ends := scan p q (combinedState p q []) 0 text
  let l := if p.length=0 then 0::ends.1 else ends.1
  let r := if q.length=0 then 0::ends.2 else ends.2
  (l.map (·-p.length),r.map (·-q.length))

theorem matchBoth_correct (p q text : List α) (s : ℕ) :
    (s ∈ (matchBoth p q text).1 ↔ MatchAt p text s) ∧
    (s ∈ (matchBoth p q text).2 ↔ MatchAt q text s) := by
  have h := scan_refines p q [] text
  simp only [List.length_nil,suffixLength_empty] at h
  simpa only [matchBoth,h,pairedMatch] using pairedMatch_correct p q text s

end CLRS.StringMatching.SharedAutomaton
