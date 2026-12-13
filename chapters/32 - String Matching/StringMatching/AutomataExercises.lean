import StringMatching.AutomataMatcher

namespace CLRS.StringMatching

variable {α : Type} [DecidableEq α]

/-- Every prefix lacks a nonempty proper border. -/
def Nonoverlappable (p : List α) : Prop :=
  ∀ k q, k ≤ q → q ≤ p.length → p.take k <:+ p.take q → k = 0 ∨ k = q

theorem transition_spine {p : List α} {q : ℕ} {a : α} (hq : q ≤ p.length) :
    transition p q a = q+1 ↔ q+1 ≤ p.length ∧ p.take (q+1) = p.take q ++ [a] := by
  constructor
  · intro h
    have spec := suffixLength_spec p (p.take q++[a])
    change suffixLength p (p.take q++[a]) = q+1 at h
    rw [h] at spec
    refine ⟨spec.1,spec.2.eq_of_length ?_⟩
    simp [List.length_take_of_le hq,List.length_take_of_le spec.1]
  · rintro ⟨hm,he⟩
    have lower := suffixLength_greatest (p:=p) ⟨hm,by rw [he]⟩
    have upper := prefixSuffix_le_text (suffixLength_spec p (p.take q++[a]))
    rw [List.length_append,List.length_take_of_le hq,List.length_singleton] at upper
    exact Nat.le_antisymm upper lower

/-- Off the spine, the transition can return only states zero or one. -/
theorem transition_nonoverlap_mismatch {p : List α} (good : Nonoverlappable p)
    {q : ℕ} {a : α} (hq : q ≤ p.length) (h : transition p q a ≠ q+1) :
    transition p q a ≤ 1 := by
  cases eq : transition p q a with
  | zero => simp
  | succ k =>
    have spec := suffixLength_spec p (p.take q++[a])
    change suffixLength p (p.take q++[a]) = k+1 at eq
    rw [eq] at spec
    have before := prefixSuffix_before_char spec
    have len := prefixSuffix_le_text before
    rw [List.length_take_of_le hq] at len
    rcases good k q len hq before.2 with z | e
    · simp [z]
    · exfalso
      exact h (eq.trans (by omega))

theorem transition_positive_iff {p : List α} {q : ℕ} {a : α}
    (b : transition p q a ≤ 1) :
    transition p q a = 1 ↔ 1 ≤ p.length ∧ p.take 1 <:+ p.take q ++ [a] := by
  constructor
  · intro h
    have spec := suffixLength_spec p (p.take q++[a])
    change suffixLength p (p.take q++[a]) = 1 at h
    rwa [h] at spec
  · intro h
    exact Nat.le_antisymm b (suffixLength_greatest h)

/-- Product-state scan for two patterns in one traversal. -/
def pairEndsFrom (p p' : List α) : ℕ → ℕ → ℕ → List α → List ℕ × List ℕ
  | _, _, _, [] => ([],[])
  | q, q', i, a::as =>
    let r := transition p q a
    let r' := transition p' q' a
    let tail := pairEndsFrom p p' r r' (i+1) as
    ((if r=p.length then (i+1)::tail.1 else tail.1),
      (if r'=p'.length then (i+1)::tail.2 else tail.2))

theorem pairEndsFrom_eq (p p' : List α) (q q' i : ℕ) (text : List α) :
    pairEndsFrom p p' q q' i text =
      (acceptingEndsFrom (transition p) p.length q i text,
        acceptingEndsFrom (transition p') p'.length q' i text) := by
  induction text generalizing q q' i with
  | nil => rfl
  | cons a t ih => simp only [pairEndsFrom,acceptingEndsFrom,ih]

def pairedMatch (p p' text : List α) : List ℕ × List ℕ :=
  let ends := pairEndsFrom p p' 0 0 0 text
  let a := if p.length=0 then 0::ends.1 else ends.1
  let b := if p'.length=0 then 0::ends.2 else ends.2
  (a.map (fun i => i-p.length),b.map (fun i => i-p'.length))

theorem pairedMatch_correct (p p' text : List α) (s : ℕ) :
    (s ∈ (pairedMatch p p' text).1 ↔ MatchAt p text s) ∧
    (s ∈ (pairedMatch p p' text).2 ↔ MatchAt p' text s) := by
  simp only [pairedMatch,pairEndsFrom_eq,Prod.fst,Prod.snd]
  exact ⟨automatonMatch_correct p _ (fun _ _ _ => rfl) text s,
    automatonMatch_correct p' _ (fun _ _ _ => rfl) text s⟩

/-- The state for the shorter suffix is determined by the longer suffix alone.
    Consequently only the distinct prefixes of the two patterns need states. -/
theorem shorter_state_determined (p p' text : List α)
    (bound : suffixLength p' text ≤ suffixLength p text) :
    suffixLength p' text = suffixLength p' (p.take (suffixLength p text)) := by
  let q := suffixLength p text
  let q' := suffixLength p' text
  have hp : PrefixSuffix p text q := suffixLength_spec p text
  have hp' : PrefixSuffix p' text q' := suffixLength_spec p' text
  apply Nat.le_antisymm
  · apply suffixLength_greatest
    refine ⟨hp'.1,suffix_compare hp'.2 hp.2 ?_⟩
    change (p'.take q').length ≤ (p.take q).length
    simpa only [List.length_take_of_le hp'.1,List.length_take_of_le hp.1] using bound
  · have h := suffixLength_spec p' (p.take q)
    exact suffixLength_greatest ⟨h.1,h.2.trans hp.2⟩

end CLRS.StringMatching
