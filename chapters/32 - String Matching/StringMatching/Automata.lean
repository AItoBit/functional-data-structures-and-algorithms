import Mathlib.Data.List.Infix

namespace CLRS.StringMatching

variable {α : Type}

/-- A candidate for the suffix function of a pattern. -/
def PrefixSuffix (p text : List α) (k : ℕ) : Prop :=
  k ≤ p.length ∧ p.take k <:+ text

theorem prefixSuffix_zero (p text : List α) : PrefixSuffix p text 0 := by
  simp [PrefixSuffix]

theorem prefixSuffix_le_text {p text : List α} {k : ℕ} (h : PrefixSuffix p text k) :
    k ≤ text.length := by
  have b := h.2.length_le
  rwa [List.length_take_of_le h.1] at b

/-- Descending search for the longest prefix length within the given bound. -/
def suffixSearch [DecidableEq α] (p text : List α) : ℕ → ℕ
  | 0 => 0
  | k+1 => if (p.take (k+1)).isSuffixOf text then k+1 else suffixSearch p text k

theorem suffixSearch_bound [DecidableEq α] (p text : List α) (n : ℕ) :
    suffixSearch p text n ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih => unfold suffixSearch; split <;> omega

theorem suffixSearch_valid [DecidableEq α] (p text : List α) (n : ℕ) (b : n ≤ p.length) :
    PrefixSuffix p text (suffixSearch p text n) := by
  induction n with
  | zero => exact prefixSuffix_zero p text
  | succ n ih =>
    unfold suffixSearch
    split
    · exact ⟨b, List.isSuffixOf_iff_suffix.mp (by assumption)⟩
    · exact ih (by omega)

theorem suffixSearch_greatest [DecidableEq α] (p text : List α) (n : ℕ) {k : ℕ}
    (b : k ≤ n) (h : PrefixSuffix p text k) : k ≤ suffixSearch p text n := by
  induction n with
  | zero => simpa [suffixSearch] using b
  | succ n ih =>
    unfold suffixSearch
    split
    · exact b
    · apply ih
      have ne : k ≠ n+1 := by
        intro e
        subst k
        exact (by assumption : ¬ (p.take (n+1)).isSuffixOf text = true)
          (List.isSuffixOf_iff_suffix.mpr h.2)
      omega

/-- Equation 32.3, searched from the largest possible candidate. -/
def suffixLength [DecidableEq α] (p text : List α) : ℕ :=
  suffixSearch p text (min p.length text.length)

theorem suffixLength_spec [DecidableEq α] (p text : List α) :
    PrefixSuffix p text (suffixLength p text) := suffixSearch_valid _ _ _ (Nat.min_le_left _ _)

theorem suffixLength_greatest [DecidableEq α] {p text : List α} {k : ℕ} (h : PrefixSuffix p text k) :
    k ≤ suffixLength p text := suffixSearch_greatest _ _ _ (Nat.le_min.mpr ⟨h.1,prefixSuffix_le_text h⟩) h

theorem suffixLength_empty [DecidableEq α] (p : List α) : suffixLength p [] = 0 := by
  simp [suffixLength,suffixSearch]

theorem suffixLength_full [DecidableEq α] (p text : List α) :
    suffixLength p text = p.length ↔ p <:+ text := by
  constructor
  · intro h
    simpa [h] using (suffixLength_spec p text).2
  · intro h
    exact Nat.le_antisymm (suffixLength_spec p text).1
      (suffixLength_greatest (k := p.length) (p := p) ⟨le_rfl, by simpa using h⟩)

theorem suffix_snoc {u v : List α} (h : u <:+ v) (a : α) : u ++ [a] <:+ v ++ [a] := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨z,by simp [List.append_assoc]⟩

theorem prefixSuffix_before_char {p text : List α} {a : α} {k : ℕ}
    (h : PrefixSuffix p (text ++ [a]) (k+1)) : PrefixSuffix p text k := by
  obtain ⟨bound,suf⟩ := h
  rcases List.suffix_concat_iff.mp suf with hnil | ⟨v,hv,hs⟩
  · have eq := congrArg List.length hnil
    simp [List.length_take_of_le bound] at eq
  · have len := congrArg List.length hv
    simp [List.length_take_of_le bound] at len
    refine ⟨by omega,?_⟩
    have eq := congrArg (List.take k) hv
    rw [List.take_take,Nat.min_eq_left (by omega : k ≤ k+1),
      List.take_append_of_le_length (by omega : k ≤ v.length),
      List.take_of_length_le (by omega : v.length ≤ k)] at eq
    exact eq.symm ▸ hs

/-- Lemma 32.2. -/
theorem suffixLength_snoc_le [DecidableEq α] (p text : List α) (a : α) :
    suffixLength p (text ++ [a]) ≤ suffixLength p text + 1 := by
  have h := suffixLength_spec p (text ++ [a])
  cases e : suffixLength p (text ++ [a]) with
  | zero => simp
  | succ k =>
    rw [e] at h
    exact Nat.succ_le_succ (suffixLength_greatest (prefixSuffix_before_char h))

/-- Lemma 32.1. Comparable suffixes of a common string are ordered by length. -/
theorem suffix_compare {a b text : List α} (ha : a <:+ text) (hb : b <:+ text)
    (len : a.length ≤ b.length) : a <:+ b := List.suffix_of_suffix_length_le ha hb len

/-- Lemma 32.3. Only the current prefix state is needed to append one character. -/
theorem suffixLength_recursion [DecidableEq α] (p text : List α) (a : α) :
    suffixLength p (text ++ [a]) =
      suffixLength p (p.take (suffixLength p text) ++ [a]) := by
  let q := suffixLength p text
  have hq : PrefixSuffix p text q := suffixLength_spec p text
  have whole : p.take q ++ [a] <:+ text ++ [a] := suffix_snoc hq.2 a
  apply Nat.le_antisymm
  · let r := suffixLength p (text ++ [a])
    have hr : PrefixSuffix p (text ++ [a]) r := suffixLength_spec _ _
    have bound : r ≤ q+1 := suffixLength_snoc_le _ _ _
    apply suffixLength_greatest
    refine ⟨hr.1,suffix_compare hr.2 whole ?_⟩
    change (p.take r).length ≤ (p.take q ++ [a]).length
    simpa only [List.length_take_of_le hr.1,List.length_append,List.length_take_of_le hq.1,List.length_singleton] using bound
  · have hr := suffixLength_spec p (p.take q ++ [a])
    exact suffixLength_greatest ⟨hr.1,hr.2.trans whole⟩

/-- Equation 32.4. States at runtime stay within the pattern length. -/
def transition [DecidableEq α] (p : List α) (q : ℕ) (a : α) : ℕ :=
  suffixLength p (p.take q ++ [a])

def finalState (step : ℕ → α → ℕ) (text : List α) : ℕ :=
  text.foldl step 0

/-- Theorem 32.4, for every input prefix (or any entire input). -/
theorem finalState_suffixLength [DecidableEq α] (p text : List α) :
    finalState (transition p) text = suffixLength p text := by
  induction text using List.reverseRecOn with
  | nil => simp [finalState,suffixLength_empty]
  | append_singleton text a ih =>
    simp only [finalState,List.foldl_append,List.foldl_cons,List.foldl_nil] at *
    rw [ih]
    exact (suffixLength_recursion p text a).symm

theorem finalState_accepts [DecidableEq α] (p text : List α) :
    finalState (transition p) text = p.length ↔ p <:+ text := by
  rw [finalState_suffixLength,suffixLength_full]

end CLRS.StringMatching
