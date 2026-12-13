import StringMatching.Automata
import StringMatching.Core

namespace CLRS.StringMatching

variable {α : Type}

/-- Emit the length of the processed prefix at each accepting state. -/
def acceptingEndsFrom (step : ℕ → α → ℕ) (accept : ℕ) : ℕ → ℕ → List α → List ℕ
  | _, _, [] => []
  | q, i, a::as =>
    let q' := step q a
    let tail := acceptingEndsFrom step accept q' (i+1) as
    if q' = accept then (i+1)::tail else tail

/-- An empty pattern also accepts before reading the first character. -/
def acceptingEnds (step : ℕ → α → ℕ) (accept : ℕ) (text : List α) : List ℕ :=
  let ends := acceptingEndsFrom step accept 0 0 text
  if accept = 0 then 0::ends else ends

theorem mem_acceptingEndsFrom [DecidableEq α] (p : List α) (step : ℕ → α → ℕ)
    (ok : ∀ q a, q ≤ p.length → step q a = transition p q a)
    (x text : List α) (e : ℕ) :
    e ∈ acceptingEndsFrom step p.length (suffixLength p x) x.length text ↔
      ∃ i, 0 < i ∧ i ≤ text.length ∧ e = x.length+i ∧ p <:+ x ++ text.take i := by
  induction text generalizing x with
  | nil => simp [acceptingEndsFrom]
  | cons a rest ih =>
    have nxt : step (suffixLength p x) a = suffixLength p (x++[a]) :=
      (ok _ _ (suffixLength_spec p x).1).trans (suffixLength_recursion p x a).symm
    unfold acceptingEndsFrom
    rw [nxt]
    dsimp only
    have tail : e ∈ acceptingEndsFrom step p.length (suffixLength p (x++[a])) (x.length+1) rest ↔
        ∃ i, 0 < i ∧ i ≤ rest.length ∧ e = x.length+1+i ∧ p <:+ (x++[a]) ++ rest.take i := by
      simpa only [List.length_append,List.length_singleton] using ih (x++[a])
    have test : (suffixLength p (x++[a]) = p.length) ↔ p <:+ x++[a] := suffixLength_full _ _
    constructor
    · intro h
      by_cases accept : suffixLength p (x++[a]) = p.length
      · simp only [accept,if_pos,List.mem_cons] at h
        rcases h with he | h
        · exact ⟨1,by omega,by simp,he,by simpa using test.mp accept⟩
        · obtain ⟨i,hi,bi,ei,si⟩ := tail.mp (by simpa [accept] using h)
          exact ⟨i+1,by omega,by simp [bi],by omega,by simpa [List.append_assoc] using si⟩
      · simp only [accept,if_false] at h
        obtain ⟨i,hi,bi,ei,si⟩ := tail.mp h
        exact ⟨i+1,by omega,by simp [bi],by omega,by simpa [List.append_assoc] using si⟩
    · rintro ⟨i,hi,bi,ei,si⟩
      cases i with
      | zero => omega
      | succ i =>
        by_cases z : i=0
        · subst i
          have accept : suffixLength p (x++[a]) = p.length := test.mpr (by simpa using si)
          simp [accept,ei]
        · have hm := tail.mpr ⟨i,by omega,by simpa using bi,by omega,by
              simpa [List.append_assoc] using si⟩
          by_cases ac : suffixLength p (x++[a]) = p.length
          · simpa only [ac,if_pos,List.mem_cons] using Or.inr (show e ∈ acceptingEndsFrom step p.length p.length (x.length+1) rest by simpa [ac] using hm)
          · simpa only [ac,if_false] using hm

theorem mem_acceptingEnds [DecidableEq α] (p : List α) (step : ℕ → α → ℕ)
    (ok : ∀ q a, q ≤ p.length → step q a = transition p q a)
    (text : List α) (e : ℕ) :
    e ∈ acceptingEnds step p.length text ↔ e ≤ text.length ∧ p <:+ text.take e := by
  have h := mem_acceptingEndsFrom p step ok [] text e
  simp only [suffixLength_empty,List.length_nil,Nat.zero_add,List.nil_append] at h
  have h' : e ∈ acceptingEndsFrom step p.length 0 0 text ↔
      0 < e ∧ e ≤ text.length ∧ p <:+ text.take e := by
    constructor
    · intro he
      obtain ⟨i,hi,ib,rfl,ip⟩ := h.mp he
      exact ⟨hi,ib,ip⟩
    · rintro ⟨he,hb,hp⟩
      exact h.mpr ⟨e,he,hb,rfl,hp⟩
  unfold acceptingEnds
  by_cases zero : p.length=0
  · have eq := List.length_eq_zero_iff.mp zero
    subst p
    have end0 : e ∈ acceptingEndsFrom step 0 0 0 text ↔ 0 < e ∧ e ≤ text.length := by
      simpa only [List.length_nil,List.nil_suffix,and_true] using h'
    simp only [List.length_nil,if_pos rfl,if_true,List.mem_cons,end0,List.nil_suffix,and_true]
    constructor
    · rintro (rfl | ⟨_,h⟩)
      · exact Nat.zero_le _
      · exact h
    · intro he
      by_cases hz : e=0
      · exact Or.inl hz
      · exact Or.inr ⟨Nat.pos_of_ne_zero hz,he⟩
  · simp only [zero,if_false,h']
    constructor
    · rintro ⟨_,b,s⟩
      exact ⟨b,s⟩
    · rintro ⟨b,s⟩
      have l := s.length_le
      rw [List.length_take_of_le b] at l
      exact ⟨by omega,b,s⟩

/-- Convert accepting prefix lengths to zero-based shift positions. -/
def automatonMatch (step : ℕ → α → ℕ) (accept : ℕ) (text : List α) : List ℕ :=
  (acceptingEnds step accept text).map (fun i => i-accept)

theorem automatonMatch_correct [DecidableEq α] (p : List α) (step : ℕ → α → ℕ)
    (ok : ∀ q a, q ≤ p.length → step q a = transition p q a)
    (text : List α) (s : ℕ) :
    s ∈ automatonMatch step p.length text ↔ MatchAt p text s := by
  unfold automatonMatch
  constructor
  · intro h
    obtain ⟨e,hm,rfl⟩ := List.mem_map.mp h
    obtain ⟨b,suf⟩ := (mem_acceptingEnds p step ok text e).mp hm
    have ep := List.length_take_of_le b
    have len : p.length ≤ e := by simpa only [ep] using suf.length_le
    refine ⟨by omega,?_⟩
    rw [List.take_drop,show (e-p.length)+p.length=e by omega]
    simpa only [ep] using (List.suffix_iff_eq_drop.mp suf).symm
  · intro h
    have fit := h.fits
    let e := s+p.length
    have ep : (text.take e).length = e := List.length_take_of_le fit
    refine List.mem_map.mpr ⟨e,(mem_acceptingEnds p step ok text e).mpr ⟨fit,?_⟩,by simp [e]⟩
    apply List.suffix_iff_eq_drop.mpr
    rw [ep,show e-p.length=s by simp [e], List.drop_take,show e-s=p.length by simp [e]]
    exact h.2.symm

/-- Materialized transition rows for a finite alphabet numbered by `Fin n`. -/
def transitionTable {n : ℕ} (p : List (Fin n)) : Array (Array ℕ) :=
  Array.ofFn fun q : Fin (p.length+1) => Array.ofFn fun a : Fin n => transition p q.val a

def tableStep {n : ℕ} (table : Array (Array ℕ)) (q : ℕ) (a : Fin n) : ℕ :=
  (table[q]?.getD #[])[a.val]?.getD 0

theorem tableStep_transition {n : ℕ} (p : List (Fin n)) (q : ℕ) (a : Fin n)
    (h : q ≤ p.length) : tableStep (transitionTable p) q a = transition p q a := by
  have lt : q < p.length+1 := by omega
  simp [tableStep,transitionTable,Array.getElem?_ofFn,lt,a.isLt]

def finiteMatch {n : ℕ} (p text : List (Fin n)) : List ℕ :=
  let table := transitionTable p
  automatonMatch (tableStep table) p.length text

theorem finiteMatch_correct {n : ℕ} (p text : List (Fin n)) (s : ℕ) :
    s ∈ finiteMatch p text ↔ MatchAt p text s :=
  automatonMatch_correct p _ (tableStep_transition p) text s

/-- Exact number of table lookups in the matching loop. -/
def transitionCalls {β : Type} : List β → ℕ
  | [] => 0
  | _::as => 1+transitionCalls as

theorem transitionCalls_eq {β : Type} (text : List β) : transitionCalls text = text.length := by
  induction text with
  | nil => rfl
  | cons a t ih => simp [transitionCalls,ih,Nat.add_comm]

/-- Comparison budget for descending suffix tests for all states and symbols.
    Each test compares at most m characters. -/
def transitionComparisonBudget (m alphabet : ℕ) : ℕ := (m+1)*alphabet*((m+1)*m)

end CLRS.StringMatching
