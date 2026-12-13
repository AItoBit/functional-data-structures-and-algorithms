import StringMatching.AutomataMatcher
import StringMatching.KMPTable
import StringMatching.AutomataExercises

namespace CLRS.StringMatching

variable {α : Type} [DecidableEq α]

theorem transition_success {p : List α} {q : ℕ} {a : α} (h : p[q]? = some a) :
    transition p q a = q+1 := by
  have b : q < p.length := by
    by_contra! h'
    simp [List.getElem?_eq_none_iff.mpr h'] at h
  have next : p[q] = a := by
    simpa [List.getElem?_eq_getElem b] using h
  exact (transition_spine (Nat.le_of_lt b)).mpr
    ⟨by omega,by rw [List.take_succ_eq_append_getElem b,next]⟩

theorem transition_ne_success {p : List α} {q : ℕ} {a : α} (b : q ≤ p.length)
    (miss : p[q]? ≠ some a) : transition p q a ≠ q+1 := by
  intro h
  obtain ⟨len,eq⟩ := (transition_spine b).mp h
  have qb : q < p.length := by omega
  rw [List.take_succ_eq_append_getElem qb,List.append_right_inj] at eq
  apply miss
  rw [List.getElem?_eq_getElem qb]
  simpa using eq

theorem transition_first_miss {p : List α} {a : α} (miss : p[0]? ≠ some a) :
    transition p 0 a = 0 := by
  have h := prefixSuffix_le_text (suffixLength_spec p (p.take 0++[a]))
  have no := transition_ne_success (Nat.zero_le p.length) miss
  change ¬suffixLength p (p.take 0++[a]) = 1 at no
  change suffixLength p (p.take 0++[a]) = 0
  simp only [List.take_zero,List.nil_append,List.length_singleton] at h no ⊢
  omega

/-- Exercise 32.4-8. A mismatch in a positive state can use the whole row
    of the longest proper border, including when the state is accepting. -/
theorem transition_failure (p : List α) (f : ℕ → ℕ) {q : ℕ} (hq : 0 < q)
    (bound : q ≤ p.length) (ok : KMP.TableOK p f q) (a : α) (miss : p[q]? ≠ some a) :
    transition p q a = transition p (f q) a := by
  let r := transition p q a
  let r' := transition p (f q) a
  have hr : PrefixSuffix p (p.take q++[a]) r := suffixLength_spec _ _
  have hr' : PrefixSuffix p (p.take (f q)++[a]) r' := suffixLength_spec _ _
  have fb := ok q hq le_rfl
  have fl : f q ≤ p.length := by have := fb.bound; omega
  have whole : p.take (f q)++[a] <:+ p.take q++[a] := suffix_snoc fb.suffix a
  apply Nat.le_antisymm
  · have no : r ≠ q+1 := transition_ne_success bound miss
    have rb : r ≤ q+1 := by
      simpa only [List.length_append,List.length_take_of_le bound,List.length_singleton]
        using prefixSuffix_le_text hr
    by_cases zero : r=0
    · change r ≤ r'
      omega
    · have rpos : r-1+1 = r := by omega
      have b : PrefixSuffix p (p.take q++[a]) (r-1+1) := rpos.symm ▸ hr
      have prior := prefixSuffix_before_char b
      have smaller : r-1 ≤ f q := fb.greatest _ (by omega) prior.2
      have len : (p.take r).length ≤ (p.take (f q)++[a]).length := by
        rw [List.length_take_of_le hr.1,List.length_append,List.length_take_of_le fl,List.length_singleton]
        omega
      exact suffixLength_greatest ⟨hr.1,suffix_compare hr.2 whole len⟩
  · exact suffixLength_greatest ⟨hr'.1,hr'.2.trans whole⟩

/-- In a transition row the direct success case uses the next pattern symbol.
    Otherwise reuse one already materialized row indexed by the failure link. -/
def fastTransitionValue {n : ℕ} (get : ℕ → Option (Fin n)) (failure : ℕ → ℕ)
    (rows : Array (Array ℕ)) (q : ℕ) (a : Fin n) : ℕ :=
  if get q = some a then q+1 else if q = 0 then 0 else tableStep rows (failure q) a

def fastTransitionRows {n : ℕ} (get : ℕ → Option (Fin n)) (failure : ℕ → ℕ) :
    ℕ → Array (Array ℕ)
  | 0 => #[]
  | q+1 =>
    let rows := fastTransitionRows get failure q
    rows.push (Array.ofFn (fastTransitionValue get failure rows q))

@[simp] theorem fastTransitionRows_size {n : ℕ} (get : ℕ → Option (Fin n))
    (failure : ℕ → ℕ) (q : ℕ) : (fastTransitionRows get failure q).size = q := by
  induction q with
  | zero => rfl
  | succ q ih => simp [fastTransitionRows,ih]

theorem tableStep_push_self {n : ℕ} (rows : Array (Array ℕ)) (r : Fin n → ℕ) (a : Fin n) :
    tableStep (rows.push (Array.ofFn r)) rows.size a = r a := by
  simp [tableStep,Array.getElem?_ofFn,a.isLt]

theorem tableStep_push_earlier {n : ℕ} (rows : Array (Array ℕ)) (row : Array ℕ) (q : ℕ) (a : Fin n)
    (lt : q < rows.size) : tableStep (rows.push row) q a = tableStep rows q a := by
  simp [tableStep,Array.getElem?_push,show q ≠ rows.size by omega]

theorem fastTransitionRows_correct {n : ℕ} (p : List (Fin n)) (get : ℕ → Option (Fin n))
    (same : ∀ i, get i = p[i]?) (failure : ℕ → ℕ) (ok : KMP.TableOK p failure p.length)
    (r : ℕ) (rb : r ≤ p.length+1) (q : ℕ) (qb : q < r) (a : Fin n) :
    tableStep (fastTransitionRows get failure r) q a = transition p q a := by
  induction r generalizing q with
  | zero => omega
  | succ r ih =>
    rw [fastTransitionRows]
    by_cases eq : q=r
    · subst q
      have last :
          tableStep ((fastTransitionRows get failure r).push
            (Array.ofFn (fastTransitionValue get failure (fastTransitionRows get failure r) r))) r a =
            fastTransitionValue get failure (fastTransitionRows get failure r) r a := by
        simpa only [fastTransitionRows_size] using tableStep_push_self
          (fastTransitionRows get failure r) (fastTransitionValue get failure (fastTransitionRows get failure r) r) a
      rw [last]
      unfold fastTransitionValue
      rw [same]
      split
      · exact (transition_success (by assumption)).symm
      · rename_i miss
        split
        · rename_i zero
          subst r
          exact (transition_first_miss miss).symm
        · have pos : 0 < r := by omega
          have b : r ≤ p.length := by omega
          have smaller := (ok r pos b).bound
          rw [ih (by omega) _ (by omega)]
          exact (transition_failure p failure pos b (fun q hp hq => ok q hp (by omega)) a miss).symm
    · rw [tableStep_push_earlier _ _ _ _ (by simp; omega)]
      exact ih (by omega) q (by omega)

def fastTransitionTable {n : ℕ} (p : List (Fin n)) : Array (Array ℕ) :=
  let chars := p.toArray
  let failure := KMP.prefixTable p
  fastTransitionRows (fun i => chars[i]?) (KMP.read failure) (p.length+1)

theorem fastTransitionTable_correct {n : ℕ} (p : List (Fin n))
    (q : ℕ) (a : Fin n) (b : q ≤ p.length) :
    tableStep (fastTransitionTable p) q a = transition p q a :=
  fastTransitionRows_correct p _ (fun _ => List.getElem?_toArray) _ (KMP.prefixTable_correct p)
    _ le_rfl q (by omega) a

def fastFiniteMatch {n : ℕ} (p text : List (Fin n)) : List ℕ :=
  let tab := fastTransitionTable p
  automatonMatch (tableStep tab) p.length text

theorem fastFiniteMatch_correct {n : ℕ} (p text : List (Fin n)) (s : ℕ) :
    s ∈ fastFiniteMatch p text ↔ MatchAt p text s :=
  automatonMatch_correct p _ (fastTransitionTable_correct p) text s

/-- The number of generated entries after computing the prefix table.
    Each generated entry uses one symbol test and at most one earlier lookup. -/
theorem fastTransitionTable_rows {n : ℕ} (p : List (Fin n)) :
    (fastTransitionTable p).size * n = (p.length+1)*n := by
  simp [fastTransitionTable]

end CLRS.StringMatching
