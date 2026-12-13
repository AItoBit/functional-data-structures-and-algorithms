import ShortestPaths.ArbitrageWitness
import Mathlib.Tactic.Ring

namespace CLRS.ShortestPaths.Arbitrage

theorem allTable_length (r : Fin n → Fin n → ℚ) (k : ℕ) (u : Fin n)
    (out : Candidate n) (h : (allTable r k).get u = some out) :
    out.2.length ≤ k := by
  induction k generalizing u out with
  | zero =>
    simp [allTable] at h
    cases h
    exact le_rfl
  | succ k ih =>
    simp only [allTable,vector_ofFn_get] at h
    rcases List.mem_cons.mp (choose_value h) with hInit | other
    · have eq := Option.some.inj hInit
      cases eq
      exact Nat.zero_le _
    · obtain ⟨v,_,eq⟩ := List.mem_map.mp other
      cases ev : (allTable r k).get v with
      | none => simp [ev] at eq
      | some p =>
        rw [ev] at eq
        change some (r u v*p.1,v::p.2) = some out at eq
        have eq := Option.some.inj eq
        subst out
        exact Nat.succ_le_succ (ih v p ev)

theorem firstBad_length (r : Fin n → Fin n → ℚ) {u : Fin n} {vs : List (Fin n)}
    (h : firstBad r = some (u,vs)) : vs.length ≤ n+1 := by
  obtain ⟨a,_,ha⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨b,_,hb⟩ := List.exists_of_findSome?_eq_some ha
  unfold badStep at hb
  obtain ⟨p,hfilter,eq⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have ⟨hit,_⟩ := Option.filter_eq_some.mp hfilter
  exact Nat.succ_le_succ (allTable_length r n b p hit)

theorem normalize_length [DecidableEq V] (r : V → V → ℚ) (u : V) (xs out : List V)
    (h : normalize r u xs = .inr out) : out.length ≤ xs.length := by
  induction xs generalizing u out with
  | nil => simp [normalize] at h; simp [h]
  | cons v vs ih =>
    cases er : normalize r v vs with
    | inl out => simp [normalize,er] at h
    | inr p =>
      have bound := ih v p er
      cases ec : cutAt u v p with
      | none => simp [normalize,er,ec] at h; simp [← h,bound]
      | some pair =>
        obtain ⟨a,b⟩ := pair
        simp only [normalize,er,ec] at h
        split at h
        · contradiction
        · cases h
          have eq := (cutAt_spec ec).1
          rw [eq,List.length_append] at bound
          simp
          omega

/-- Count a normalization step, its search over a suffix, and any product
calculation on a prefix. This is a conservative visit count. -/
def normalizeWork [DecidableEq V] (r : V → V → ℚ) (u : V) : List V → ℕ
  | [] => 1
  | v::vs =>
    let sub := normalizeWork r v vs
    match normalize r v vs with
    | .inl _ => sub+1
    | .inr p =>
      match cutAt u v p with
      | none => sub+1+(p.length+1)
      | some (a,_) => sub+1+(p.length+1)+(a.length+1)

theorem normalization_quadratic [DecidableEq V] (r : V → V → ℚ) (u : V) (xs : List V) :
    normalizeWork r u xs ≤ 3*(xs.length+1)*(xs.length+1) := by
  induction xs generalizing u with
  | nil => simp [normalizeWork]
  | cons v vs ih =>
    have ub := ih v
    have grow : 3*(vs.length+2)*(vs.length+2) =
        3*(vs.length+1)*(vs.length+1) + 6*vs.length + 9 := by ring
    simp only [normalizeWork,List.length_cons,Nat.succ_eq_add_one,Nat.add_assoc]
    rw [grow]
    cases er : normalize r v vs with
    | inl _ => simp only; omega
    | inr p =>
      have len := normalize_length r v vs p er
      cases ec : cutAt u v p with
      | none => simp only [ec]; omega
      | some pair =>
        obtain ⟨a,b⟩ := pair
        have eq := congrArg List.length (cutAt_spec ec).1
        simp only [List.length_append] at eq
        simp only [ec]
        omega

end CLRS.ShortestPaths.Arbitrage
