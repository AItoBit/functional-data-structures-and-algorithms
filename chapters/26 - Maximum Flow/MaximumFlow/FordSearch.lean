import MaximumFlow.AugmentPath
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Card

namespace CLRS.MaximumFlow.Ford

/-- Bounded, cycle-avoiding reference search. The returned list omits the
source; a target reached immediately therefore returns an empty list. -/
def search (positive : Fin n → Fin n → Bool) (target : Fin n) :
    ℕ → Fin n → List (Fin n) → Option (List (Fin n))
  | 0, u, _ => if u = target then some [] else none
  | fuel+1, u, seen =>
    if u = target then some []
    else (List.finRange n).findSome? (fun v =>
      if v ∈ u::seen ∨ positive u v = false then none
      else (search positive target fuel v (u::seen)).map (v::·))

theorem search_sound {positive : Fin n → Fin n → Bool} {target : Fin n}
    {fuel : ℕ} {u : Fin n} {seen xs : List (Fin n)}
    (res : search positive target fuel u seen = some xs) :
    pathEnd u xs = target ∧ (u::xs).Nodup ∧ (∀ v ∈ xs, v ∉ seen) ∧
      ∀ a b, (a,b) ∈ pathArcs u xs → positive a b = true := by
  induction fuel generalizing u seen xs with
  | zero =>
    by_cases h : u = target
    · simp [search,h] at res
      subst xs
      simp [pathEnd,pathArcs,h]
    · simp [search,h] at res
  | succ fuel ih =>
    by_cases h : u = target
    · simp [search,h] at res
      subst xs
      simp [pathEnd,pathArcs,h]
    · simp only [search,if_neg h] at res
      obtain ⟨before,v,after,_,find,_⟩ := List.findSome?_eq_some_iff.mp res
      split at find
      · contradiction
      · rename_i valid
        cases e : search positive target fuel v (u::seen) with
        | none => simp [e] at find
        | some ys =>
          simp [e] at find
          subst xs
          obtain ⟨ending,nd,avoid,good⟩ := ih e
          have fresh := fun h => valid (.inl h)
          have positiveEdge : positive u v = true :=
            Bool.eq_true_of_not_eq_false (fun h => valid (.inr h))
          refine ⟨ending, List.nodup_cons.mpr ⟨?_,nd⟩, ?_, ?_⟩
          · intro um
            rcases List.mem_cons.mp um with eq | ym
            · exact fresh (List.mem_cons.mpr (.inl eq.symm))
            · exact avoid u ym (List.mem_cons_self)
          · intro w wm ws
            rcases List.mem_cons.mp wm with rfl | ym
            · exact fresh (List.mem_cons_of_mem _ ws)
            · exact avoid w ym (List.mem_cons_of_mem _ ws)
          · intro a b edge
            rcases List.mem_cons.mp edge with eq | rem
            · cases eq
              exact positiveEdge
            · exact good _ _ rem

/-- The search never returns a route longer than the supplied edge budget. -/
theorem search_length {positive : Fin n → Fin n → Bool} {target : Fin n}
    {fuel : ℕ} {u : Fin n} {seen xs : List (Fin n)}
    (res : search positive target fuel u seen = some xs) : xs.length ≤ fuel := by
  induction fuel generalizing u seen xs with
  | zero =>
    by_cases h : u = target
    · simp [search,h] at res
      simp [← res]
    · simp [search,h] at res
  | succ fuel ih =>
    by_cases h : u = target
    · simp [search,h] at res
      subst xs
      simp
    · simp only [search,if_neg h] at res
      obtain ⟨_,v,_,_,found,_⟩ := List.findSome?_eq_some_iff.mp res
      split at found
      · contradiction
      · cases e : search positive target fuel v (u::seen) with
        | none => simp [e] at found
        | some ys =>
          simp [e] at found
          subst xs
          exact Nat.succ_le_succ (ih e)

theorem search_complete (positive : Fin n → Fin n → Bool) (target : Fin n)
    (fuel : ℕ) (u : Fin n) (seen xs : List (Fin n))
    (endAt : pathEnd u xs = target) (nd : (u::xs).Nodup)
    (avoid : ∀ v ∈ xs, v ∉ seen)
    (good : ∀ a b, (a,b) ∈ pathArcs u xs → positive a b = true)
    (length : xs.length ≤ fuel) : ∃ ys, search positive target fuel u seen = some ys := by
  induction fuel generalizing u seen xs with
  | zero =>
    have e : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero length)
    subst xs
    exact ⟨[], by simp [search,show u = target from endAt]⟩
  | succ fuel ih =>
    by_cases h : u = target
    · exact ⟨[], by simp [search,h]⟩
    · cases xs with
      | nil => exact (h endAt).elim
      | cons v xs =>
        have fresh : v ∉ u::seen := by
          intro mv
          rcases List.mem_cons.mp mv with e | e
          · subst v
            exact (List.nodup_cons.mp nd).1 (List.mem_cons_self)
          · exact avoid v List.mem_cons_self e
        have avoidTail : ∀ w ∈ xs, w ∉ u::seen := by
          intro w hw wm
          rcases List.mem_cons.mp wm with rfl | mem
          · exact (List.nodup_cons.mp nd).1 (List.mem_cons_of_mem _ hw)
          · exact avoid w (List.mem_cons_of_mem _ hw) mem
        have pv : positive u v = true := good _ _ (List.mem_cons_self)
        obtain ⟨ys, rec⟩ := ih v (u::seen) xs endAt nd.tail avoidTail
          (fun a b edge => good _ _ (List.mem_cons_of_mem _ edge))
          (Nat.le_of_succ_le_succ length)
        cases found : search positive target (fuel+1) u seen with
        | some walk => exact ⟨walk,rfl⟩
        | none =>
          simp only [search,if_neg h] at found
          have misses := List.findSome?_eq_none_iff.mp found v (List.mem_finRange _)
          simp [fresh,pv,rec] at misses

def findPath (positive : Fin n → Fin n → Bool) (s t : Fin n) : Option (List (Fin n)) :=
  search positive t (n-1) s []

theorem findPath_none_iff {positive : Fin n → Fin n → Bool} {s t : Fin n} :
    findPath positive s t = none ↔ ¬ ResidualReach (fun u v => positive u v = true) s t := by
  constructor
  · intro hn p
    obtain ⟨xs,ending,nd,good⟩ := reach_to_simple p
    have card := Finset.card_le_univ (s::xs).toFinset
    rw [List.toFinset_card_of_nodup nd] at card
    have size : xs.length ≤ n-1 := by simp at card; omega
    obtain ⟨ys, found⟩ := search_complete positive t (n-1) s [] xs ending nd
      (by simp) good size
    unfold findPath at hn
    simp [hn] at found
  · intro blocked
    cases e : findPath positive s t with
    | none => rfl
    | some xs =>
      obtain ⟨ending,_,_,good⟩ := search_sound e
      exact (blocked (ending ▸ path_reaches good)).elim

end CLRS.MaximumFlow.Ford
