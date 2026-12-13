import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Find

namespace CLRS.StringMatching.KMP

variable {α : Type} [DecidableEq α]

/-- Length of the largest prefix of p, bounded by b, that is a suffix of the text read. -/
structure Best (p t : List α) (b q : ℕ) : Prop where
  bound : q ≤ b
  suffix : p.take q <:+ t
  greatest : ∀ i ≤ b, p.take i <:+ t → i ≤ q

def TableOK (p : List α) (f : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ q, 0 < q → q ≤ n → Best p (p.take q) (q-1) (f q)

private theorem suffix_snoc {a b : List α} {x y : α} :
    (a++[x] <:+ b++[y]) ↔ a <:+ b ∧ x=y := by
  constructor
  · rintro ⟨c,h⟩
    rw [← List.append_assoc] at h
    obtain ⟨hh,xy⟩ := List.append_inj' h (by simp)
    exact ⟨⟨c,hh⟩,by simpa using xy⟩
  · rintro ⟨⟨c,rfl⟩,rfl⟩
    exact ⟨c,(List.append_assoc _ _ _).symm⟩

private theorem suffix_next {p t : List α} {q : ℕ} {x : α} (hq : q < p.length) :
    p.take (q+1) <:+ t++[x] ↔ p.take q <:+ t ∧ p[q]? = some x := by
  rw [List.take_succ_eq_append_getElem hq,suffix_snoc,List.getElem?_eq_getElem hq]
  simp

/-- KMP's failure-loop transition. The second component counts symbol comparisons.
The guard on a failing link makes the routine total on arbitrary tables. -/
def advance (get : ℕ → Option α) (failure : ℕ → ℕ) (q : ℕ) (x : α) : ℕ × ℕ :=
  if get q = some x then (q+1,1)
  else if h : failure q < q then
    let r := advance get failure (failure q) x
    (r.1,r.2+1)
  else (0,1)
termination_by q

theorem advance_cost (get : ℕ → Option α) (f : ℕ → ℕ) (q : ℕ) (x : α) :
    (advance get f q x).2 + (advance get f q x).1 ≤ q+2 := by
  rw [advance]
  split
  · simp; omega
  · split
    · have h := advance_cost get f (f q) x
      simp only [Prod.fst,Prod.snd]
      omega
    · simp
termination_by q
decreasing_by assumption

theorem advance_correct (p t : List α) (get : ℕ → Option α) (f : ℕ → ℕ)
    (q : ℕ) (x : α) (same : ∀ i, get i = p[i]?)
    (hq : q < p.length) (ok : TableOK p f q) (suff : p.take q <:+ t) :
    Best p (t++[x]) (q+1) (advance get f q x).1 := by
  rw [advance]
  split
  · rename_i eq
    exact ⟨le_rfl,(suffix_next hq).mpr ⟨suff,(same q) ▸ eq⟩, fun _ h _ => h⟩
  · rename_i neq
    have no : ¬ p.take (q+1) <:+ t++[x] := fun hp => neq ((same q).symm ▸ ((suffix_next hq).mp hp).2)
    split
    · rename_i less
      have pos : 0 < q := by omega
      have border := ok q pos (by omega)
      have rec := advance_correct p t get f (f q) x same (by omega)
        (fun i hi hq' => ok i hi (by omega)) (border.suffix.trans suff)
      refine ⟨rec.bound.trans (by omega), rec.suffix,?_⟩
      intro i ib si
      have strict : i < q+1 := lt_of_le_of_ne ib (fun eq => no (eq ▸ si))
      by_cases iz : i = 0
      · omega
      · have ll : i-1 < p.length := by omega
        have cand : p.take (i-1) <:+ t := ((suffix_next ll).mp (by simpa [show i-1+1=i by omega] using si)).1
        have len : (p.take (i-1)).length ≤ (p.take q).length := by simp; omega
        have cb := List.suffix_of_suffix_length_le cand suff len
        have yes := border.greatest (i-1) (by omega) cb
        exact rec.greatest i (by omega) si
    · rename_i noLess
      have z : q = 0 := by
        by_contra nz
        have b := (ok q (by omega) le_rfl).bound
        omega
      refine ⟨Nat.zero_le _,by simp,?_⟩
      intro i ib si
      by_contra nz
      have e : i = q+1 := by omega
      exact no (e ▸ si)
termination_by q
decreasing_by assumption

/-- Enlarge the bound on the candidate result if the previous state was already maximal. -/
theorem advance_best (p t : List α) (get : ℕ → Option α) (f : ℕ → ℕ)
    (b q : ℕ) (x : α) (same : ∀ i, get i = p[i]?)
    (hb : b < p.length) (ok : TableOK p f b) (best : Best p t b q) :
    Best p (t++[x]) (b+1) (advance get f q x).1 := by
  have bq := best.bound
  have a := advance_correct p t get f q x same (by omega)
    (fun i hi hq => ok i hi (by omega)) best.suffix
  refine ⟨a.bound.trans (by omega),a.suffix,?_⟩
  intro i ib si
  by_cases iz : i=0
  · omega
  · have ll : i-1 < p.length := by omega
    have cand : p.take (i-1) <:+ t := ((suffix_next ll).mp (by simpa [show i-1+1=i by omega] using si)).1
    have bound := best.greatest (i-1) (by omega) cand
    exact a.greatest i (by omega) si

end CLRS.StringMatching.KMP
