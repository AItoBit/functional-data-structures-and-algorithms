import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic
import Mathlib.Order.Defs.LinearOrder

namespace CLRS.DynamicProgramming.LIS

/-- Binary search over indices in [lo,lo+len). The second component counts
the inspected entries. The side conditions live in the proof, not the code. -/
def bisect (cut : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, _ => (lo,0)
  | _+1, lo, 0 => (lo,0)
  | fuel+1, lo, w+1 =>
    let half := (w+1)/2
    let mid := lo+half
    let r := if cut mid then bisect cut fuel (mid+1) (w-half)
      else bisect cut fuel lo half
    (r.1,r.2+1)

theorem bisect_spec (cut : ℕ → Bool) (bound fuel lo w : ℕ)
    (fit : lo+w ≤ bound) (enough : w < 2^fuel)
    (sorted : ∀ i j, i ≤ j → j < bound → cut j = true → cut i = true)
    (pre : ∀ i < lo, cut i = true)
    (post : ∀ i, lo+w ≤ i → i < bound → cut i = false) :
    let r := bisect cut fuel lo w
    lo ≤ r.1 ∧ r.1 ≤ lo+w ∧ r.2 ≤ fuel ∧
      (∀ i < r.1, cut i = true) ∧ (∀ i, r.1 ≤ i → i < bound → cut i = false) := by
  induction fuel generalizing lo w with
  | zero =>
    have : w = 0 := by simpa using Nat.lt_one_iff.mp enough
    subst w
    simpa [bisect] using And.intro pre post
  | succ f ih =>
    cases w with
    | zero => simpa [bisect] using And.intro pre post
    | succ w =>
      let half := (w+1)/2
      have hh : half ≤ w := by dsimp [half]; omega
      have ht : half < 2^f := by
        rw [Nat.pow_succ] at enough
        dsimp [half]; omega
      have hrt : w-half < 2^f := by
        rw [Nat.pow_succ] at enough
        dsimp [half]; omega
      rw [bisect]
      change let r := if cut (lo+half) then bisect cut f (lo+half+1) (w-half)
             else bisect cut f lo half
             lo ≤ r.1 ∧ r.1 ≤ lo+(w+1) ∧ r.2+1 ≤ f+1 ∧
             (∀ i < r.1, cut i = true) ∧ (∀ i, r.1 ≤ i → i < bound → cut i = false)
      dsimp only
      by_cases yes : cut (lo+half) = true
      · rw [if_pos yes]
        have lo' : ∀ i < lo+half+1, cut i = true := fun i h =>
          sorted i (lo+half) (by omega) (by omega) yes
        have post' : ∀ i, lo+half+1+(w-half) ≤ i → i < bound → cut i = false :=
          fun i h hi => post i (by omega) hi
        obtain ⟨hl,hu,hc,hp,hq⟩ := ih (lo+half+1) (w-half) (by omega) hrt lo' post'
        exact ⟨by omega,by omega,by omega,hp,hq⟩
      · rw [if_neg yes]
        have post' : ∀ i, lo+half ≤ i → i < bound → cut i = false := by
          intro i h hi
          cases he : cut i with
          | false => rfl
          | true => exact (yes (sorted _ _ h hi he)).elim
        obtain ⟨hl,hu,hc,hp,hq⟩ := ih lo half (by omega) ht pre post'
        exact ⟨hl,by omega,by omega,hp,hq⟩

def lowerBound (cut : ℕ → Bool) (n : ℕ) : ℕ × ℕ :=
  bisect cut (Nat.clog 2 (n+1)) 0 n

theorem lowerBound_spec (cut : ℕ → Bool) (n : ℕ)
    (sorted : ∀ i j, i ≤ j → j < n → cut j = true → cut i = true) :
    (lowerBound cut n).1 ≤ n ∧ (lowerBound cut n).2 ≤ Nat.clog 2 (n+1) ∧
      (∀ i < (lowerBound cut n).1, cut i = true) ∧
      (∀ i, (lowerBound cut n).1 ≤ i → i < n → cut i = false) := by
  have pow := Nat.le_pow_clog (by decide : 1 < 2) (n+1)
  have := bisect_spec cut n (Nat.clog 2 (n+1)) 0 n (by simp) (by omega) sorted
      (by omega) (by omega)
  simpa [lowerBound] using this

end CLRS.DynamicProgramming.LIS
