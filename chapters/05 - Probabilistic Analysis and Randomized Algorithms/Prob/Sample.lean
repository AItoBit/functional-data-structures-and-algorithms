import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp

/-! # Exercise 5.3-7 · Sampling without replacement

Write n = d + m. This keeps the difference d fixed during recursion.
A random tape stores one independent uniform choice at each positive
depth. The returned pair contains the zero-based sample and call count.
-/

namespace CLRS.Prob.Sample
open Finset

def Tape (d : ℕ) : ℕ → Type
  | 0 => Unit
  | m + 1 => Tape d m × Fin (d + m + 1)

instance tapeFinite (d : ℕ) : (m : ℕ) → Fintype (Tape d m)
  | 0 => inferInstanceAs (Fintype Unit)
  | m + 1 => by
    letI := tapeFinite d m
    exact inferInstanceAs (Fintype (Tape d m × Fin (d + m + 1)))

/-- A repeated draw selects the newly available element. -/
def extend (n i : ℕ) (s : Finset ℕ) :=
  if i ∈ s then insert n s else insert i s

def run (d : ℕ) : (m : ℕ) → Tape d m → Finset ℕ × ℕ
  | 0, _ => (∅, 0)
  | m+1, t =>
    let t' : Tape d m × Fin (d+m+1) := t
    let prev := run d m t'.1
    (extend (d+m) t'.2 prev.1, prev.2 + 1)

theorem run_spec (d m : ℕ) (t : Tape d m) :
    (run d m t).1 ⊆ range (d+m) ∧ (run d m t).1.card = m ∧ (run d m t).2 = m := by
  induction m with
  | zero => simp [run]
  | succ m ih =>
    change Tape d m × Fin (d+m+1) at t
    rcases t with ⟨p,i⟩
    obtain ⟨hs,hc,ht⟩ := ih p
    have hu := hs.trans (range_mono (Nat.le_succ (d+m)))
    have hn : d+m ∉ (run d m p).1 := fun h => (lt_irrefl _) (mem_range.mp (hs h))
    simp only [run, ht, and_true, extend, ← Nat.add_assoc]
    split
    · exact ⟨insert_subset (mem_range.mpr (by omega)) hu, by rw [card_insert_of_not_mem hn, hc]⟩
    · next hi => exact ⟨insert_subset (mem_range.mpr i.isLt) hu, by rw [card_insert_of_not_mem hi, hc]⟩

variable {n i : ℕ} {a s : Finset ℕ}

/-- Fix a target sample s and last draw i. Exactly one previous sample
can lead to s if i belongs to s, and none otherwise. -/
theorem extend_iff (ha : a ⊆ range n) :
    extend n i a = s ↔ i ∈ s ∧ a = s.erase (if n ∈ s then n else i) := by
  have hn : n ∉ a := fun h => (lt_irrefl _) (mem_range.mp (ha h))
  constructor
  · intro h
    subst s
    unfold extend
    split
    · next h => simp [h,erase_insert hn]
    · next h =>
        by_cases e : n = i
        · subst n; simp [erase_insert hn]
        · simp [hn,e,erase_insert h]
  · rintro ⟨hi,rfl⟩
    by_cases h : n ∈ s
    · rw [if_pos h]
      by_cases e : i = n
      · subst i; simp [extend,insert_erase h]
      · rw [extend, if_pos (mem_erase.mpr ⟨e,hi⟩),insert_erase h]
    · rw [if_neg h]
      simp [extend,insert_erase hi]

private theorem smaller (hs : s ⊆ range (n+1)) (i : ℕ) :
    s.erase (if n ∈ s then n else i) ⊆ range n := by
  intro j hj
  obtain ⟨h,hh⟩ := mem_erase.mp hj
  have hlt := mem_range.mp (hs hh)
  have he : j ≠ n := by
    intro e
    subst j
    simp [hh] at h
  exact mem_range.mpr (by omega)

theorem ways (d m : ℕ) (s : Finset ℕ) (hs : s ⊆ range (d+m)) (hc : s.card = m) :
    (∑ t : Tape d m, if (run d m t).1 = s then 1 else 0 : ℕ) = m.factorial := by
  induction m generalizing s with
  | zero =>
    rw [card_eq_zero.mp hc]
    change (∑ _ : Unit, if (∅ : Finset ℕ) = ∅ then 1 else 0 : ℕ) = _
    simp
  | succ m ih =>
    rw [← Nat.add_assoc] at hs
    let f (t : Tape d m × Fin (d+m+1)) : ℕ :=
      if extend (d+m) t.2 (run d m t.1).1 = s then 1 else 0
    change (∑ t, f t) = _
    rw [Fintype.sum_prod_type_right]
    calc
      _ = ∑ i : Fin (d+m+1), if (i:ℕ) ∈ s then m.factorial else 0 := by
        refine sum_congr rfl fun i _ => ?_
        simp only [f, extend_iff (run_spec d m _).1]
        by_cases hi : (i:ℕ) ∈ s
        · simp only [hi,true_and,if_true]
          apply ih _ (smaller hs i)
          have hh : (if d+m ∈ s then d+m else (i:ℕ)) ∈ s := by split <;> assumption
          rw [card_erase_of_mem hh,hc,Nat.add_sub_cancel]
        · simp [hi]
      _ = _ := by
        rw [Fin.sum_univ_eq_sum_range (fun i => if i ∈ s then m.factorial else 0),
          ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs, sum_const, smul_eq_mul, hc,
          Nat.factorial_succ]

theorem tape_card (d m : ℕ) :
    Fintype.card (Tape d m) = m.factorial * (d+m).choose m := by
  induction m with
  | zero => change Fintype.card Unit = _; simp
  | succ m ih =>
    change Fintype.card (Tape d m × Fin (d+m+1)) = _
    rw [Fintype.card_prod, Fintype.card_fin, ih, ← Nat.descFactorial_eq_factorial_mul_choose,
      ← Nat.descFactorial_eq_factorial_mul_choose, ← Nat.add_assoc]
    exact (Nat.mul_comm _ _).trans (Nat.succ_descFactorial_succ _ _).symm

/-- The probability of each valid sample is exactly one over n choose m. -/
theorem uniform (d m : ℕ) (s : Finset ℕ) (hs : s ⊆ range (d+m)) (hc : s.card = m) :
    ((#{t : Tape d m | (run d m t).1 = s} : ℝ) / Fintype.card (Tape d m)) =
      1 / ((d+m).choose m : ℝ) := by
  rw [card_filter, ways d m s hs hc, tape_card, Nat.cast_mul]
  have h : (m.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  rw [div_mul_eq_div_div, div_self h]

end CLRS.Prob.Sample
