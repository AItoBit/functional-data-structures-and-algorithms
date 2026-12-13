import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-! # Least-significant-digit radix sort -/
namespace CLRS.Linear.Radix

variable {α β : Type*}

def StableOn [DecidableEq β] (key : α → β) (xs ys : List α) : Prop :=
  ∀ v, ys.filter (fun x => decide (key x = v)) =
    xs.filter (fun x => decide (key x = v))

/-- If all equal-high-digit subsequences are ordered, ordering the high
digit is enough for the two-digit lexicographic condition. -/
theorem refine_order [LinearOrder β] {key : α → β} {R : α → α → Prop}
    {xs : List α} (h : xs.Pairwise (fun a b => key a ≤ key b))
    (sub : ∀ v, (xs.filter fun x => decide (key x = v)).Pairwise R) :
    xs.Pairwise (fun a b => key a < key b ∨ (key a = key b ∧ R a b)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons] at h ⊢
    constructor
    · intro y hy
      rcases lt_or_eq_of_le (h.1 y hy) with lt|eq
      · exact Or.inl lt
      · right
        refine ⟨eq,?_⟩
        have s := sub (key x)
        simp only [List.filter_cons,decide_true,if_true,List.pairwise_cons] at s
        exact s.1 y (List.mem_filter.mpr ⟨hy,decide_eq_true eq.symm⟩)
    · apply ih h.2
      intro v
      have s := sub v
      rw [List.filter_cons] at s
      split at s
      · exact s.of_cons
      · exact s

def digit (base : ℕ) (hb : 0 < base) (i n : ℕ) : Fin base :=
  ⟨(n / base^i) % base, Nat.mod_lt _ hb⟩

theorem remainder_step (b i x : ℕ) :
    x % b^(i+1) = b^i * ((x/b^i)%b) + x % b^i := by
  rw [Nat.pow_succ]
  conv => lhs; rw [← Nat.mod_add_div (x % (b^i*b)) (b^i)]
  rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ ⟨b,rfl⟩, Nat.add_comm]

variable {b : ℕ} (hb : 0 < b) (key : α → ℕ)
abbrev Pass (α : Type*) (b : ℕ) := (α → Fin b) → List α → List α

def run (sort : Pass α b) : ℕ → List α → List α
  | 0, xs => xs
  | d+1, xs => sort (fun x => digit b hb d (key x)) (run sort d xs)

theorem run_perm (sort : Pass α b) (perm : ∀ key xs, (sort key xs).Perm xs)
    (xs : List α) (d : ℕ) : (run hb key sort d xs).Perm xs := by
  induction d with
  | zero => exact List.Perm.refl _
  | succ d ih => exact (perm _ _).trans ih

theorem run_remainder (sort : Pass α b)
    (sorted : ∀ key xs, (sort key xs).Pairwise (fun a b => key a ≤ key b))
    (stable : ∀ key xs, StableOn key xs (sort key xs))
    (xs : List α) (d : ℕ) :
    (run hb key sort d xs).Pairwise (fun a c => key a % b^d ≤ key c % b^d) := by
  induction d with
  | zero => simp [run,List.pairwise_iff_getElem,Nat.mod_one]
  | succ d ih =>
    let f := fun x => digit b hb d (key x)
    have h := refine_order (R:=fun a c => key a % b^d ≤ key c % b^d) (sorted f (run hb key sort d xs)) (fun v => by
      have e := stable f (run hb key sort d xs) v
      convert ih.filter (fun x => decide (f x = v)) using 1
      convert e using 2; funext x; by_cases h : f x = v <;> simp [h])
    change (sort f (run hb key sort d xs)).Pairwise _
    apply h.imp
    intro x y le
    rw [remainder_step,remainder_step]
    rcases le with lt|⟨eq,le⟩
    · have hlt : ((key x / b^d)%b) < (key y/b^d)%b := lt
      have hlt' := Nat.mul_le_mul_left (b^d) (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at hlt'
      have hmod : key x % b^d < b^d := Nat.mod_lt (key x) (Nat.pow_pos hb)
      apply le_trans ?_ (Nat.le_add_right _ _)
      exact (Nat.add_le_add_left hmod.le _).trans hlt'
    · have he := congrArg Fin.val eq
      change ((key x/b^d)%b) = (key y/b^d)%b at he
      rw [he]
      exact Nat.add_le_add_left le _

theorem run_sorted (sort : Pass α b)
    (perm : ∀ key xs, (sort key xs).Perm xs)
    (sorted : ∀ key xs, (sort key xs).Pairwise (fun a b => key a ≤ key b))
    (stable : ∀ key xs, StableOn key xs (sort key xs))
    (xs : List α) (d : ℕ) (bounded : ∀ x ∈ xs, key x < b^d) :
    (run hb key sort d xs).Pairwise (fun a c => key a ≤ key c) := by
  rw [List.pairwise_iff_getElem] at ⊢
  intro i j hi hj hij
  have H := List.pairwise_iff_getElem.mp (run_remainder hb key sort sorted stable xs d) i j hi hj hij
  have p := run_perm hb key sort perm xs d
  rw [Nat.mod_eq_of_lt (bounded _ (p.mem_iff.mp (List.getElem_mem hi))),
    Nat.mod_eq_of_lt (bounded _ (p.mem_iff.mp (List.getElem_mem hj)))] at H
  exact H

end CLRS.Linear.Radix
