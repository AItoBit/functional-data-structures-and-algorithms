import GettingStarted.Inversions
import Mathlib.Data.List.Permutation
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! CLRS §2.2: uniform average insertion cost on distinct keys. -/

namespace CLRS.GettingStarted

variable {α : Type*} [LinearOrder α]

private theorem counts_complement (x : α) (xs : List α) (h : x ∉ xs) :
    xs.countP (fun y => decide (y < x)) + xs.countP (fun y => decide (x < y)) = xs.length := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hne : x ≠ y := fun he => h (by simp [he])
    have hn : x ∉ ys := fun hm => h (List.mem_cons_of_mem _ hm)
    have htail := ih hn
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · simp [List.countP_cons, hxy, not_lt_of_ge hxy.le, ← htail, Nat.add_assoc,
        Nat.add_left_comm, Nat.add_comm]
    · simp [List.countP_cons, hyx, not_lt_of_ge hyx.le, ← htail, Nat.add_assoc,
        Nat.add_left_comm, Nat.add_comm]

/-- Every pair of positions in a distinct-key input contributes an inversion
in exactly one of the forward and reverse orderings. -/
theorem inversionCount_add_reverse (xs : List α) (h : xs.Nodup) :
    inversionCount xs + inversionCount xs.reverse = pairCapacity xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hn, hu⟩ := List.nodup_cons.mp h
    have hc := crossInversions_perm (List.reverse_perm xs) (List.Perm.refl [x])
    have hp := counts_complement x xs hn
    have hi := ih hu
    rw [List.reverse_cons, inversionCount_append, hc]
    simp only [inversionCount, crossInversions, List.countP_nil, Nat.add_zero,
      List.length_cons, pairCapacity]
    omega

omit [LinearOrder α] in
private theorem reverse_permutations_perm (xs : List α) (h : xs.Nodup) :
    (xs.permutations.map List.reverse).Perm xs.permutations := by
  have hn := List.nodup_permutations xs h
  have hi : Function.Injective (List.reverse : List α → List α) :=
    fun a b he => by simpa only [List.reverse_reverse] using congrArg List.reverse he
  refine (List.perm_ext_iff_of_nodup (hn.map hi) hn).mpr ?_
  intro ys
  constructor
  · intro hm
    obtain ⟨zs, hz, rfl⟩ := List.mem_map.mp hm
    exact List.mem_permutations.mpr ((List.reverse_perm zs).trans (List.mem_permutations.mp hz))
  · intro hm
    have hp := List.mem_permutations.mp hm
    exact List.mem_map.mpr ⟨ys.reverse,
      List.mem_permutations.mpr ((List.reverse_perm ys).trans hp), List.reverse_reverse _⟩

private theorem sum_inversions_and_reverse (inputs : List (List α)) (n : Nat)
    (h : ∀ xs ∈ inputs, xs.Nodup ∧ xs.length = n) :
    (inputs.map inversionCount).sum + (inputs.map (fun xs => inversionCount xs.reverse)).sum =
      inputs.length * pairCapacity n := by
  induction inputs with
  | nil => simp
  | cons xs inputs ih =>
    have hx := h xs (by simp)
    have hr := ih (fun ys hy => h ys (by simp [hy]))
    have he := inversionCount_add_reverse xs hx.1
    rw [hx.2] at he
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Under the uniform distribution on the permutations of distinct keys, the
average shift count is n(n−1)/4. This is the exact integer equation for the
total over that sample space, without rounding the average. -/
theorem uniformInsertionShifts (xs : List α) (h : xs.Nodup) :
    4 * (xs.permutations.map (insertionShiftCount id)).sum =
      xs.length.factorial * (xs.length * (xs.length - 1)) := by
  have hsum := sum_inversions_and_reverse xs.permutations xs.length
    (fun ys hy => let hp := List.mem_permutations.mp hy
      ⟨hp.nodup_iff.mpr h, hp.length_eq⟩)
  have heq : (xs.permutations.map (fun ys => inversionCount ys.reverse)).sum =
      (xs.permutations.map inversionCount).sum := by
    simpa only [List.map_map, Function.comp_def] using
      ((reverse_permutations_perm xs h).map inversionCount).sum_eq
  rw [heq, List.length_permutations] at hsum
  have hmap : (xs.permutations.map (insertionShiftCount id)) =
      xs.permutations.map inversionCount := by
    apply List.map_congr_left
    intro ys _
    simp [insertionShiftCount_eq_inversions]
  rw [hmap]
  have hp := pairCapacity_double xs.length
  rw [← hp, ← Nat.mul_assoc, Nat.mul_comm xs.length.factorial 2, Nat.mul_assoc, ← hsum]
  omega

end CLRS.GettingStarted
