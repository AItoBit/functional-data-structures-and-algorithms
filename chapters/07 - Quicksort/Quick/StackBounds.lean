import Quick.Stack

namespace CLRS.Quick.Stack

open Core
variable {α : Type*} [LinearOrder α]

theorem smaller_cap (p r : ℕ) (A : Arr α) (frame peak cost cap : ℕ)
    (hp : peak ≤ cap) (hf : frame + Nat.log 2 (len p r) ≤ cap) :
    (run true p r A frame peak cost).depth ≤ cap := by
  rw [run]
  split
  · rename_i h
    let z := partition p r A
    have hz := (partition_spec p r A h.2.le).1
    have zp : p ≤ z.1 := hz.1
    have zr : z.1 ≤ r := hz.2.1
    have hlog : Nat.log 2 (len p r) = Nat.log 2 (len p r / 2) + 1 :=
      Nat.log_of_one_lt_of_le (by decide) (by unfold len; omega)
    rw [hlog] at hf
    dsimp only
    split
    · rename_i e
      change smallRight true p z.1 r = true at e
      have l : r-z.1 < z.1-p := by simpa [smallRight] using e
      have hs : len (z.1+1) r ≤ len p r / 2 := by unfold len; omega
      have hl := Nat.log_mono_right (b:=2) hs
      let B := run true (z.1+1) r z.2 (frame+1) (max peak (frame+1)) (cost+r-p)
      have bp : B.depth ≤ cap :=
        smaller_cap (z.1+1) r z.2 (frame+1) (max peak (frame+1)) (cost+r-p) cap
          (max_le hp (by omega)) (by omega)
      have ht : len p (z.1-1) ≤ len p r := by unfold len; omega
      have hh := Nat.log_mono_right (b:=2) ht
      exact smaller_cap p (z.1-1) B.out frame B.depth B.cost cap bp (by omega)
    · rename_i e
      change ¬smallRight true p z.1 r = true at e
      have l : z.1-p ≤ r-z.1 := Nat.le_of_not_gt (by simpa [smallRight] using e)
      have hs : len p (z.1-1) ≤ len p r / 2 := by unfold len; omega
      have hl := Nat.log_mono_right (b:=2) hs
      let B := run true p (z.1-1) z.2 (frame+1) (max peak (frame+1)) (cost+r-p)
      have bp : B.depth ≤ cap :=
        smaller_cap p (z.1-1) z.2 (frame+1) (max peak (frame+1)) (cost+r-p) cap
          (max_le hp (by omega)) (by omega)
      have ht : len (z.1+1) r ≤ len p r := by unfold len; omega
      have hh := Nat.log_mono_right (b:=2) ht
      exact smaller_cap (z.1+1) r B.out frame B.depth B.cost cap bp (by omega)
  · exact hp
termination_by len p r
decreasing_by all_goals have := hz.1; have := hz.2.1; unfold len; omega

theorem smallerFirst_depth (p r : ℕ) (A : Arr α) :
    (smallerFirst p r A).depth ≤ Nat.log 2 (len p r) + 1 := by
  apply smaller_cap <;> omega

theorem scan_self (r : ℕ) (x : α) (i f : ℕ) (A : Arr α)
    (h : ∀ j, i ≤ j → j < i+f → A j ≤ x) :
    scan r x f i i A = (i+f,A) := by
  induction f generalizing i with
  | zero => rfl
  | succ f ih =>
    rw [scan,if_pos (h i le_rfl (by omega))]
    have e : swap A i i = A := by
      funext j
      by_cases e : j = i
      · subst j; exact swap_left A i i
      · exact swap_other A e e
    rw [e,ih _ (fun j a b => h j (by omega) (by omega))]
    congr 1
    omega

theorem partition_sorted (p r : ℕ) (A : Arr α) (h : p ≤ r) (s : Ordered p r A) :
    partition p r A = (r,A) := by
  unfold partition
  rw [scan_self r (A r) p (r-p) A (fun j a b => s j r a (by omega) le_rfl),
    Nat.add_sub_of_le h]
  change (r, swap A r r) = (r,A)
  congr 1
  funext j
  by_cases e : j = r
  · subst j; exact swap_left A r r
  · exact swap_other A e e

theorem ascending_depth (p r : ℕ) (A : Arr α) (hi : 0 < p) (hr : p ≤ r)
    (s : Ordered p r A) (frame peak cost : ℕ) (h : frame ≤ peak) :
    (run false p r A frame peak cost).depth = max peak (frame + (r-p)) := by
  rw [run]
  by_cases e : p < r
  · rw [dif_pos ⟨hi,e⟩]
    dsimp only
    rw [partition_sorted p r A hr s]
    simp only [smallRight, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    let B := run false p (r-1) A (frame+1) (max peak (frame+1)) (cost+r-p)
    have b : B.depth = max (max peak (frame+1)) (frame+1+(r-1-p)) :=
      ascending_depth p (r-1) A hi (by omega)
        (fun i j a b c => s i j a b (by omega)) (frame+1) (max peak (frame+1))
        (cost+r-p) (le_max_right _ _)
    change (run false (r+1) r B.out frame B.depth B.cost).depth = _
    rw [run, dif_neg (by omega)]
    change B.depth = _
    rw [b]
    omega
  · rw [dif_neg (by omega)]
    change peak = _
    rw [show r-p = 0 by omega, Nat.add_zero, max_eq_left h]
termination_by len p r
decreasing_by unfold len; omega

theorem tailRecursive_linear {p r : ℕ} (hp : 0 < p) (hr : p ≤ r) (A : Arr α)
    (s : Ordered p r A) : (tailRecursive p r A).depth = len p r := by
  unfold tailRecursive
  rw [ascending_depth p r A hp hr s 1 1 0 le_rfl]
  unfold len
  omega

end CLRS.Quick.Stack
