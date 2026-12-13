import Heap.DaryBuild
import Mathlib.Data.List.FinRange

/-! Each update preserves the expected multiset of keys. Equivalences
on indices are supported on the active portion of the array. -/
namespace CLRS.Heap.Dary

variable {α : Type*} [LinearOrder α]

omit [LinearOrder α] in
theorem swap_equiv (A : ℕ → α) (i j k : ℕ) :
    swap A i j k = A (Equiv.swap i j k) := by
  by_cases a : k = i
  · subst k; simp [swap]
  · by_cases b : k = j
    · subst k; simp [swap,a]
    · simp [swap,a,b,Equiv.swap_apply_of_ne_of_ne a b]

/-- Every moved index belongs to the active array. -/
def Rearranges (n : ℕ) (A B : ℕ → α) : Prop :=
  ∃ σ : Equiv.Perm ℕ, (∀ j, B j = A (σ j)) ∧ ∀ j ≥ n, σ j = j

omit [LinearOrder α] in
theorem Rearranges.refl (n : ℕ) (A : ℕ → α) : Rearranges n A A :=
  ⟨Equiv.refl _,fun _ => rfl,fun _ _ => rfl⟩

omit [LinearOrder α] in
theorem Rearranges.trans {n : ℕ} {A B C : ℕ → α}
    (h : Rearranges n A B) (h' : Rearranges n B C) : Rearranges n A C := by
  obtain ⟨σ,he,hf⟩ := h
  obtain ⟨τ,ge,gf⟩ := h'
  refine ⟨τ.trans σ,fun j => (ge j).trans (he (τ j)),?_⟩
  intro j hj
  change σ (τ j) = j
  rw [gf j hj,hf j hj]

omit [LinearOrder α] in
theorem Rearranges.widen {n m : ℕ} {A B : ℕ → α}
    (h : Rearranges n A B) (hm : n ≤ m) : Rearranges m A B := by
  obtain ⟨σ,he,hf⟩ := h
  exact ⟨σ,he,fun j hj => hf j (hm.trans hj)⟩

omit [LinearOrder α] in
theorem Rearranges.fixed {n : ℕ} {A B : ℕ → α}
    (h : Rearranges n A B) {j : ℕ} (hj : n ≤ j) : B j = A j := by
  obtain ⟨σ,he,hf⟩ := h
  rw [he,hf j hj]

omit [LinearOrder α] in
theorem Rearranges.swap {n : ℕ} (A : ℕ → α) {i j : ℕ} (hi : i < n) (hj : j < n) :
    Rearranges n A (swap A i j) :=
  ⟨Equiv.swap i j,swap_equiv A i j,fun _ _ => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩

theorem up_perm (d n i : ℕ) (A : ℕ → α) (hi : i < n) :
    Rearranges n A (up d A i).1 := by
  rw [up]
  split
  · rename_i h
    dsimp only
    split
    · exact (Rearranges.swap A hi ((parent_lt h).trans hi)).trans
        (up_perm d n _ _ ((parent_lt h).trans hi))
    · exact Rearranges.refl n A
  · exact Rearranges.refl n A
termination_by i
decreasing_by exact parent_lt (by assumption)

theorem down_perm (d n i : ℕ) (A : ℕ → α) :
    Rearranges n A (down d n i A).1 := by
  rw [down]
  split
  · rename_i h
    exact (Rearranges.swap A (h.1.trans h.2) h.2).trans (down_perm d n _ _)
  · exact Rearranges.refl n A
termination_by n-i
decreasing_by omega

theorem buildBy_perm (d n : ℕ) (A : ℕ → α) : Rearranges n A (buildBy d A n).1 := by
  induction n with
  | zero => exact Rearranges.refl _ _
  | succ n ih =>
    let B := (buildBy d A n).1
    have e : Function.update B n (A n) = B := by
      rw [← ih.fixed (show n ≤ n by omega)]
      exact Function.update_eq_self _ _
    change Rearranges (n+1) A (up d (Function.update B n (A n)) n).1
    rw [e]
    exact (ih.widen (Nat.le_succ n)).trans (up_perm d _ _ _ (Nat.lt_succ_self n))

/-- When A is an array of n+1 keys, move its maximum to the suffix and
rearrange the diminished heap. The extracted key fills the last slot of
the certificate, so repeated keys and ties are preserved. -/
theorem extract_perm (d n : ℕ) (A : ℕ → α) {x : α} {B : ℕ → α} {t : ℕ}
    (h : extract d (n+1) A = some (x,B,t)) :
    Rearranges (n+1) A (Function.update B n x) := by
  unfold extract at h
  simp only [Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  let C := Function.update A 0 (A n)
  obtain ⟨σ,he,hf⟩ := down_perm d n 0 C
  have swapC (k : ℕ) (hk : k ≠ n) : C k = swap A 0 n k := by
    by_cases h : k = 0
    · subst k; simp [C,swap]
    · simp [C,Function.update_of_ne h,swap,h,hk]
  refine ⟨σ.trans (Equiv.swap 0 n), ?_,?_⟩
  · intro j
    change Function.update (down d n 0 C).1 n (A 0) j = A (Equiv.swap 0 n (σ j))
    by_cases e : j = n
    · subst j; simp [hf n le_rfl]
    rw [Function.update_of_ne e,he,← swap_equiv A 0 n (σ j)]
    exact swapC (σ j) (fun h => e (σ.injective (h.trans (hf n le_rfl).symm)))
  · intro j hj
    change Equiv.swap 0 n (σ j) = j
    rw [hf j (by omega), Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

end CLRS.Heap.Dary
