import Mathlib.GroupTheory.Perm.Basic

/-! # The heapsort loop invariant

A bounded permutation preserves the array outside its active prefix and
records every occurrence of each key, including repeated keys.
-/

namespace CLRS.Heap.Sort

variable {α : Type*} [LinearOrder α]
abbrev Arr (α : Type*) := ℕ → α

def HeapFrom (A : Arr α) (n i : ℕ) :=
  ∀ j, i ≤ j → 1 ≤ j → j ≤ n → ∀ c, (c = 2*j ∨ c = 2*j+1) → c ≤ n → A c ≤ A j

def Permutes (n : ℕ) (A B : Arr α) :=
  ∃ σ : Equiv.Perm ℕ, (∀ j, B j = A (σ j)) ∧ (∀ j, n < j ∨ j = 0 → σ j = j)

theorem index_le {σ : Equiv.Perm ℕ} {n i : ℕ}
    (h : ∀ j, n < j ∨ j = 0 → σ j = j) (hi : i ≤ n) : σ i ≤ n := by
  by_contra! e
  have q := h (σ i) (Or.inl e)
  have he := σ.injective q
  omega

theorem index_pos {σ : Equiv.Perm ℕ} {n i : ℕ}
    (h : ∀ j, n < j ∨ j = 0 → σ j = j) (hi : 1 ≤ i) : 1 ≤ σ i := by
  by_contra! e
  have z : σ i = 0 := by omega
  have he := σ.injective (z.trans (h 0 (Or.inr rfl)).symm)
  omega

omit [LinearOrder α] in
theorem Permutes.trans {n : ℕ} {A B C : Arr α} (h : Permutes n A B)
    (g : Permutes n B C) : Permutes n A C := by
  obtain ⟨σ,hs,us⟩ := h
  obtain ⟨τ,ht,ut⟩ := g
  exact ⟨τ.trans σ, fun j => (ht j).trans (hs _), fun j hj => by
    change σ (τ j) = j
    rw [ut j hj,us j hj]⟩

omit [LinearOrder α] in
theorem Permutes.mono {n N : ℕ} {A B : Arr α} (h : Permutes n A B) (hn : n ≤ N) :
    Permutes N A B := by
  obtain ⟨σ,e,p⟩ := h
  exact ⟨σ,e,fun j hj => p j (hj.imp (lt_of_le_of_lt hn) id)⟩

theorem root_max {n j : ℕ} {A : Arr α} (h : HeapFrom A n 1)
    (hj : 1 ≤ j) (hn : j ≤ n) : A j ≤ A 1 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj' : j = 1
    · simp [hj']
    have p : 1 ≤ j / 2 := by omega
    have q : j / 2 < j := by omega
    have r : j = 2*(j/2) ∨ j = 2*(j/2)+1 := by omega
    exact (h _ p p (by omega) _ r hn).trans (ih _ q p (by omega))

def exchange (n : ℕ) (A : Arr α) : Arr α := fun j => A (Equiv.swap 1 n j)

omit [LinearOrder α] in
theorem exchange_perm (A : Arr α) {n : ℕ} (hn : 1 ≤ n) : Permutes n A (exchange n A) := by
  exact ⟨Equiv.swap 1 n, fun _ => rfl, fun j hj =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩

theorem exchange_prefix {n : ℕ} {A : Arr α} (h : HeapFrom A (n+1) 1) :
    HeapFrom (exchange (n+1) A) n 2 := by
  intro j hj _ hnj c hc hnc
  unfold exchange
  rw [Equiv.swap_apply_of_ne_of_ne (by omega : j ≠ 1) (by omega : j ≠ n+1),
      Equiv.swap_apply_of_ne_of_ne (by omega : c ≠ 1) (by omega : c ≠ n+1)]
  exact h j (by omega) (by omega) (by omega) c hc (by omega)

structure Invariant (N n : ℕ) (input A : Arr α) : Prop where
  size : n ≤ N
  heap : HeapFrom A n 1
  perm : Permutes N input A
  suffix : ∀ i j, n < i → i ≤ j → j ≤ N → A i ≤ A j
  separated : ∀ i j, 1 ≤ i → i ≤ n → n < j → j ≤ N → A i ≤ A j

/-- Move the maximum to its permanent position, then restore the shorter heap. -/
theorem transition {N n : ℕ} {input A : Arr α} (s : Invariant N (n+1) input A)
    (restore : Arr α → Arr α)
    (correct : HeapFrom (restore (exchange (n+1) A)) n 1)
    (preserve : Permutes n (exchange (n+1) A) (restore (exchange (n+1) A))) :
    Invariant N n input (restore (exchange (n+1) A)) := by
  obtain ⟨σ,e,p⟩ := preserve
  have bound : ∀ i, 1 ≤ i → i ≤ n → restore (exchange (n+1) A) i ≤ A 1 := by
    intro i hi hn
    rw [e]
    have h₁ := index_pos p hi
    have h₂ := index_le p hn
    unfold exchange
    exact root_max s.heap (index_pos (n:=n+1) (σ:=Equiv.swap 1 (n+1)) (fun k hk =>
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)) h₁)
      (index_le (n:=n+1) (σ:=Equiv.swap 1 (n+1)) (fun k hk =>
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)) (by omega))
  have atn : restore (exchange (n+1) A) (n+1) = A 1 := by
    rw [e,p _ (Or.inl (by omega)),exchange,Equiv.swap_apply_right]
  have after : ∀ j, n+1 < j → restore (exchange (n+1) A) j = A j := by
    intro j hj
    rw [e,p j (Or.inl (by omega)),exchange,Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  have hsize := s.size
  refine ⟨by omega,correct,s.perm.trans (((exchange_perm A (by omega)).mono s.size).trans
    ((show Permutes n _ _ from ⟨σ,e,p⟩).mono (by omega))),?_,?_⟩
  · intro i j hi hij hj
    by_cases h : i = n+1
    · subst i
      by_cases hj' : j = n+1
      · subst j; exact le_rfl
      rw [atn,after j (by omega)]
      exact s.separated 1 j (by omega) (by omega) (by omega) hj
    · rw [after i (by omega), after j (by omega)]
      exact s.suffix i j (by omega) hij hj
  · intro i j hi hn hj hjN
    by_cases h : j = n+1
    · subst j; rw [atn]; exact bound i hi hn
    rw [after j (by omega)]
    exact (bound i hi hn).trans (s.separated 1 j (by omega) (by omega) (by omega) hjN)

theorem ordered {N n : ℕ} {input A : Arr α} (s : Invariant N n input A) (hs : n ≤ 1) :
    ∀ i j, 1 ≤ i → i ≤ j → j ≤ N → A i ≤ A j := by
  intro i j hi hij hj
  by_cases h : i = j
  · subst j; exact le_rfl
  by_cases q : n < i
  · exact s.suffix i j q hij hj
  · exact s.separated i j hi (by omega) (by omega) hj

end CLRS.Heap.Sort
