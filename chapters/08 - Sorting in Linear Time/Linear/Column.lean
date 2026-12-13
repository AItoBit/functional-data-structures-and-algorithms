import Mathlib.Data.Fin.Tuple.Sort

/-! # The zero–one principle for oblivious comparison networks -/
namespace CLRS.Linear.Column

abbrev Network (n : ℕ) := List (Fin n × Fin n)

def exchange {α : Type*} [LinearOrder α] {n : ℕ} (a : Fin n → α)
    (p : Fin n × Fin n) : Fin n → α :=
  fun i => if i = p.1 then min (a p.1) (a p.2)
           else if i = p.2 then max (a p.1) (a p.2) else a i

def execute {α : Type*} [LinearOrder α] {n : ℕ} (net : Network n) (a : Fin n → α) :
    Fin n → α := net.foldl exchange a

theorem exchange_perm {α : Type*} [LinearOrder α] {n : ℕ} (a : Fin n → α)
    (p : Fin n × Fin n) : ∃ σ : Equiv.Perm (Fin n), exchange a p = a ∘ σ := by
  by_cases h : a p.1 ≤ a p.2
  · refine ⟨Equiv.refl _,funext fun i => ?_⟩
    simp only [exchange,min_eq_left h,max_eq_right h,Function.comp_apply, Equiv.refl_apply]
    split_ifs with h₁ h₂
    · rw [h₁]
    · rw [h₂]
    · rfl
  · have hh := le_of_lt (lt_of_not_ge h)
    refine ⟨Equiv.swap p.1 p.2,funext fun i => ?_⟩
    simp only [exchange,min_eq_right hh,max_eq_left hh,Function.comp_apply]
    split_ifs with h₁ h₂
    · rw [h₁,Equiv.swap_apply_left]
    · rw [h₂,Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

theorem execute_perm {α : Type*} [LinearOrder α] {n : ℕ} (net : Network n) (a : Fin n → α) :
    ∃ σ : Equiv.Perm (Fin n), execute net a = a ∘ σ := by
  induction net generalizing a with
  | nil => exact ⟨Equiv.refl _,rfl⟩
  | cons p net ih =>
    obtain ⟨τ,hτ⟩ := exchange_perm a p
    obtain ⟨σ,hσ⟩ := ih (exchange a p)
    exact ⟨σ.trans τ,by change execute net (exchange a p) = _; rw [hσ,hτ]; rfl⟩

theorem exchange_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    {n : ℕ} (f : α → β) (h : Monotone f) (p : Fin n × Fin n) (a : Fin n → α) :
    exchange (f ∘ a) p = f ∘ exchange a p := by
  funext i
  simp only [exchange,Function.comp_apply, h.map_min,h.map_max]
  split_ifs
  · exact h.map_min.symm
  · exact h.map_max.symm
  · rfl

theorem execute_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    {n : ℕ} (f : α → β) (h : Monotone f) (net : Network n) (a : Fin n → α) :
    execute net (f ∘ a) = f ∘ execute net a := by
  induction net generalizing a with
  | nil => rfl
  | cons p net ih =>
    change execute net (exchange (f ∘ a) p) = f ∘ execute net (exchange a p)
    rw [exchange_map f h,ih]

def threshold {α : Type*} [LinearOrder α] (t x : α) : Bool := decide (t < x)

theorem mono_threshold {α : Type*} [LinearOrder α] (t : α) :
    Monotone (threshold t) := by
  intro x y h
  by_cases hx : t < x
  · simp [threshold,hx,hx.trans_le h]
  · simp [threshold,hx]

theorem inversion_threshold {α : Type*} [LinearOrder α] {x y : α} (e : y < x) :
    threshold y x = true ∧ threshold y y = false := by simp [threshold,e]

theorem zero_one {α : Type*} [LinearOrder α] {n : ℕ} (net : Network n)
    (bits : ∀ a : Fin n → Bool, Monotone (execute net a)) (a : Fin n → α) :
    Monotone (execute net a) := by
  intro i j ij
  by_contra! e
  have t := bits (threshold (execute net a j) ∘ a)
  rw [execute_map _ (mono_threshold _)] at t
  have q := t ij
  simp only [Function.comp_apply] at q
  rw [(inversion_threshold e).1,(inversion_threshold e).2] at q
  exact (by decide : ¬ true ≤ false) q

end CLRS.Linear.Column
