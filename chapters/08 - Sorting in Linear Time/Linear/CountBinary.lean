import Linear.CountTrace
import Mathlib.Logic.Equiv.Basic

/-! # Binary in-place partition -/
namespace CLRS.Linear.Count
variable {α : Type*}

def exchange (A : ℕ → α) (i j : ℕ) : ℕ → α := A ∘ Equiv.swap i j

@[simp] theorem exchange_left (A : ℕ → α) (i j : ℕ) : exchange A i j i = A j := by simp [exchange]
@[simp] theorem exchange_right (A : ℕ → α) (i j : ℕ) : exchange A i j j = A i := by simp [exchange]
theorem exchange_other (A : ℕ → α) {i j q : ℕ} (h : q ≠ i) (h' : q ≠ j) :
    exchange A i j q = A q := by simp [exchange,Equiv.swap_apply_of_ne_of_ne h h']

def Permutes (n : ℕ) (A B : ℕ → α) : Prop :=
  ∃ σ : Equiv.Perm ℕ, (∀ i, B i = A (σ i)) ∧ ∀ i ≥ n, σ i = i

theorem Permutes.trans {n : ℕ} {A B C : ℕ → α} (e : Permutes n A B)
    (f : Permutes n B C) : Permutes n A C := by
  obtain ⟨σ,e,h⟩ := e
  obtain ⟨τ,f,h'⟩ := f
  refine ⟨τ.trans σ,fun i => (f i).trans (e (τ i)),?_⟩
  intro i hi
  simp [h i hi,h' i hi]

theorem exchange_perm (A : ℕ → α) {n i j : ℕ} (hi : i < n) (hj : j < n) :
    Permutes n A (exchange A i j) :=
  ⟨Equiv.swap i j,fun _ => rfl,fun _ h => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩

def binaryStep (key : α → Bool) (j : ℕ) (s : ℕ × (ℕ → α)) : ℕ × (ℕ → α) :=
  if key (s.2 j) then s else (s.1+1, exchange s.2 s.1 j)

def binaryLoop (key : α → Bool) (A : ℕ → α) : ℕ → ℕ × (ℕ → α)
  | 0 => (0,A)
  | j+1 => binaryStep key j (binaryLoop key A j)

def BinaryInv (key : α → Bool) (j : ℕ) (s : ℕ × (ℕ → α)) : Prop :=
  s.1 ≤ j ∧ (∀ i < s.1, key (s.2 i) = false) ∧
  ∀ i, s.1 ≤ i → i < j → key (s.2 i) = true

theorem binary_step_inv (key : α → Bool) (j : ℕ) (s : ℕ × (ℕ → α))
    (h : BinaryInv key j s) : BinaryInv key (j+1) (binaryStep key j s) := by
  obtain ⟨i,A⟩ := s
  obtain ⟨ij,lo,hi⟩ := h
  unfold binaryStep
  cases e : key (A j)
  · simp only [e, Bool.false_eq_true, if_false]
    refine ⟨by omega,?_,?_⟩
    · intro l hl
      change l < i+1 at hl
      change key (exchange A i j l) = false
      by_cases hh : l = i
      · subst l; simpa
      · rw [exchange_other (j:=j) _ hh (by omega)]
        exact lo l (by omega)
    · intro l hl hr
      change i+1 ≤ l at hl
      change key (exchange A i j l) = true
      by_cases hh : l = j
      · subst l
        simp only [exchange_right]
        exact hi i le_rfl (by omega)
      · rw [exchange_other (i:=i) _ (by omega) hh]
        exact hi l (by omega) (by omega)
  · simp only [e,if_true]
    refine ⟨by omega,lo,?_⟩
    intro l hl hr
    by_cases h : l = j
    · simpa [h]
    · exact hi l hl (by omega)

theorem binary_loop_spec (key : α → Bool) (A : ℕ → α) (n : ℕ) :
    BinaryInv key n (binaryLoop key A n) ∧ Permutes n A (binaryLoop key A n).2 := by
  induction n with
  | zero =>
    exact ⟨⟨by simp [binaryLoop],by simp [binaryLoop],by simp [binaryLoop]⟩,
      ⟨Equiv.refl _,fun _ => rfl,fun _ _ => rfl⟩⟩
  | succ j ih =>
    refine ⟨binary_step_inv _ _ _ ih.1,?_⟩
    have H : Permutes (j+1) A (binaryLoop key A j).2 := by
      obtain ⟨σ,e,h⟩ := ih.2
      exact ⟨σ,e,fun i hi => h i (by omega)⟩
    refine H.trans ?_
    have e := ih.1.1
    simp only [binaryLoop,binaryStep]
    split
    · exact ⟨Equiv.refl _,fun _ => rfl,fun _ _ => rfl⟩
    · exact exchange_perm _ (by omega) (by omega)

theorem binary_ordered (key : α → Bool) (A : ℕ → α) (n : ℕ)
    (i j : ℕ) (hij : i ≤ j) (hj : j < n) :
    key ((binaryLoop key A n).2 i) ≤ key ((binaryLoop key A n).2 j) := by
  let s := binaryLoop key A n
  obtain ⟨_,lo,hi⟩ := (binary_loop_spec key A n).1
  by_cases h : i < s.1
  · rw [lo i h]
    exact Bool.false_le _
  · rw [hi j (by change s.1 ≤ j; omega) hj]
    exact Bool.le_true _

/-- Two tied records are inverted by moving a later zero past the first. -/
theorem binary_unstable :
    let A : ℕ → Bool × ℕ := fun i =>
      [(true,0),(true,1),(false,2)][i]?.getD (false,0)
    ((List.range 3).map (binaryLoop Prod.fst A 3).2) =
      [(false,2),(true,1),(true,0)] := by decide +kernel

/-- Unit index model, one visit and at most one exchange per item. -/
def binaryWork (n : ℕ) := n

end CLRS.Linear.Count
