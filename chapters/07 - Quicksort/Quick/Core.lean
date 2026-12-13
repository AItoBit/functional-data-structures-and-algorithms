import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.Basic
import Mathlib.GroupTheory.Perm.Basic

namespace CLRS.Quick.Core
abbrev Arr (α : Type*) := ℕ → α
variable {α : Type*}
def swap (A : Arr α) (i j : ℕ) : Arr α := fun k => A (Equiv.swap i j k)
@[simp] theorem swap_left (A : Arr α) (i j : ℕ) : swap A i j i = A j := by simp [swap]
@[simp] theorem swap_right (A : Arr α) (i j : ℕ) : swap A i j j = A i := by simp [swap]
theorem swap_other (A : Arr α) {i j k : ℕ} (a : k ≠ i) (b : k ≠ j) :
    swap A i j k = A k := by simp [swap, Equiv.swap_apply_of_ne_of_ne a b]

/-- Permutations supported on an inclusive interval preserve indices and multiplicities. -/
def Permutes (p r : ℕ) (A B : Arr α) :=
  ∃ σ : Equiv.Perm ℕ, (∀ k, B k = A (σ k)) ∧ (∀ k, k < p ∨ r < k → σ k = k)

theorem Permutes.refl (p r : ℕ) (A : Arr α) : Permutes p r A A :=
  ⟨Equiv.refl _,fun _ => rfl,fun _ _ => rfl⟩
theorem Permutes.trans {p r : ℕ} {A B C : Arr α} (h : Permutes p r A B)
    (g : Permutes p r B C) : Permutes p r A C := by
  obtain ⟨σ,s,f⟩ := h
  obtain ⟨τ,t,j⟩ := g
  exact ⟨τ.trans σ,fun k => by rw [t,s]; rfl,fun k hk => by simp [j k hk,f k hk]⟩
theorem Permutes.mono {p r l u : ℕ} {A B : Arr α} (h : Permutes p r A B)
    (a : l ≤ p) (b : r ≤ u) : Permutes l u A B := by
  obtain ⟨σ,s,f⟩ := h
  exact ⟨σ,s,fun k hk => f k (by omega)⟩
theorem Permutes.fixed {p r : ℕ} {A B : Arr α} (h : Permutes p r A B)
    {k : ℕ} (hk : k < p ∨ r < k) : B k = A k := by
  obtain ⟨σ,s,f⟩ := h
  rw [s,f k hk]
theorem Permutes.image {p r : ℕ} {A B : Arr α} (h : Permutes p r A B)
    {k : ℕ} (a : p ≤ k) (b : k ≤ r) : ∃ t, p ≤ t ∧ t ≤ r ∧ B k = A t := by
  obtain ⟨σ,s,f⟩ := h
  have g : ¬ (σ k < p ∨ r < σ k) := by
    intro e
    have := σ.injective (f _ e)
    omega
  exact ⟨σ k,by omega,by omega,s k⟩

theorem swap_perm {p r i j : ℕ} (A : Arr α)
    (a : p ≤ i) (b : i ≤ r) (c : p ≤ j) (d : j ≤ r) : Permutes p r A (swap A i j) :=
  ⟨Equiv.swap i j,fun _ => rfl,fun k hk => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩

variable [LinearOrder α]

/-- i is the first index above the pivot among processed entries. -/
def scan (r : ℕ) (x : α) : ℕ → ℕ → ℕ → Arr α → ℕ × Arr α
  | 0, i, _, A => (i,A)
  | fuel+1, i, j, A =>
    if A j ≤ x then scan r x fuel (i+1) (j+1) (swap A i j)
    else scan r x fuel i (j+1) A

def Invariant (p r : ℕ) (x : α) (i j : ℕ) (A : Arr α) : Prop :=
  p ≤ i ∧ i ≤ j ∧ j ≤ r ∧ A r = x ∧
  (∀ k, p ≤ k → k < i → A k ≤ x) ∧
  (∀ k, i ≤ k → k < j → x < A k)

theorem scan_invariant {p r i j : ℕ} {x : α} {A : Arr α} (h : Invariant p r x i j A)
    (hjr : j+f ≤ r) :
    Invariant p r x (scan r x f i j A).1 (j+f) (scan r x f i j A).2 ∧
    Permutes p r A (scan r x f i j A).2 := by
  induction f generalizing i j A with
  | zero => exact ⟨h,Permutes.refl _ _ _⟩
  | succ f ih =>
    obtain ⟨a,b,c,px,lo,hi⟩ := h
    have jr : j < r := by omega
    rw [scan]
    split
    · rename_i e
      have step : Invariant p r x (i+1) (j+1) (swap A i j) := by
        refine ⟨by omega,by omega,by omega,?_,?_,?_⟩
        · rwa [swap_other A (by omega) (by omega)]
        · intro k kp ki
          by_cases ek : k = i
          · subst k; simpa using e
          · rw [swap_other A ek (by omega)]
            exact lo k kp (by omega)
        · intro k ki kj
          by_cases ek : k = j
          · subst k
            rw [swap_right]
            exact hi i le_rfl (by omega)
          · rw [swap_other A (by omega) ek]
            exact hi k (by omega) (by omega)
      obtain ⟨v,w⟩ := ih step (by omega)
      rw [show j+(f+1) = j+1+f by omega]
      exact ⟨v,(swap_perm A a (by omega) (by omega) (by omega)).trans w⟩
    · rename_i e
      have step : Invariant p r x i (j+1) A := by
        refine ⟨a,by omega,by omega,px,lo,?_⟩
        intro k ki kj
        by_cases ek : k = j
        · subst k; exact lt_of_not_ge e
        · exact hi k ki (by omega)
      rw [show j+(f+1) = j+1+f by omega]
      exact ih step (by omega)

def partition (p r : ℕ) (A : Arr α) : ℕ × Arr α :=
  let z := scan r (A r) (r-p) p p A
  (z.1, swap z.2 z.1 r)

def Parted (p q r : ℕ) (A : Arr α) : Prop :=
  p ≤ q ∧ q ≤ r ∧ (∀ k, p ≤ k → k < q → A k ≤ A q) ∧
  (∀ k, q < k → k ≤ r → A q < A k)

theorem partition_spec (p r : ℕ) (A : Arr α) (h : p ≤ r) :
    let z := partition p r A
    Parted p z.1 r z.2 ∧ z.2 z.1 = A r ∧ Permutes p r A z.2 := by
  unfold partition
  let z := scan r (A r) (r-p) p p A
  have start : Invariant p r (A r) p p A := ⟨le_rfl,le_rfl,h,rfl,by omega,by omega⟩
  obtain ⟨v,w⟩ := scan_invariant (f:=r-p) start (by omega)
  rw [show p+(r-p)=r by omega] at v
  obtain ⟨a,b,_,e,l,u⟩ := v
  change p ≤ z.1 at a
  change z.1 ≤ r at b
  change z.2 r = A r at e
  change (∀ k, p ≤ k → k < z.1 → z.2 k ≤ A r) at l
  change (∀ k, z.1 ≤ k → k < r → A r < z.2 k) at u
  change Parted p z.1 r (swap z.2 z.1 r) ∧ swap z.2 z.1 r z.1 = A r ∧
    Permutes p r A (swap z.2 z.1 r)
  refine ⟨⟨a,b,?_,?_⟩,by simpa using e,w.trans (swap_perm z.2 a b h le_rfl)⟩
  · intro k kp kq
    rw [swap_left,swap_other z.2 (by omega) (by omega),e]
    exact l k kp kq
  · intro k kq kr
    rw [swap_left,e]
    by_cases ek : k = r
    · subst k
      rw [swap_right]
      exact u z.1 le_rfl kq
    · rw [swap_other z.2 (by omega) ek]
      exact u k (by omega) (by omega)

end CLRS.Quick.Core
