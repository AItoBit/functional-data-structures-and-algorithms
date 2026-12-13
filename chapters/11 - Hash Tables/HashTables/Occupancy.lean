import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Positivity

/-! # Maximum chain length under independent uniform hashing -/

open Finset
open scoped BigOperators

namespace CLRS.HashTables.Occupancy

abbrev Allocation (n : ℕ) := Fin n → Fin n

def occupants (f : Allocation n) (b : Fin n) : Finset (Fin n) :=
  univ.filter (fun i => f i = b)

def load (f : Allocation n) (b : Fin n) := (occupants f b).card

def maximum (f : Allocation n) : ℕ := univ.sup (load f)

theorem load_le_maximum (f : Allocation n) (b : Fin n) : load f b ≤ maximum f :=
  le_sup (f := load f) (mem_univ b)

theorem maximum_le (f : Allocation n) : maximum f ≤ n := by
  apply Finset.sup_le_iff.mpr
  intro b _
  exact (card_filter_le (univ : Finset (Fin n)) (fun i => f i = b)).trans_eq (by simp)

/-- Uniform probability on the finite set of independently sampled bucket assignments. -/
noncomputable def probability (n : ℕ) (p : Allocation n → Prop) : ℝ :=
  (Nat.card { f : Allocation n // p f } : ℝ) / (n : ℝ)^n

noncomputable def meanMaximum (n : ℕ) : ℝ :=
  (∑ f : Allocation n, (maximum f : ℝ)) / (n : ℝ)^n

theorem probability_filter (n : ℕ) (p : Allocation n → Prop) [DecidablePred p] :
    probability n p = ((univ.filter p).card : ℝ) / (n : ℝ)^n := by
  rw [probability, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- After fixing a bucket's occupants, only the other keys and buckets remain free. -/
def fiberEquiv (s : Finset (Fin n)) (b : Fin n) :
    { f : Allocation n // occupants f b = s } ≃
      ({ i : Fin n // i ∉ s } → { j : Fin n // j ≠ b }) where
  toFun f i := ⟨f.1 i, fun eq => i.2 (by have hh : i.val ∈ occupants f.1 b := mem_filter.mpr ⟨mem_univ i.val, eq⟩; simpa only [f.2] using hh)⟩
  invFun g :=
    ⟨fun i => if h : i ∈ s then b else g ⟨i, h⟩, by
      ext i
      by_cases h : i ∈ s
      · simp [occupants, h]
      · simp [occupants, h, (g ⟨i, h⟩).2]⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    by_cases h : i ∈ s
    · have hh : i ∈ occupants f.1 b := f.2.symm ▸ h
      have eq : f.1 i = b := (mem_filter.mp hh).2
      simp [h, eq]
    · simp [h]
  right_inv g := by
    funext i
    apply Subtype.ext
    simp [i.2]

theorem fiber_card (s : Finset (Fin n)) (b : Fin n) :
    Nat.card { f : Allocation n // occupants f b = s } = (n-1)^(n-s.card) := by
  rw [Nat.card_congr (fiberEquiv s b), Nat.card_eq_fintype_card, Fintype.card_fun]
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
  simp [Fintype.card_subtype]

/-- An assignment with a given load determines a unique subset of keys in the bucket. -/
def loadEquiv (b : Fin n) (k : ℕ) :
    { f : Allocation n // load f b = k } ≃
      Σ s : ↥((univ : Finset (Fin n)).powersetCard k), { f : Allocation n // occupants f b = s.val } where
  toFun f := ⟨⟨occupants f b, mem_powersetCard.mpr ⟨subset_univ _, f.2⟩⟩, f, rfl⟩
  invFun g := ⟨g.2, by rw [load, g.2.2]; exact (mem_powersetCard.mp g.1.2).2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨s, hs⟩, ⟨f, eq⟩⟩
    change occupants f b = s at eq
    subst s
    rfl

theorem load_card (b : Fin n) (k : ℕ) :
    Nat.card { f : Allocation n // load f b = k } = n.choose k * (n-1)^(n-k) := by
  rw [Nat.card_congr (loadEquiv b k), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [← Nat.card_eq_fintype_card, fiber_card]
  have hs (s : ↥((univ : Finset (Fin n)).powersetCard k)) : s.val.card = k :=
    (mem_powersetCard.mp s.2).2
  simp [hs, Fintype.card_coe, card_powersetCard]

theorem load_probability (b : Fin n) (k : ℕ) :
    probability n (fun f => load f b = k) = (n.choose k * (n-1)^(n-k) : ℕ) / (n : ℝ)^n := by
  rw [probability, load_card]


theorem load_probability_binomial (b : Fin n) (k : ℕ) (hk : k ≤ n) :
    probability n (fun f => load f b = k) =
      (1 / (n : ℝ))^k * (1 - 1 / (n : ℝ))^(n-k) * n.choose k := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Fin.pos b)
  rw [load_probability]
  push_cast
  rw [Nat.cast_sub (show 1 ≤ n by have := Fin.pos b; omega), Nat.cast_one, show 1 - 1 / (n : ℝ) = ((n : ℝ)-1)/(n : ℝ) by field_simp]
  simp only [div_pow, one_pow]
  have hpow : (n : ℝ)^k * (n : ℝ)^(n-k) = (n : ℝ)^n := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [← hpow]
  field_simp; ring

theorem maximum_attained (f : Allocation n) (hn : 0 < n) :
    ∃ b, maximum f = load f b := by
  obtain ⟨b, _, h⟩ :=
    exists_mem_eq_sup univ ⟨⟨0, hn⟩, mem_univ _⟩ (load f)
  exact ⟨b, h⟩

theorem maximum_card (n k : ℕ) (hn : 0 < n) :
    (univ.filter (fun f : Allocation n => maximum f = k)).card ≤
      n * (n.choose k * (n-1)^(n-k)) := by
  classical
  let T (b : Fin n) := univ.filter (fun f : Allocation n => load f b = k)
  calc
    _ ≤ (univ.biUnion T).card := card_le_card (by
      intro f hf
      obtain ⟨b, hb⟩ := maximum_attained f hn
      refine mem_biUnion.mpr ⟨b, mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      exact hb.symm.trans (mem_filter.mp hf).2)
    _ ≤ (univ : Finset (Fin n)).card * (n.choose k * (n-1)^(n-k)) :=
      card_biUnion_le_card_mul _ _ _ (by
        intro b _
        exact le_of_eq (by
          have h := load_card b k
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
          exact h))
    _ = _ := by simp

theorem maximum_probability (b : Fin n) (k : ℕ) :
    probability n (fun f => maximum f = k) ≤
      n * probability n (fun f => load f b = k) := by
  rw [probability_filter, load_probability, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast maximum_card n k (Fin.pos b)

/-- Specifying some keys that must land in a bucket leaves every other address uniform. -/
def coverEquiv (s : Finset (Fin n)) (b : Fin n) :
    { f : Allocation n // s ⊆ occupants f b } ≃ ({ i : Fin n // i ∉ s } → Fin n) where
  toFun f i := f.1 i
  invFun g :=
    ⟨fun i => if h : i ∈ s then b else g ⟨i,h⟩, by
      intro i hi
      simp [occupants, hi]⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    by_cases h : i ∈ s
    · have eq : f.1 i = b := (mem_filter.mp (f.2 h)).2
      simp [h,eq]
    · simp [h]
  right_inv g := by
    funext i
    simp [i.2]

theorem cover_card (s : Finset (Fin n)) (b : Fin n) :
    Nat.card { f : Allocation n // s ⊆ occupants f b } = n^(n-s.card) := by
  rw [Nat.card_congr (coverEquiv s b), Nat.card_eq_fintype_card, Fintype.card_fun]
  rw [Fintype.card_subtype_compl]
  simp

theorem load_tail_card (b : Fin n) (k : ℕ) :
    (univ.filter (fun f : Allocation n => k ≤ load f b)).card ≤ n.choose k * n^(n-k) := by
  classical
  let S := (univ : Finset (Fin n)).powersetCard k
  let T (s : Finset (Fin n)) := univ.filter (fun f : Allocation n => s ⊆ occupants f b)
  calc
    _ ≤ (S.biUnion T).card := card_le_card (by
      intro f hf
      obtain ⟨s, hs, hc⟩ := exists_subset_card_eq (mem_filter.mp hf).2
      exact mem_biUnion.mpr ⟨s, mem_powersetCard.mpr ⟨subset_univ _, hc⟩, mem_filter.mpr ⟨mem_univ _, hs⟩⟩)
    _ ≤ S.card * n^(n-k) := card_biUnion_le_card_mul _ _ _ (by
      intro s hs
      have h := cover_card s b
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, (mem_powersetCard.mp hs).2] at h
      exact h.le)
    _ = _ := by simp [S, card_powersetCard]

theorem maximum_tail_card (n k : ℕ) (hn : 0 < n) :
    (univ.filter (fun f : Allocation n => k ≤ maximum f)).card ≤
      n * (n.choose k * n^(n-k)) := by
  classical
  let T (b : Fin n) := univ.filter (fun f : Allocation n => k ≤ load f b)
  calc
    _ ≤ (univ.biUnion T).card := card_le_card (by
      intro f hf
      obtain ⟨b, hb⟩ := maximum_attained f hn
      refine mem_biUnion.mpr ⟨b, mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      exact (mem_filter.mp hf).2.trans_eq hb)
    _ ≤ (univ : Finset (Fin n)).card * (n.choose k * n^(n-k)) :=
      card_biUnion_le_card_mul _ _ _ (by intro b _; exact load_tail_card b k)
    _ = _ := by simp

theorem count_tail_normalized (n k : ℕ) (hn : 0 < n) :
    ((n.choose k * n^(n-k) : ℕ) : ℝ) / (n : ℝ)^n ≤ 1 / (k.factorial : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  by_cases hk : k ≤ n
  · have powEq : (n : ℝ)^n = (n : ℝ)^k * (n : ℝ)^(n-k) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    rw [powEq]
    push_cast
    rw [mul_div_mul_right _ _ (pow_ne_zero _ hn'.ne')]
    have h := Nat.choose_le_pow_div (α := ℝ) k n
    apply (div_le_div_iff₀ (pow_pos hn' _) (by positivity)).2
    exact (le_div_iff₀ (by positivity)).1 (by simpa using h)
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < k), div_nonneg]

theorem maximum_tail (n k : ℕ) (hn : 0 < n) :
    probability n (fun f => k ≤ maximum f) ≤ (n : ℝ) / k.factorial := by
  rw [probability_filter]
  calc
    _ ≤ ((n * (n.choose k * n^(n-k)) : ℕ) : ℝ) / (n : ℝ)^n := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast maximum_tail_card n k hn
    _ ≤ _ := by
      push_cast
      rw [mul_div_assoc, div_eq_mul_inv (n : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [Nat.cast_mul, Nat.cast_pow, one_div] using count_tail_normalized n k hn


/-- Sharing a single uniform draw gives uniform marginals with maximal dependence. -/
theorem shared_draw_maximum (b : Fin n) : maximum (fun _ : Fin n => b) = n := by
  apply le_antisymm (maximum_le _)
  have he : load (fun _ : Fin n => b) b = n := by simp [load, occupants]
  exact he.symm.trans_le (load_le_maximum _ b)

end CLRS.HashTables.Occupancy
