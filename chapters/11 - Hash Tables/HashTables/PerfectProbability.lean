import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

namespace CLRS.HashTables.Perfect

variable {α β σ : Type*} [DecidableEq α] [DecidableEq β] [Fintype β] [Fintype σ]

/-- Uniform expectation over the family indices. -/
noncomputable def mean (f : σ → ℝ) : ℝ :=
  (∑ s, f s) / Fintype.card σ

theorem mean_mono {f g : σ → ℝ} (h : ∀ s, f s ≤ g s) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => h s) (by positivity)

theorem mean_const [Nonempty σ] (c : ℝ) : mean (fun _ : σ => c) = c := by
  have hp : (Fintype.card σ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean, hp, mul_comm, mul_div_cancel_left₀]

theorem mean_add (f g : σ → ℝ) : mean (fun s => f s + g s) = mean f + mean g := by
  simp only [mean, Finset.sum_add_distrib, add_div]

theorem mean_sum {ι : Type*} (I : Finset ι) (f : ι → σ → ℝ) :
    mean (fun s => ∑ i ∈ I, f i s) = ∑ i ∈ I, mean (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [mean]
  | insert x I hx ih => simp only [Finset.sum_insert hx, mean_add, ih]

/-- A universal-family bound measures the collision event for each pair of distinct keys. -/
def Universal (f : σ → α → β) : Prop :=
  ∀ x y, x ≠ y → mean (fun s => if f s x = f s y then 1 else 0) ≤ 1 / Fintype.card β

def bucket (K : Finset α) (h : α → β) (b : β) := K.filter fun x => h x = b

def orderedPairs (K : Finset α) : Finset (α × α) := (K ×ˢ K).filter (fun xy => xy.1 ≠ xy.2)

def colliding (K : Finset α) (h : α → β) := (orderedPairs K).filter (fun xy => h xy.1 = h xy.2)

def secondarySpace (K : Finset α) (h : α → β) := ∑ b, (bucket K h b).card ^ 2

theorem orderedPairs_card (K : Finset α) : (orderedPairs K).card = K.card * (K.card - 1) := by
  rw [orderedPairs, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  have each (x : α) (hx : x ∈ K) : (∑ y ∈ K, if (x : α) ≠ y then (1 : ℕ) else 0) = K.card - 1 := by
    rw [← Finset.sum_filter]
    have eq : K.filter (fun y => x ≠ y) = K.erase x := by ext y; simp [ne_comm, and_comm]
    rw [eq, ← Finset.card_eq_sum_ones, Finset.card_erase_of_mem hx]
  calc
    _ = ∑ _x ∈ K, (K.card - 1) := Finset.sum_congr rfl each
    _ = _ := by simp

theorem secondarySpace_eq (K : Finset α) (h : α → β) :
    secondarySpace K h = K.card + (colliding K h).card := by
  let P := (K ×ˢ K).filter fun xy => h xy.1 = h xy.2
  have sum_eq : secondarySpace K h = P.card := by
    rw [secondarySpace, Finset.card_eq_sum_ones]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun xy : α × α => h xy.1)
      (t := (Finset.univ : Finset β)) (fun _ _ => Finset.mem_univ _) (fun _ => (1 : ℕ))]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.card_eq_sum_ones, pow_two, ← Finset.card_product]
    congr 1
    ext xy
    simp only [Finset.mem_product, bucket, Finset.mem_filter, P]
    constructor
    · rintro ⟨⟨hx, ex⟩, hy, ey⟩
      exact ⟨⟨⟨hx, hy⟩, ex.trans ey.symm⟩, ex⟩
    · rintro ⟨⟨⟨hx, hy⟩, he⟩, ex⟩
      exact ⟨⟨hx, ex⟩, hy, he.symm.trans ex⟩
  have diag : P.filter (fun xy => xy.1 = xy.2) = K.image (fun x => (x,x)) := by
    ext ⟨x,y⟩
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨hx, _⟩, _⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨z, hz, eq⟩
      cases eq
      exact ⟨⟨⟨hz, hz⟩, rfl⟩, rfl⟩
  have off : P.filter (fun xy => ¬xy.1 = xy.2) = colliding K h := by
    ext xy
    simp only [P, colliding, orderedPairs, Finset.mem_filter]
    tauto
  have hc : (K.image fun x => (x,x)).card = K.card :=
    Finset.card_image_of_injective K (fun _ _ h => congrArg Prod.fst h)
  rw [sum_eq, ← hc, ← diag, ← off]
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro xy _
  by_cases e : xy.1 = xy.2 <;> simp [e]

theorem mean_colliding (K : Finset α) (f : σ → α → β) (U : Universal f) :
    mean (fun s => ((colliding K (f s)).card : ℝ)) ≤
      (K.card : ℝ) * (K.card - 1 : ℕ) / Fintype.card β := by
  have eq (s : σ) : ((colliding K (f s)).card : ℝ) =
      ∑ xy ∈ orderedPairs K, if f s xy.1 = f s xy.2 then 1 else 0 := by
    rw [colliding, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro xy _
    split <;> simp
  simp_rw [eq]
  rw [mean_sum]
  calc
    _ ≤ ∑ _xy ∈ orderedPairs K, (1 : ℝ) / Fintype.card β :=
      Finset.sum_le_sum fun xy hx => U xy.1 xy.2 (Finset.mem_filter.mp hx).2
    _ = _ := by simp [orderedPairs_card, div_eq_mul_inv, mul_assoc]

theorem mean_secondary_lt [Nonempty σ] (K : Finset α) (hK : K.Nonempty)
    (f : σ → α → β) (U : Universal f) (size : Fintype.card β = K.card) :
    mean (fun s => ((secondarySpace K (f s)) : ℝ)) < 2 * K.card := by
  simp_rw [secondarySpace_eq, Nat.cast_add]
  rw [mean_add, mean_const]
  have hp : (0 : ℝ) < K.card := by exact_mod_cast Finset.card_pos.mpr hK
  have hk : 1 ≤ K.card := Finset.card_pos.mpr hK
  have h := mean_colliding K f U
  rw [size, mul_div_cancel_left₀ _ (ne_of_gt hp), Nat.cast_sub hk] at h
  norm_num at h
  linarith

omit [Fintype β] in
theorem colliding_two (K : Finset α) (h : α → β) (bad : ¬ Set.InjOn h ↑K) :
    2 ≤ (colliding K h).card := by
  classical
  unfold Set.InjOn at bad
  push_neg at bad
  obtain ⟨x, hx, y, hy, he, hne⟩ := bad
  change x ∈ K at hx
  change y ∈ K at hy
  have hxy : (x,y) ∈ colliding K h := by simp [colliding, orderedPairs, hx, hy, he, hne]
  have hyx : (y,x) ∈ colliding K h := by simp [colliding, orderedPairs, hx, hy, he.symm, hne.symm]
  have hsub : ({(x,y),(y,x)} : Finset (α × α)) ⊆ colliding K h := by
    intro xy hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> assumption
  have H := Finset.card_le_card hsub
  have hd : (x,y) ≠ (y,x) := fun hp => hne (congrArg Prod.fst hp)
  simpa [hd] using H

noncomputable def failure (K : Finset α) (f : σ → α → β) : ℝ := by
  classical
  exact mean (fun s => if Set.InjOn (f s) ↑K then 0 else 1)

theorem failure_lt_half [Nonempty σ] (K : Finset α) (hK : K.Nonempty)
    (f : σ → α → β) (U : Universal f) (size : Fintype.card β = K.card ^ 2) :
    failure K f < 1 / 2 := by
  classical
  have A : (2 : ℝ) * failure K f ≤ mean (fun s => ((colliding K (f s)).card : ℝ)) := by
    unfold failure mean
    rw [← mul_div_assoc, Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro s _
    split
    · simp
    · simp only [mul_one]
      exact_mod_cast colliding_two K (f s) (by assumption)
  have hc := mean_colliding K f U
  have hn : (0 : ℝ) < K.card := by exact_mod_cast Finset.card_pos.mpr hK
  have hk : 1 ≤ K.card := Finset.card_pos.mpr hK
  rw [size, Nat.cast_pow, Nat.cast_sub hk] at hc
  push_cast at hc
  have q : (K.card : ℝ) * ((K.card : ℝ) - 1) / (K.card : ℝ)^2 < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

noncomputable def oversized (K : Finset α) (f : σ → α → β) : ℝ :=
  mean (fun s => if 4 * K.card ≤ secondarySpace K (f s) then 1 else 0)

theorem oversized_lt_half [Nonempty σ] (K : Finset α) (hK : K.Nonempty)
    (f : σ → α → β) (U : Universal f) (size : Fintype.card β = K.card) :
    oversized K f < 1 / 2 := by
  classical
  have A : (4 * K.card : ℝ) * oversized K f ≤ mean (fun s => ((secondarySpace K (f s)) : ℝ)) := by
    unfold oversized mean
    rw [← mul_div_assoc, Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro s _
    split
    next hs =>
      simp only [mul_one]
      exact_mod_cast hs
    next => simp
  have hs := mean_secondary_lt K hK f U size
  have hp : (0 : ℝ) < K.card := by exact_mod_cast Finset.card_pos.mpr hK
  by_contra! h
  have := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 4 * K.card by positivity)
  linarith

theorem collisionFree_exists [Nonempty σ] (K : Finset α) (hK : K.Nonempty)
    (f : σ → α → β) (U : Universal f) (size : Fintype.card β = K.card ^ 2) :
    ∃ s, Set.InjOn (f s) ↑K := by
  classical
  by_contra! h
  have H := failure_lt_half K hK f U size
  simp only [failure, h, if_false, mean_const] at H
  norm_num at H

theorem smallPrimary_exists [Nonempty σ] (K : Finset α) (hK : K.Nonempty)
    (f : σ → α → β) (U : Universal f) (size : Fintype.card β = K.card) :
    ∃ s, secondarySpace K (f s) < 4 * K.card := by
  by_contra! h
  have H := oversized_lt_half K hK f U size
  simp only [oversized, h, if_true, mean_const] at H
  norm_num at H

/-- Two-level parameter selection from a universal family available at every
positive slot count. All allocated secondary tables are collision-free, and
the sum of their capacities is below four times the number of stored keys. -/
theorem twoLevel_exists {S : ℕ → Type*} [∀ m, Fintype (S m)] [∀ m, Nonempty (S m)]
    (K : Finset α) (hK : K.Nonempty) (f : ∀ m, 0 < m → S m → α → Fin m)
    (U : ∀ m (hm : 0 < m), Universal (f m hm)) :
    let primary := f K.card (Finset.card_pos.mpr hK)
    ∃ p : S K.card, secondarySpace K (primary p) < 4 * K.card ∧
      ∀ b : Fin K.card, ∃ h : α → ℕ,
        (∀ x, x ∈ bucket K (primary p) b → h x < (bucket K (primary p) b).card ^ 2) ∧
        Set.InjOn h ↑(bucket K (primary p) b) := by
  let hn := Finset.card_pos.mpr hK
  obtain ⟨p, hp⟩ := smallPrimary_exists K hK _ (U _ hn) (by simp)
  refine ⟨p, hp, fun b => ?_⟩
  let B := bucket K (f K.card hn p) b
  change ∃ h : α → ℕ, (∀ x, x ∈ B → h x < B.card ^ 2) ∧ Set.InjOn h ↑B
  by_cases hb : B.Nonempty
  · have hs : 0 < B.card ^ 2 := pow_pos (Finset.card_pos.mpr hb) _
    obtain ⟨s, inj⟩ := collisionFree_exists B hb _ (U _ hs) (by simp)
    exact ⟨fun x => f _ hs s x, fun x _ => (f _ hs s x).isLt,
      fun _ hx _ hy he => inj hx hy (Fin.ext he)⟩
  · simp only [Finset.not_nonempty_iff_eq_empty] at hb
    simp [hb, Set.injOn_empty]

end CLRS.HashTables.Perfect
