import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Data.Real.Basic

/-! CLRS §3.1. All five predicates keep the sign conditions from the text.
On ℕ, eventually at infinity means "for every n from some threshold onward".
A threshold may always be increased to at least 1. -/

open Filter

namespace CLRS.Growth

def BigO (f g : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, 0 ≤ f n ∧ f n ≤ c * g n

def BigOmega (f g : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, 0 ≤ c * g n ∧ c * g n ≤ f n

def BigTheta (f g : ℕ → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ n in atTop, 0 ≤ a * g n ∧ a * g n ≤ f n ∧ f n ≤ b * g n

def LittleO (f g : ℕ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, 0 ≤ f n ∧ f n < c * g n

def LittleOmega (f g : ℕ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, 0 ≤ c * g n ∧ c * g n < f n

variable {f g h : ℕ → ℝ}

/-- Theorem 3.1 and Exercise 3.1-5. Intersect the eventual bounds to get one
threshold valid for both constants. -/
theorem bigTheta_iff : BigTheta f g ↔ BigO f g ∧ BigOmega f g := by
  constructor
  · rintro ⟨a, b, ha, hb, H⟩
    exact ⟨⟨b, hb, H.mono fun _ h => ⟨h.1.trans h.2.1, h.2.2⟩⟩,
      ⟨a, ha, H.mono fun _ h => ⟨h.1, h.2.1⟩⟩⟩
  · rintro ⟨⟨b, hb, H⟩, ⟨a, ha, K⟩⟩
    exact ⟨a, b, ha, hb, (H.and K).mono fun _ h => ⟨h.2.1, h.2.2, h.1.2⟩⟩

theorem bigO_iff_bigOmega : BigO f g ↔ BigOmega g f := by
  constructor
  · rintro ⟨c, hc, H⟩
    exact ⟨c⁻¹, inv_pos.mpr hc, H.mono fun _ h =>
      ⟨mul_nonneg (inv_nonneg.mpr hc.le) h.1, (inv_mul_le_iff₀ hc).mpr h.2⟩⟩
  · rintro ⟨c, hc, H⟩
    exact ⟨c⁻¹, inv_pos.mpr hc, H.mono fun _ h =>
      ⟨nonneg_of_mul_nonneg_right h.1 hc, (le_inv_mul_iff₀ hc).mpr h.2⟩⟩

theorem littleO_iff_littleOmega : LittleO f g ↔ LittleOmega g f := by
  constructor
  · intro H c hc
    exact (H c⁻¹ (inv_pos.mpr hc)).mono fun _ h =>
      ⟨mul_nonneg hc.le h.1, (lt_inv_mul_iff₀ hc).mp h.2⟩
  · intro H c hc
    exact (H c⁻¹ (inv_pos.mpr hc)).mono fun _ h =>
      ⟨nonneg_of_mul_nonneg_right h.1 (inv_pos.mpr hc), (inv_mul_lt_iff₀ hc).mp h.2⟩

theorem BigO.trans (h₁ : BigO f g) (h₂ : BigO g h) : BigO f h := by
  obtain ⟨a, ha, H⟩ := h₁
  obtain ⟨b, hb, K⟩ := h₂
  refine ⟨a*b, mul_pos ha hb, ?_⟩
  filter_upwards [H, K] with n p q
  rw [mul_assoc]
  exact ⟨p.1, p.2.trans (mul_le_mul_of_nonneg_left q.2 ha.le)⟩

theorem BigOmega.trans (h₁ : BigOmega f g) (h₂ : BigOmega g h) : BigOmega f h :=
  bigO_iff_bigOmega.mp ((bigO_iff_bigOmega.mpr h₂).trans (bigO_iff_bigOmega.mpr h₁))

theorem BigTheta.trans (h₁ : BigTheta f g) (h₂ : BigTheta g h) : BigTheta f h :=
  bigTheta_iff.mpr ⟨(bigTheta_iff.mp h₁).1.trans (bigTheta_iff.mp h₂).1,
    (bigTheta_iff.mp h₁).2.trans (bigTheta_iff.mp h₂).2⟩

theorem LittleO.trans (h₁ : LittleO f g) (h₂ : LittleO g h) : LittleO f h := by
  intro c hc
  filter_upwards [h₁ 1 one_pos, h₂ c hc] with n p q
  rw [one_mul] at p
  exact ⟨p.1, p.2.trans q.2⟩

theorem LittleOmega.trans (h₁ : LittleOmega f g) (h₂ : LittleOmega g h) : LittleOmega f h :=
  littleO_iff_littleOmega.mp
    ((littleO_iff_littleOmega.mpr h₂).trans (littleO_iff_littleOmega.mpr h₁))

theorem BigO.refl (hf : ∀ᶠ n in atTop, 0 ≤ f n) : BigO f f :=
  ⟨1, one_pos, hf.mono fun _ h => ⟨h, by rw [one_mul]⟩⟩

theorem BigOmega.refl (hf : ∀ᶠ n in atTop, 0 ≤ f n) : BigOmega f f :=
  bigO_iff_bigOmega.mp (BigO.refl hf)

theorem BigTheta.refl (hf : ∀ᶠ n in atTop, 0 ≤ f n) : BigTheta f f :=
  bigTheta_iff.mpr ⟨BigO.refl hf, BigOmega.refl hf⟩

theorem bigTheta_symm : BigTheta f g ↔ BigTheta g f := by
  rw [bigTheta_iff, bigTheta_iff, ← bigO_iff_bigOmega, ← bigO_iff_bigOmega, and_comm]

end CLRS.Growth
