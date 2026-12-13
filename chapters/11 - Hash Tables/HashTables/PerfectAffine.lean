import HashTables.PerfectTable
import HashTables.AffineHash

namespace CLRS.HashTables.Perfect

/-- The probability formulation used for secondary storage follows from the
collision-count formulation used to verify the modular affine family. -/
theorem of_count_universal {α β σ : Type*} [DecidableEq β] [Fintype β]
    [Fintype σ] [Nonempty σ] (f : σ → α → β)
    (h : CLRS.HashTables.Universal.IsUniversal f) : Universal f := by
  intro x y hxy
  unfold mean
  have hp : (0 : ℝ) < Fintype.card σ := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hp).mpr
  convert h x y hxy using 1
  unfold CLRS.HashTables.Universal.collisions
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  split <;> simp_all

/-- Instantiate the two-level construction with the verified modular affine
family. The theorem includes primary and secondary array slots. Each primary
slot stores a constant-size row descriptor and secondary hash parameters. -/
theorem affinePerfectTable_exists {p : ℕ} [Fact p.Prime] (keys : List (ZMod p))
    (nd : keys.Nodup) (hne : keys ≠ []) :
    ∃ (T : Array (Secondary (ZMod p))) (outer : ZMod p → ℕ),
      T.size = keys.length ∧ T.size + arraySpace keys.length T < 5 * keys.length ∧
      (∀ x, search T outer x = some x ↔ x ∈ keys) ∧ (∀ x, probes T outer x ≤ 2) := by
  letI : Nonempty (AffineHash.Params p) := ⟨⟨⟨1, one_ne_zero⟩, 0⟩⟩
  letI : ∀ m : ℕ, Nonempty ((fun _ : ℕ => AffineHash.Params p) m) := fun _ => inferInstance
  obtain ⟨T, outer, hsize, space, correct, bound⟩ :=
    perfectTable_exists (S := fun _ => AffineHash.Params p) keys nd hne (AffineHash.hash (p := p))
      (fun m h => of_count_universal _ (AffineHash.universal (p := p) (m := m) h))
  exact ⟨T, outer, hsize, by omega, correct, bound⟩

end CLRS.HashTables.Perfect
