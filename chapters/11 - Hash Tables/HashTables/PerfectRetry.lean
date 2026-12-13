import HashTables.PerfectProbability

open scoped BigOperators

namespace CLRS.HashTables.Perfect

/-- Each draw is uniform from the same finite family and independent of the
other draws. The probability of a wholly rejected length-`k` prefix is the
`k`th power of the one-draw rejection probability. -/
theorem retry_tail {σ : Type*} [Fintype σ] (bad : σ → Prop)
    [DecidablePred bad] (k : ℕ) :
    (Fintype.card {ds : Fin k → σ // ∀ i, bad (ds i)} : ℝ) / Fintype.card (Fin k → σ) =
      ((Fintype.card {s : σ // bad s} : ℝ) / Fintype.card σ)^k := by
  let e : {ds : Fin k → σ // ∀ i, bad (ds i)} ≃ (Fin k → {s : σ // bad s}) :=
    { toFun := fun ds i => ⟨ds.val i, ds.property i⟩
      invFun := fun ds => ⟨fun i => (ds i).val, fun i => (ds i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_pow, div_pow]

/-- The expected attempts with a fixed retry budget are obtained by summing
the probability of reaching each attempt. A rejection probability below
one half gives a uniform bound below two for every finite budget. -/
theorem retry_mean_lt_two (p : ℝ) (hp : 0 ≤ p) (hhalf : p < 1 / 2) (budget : ℕ) :
    (∑ k ∈ Finset.range budget, p^k) < 2 := by
  have product : (1-p) * (∑ k ∈ Finset.range budget, p^k) = 1-p^budget := by
    induction budget with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have pow_nonneg := pow_nonneg hp budget
  have hs : (∑ k ∈ Finset.range budget, p^k) ≤ 1 / (1 - p) := by
    apply (le_div_iff₀ (by linarith)).mpr
    rw [mul_comm, product]
    linarith
  apply hs.trans_lt
  apply (div_lt_iff₀ (by linarith)).mpr
  linarith

end CLRS.HashTables.Perfect
