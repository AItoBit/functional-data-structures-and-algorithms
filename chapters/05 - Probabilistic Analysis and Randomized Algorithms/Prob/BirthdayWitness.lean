import Prob.Birthday

/-! # Exercise 5.4-3. Pairwise independence is insufficient

The nine equally likely seeds are ordered pairs of residues modulo three.
The birthdays are the first residue, the second residue and the negative
of their sum. Each ordered two-coordinate marginal is uniform. -/
namespace CLRS.Prob.Birthday
open Finset

abbrev Seed := Fin 3 × Fin 3

def triple (s : Seed) : Word 3 3 :=
  ![s.1, s.2, -(s.1 + s.2)]

def seeds (p : Seed → Prop) [DecidablePred p] : ℕ := (univ.filter p).card

theorem single_uniform :
    ∀ i d, seeds (fun s => triple s i = d) = 3 := by decide

theorem pairs_uniform :
    ∀ i j, i ≠ j → ∀ d e, seeds (fun s => triple s i = d ∧ triple s j = e) = 1 := by
  decide +kernel

theorem pairwise_independent (i j : Fin 3) (hne : i ≠ j) (d e : Fin 3) :
    (seeds (fun s => triple s i = d ∧ triple s j = e) : ℝ) / Fintype.card Seed =
      ((seeds (fun s => triple s i = d) : ℝ) / Fintype.card Seed) *
      ((seeds (fun s => triple s j = e) : ℝ) / Fintype.card Seed) := by
  rw [pairs_uniform i j hne, single_uniform, single_uniform]
  norm_num [Seed]

theorem distinct_triples :
    seeds (fun s => Function.Injective (triple s)) = 6 := by decide +kernel

/-- Only one third of the dependent triples collide. Under joint uniformity
seven ninths collide, so the two probabilities straddle one half. -/
theorem collision_contrast :
    1 - (seeds (fun s => Function.Injective (triple s)) : ℝ) / Fintype.card Seed = 1/3 ∧
    1 - distinct 3 3 = 7/9 ∧ (1:ℝ)/3 < 1/2 ∧ (1:ℝ)/2 < 7/9 := by
  rw [distinct_triples, distinct_eq]
  norm_num [Seed, Nat.descFactorial]

end CLRS.Prob.Birthday
