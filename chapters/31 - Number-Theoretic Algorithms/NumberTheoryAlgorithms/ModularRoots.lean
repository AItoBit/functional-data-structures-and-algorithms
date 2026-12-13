import NumberTheoryAlgorithms.Congruence
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots

namespace CLRS.NumberTheoryAlgorithms

section Roots
variable {p : ℕ} [Fact p.Prime]

open Polynomial

theorem modular_root_factor {f : Polynomial (ZMod p)} (hf : f ≠ 0) {a : ZMod p}
    (h : f.eval a = 0) :
    ∃ g : Polynomial (ZMod p), f = (X-C a)*g ∧ g.natDegree + 1 = f.natDegree := by
  obtain ⟨g,hg⟩ : X - C a ∣ f := by
    simpa [h] using (X_sub_C_dvd_sub_C_eval (p := f) (a := a))
  have gn : g ≠ 0 := by
    intro hz
    exact hf (by simp [hg,hz])
  refine ⟨g,hg,?_⟩
  rw [hg, natDegree_mul (X_sub_C_ne_zero a) gn, natDegree_X_sub_C]
  exact Nat.add_comm _ _

theorem modular_root_bound {f : Polynomial (ZMod p)} (hf : f ≠ 0) :
    (Finset.univ.filter fun a : ZMod p => f.eval a = 0).card ≤ f.natDegree := by
  classical
  have eq : (Finset.univ.filter fun a : ZMod p => f.eval a = 0) = f.roots.toFinset := by
    ext a
    simp [Polynomial.mem_roots hf, Polynomial.IsRoot]
  rw [eq]
  exact (Multiset.toFinset_card_le f.roots).trans (card_roots' f)

end Roots

theorem cancel_coprime {a n x y : ℤ} (h : Int.gcd a n = 1) (hn : n ≠ 0)
    (cong : a*x ≡ a*y [ZMOD n]) : x ≡ y [ZMOD n] := by
  simpa [h] using (congruence_cancel hn).mp cong

theorem nonunit_cancellation_fails :
    ((2 : ℤ)*1 ≡ 2*4 [ZMOD 6]) ∧ ¬((1 : ℤ) ≡ 4 [ZMOD 6]) := by decide


end CLRS.NumberTheoryAlgorithms
