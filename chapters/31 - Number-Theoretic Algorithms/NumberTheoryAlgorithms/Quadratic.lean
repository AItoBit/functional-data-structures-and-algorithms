import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.LinearCombination

open scoped BigOperators

namespace CLRS.NumberTheoryAlgorithms.Quadratic

variable {p : ℕ} [Fact p.Prime]

def test (a : ZMod p) : Bool := decide (a ≠ 0 ∧ a^(p/2)=1)

theorem test_correct {a : ZMod p} : test a = true ↔ a ≠ 0 ∧ IsSquare a := by
  simp only [test,decide_eq_true_eq]
  exact and_congr_right (fun ha => (ZMod.euler_criterion p ha).symm)

theorem symbol_criterion (a : ℤ) :
    (legendreSym p a : ZMod p) = (a : ZMod p)^(p/2) := legendreSym.eq_pow _ _

def root (k : ℕ) (a : ZMod p) : ZMod p := a^(k+1)

theorem root_correct {k : ℕ} (hp : p=4*k+3) {a : ZMod p} (ha : a ≠ 0)
    (sq : IsSquare a) : root k a ^ 2 = a := by
  have one := (ZMod.euler_criterion p ha).mp sq
  unfold root
  rw [← pow_mul,show (k+1)*2 = p/2+1 by omega,pow_succ,one,one_mul]

/-- The nonzero square values, with each value listed once. -/
def residues (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  (Finset.univ.erase 0).image (fun x => x^2)

theorem mem_residues {a : ZMod p} : a ∈ residues p ↔ a ≠ 0 ∧ IsSquare a := by
  constructor
  · intro hm
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hm
    exact ⟨pow_ne_zero _ (Finset.ne_of_mem_erase hb),⟨b,pow_two _⟩⟩
  · rintro ⟨nz,b,rfl⟩
    have h : b ≠ 0 := by intro eq; simp [eq] at nz
    exact Finset.mem_image.mpr ⟨b,Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩,pow_two _⟩

theorem residues_card (odd : p ≠ 2) : (residues p).card = (p-1)/2 := by
  classical
  let G := (Finset.univ : Finset (ZMod p)).erase 0
  have two : (2 : ZMod p) ≠ 0 := by
    have pp : p.Prime := Fact.out
    intro eq
    have dvd := (ZMod.natCast_zmod_eq_zero_iff_dvd 2 p).mp eq
    exact odd (Nat.le_antisymm (Nat.le_of_dvd (by decide : 0 < 2) dvd) pp.two_le)
  have size := Finset.card_eq_sum_card_image (fun x : ZMod p => x^2) G
  change G.card = ∑ a ∈ residues p, (G.filter fun y => y^2 = a).card at size
  have count (a : ZMod p) (ha : a ∈ residues p) :
      (G.filter fun y => y^2 = a).card = 2 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    have nx : x ≠ 0 := Finset.ne_of_mem_erase hx
    have diff : x ≠ -x := by
      intro eq
      apply mul_ne_zero two nx
      rw [two_mul]
      exact add_eq_zero_iff_eq_neg.mpr eq
    have fibers : G.filter (fun y => y^2 = x^2) = {x,-x} := by
      ext y
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · intro h
        have prod : (y-x)*(y+x)=0 := by linear_combination h.2
        exact (mul_eq_zero.mp prod).imp sub_eq_zero.mp add_eq_zero_iff_eq_neg.mp
      · rintro (rfl | rfl)
        · exact ⟨hx,rfl⟩
        · exact ⟨Finset.mem_erase.mpr ⟨neg_ne_zero.mpr nx,Finset.mem_univ _⟩,by simp⟩
    rw [fibers,Finset.card_insert_of_not_mem]
    · simp
    · simpa using diff
  rw [Finset.sum_congr rfl count,Finset.sum_const] at size
  have hc : G.card = p-1 := by simp [G,Finset.card_erase_of_mem,ZMod.card]
  change G.card = (residues p).card*2 at size
  rw [hc] at size
  omega

end CLRS.NumberTheoryAlgorithms.Quadratic
