import HashTables.Universal
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

/-! The Carter–Wegman affine family with a second reduction to an arbitrary
positive table capacity. -/
namespace CLRS.HashTables.AffineHash

open Finset
variable {p m : ℕ} [Fact p.Prime]

def Params (p : ℕ) := {a : ZMod p // a ≠ 0} × ZMod p

instance : Fintype (Params p) := by unfold Params; infer_instance

def affine (ab : Params p) (x : ZMod p) : ZMod p := ab.1.val * x + ab.2

def hash (m : ℕ) (hm : 0 < m) (ab : Params p) (x : ZMod p) : Fin m :=
  ⟨(affine ab x).val % m, Nat.mod_lt _ hm⟩

theorem affine_injective (ab : Params p) : Function.Injective (affine ab) := by
  intro x y he
  have E : ab.1.val * (x - y) = 0 := by
    unfold affine at he
    linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left ab.1.property)

theorem affine_pair_injective {x y : ZMod p} (h : x ≠ y) :
    Function.Injective (fun ab : Params p => (affine ab x, affine ab y)) := by
  intro ab ab' E
  have Hx := congrArg Prod.fst E
  have Hy := congrArg Prod.snd E
  simp only [affine] at Hx Hy
  have Ea : (ab.1.val - ab'.1.val) * (x - y) = 0 := by
    linear_combination Hx - Hy
  have E1 := sub_eq_zero.mp ((mul_eq_zero.mp Ea).resolve_right (sub_ne_zero.mpr h))
  have E2 : ab.2 = ab'.2 := by rw [E1] at Hx; exact add_left_cancel Hx
  exact Prod.ext (Subtype.ext E1) E2

theorem affine_pair_existsUnique {x y r s : ZMod p} (hxy : x ≠ y) (hrs : r ≠ s) :
    ∃! ab : Params p, affine ab x = r ∧ affine ab y = s := by
  let a := (r - s) / (x - y)
  let b := r - a*x
  have ha : a ≠ 0 := div_ne_zero (sub_ne_zero.mpr hrs) (sub_ne_zero.mpr hxy)
  let ab : Params p := (⟨a, ha⟩, b)
  have ex : affine ab x = r := by dsimp [affine, ab, b]; ring
  have ey : affine ab y = s := by
    change a * y + (r - a*x) = s
    have d : a * (x-y) = r-s := div_mul_cancel₀ _ (sub_ne_zero.mpr hxy)
    linear_combination -d
  refine ⟨ab, ⟨ex, ey⟩, ?_⟩
  intro cd h
  exact affine_pair_injective hxy (Prod.ext (h.1.trans ex.symm) (h.2.trans ey.symm))

/-- Encode the quotient of a second residue by deleting the first
residue's quotient from the ordered range of quotients. -/
def quotientSkip (m r s : ℕ) := if s / m < r / m then s / m else s / m - 1

omit [Fact p.Prime] in
theorem quotientSkip_lt (r s : ℕ) (hp : s < p)
    (rp : r < p) (hne : s ≠ r) (same : s % m = r % m) :
    quotientSkip m r s < (p - 1) / m := by
  have A : s / m ≤ (p - 1) / m := Nat.div_le_div_right (by omega)
  have B : r / m ≤ (p - 1) / m := Nat.div_le_div_right (by omega)
  have ne : s / m ≠ r / m := by
    intro E
    apply hne
    calc
      s = s % m + m * (s / m) := (Nat.mod_add_div _ _).symm
      _ = r % m + m * (r / m) := by rw [same, E]
      _ = r := Nat.mod_add_div _ _
  unfold quotientSkip
  generalize hs : s / m = a at *
  generalize hr : r / m = b at *
  generalize hc : (p - 1) / m = c at *
  split <;> omega

theorem quotientSkip_inj {r v w : ℕ}
    (hv : v ≠ r) (hw : w ≠ r) (hmv : v % m = r % m)
    (hmw : w % m = r % m) (h : quotientSkip m r v = quotientSkip m r w) :
    v = w := by
  have full : ∀ a b : ℕ, a / m = b / m → a % m = b % m → a = b := by
    intro a b hb hc
    calc
      a = a % m + m * (a / m) := (Nat.mod_add_div _ _).symm
      _ = b % m + m * (b / m) := by rw [hb, hc]
      _ = b := Nat.mod_add_div _ _
  apply full _ _ _ (hmv.trans hmw.symm)
  have V : v / m ≠ r / m := fun e => hv (full _ _ e hmv)
  have W : w / m ≠ r / m := fun e => hw (full _ _ e hmw)
  unfold quotientSkip at h
  generalize hV : v / m = a at *
  generalize hW : w / m = b at *
  generalize hR : r / m = c at *
  split at h <;> split at h <;> omega

theorem card_params : Fintype.card (Params p) = (p - 1) * p := by
  classical
  unfold Params
  rw [Fintype.card_prod]
  congr 1
  · rw [Fintype.card_subtype_compl (fun x : ZMod p => x = 0), Fintype.card_subtype_eq, ZMod.card]
  · exact ZMod.card p

theorem bounded_collisions (hm : 0 < m) {x y : ZMod p} (hne : x ≠ y) :
    Universal.collisions (hash m hm) x y ≤ p * ((p - 1) / m) := by
  unfold Universal.collisions
  let f (ab : Params p) := (affine ab x, quotientSkip m (affine ab x).val (affine ab y).val)
  let t : Finset (ZMod p × ℕ) := univ ×ˢ range ((p - 1) / m)
  have same (ab : Params p) (h : hash m hm ab x = hash m hm ab y) :
      (affine ab y).val % m = (affine ab x).val % m :=
    (congrArg Fin.val h).symm
  have dy (ab : Params p) : (affine ab y).val ≠ (affine ab x).val :=
    fun e => hne (affine_injective ab (ZMod.val_injective p e).symm)
  have bound : (univ.filter (fun ab => hash m hm ab x = hash m hm ab y)).card ≤ t.card := by
    apply card_le_card_of_injOn f
    · intro ab hab
      apply mem_product.mpr
      refine ⟨mem_univ _, mem_range.mpr ?_⟩
      exact quotientSkip_lt _ _ (ZMod.val_lt _) (ZMod.val_lt _) (dy ab)
        (same ab (mem_filter.mp hab).2)
    · intro a ha b hb hz
      have h₁ : affine a x = affine b x := congrArg Prod.fst hz
      have hz₂ := congrArg Prod.snd hz
      change quotientSkip m (affine a x).val (affine a y).val =
        quotientSkip m (affine b x).val (affine b y).val at hz₂
      rw [← h₁] at hz₂
      have hd : (affine b y).val ≠ (affine a x).val := by simpa [h₁] using dy b
      have hb₁ : (affine b y).val % m = (affine a x).val % m := by
        simpa [h₁] using same b (mem_filter.mp hb).2
      have h₂ := ZMod.val_injective p
        (quotientSkip_inj (dy a) hd (same a (mem_filter.mp ha).2) hb₁ hz₂)
      exact affine_pair_injective hne (Prod.ext h₁ h₂)
  simpa [t, card_product, ZMod.card] using bound

theorem universal (hm : 0 < m) : Universal.IsUniversal (hash (p := p) m hm) := by
  intro x y hne
  have h := bounded_collisions hm hne
  have hd := Nat.mul_div_le (p - 1) m
  rw [Fintype.card_fin, card_params]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [one_div, inv_mul_eq_div]
  apply (le_div_iff₀ hm').mpr
  calc
    _ ≤ (↑(p * ((p - 1) / m)) : ℝ) * m := by gcongr
    _ ≤ _ := by
      exact_mod_cast (show (p * ((p - 1) / m)) * m ≤ (p - 1) * p by
        simpa [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using Nat.mul_le_mul_right p hd)

end CLRS.HashTables.AffineHash
