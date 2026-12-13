import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.ZMod.Basic

open scoped BigOperators

namespace CLRS.NumberTheoryAlgorithms

section ChineseRemainder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Product of all moduli other than the one indexed by `i`. -/
def crtComplement (n : ι → ℕ) (i : ι) : ℕ :=
  ∏ j ∈ Finset.univ.erase i, n j

/-- CRT basis element: the complementary product times its inverse modulo `n i`. -/
def crtBasis (n : ι → ℕ) (i : ι) : ℕ :=
  let m := crtComplement n i
  m * ((m : ZMod (n i))⁻¹).val

/-- Compute the standard representative modulo the product of the moduli. -/
def crtSolve (n a : ι → ℕ) : ℕ :=
  (∑ i, a i * crtBasis n i) % (∏ i, n i)

theorem crtBasis_mod (n : ι → ℕ) (h : Pairwise fun i j => (n i).Coprime (n j))
    (i j : ι) : (crtBasis n i : ZMod (n j)) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, crtBasis, Nat.cast_mul]
    apply ZMod.mul_val_inv
    apply Nat.Coprime.prod_left
    intro k hk
    exact h (Finset.ne_of_mem_erase hk)
  · rw [if_neg hij, ZMod.natCast_zmod_eq_zero_iff_dvd]
    have hd : n j ∣ crtComplement n i := by
      exact Finset.dvd_prod_of_mem n (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩)
    exact hd.mul_right _

theorem crtSolve_mod (n a : ι → ℕ) (h : Pairwise fun i j => (n i).Coprime (n j))
    (j : ι) : crtSolve n a ≡ a j [MOD n j] := by
  have hd : n j ∣ ∏ i, n i := Finset.dvd_prod_of_mem n (Finset.mem_univ _)
  have he : crtSolve n a ≡ (∑ i, a i * crtBasis n i) [MOD n j] :=
    (Nat.mod_modEq _ _).of_dvd hd
  refine he.trans ((ZMod.natCast_eq_natCast_iff _ _ _).mp ?_)
  rw [Nat.cast_sum]
  simp only [Nat.cast_mul]
  simp [crtBasis_mod n h, mul_ite]

omit [Fintype ι] in
private theorem modEq_prod_of_pairwise (n : ι → ℕ)
    (h : Pairwise fun i j => (n i).Coprime (n j)) (s : Finset ι) {x y : ℕ}
    (hmod : ∀ i ∈ s, x ≡ y [MOD n i]) : x ≡ y [MOD ∏ i ∈ s, n i] := by
  induction s using Finset.induction_on with
  | empty => simpa using Nat.modEq_one
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi]
    apply (Nat.modEq_and_modEq_iff_modEq_mul ?_).mp
    · exact ⟨hmod i (Finset.mem_insert_self _ _),
        ih (fun j hj => hmod j (Finset.mem_insert_of_mem hj))⟩
    · apply Nat.Coprime.prod_right
      exact fun j hj => h (fun e => hi (e ▸ hj))

theorem crt_modEq_iff (n : ι → ℕ) (h : Pairwise fun i j => (n i).Coprime (n j))
    (x y : ℕ) : (x ≡ y [MOD ∏ i, n i]) ↔ ∀ i, x ≡ y [MOD n i] :=
  ⟨fun hxy i => hxy.of_dvd (Finset.dvd_prod_of_mem n (Finset.mem_univ i)),
    fun hxy => modEq_prod_of_pairwise n h Finset.univ (fun i _ => hxy i)⟩

theorem crtSolve_complete (n a : ι → ℕ) (h : Pairwise fun i j => (n i).Coprime (n j))
    (x : ℕ) : (∀ i, x ≡ a i [MOD n i]) ↔ x ≡ crtSolve n a [MOD ∏ i, n i] := by
  rw [crt_modEq_iff n h]
  exact ⟨fun hx i => (hx i).trans (crtSolve_mod n a h i).symm,
    fun hx i => (hx i).trans (crtSolve_mod n a h i)⟩

theorem crtSolve_lt (n a : ι → ℕ) (h : ∀ i, 0 < n i) : crtSolve n a < ∏ i, n i :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (h i).ne'))

/-- The forward map reduces a residue independently into every modulus. -/
def crtCoordinate (n : ι → ℕ) (i : ι) : ZMod (∏ i, n i) →+* ZMod (n i) :=
  ZMod.castHom (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) _

def crtEncode (n : ι → ℕ) (x : ZMod (∏ i, n i)) (i : ι) : ZMod (n i) :=
  crtCoordinate n i x

/-- The inverse map assembles the canonical coordinate representatives. -/
def crtDecode (n : ι → ℕ) (x : ∀ i, ZMod (n i)) : ZMod (∏ i, n i) :=
  crtSolve n (fun i => (x i).val)

theorem crtEncode_decode (n : ι → ℕ) (hpos : ∀ i, 0 < n i)
    (h : Pairwise fun i j => (n i).Coprime (n j)) (x : ∀ i, ZMod (n i)) :
    crtEncode n (crtDecode n x) = x := by
  funext i
  haveI : NeZero (n i) := ⟨(hpos i).ne'⟩
  rw [crtEncode, crtDecode, map_natCast, ← ZMod.natCast_zmod_val (x i)]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  exact crtSolve_mod n _ h i

theorem crtEncode_injective (n : ι → ℕ) (hpos : ∀ i, 0 < n i)
    (h : Pairwise fun i j => (n i).Coprime (n j)) : Function.Injective (crtEncode n) := by
  haveI : NeZero (∏ i, n i) := ⟨Finset.prod_ne_zero_iff.mpr fun i _ => (hpos i).ne'⟩
  intro x y he
  rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y] at he ⊢
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  refine (crt_modEq_iff n h _ _).2 fun i => (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_
  simpa only [crtEncode, map_natCast] using congrFun he i

/-- Theorem 31.27, including the correspondence for arithmetic, via a ring
equivalence whose inverse computes the textbook CRT basis expansion. -/
def crtRingEquiv (n : ι → ℕ) (hpos : ∀ i, 0 < n i)
    (h : Pairwise fun i j => (n i).Coprime (n j)) :
    ZMod (∏ i, n i) ≃+* (∀ i, ZMod (n i)) where
  toFun := crtEncode n
  invFun := crtDecode n
  left_inv _ := crtEncode_injective n hpos h (crtEncode_decode n hpos h _)
  right_inv := crtEncode_decode n hpos h
  map_mul' x y := funext fun i => map_mul (ZMod.castHom _ (ZMod (n i))) x y
  map_add' x y := funext fun i => map_add (ZMod.castHom _ (ZMod (n i))) x y

omit [DecidableEq ι] in
theorem crtEncode_inv (n : ι → ℕ) {x : ZMod (∏ i, n i)} (h : IsUnit x) (i : ι) :
    crtEncode n x⁻¹ i = (crtEncode n x i)⁻¹ := by
  let f : ZMod (∏ i, n i) →+* ZMod (n i) :=
    ZMod.castHom (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) _
  change f x⁻¹ = (f x)⁻¹
  symm
  apply ZMod.inv_eq_of_mul_eq_one
  rw [← map_mul, ZMod.mul_inv_of_unit _ h, map_one]

/-- The basis expansion with a shared product. Each complementary product
is obtained by one exact division for positive moduli. -/
def crtSolveShared (n a : ι → ℕ) : ℕ :=
  let modulus : ℕ := ∏ i, n i
  (∑ i, let m := modulus / n i; a i * (m * ((m : ZMod (n i))⁻¹).val)) % modulus

theorem crtSolveShared_eq (n a : ι → ℕ) (h : ∀ i, 0 < n i) :
    crtSolveShared n a = crtSolve n a := by
  have hc : ∀ i, (∏ j, n j) / n i = crtComplement n i := by
    intro i
    rw [← Finset.prod_erase_mul Finset.univ n (Finset.mem_univ i)]
    exact Nat.mul_div_cancel _ (h i)
  simp [crtSolveShared, crtSolve, crtBasis, hc]

/-- Exercise 31.5-4: roots correspond independently under the CRT. -/
def crtRootEquiv (n : ι → ℕ) (hpos : ∀ i, 0 < n i)
    (h : Pairwise fun i j => (n i).Coprime (n j))
    (p : Polynomial (ZMod (∏ i, n i))) :
    {x // p.eval x = 0} ≃ (∀ i, {x // (p.map (crtCoordinate n i)).eval x = 0}) := by
  let e := crtRingEquiv n hpos h
  have he (x : ZMod (∏ i, n i)) (i : ι) :
      (p.map (crtCoordinate n i)).eval (e x i) = e (p.eval x) i := by
    change (p.map (crtCoordinate n i)).eval (crtCoordinate n i x) =
      crtCoordinate n i (p.eval x)
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  refine
    { toFun := fun x i => ⟨e x.val i, by rw [he, x.property, map_zero]; rfl⟩
      invFun := fun x => ⟨e.symm (fun i => (x i).val), ?_⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun x => funext fun i => Subtype.ext (congrFun (e.apply_symm_apply _) i) }
  apply e.injective
  rw [map_zero]
  funext i
  rw [← he, e.apply_symm_apply]
  exact (x i).property

theorem crt_root_count (n : ι → ℕ) (hpos : ∀ i, 0 < n i)
    (h : Pairwise fun i j => (n i).Coprime (n j))
    (p : Polynomial (ZMod (∏ i, n i))) :
    Nat.card {x // p.eval x = 0} =
      ∏ i, Nat.card {x // (p.map (crtCoordinate n i)).eval x = 0} :=
  (Nat.card_congr (crtRootEquiv n hpos h p)).trans Nat.card_pi

end ChineseRemainder

/- Exercises 31.5-1 and 31.5-2, with uniqueness supplied by `crtSolve_complete`. -/
#guard crtSolveShared (fun i : Fin 2 => if i = 0 then 5 else 11)
  (fun i => if i = 0 then 4 else 5) == 49
#guard crtSolveShared (fun i : Fin 3 => if i = 0 then 9 else if i = 1 then 8 else 7)
  (fun i => i.val + 1) == 10

end CLRS.NumberTheoryAlgorithms
