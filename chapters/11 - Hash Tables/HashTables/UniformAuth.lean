import HashTables.Authentication
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CLRS.HashTables.Authentication

section Families

variable {Secret Key Tag : Type*} [Fintype Secret] [Fintype Tag] [DecidableEq Tag]

abbrev Marginal (h : Secret → Key → Tag) (x : Key) (u : Tag) :=
  {s : Secret // h s x = u}

abbrev PairFiber (h : Secret → Key → Tag) (x y : Key) (u v : Tag) :=
  {s : Secret // h s x = u ∧ h s y = v}

def TwoUniform (h : Secret → Key → Tag) : Prop :=
  ∀ x y, x ≠ y → ∀ u v u' v', Fintype.card (PairFiber h x y u v) =
    Fintype.card (PairFiber h x y u' v')

def slice (h : Secret → Key → Tag) (x y : Key) (u v : Tag) :
    {s : Marginal h x u // h s.val y = v} ≃ PairFiber h x y u v where
  toFun s := ⟨s.val.val,s.val.property,s.property⟩
  invFun s := ⟨⟨s.val,s.property.1⟩,s.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem conditional_count (h : Secret → Key → Tag) (hu : TwoUniform h)
    (x y : Key) (xy : x ≠ y) (u v : Tag) :
    Fintype.card (PairFiber h x y u v) * Fintype.card Tag =
      Fintype.card (Marginal h x u) := by
  classical
  let e (w : Tag) : {s : Marginal h x u // h s.val y = w} ≃ PairFiber h x y u v :=
    (slice h x y u w).trans (Fintype.equivOfCardEq (hu x y xy u w u v))
  let m := (Equiv.sigmaFiberEquiv (fun s : Marginal h x u => h s.val y)).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaEquivProd _ _))
  rw [Fintype.card_congr m, Fintype.card_prod, mul_comm]

abbrev Collisions (h : Secret → Key → Tag) (x y : Key) :=
  {s : Secret // h s x = h s y}

def diagSlice (h : Secret → Key → Tag) (x y : Key) (u : Tag) :
    {s : Collisions h x y // h s.val x = u} ≃ PairFiber h x y u u where
  toFun s := ⟨s.val.val,s.property,s.val.property.symm.trans s.property⟩
  invFun s := ⟨⟨s.val,s.property.1.trans s.property.2.symm⟩,s.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Pairwise uniform output implies universal hashing. -/
theorem collision_count (h : Secret → Key → Tag) (hu : TwoUniform h)
    (x y : Key) (xy : x ≠ y) :
    Fintype.card (Collisions h x y) * Fintype.card Tag = Fintype.card Secret := by
  classical
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (fun s : Collisions h x y => h s.val x)),
    ← Fintype.card_congr (Equiv.sigmaFiberEquiv (fun s : Secret => h s x)),
    Fintype.card_sigma, Fintype.card_sigma, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Fintype.card_congr (diagSlice h x y u), conditional_count h hu x y xy u u]

/-- The replacement may depend arbitrarily on the intercepted tag. A changed
message has the conditional success fraction 1/|Tag|. Changing only the tag fails. -/
theorem substitution_bound (h : Secret → Key → Tag) (hu : TwoUniform h) (x : Key)
    (replacement : Tag → Key × Tag) (u : Tag) (different : replacement u ≠ (x,u)) :
    Fintype.card (PairFiber h x (replacement u).1 u (replacement u).2) *
      Fintype.card Tag ≤ Fintype.card (Marginal h x u) := by
  by_cases hx : x = (replacement u).1
  · have hv : u ≠ (replacement u).2 := fun hv => different (Prod.ext hx.symm hv.symm)
    letI : IsEmpty (PairFiber h x (replacement u).1 u (replacement u).2) :=
      ⟨fun s => hv (s.property.1.symm.trans ((congrArg (h s.val) hx).trans s.property.2))⟩
    simp [Fintype.card_of_isEmpty]
  · exact (conditional_count h hu x _ hx u _).le

abbrev Accepting (h : Secret → Key → Tag) (x : Key) (replacement : Tag → Key × Tag) :=
  {s : Secret // h s (replacement (h s x)).1 = (replacement (h s x)).2}

def acceptingSlice (h : Secret → Key → Tag) (x : Key) (replacement : Tag → Key × Tag) (u : Tag) :
    {s : Accepting h x replacement // h s.val x = u} ≃
      PairFiber h x (replacement u).1 u (replacement u).2 where
  toFun s := ⟨s.val.val, s.property, by simpa [s.property] using s.val.property⟩
  invFun s := ⟨⟨s.val, by simpa [s.property.1] using s.property.2⟩,s.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem adaptive_substitution_bound (h : Secret → Key → Tag) (hu : TwoUniform h) (x : Key)
    (replacement : Tag → Key × Tag) (different : ∀ u, replacement u ≠ (x,u)) :
    Fintype.card (Accepting h x replacement) * Fintype.card Tag ≤ Fintype.card Secret := by
  classical
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv
        (fun s : Accepting h x replacement => h s.val x)),
      ← Fintype.card_congr (Equiv.sigmaFiberEquiv (fun s : Secret => h s x)),
      Fintype.card_sigma, Fintype.card_sigma, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro u _
  rw [Fintype.card_congr (acceptingSlice h x replacement u)]
  exact substitution_bound h hu x replacement u (different u)

end Families

section Affine

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

theorem affine_two_uniform : TwoUniform (affineTag (F:=F) (n:=n)) := by
  intro x y xy u v u' v'
  have e := (affine_pair_rate x y xy u v).trans (affine_pair_rate x y xy u' v').symm
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (Fintype.card_pos_iff.mpr ⟨(0 : F)⟩) 2) e

theorem linear_not_two_uniform (hn : 0 < n) :
    ¬ TwoUniform (linearTag (F:=F) (n:=n)) := by
  intro h
  let x : Vec F n := fun _ => 0
  let y : Vec F n := fun _ => 1
  have xy : x ≠ y := fun eq => zero_ne_one (congrFun eq ⟨0, hn⟩)
  let a : Vec F n := fun _ => 0
  let w : PairFiber (linearTag (F:=F)) x y 0 0 := ⟨a, by simp [a, linearTag]⟩
  letI : IsEmpty (PairFiber (linearTag (F:=F)) x y 1 0) :=
    ⟨fun s => zero_ne_one ((linear_zero s.val).symm.trans s.property.1)⟩
  have e := h x y xy 0 0 1 0
  have empty : Fintype.card (PairFiber (linearTag (F:=F)) x y 1 0) = 0 := Fintype.card_of_isEmpty
  rw [empty] at e
  have pos := Fintype.card_pos_iff.mpr (Nonempty.intro w)
  omega

omit [Fintype F] [DecidableEq F] in
theorem linear_unit (a : Vec F n) (i : Fin n) :
    linearTag a (fun j => if j = i then 1 else 0) = a i := by
  simp [linearTag, mul_ite, Finset.sum_ite_eq']

omit [Fintype F] [DecidableEq F] in
theorem linear_injective : Function.Injective (linearTag (F:=F) (n:=n)) := by
  intro a b eq
  funext i
  simpa only [linear_unit] using congrFun eq (fun j => if j = i then 1 else 0)

omit [Fintype F] [DecidableEq F] in
theorem affine_injective : Function.Injective (affineTag (F:=F) (n:=n)) := by
  intro a b eq
  have hb : a.2 = b.2 := by simpa [affineTag, linear_zero] using congrFun eq (fun _ => 0)
  apply Prod.ext _ hb
  apply linear_injective
  funext x
  have hx := congrFun eq x
  simp [affineTag, hb] at hx
  exact hx

end Affine

end CLRS.HashTables.Authentication
