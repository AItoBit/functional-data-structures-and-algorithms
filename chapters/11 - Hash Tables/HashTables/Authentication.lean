import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace CLRS.HashTables.Authentication

open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

abbrev Vec (F : Type*) (n : ℕ) := Fin n → F

def linearTag (a x : Vec F n) : F := ∑ i, a i * x i

def affineTag (s : Vec F n × F) (x : Vec F n) : F := linearTag s.1 x + s.2

omit [Fintype F] [DecidableEq F] in
theorem linear_sub (a x y : Vec F n) :
    linearTag a (fun i => y i - x i) = linearTag a y - linearTag a x := by
  simp [linearTag, mul_sub, Finset.sum_sub_distrib]

abbrev ZeroAt (i : Fin n) := {a : Vec F n // a i = 0}

omit [Fintype F] [DecidableEq F] in
theorem update_tag (a x : Vec F n) (i : Fin n) (c : F) :
    linearTag (Function.update a i c) x = linearTag a x + (c - a i) * x i := by
  unfold linearTag
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i : i ∈ (Finset.univ : Finset (Fin n)))]
  have he : (∑ j ∈ Finset.univ.erase i, Function.update a i c j * x j) =
      ∑ j ∈ Finset.univ.erase i, a j * x j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hh := Finset.sum_erase_add (f := fun j => a j * x j) Finset.univ (Finset.mem_univ i)
  rw [he, Function.update_self, ← hh, sub_mul]
  ring

def zeroAt (a : Vec F n) (i : Fin n) : ZeroAt (F:=F) i :=
  ⟨Function.update a i 0, Function.update_self ..⟩

omit [Fintype F] [DecidableEq F] in
@[simp] theorem update_reset (a : Vec F n) (i : Fin n) (c : F) :
    Function.update (zeroAt a i).val i c = Function.update a i c := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [zeroAt, Function.update_of_ne h]

omit [Fintype F] [DecidableEq F] in
theorem reset_update (a : ZeroAt (F:=F) i) (c : F) :
    zeroAt (Function.update a.val i c) i = a := by
  apply Subtype.ext
  funext j
  by_cases h : j = i
  · subst j; simpa [zeroAt] using a.property.symm
  · simp [zeroAt, Function.update_of_ne h]

def fillEquiv (i : Fin n) : ZeroAt (F:=F) i × F ≃ Vec F n where
  toFun t := Function.update t.1.val i t.2
  invFun a := (zeroAt a i, a i)
  left_inv t := by simp [reset_update]
  right_inv a := by
    change Function.update (zeroAt a i).val i (a i) = a
    rw [update_reset]
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [Function.update_of_ne h]

def valueEquiv (x : Vec F n) (i : Fin n) (hi : x i ≠ 0) (v : F) :
    ZeroAt (F:=F) i ≃ {a : Vec F n // linearTag a x = v} where
  toFun t :=
    let c := (v - linearTag t.val x) / x i
    ⟨Function.update t.val i c, by
      rw [update_tag, t.property, sub_zero, div_mul_cancel₀ _ hi]
      ring⟩
  invFun a := zeroAt a.val i
  left_inv a := reset_update a _
  right_inv a := by
    apply Subtype.ext
    have hc : (v - linearTag (zeroAt a.val i).val x) / x i = a.val i := by
      rw [div_eq_iff hi, zeroAt, update_tag, zero_sub, neg_mul]
      linear_combination -a.property
    change Function.update (zeroAt a.val i).val i _ = a.val
    rw [hc]
    exact (fillEquiv i).right_inv a.val

omit [Fintype F] [DecidableEq F] in
theorem diff_coord {x y : Vec F n} (h : x ≠ y) : ∃ i, y i - x i ≠ 0 := by
  by_contra! h'
  apply h
  funext i
  exact (sub_eq_zero.mp (h' i)).symm

/-- Uniform collision probability for the linear family. The equality
expresses the ratio of the collision count to the total secret count as 1/|F|. -/
theorem linear_collision (x y : Vec F n) (h : x ≠ y) :
    Fintype.card {a : Vec F n // linearTag a x = linearTag a y} *
      Fintype.card F = Fintype.card (Vec F n) := by
  obtain ⟨i, hi⟩ := diff_coord h
  let e : {a : Vec F n // linearTag a x = linearTag a y} ≃
      {a : Vec F n // linearTag a (fun j => y j - x j) = 0} :=
    Equiv.subtypeEquivRight (fun a => by rw [linear_sub, sub_eq_zero, eq_comm])
  rw [Fintype.card_congr e, ← Fintype.card_congr (valueEquiv _ i hi 0),
    ← Fintype.card_prod, Fintype.card_congr (fillEquiv i)]

omit [Fintype F] [DecidableEq F] in
/-- At the zero key every linear secret produces the same tag. -/
theorem linear_zero (a : Vec F n) : linearTag a (fun _ => 0) = 0 := by
  simp [linearTag]

def conditionalEquiv (x : Vec F n) (u : F) :
    Vec F n ≃ {s : Vec F n × F // affineTag s x = u} where
  toFun a := ⟨(a, u - linearTag a x), by simp [affineTag]⟩
  invFun s := s.val.1
  left_inv _ := rfl
  right_inv s := by
    apply Subtype.ext
    have he := s.property
    change linearTag s.val.1 x + s.val.2 = u at he
    simp [← he]

def pairEquiv (x y : Vec F n) (u v : F) :
    {a : Vec F n // linearTag a (fun j => y j - x j) = v-u} ≃
    {s : Vec F n × F // affineTag s x = u ∧ affineTag s y = v} where
  toFun a := ⟨(a.val, u - linearTag a.val x), by
    have ha := a.property
    rw [linear_sub] at ha
    constructor
    · simp [affineTag]
    · dsimp [affineTag]
      linear_combination ha⟩
  invFun s := ⟨s.val.1, by
    rw [linear_sub]
    have h := s.property
    change linearTag s.val.1 x + s.val.2 = u ∧ linearTag s.val.1 y + s.val.2 = v at h
    linear_combination h.2 - h.1⟩
  left_inv _ := rfl
  right_inv s := by
    apply Subtype.ext
    have he := s.property.1
    change linearTag s.val.1 x + s.val.2 = u at he
    simp [← he]

/-- Every pair of tags is equally frequent for two distinct messages. -/
theorem affine_pair_rate (x y : Vec F n) (h : x ≠ y) (u v : F) :
    Fintype.card {s : Vec F n × F // affineTag s x = u ∧ affineTag s y = v} *
      Fintype.card F ^ 2 = Fintype.card (Vec F n × F) := by
  obtain ⟨i, hi⟩ := diff_coord h
  rw [← Fintype.card_congr (pairEquiv x y u v),
    ← Fintype.card_congr (valueEquiv _ i hi (v-u)), Fintype.card_prod, pow_two, ← mul_assoc,
    ← Fintype.card_prod, Fintype.card_congr (fillEquiv i)]

/-- After fixing the observed tag, a prescribed tag for any distinct
replacement message is correct on exactly a 1/|F| fraction of the remaining secrets. -/
theorem affine_conditional_rate (x y : Vec F n) (h : x ≠ y) (u v : F) :
    Fintype.card {s : Vec F n × F // affineTag s x = u ∧ affineTag s y = v} *
      Fintype.card F = Fintype.card {s : Vec F n × F // affineTag s x = u} := by
  obtain ⟨i, hi⟩ := diff_coord h
  rw [← Fintype.card_congr (pairEquiv x y u v),
    ← Fintype.card_congr (valueEquiv _ i hi (v-u)),
    ← Fintype.card_congr (conditionalEquiv x u),
    ← Fintype.card_prod, Fintype.card_congr (fillEquiv i)]

theorem same_message_changed_tag (x : Vec F n) (u v : F) (h : u ≠ v) :
    Fintype.card {s : Vec F n × F // affineTag s x = u ∧ affineTag s x = v} = 0 := by
  letI : IsEmpty {s : Vec F n × F // affineTag s x = u ∧ affineTag s x = v} :=
    ⟨fun s => h (s.property.1.symm.trans s.property.2)⟩
  exact Fintype.card_of_isEmpty

end CLRS.HashTables.Authentication
