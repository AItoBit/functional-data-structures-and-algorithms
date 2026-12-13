import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Polynomial
open scoped BigOperators

namespace CLRS.PolynomialFFT

section Multipoint

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Passing a remainder from a product to a factor gives the same answer
as reducing the original polynomial by that factor. -/
theorem nested_remainders (p small large : R[X]) (hs : small.Monic)
    (hl : large.Monic) (hd : small ∣ large) :
    (p %ₘ large) %ₘ small = p %ₘ small := by
  obtain ⟨k,hk⟩ := hd
  have largeDiv := modByMonic_add_div p hl
  have smallDiv := modByMonic_add_div (p %ₘ large) hs
  have decomp :
      (p %ₘ large) %ₘ small + small*((p %ₘ large) /ₘ small+k*(p /ₘ large)) = p := by
    rw [mul_add, ← add_assoc, smallDiv, ← mul_assoc, ← hk, largeDiv]
  exact (div_modByMonic_unique _ _ hs ⟨decomp,degree_modByMonic_lt _ hs⟩).2.symm

/-- All internal nodes cache the product of their linear factors. -/
inductive ProductTree (R : Type*) [CommRing R]
  | empty
  | leaf (point : R)
  | fork (product : R[X]) (left right : ProductTree R)

noncomputable def ProductTree.product : ProductTree R → R[X]
  | .empty => 1
  | .leaf x => X-C x
  | .fork p _ _ => p

def ProductTree.points : ProductTree R → List R
  | .empty => []
  | .leaf x => [x]
  | .fork _ l r => l.points ++ r.points

def ProductTree.Valid : ProductTree R → Prop
  | .empty | .leaf _ => True
  | .fork p l r => l.Valid ∧ r.Valid ∧ p = l.product * r.product

noncomputable def ProductTree.combine (l r : ProductTree R) : ProductTree R :=
  .fork (l.product * r.product) l r

noncomputable def productTree (points : List R) : ProductTree R :=
  match points with
  | [] => .empty
  | [x] => .leaf x
  | x :: y :: ys =>
    let data := x :: y :: ys
    let m := data.length / 2
    (productTree (data.take m)).combine (productTree (data.drop m))
termination_by points.length
decreasing_by all_goals simp <;> omega

theorem productTree_valid_points (points : List R) :
    (productTree points).Valid ∧ (productTree points).points = points := by
  cases points with
  | nil => simp [productTree,ProductTree.Valid,ProductTree.points]
  | cons x xs =>
    cases xs with
    | nil => simp [productTree,ProductTree.Valid,ProductTree.points]
    | cons y ys =>
      rw [productTree]
      let data := x :: y :: ys
      let m := data.length / 2
      have hl := productTree_valid_points (data.take m)
      have hr := productTree_valid_points (data.drop m)
      exact ⟨⟨hl.1,hr.1,rfl⟩,by
        change (productTree (data.take m)).points ++ (productTree (data.drop m)).points = data
        rw [hl.2,hr.2,List.take_append_drop]⟩
termination_by points.length
decreasing_by all_goals simp [data,m] <;> omega

theorem productTree_product {t : ProductTree R} (h : t.Valid) :
    t.product = (t.points.map fun x => X-C x).prod := by
  induction t with
  | empty => rfl
  | leaf x => simp [ProductTree.product,ProductTree.points]
  | fork p l r ihl ihr =>
    simp only [ProductTree.Valid] at h
    change p = _
    rw [h.2.2,ihl h.1,ihr h.2.1,ProductTree.points,List.map_append,List.prod_append]

theorem productTree_monic {t : ProductTree R} (h : t.Valid) : t.product.Monic := by
  induction t with
  | empty => exact monic_one
  | leaf x => exact monic_X_sub_C x
  | fork p l r ihl ihr =>
    simp only [ProductTree.Valid] at h
    change p.Monic
    rw [h.2.2]
    exact (ihl h.1).mul (ihr h.2.1)

theorem productTree_root {t : ProductTree R} (h : t.Valid) (x : R) (hx : x ∈ t.points) :
    t.product.eval x = 0 := by
  rw [productTree_product h,eval_list_prod,List.map_map]
  apply List.prod_eq_zero
  rw [List.mem_map]
  exact ⟨x,hx,by simp [Function.comp_def]⟩

noncomputable def ProductTree.descend (p : R[X]) : ProductTree R → List R
  | .empty => []
  | .leaf x => [(p %ₘ (X-C x)).coeff 0]
  | .fork product l r =>
    let reduced := p %ₘ product
    ProductTree.descend reduced l ++ ProductTree.descend reduced r

theorem descend_correct (p : R[X]) {t : ProductTree R} (h : t.Valid) :
    t.descend p = t.points.map p.eval := by
  induction t generalizing p with
  | empty => rfl
  | leaf x => simp [ProductTree.descend,ProductTree.points,modByMonic_X_sub_C_eq_C_eval]
  | fork product l r ihl ihr =>
    simp only [ProductTree.Valid] at h
    have monic : product.Monic := productTree_monic (t := .fork product l r) h
    have same (x : R) (hx : x ∈ l.points ++ r.points) : (p %ₘ product).eval x = p.eval x :=
      eval₂_modByMonic_eq_self_of_root (f := RingHom.id R) (p := p) monic
        (productTree_root (t := .fork product l r) h x hx)
    simp only [ProductTree.descend,ProductTree.points,List.map_append,ihl _ h.1,ihr _ h.2.1]
    congr 1
    · exact List.map_congr_left (fun x hx => same x (List.mem_append_left _ hx))
    · exact List.map_congr_left (fun x hx => same x (List.mem_append_right _ hx))

/-- Multipoint evaluation by a balanced product and remainder tree. -/
noncomputable def multipoint (p : R[X]) (points : List R) : List R :=
  (productTree points).descend p

theorem multipoint_correct (p : R[X]) (points : List R) :
    multipoint p points = points.map p.eval := by
  obtain ⟨hv,hp⟩ := productTree_valid_points points
  rw [multipoint,descend_correct p hv,hp]

noncomputable def subsetFactors {ι : Type*} (nodes : ι → R) (s : Finset ι) : R[X] :=
  ∏ i ∈ s, (X - C (nodes i))

theorem subproduct_remainder (p : R[X]) {ι : Type*} (nodes : ι → R)
    {s t : Finset ι} (h : s ⊆ t) :
    (p %ₘ subsetFactors nodes t) %ₘ subsetFactors nodes s = p %ₘ subsetFactors nodes s := by
  apply nested_remainders p
  · exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (nodes i)
  · exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (nodes i)
  · exact Finset.prod_dvd_prod_of_subset _ _ _ h

/-- Per-level arithmetic work for a complete binary tree. The charge at
height k accounts for the product and remainder operations of one node. -/
def completeTreeWork (charge : ℕ → ℕ) : ℕ → ℕ
  | 0 => charge 0
  | k+1 => 2 * completeTreeWork charge k + charge (k+1)

/-- Conditional O(n log² n) bound on the arithmetic work for n = 2^k.
The hypothesis is the chapter's fast multiplication and remainder assumption. -/
theorem completeTreeWork_bound (charge : ℕ → ℕ) (budget : ℕ)
    (fast : ∀ k, charge k ≤ budget*(k+1)*2^k) (k : ℕ) :
    completeTreeWork charge k ≤ budget*(k+1)^2*2^k := by
  induction k with
  | zero => simpa [completeTreeWork] using fast 0
  | succ k ih =>
    rw [completeTreeWork]
    calc
      _ ≤ 2*(budget*(k+1)^2*2^k) + budget*(k+1+1)*2^(k+1) :=
        Nat.add_le_add (Nat.mul_le_mul_left 2 ih) (fast (k+1))
      _ = budget*((k+1)^2+(k+2))*2^(k+1) := by rw [pow_succ 2 k]; ring
      _ ≤ budget*(k+1+1)^2*2^(k+1) := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_left
        nlinarith

end Multipoint
end CLRS.PolynomialFFT
