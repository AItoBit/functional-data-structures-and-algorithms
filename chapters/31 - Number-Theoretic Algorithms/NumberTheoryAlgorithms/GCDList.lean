import NumberTheoryAlgorithms.Euclid
import Mathlib.Data.List.Perm.Basic

namespace CLRS.NumberTheoryAlgorithms

def listGCD (xs : List ℕ) : ℕ := xs.foldr Nat.gcd 0

theorem listGCD_perm {xs ys : List ℕ} (h : xs.Perm ys) : listGCD xs = listGCD ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [listGCD, List.foldr_cons] at *; rw [ih]
  | swap a b t =>
      simp only [listGCD, List.foldr_cons]
      rw [← Nat.gcd_assoc, Nat.gcd_comm b a, Nat.gcd_assoc]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- Attach a signed coefficient to each input. A recursive result is extended by
one two-variable Bézout identity. -/
def listBezout : List ℕ → ℕ × List (ℕ × ℤ)
  | [] => (0,[])
  | a :: xs =>
    let t := listBezout xs
    let r := extendedEuclid a t.1
    (r.d, (a,r.x) :: t.2.map fun (j,x) => (j,r.y*x))

def weightedSum (xs : List (ℕ × ℤ)) : ℤ := (xs.map fun (a,x) => (a : ℤ)*x).sum

theorem weightedSum_scale (xs : List (ℕ × ℤ)) (y : ℤ) :
    weightedSum (xs.map fun (a,x) => (a,y*x)) = weightedSum xs * y := by
  induction xs with
  | nil => simp [weightedSum]
  | cons head xs ih =>
    obtain ⟨a,x⟩ := head
    simp only [List.map_cons, weightedSum, List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem listBezout_gcd (xs : List ℕ) : (listBezout xs).1 = listGCD xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [listBezout, listGCD, extendedEuclid_gcd, ih]

theorem listBezout_inputs (xs : List ℕ) : ((listBezout xs).2.map Prod.fst) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change a :: (((listBezout xs).2.map _).map Prod.fst) = a :: xs
    rw [List.map_map]
    congr 1

theorem listBezout_correct (xs : List ℕ) :
    ((listBezout xs).1 : ℤ) = weightedSum (listBezout xs).2 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    let t := listBezout xs
    let r := extendedEuclid a t.1
    change (r.d : ℤ) = weightedSum ((a,r.x) :: t.2.map (fun (j,x) => (j,r.y*x)))
    have eq : (r.d : ℤ) = a*r.x + (t.1 : ℤ)*r.y := extendedEuclid_bezout a t.1
    have ws : weightedSum ((a,r.x) :: t.2.map (fun (j,x) => (j,r.y*x))) =
        a*r.x + weightedSum (t.2.map (fun (j,x) => (j,r.y*x))) := rfl
    rw [eq,ws,weightedSum_scale]
    exact congrArg (fun z : ℤ => (a : ℤ)*r.x + z*r.y) ih

end CLRS.NumberTheoryAlgorithms
