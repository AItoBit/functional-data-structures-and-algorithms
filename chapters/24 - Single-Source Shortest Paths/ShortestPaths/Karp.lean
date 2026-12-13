import ShortestPaths.Properties
import Mathlib.Algebra.Order.Ring.Unbundled.Rat

namespace CLRS.ShortestPaths.Karp
open Bellman Properties

/-- Synchronous exact-length relaxation, without retaining old labels. -/
def exactStep (es : List (Arc n)) (d : Labels n) (v : Fin n) : Option ℤ :=
  es.foldr (fun e rest => if e.dst = v then best (extend (d e.src) e.weight) rest else rest) none

def exactLabels (es : List (Arc n)) (s : Fin n) : ℕ → Labels n
  | 0 => initial s
  | k+1 => exactStep es (exactLabels es s k)

theorem exactStep_bound (es : List (Arc n)) (d : Labels n) (v : Fin n) (c : ℤ) :
    Upper (exactStep es d v) c ↔
      ∃ e ∈ es, e.dst = v ∧ ∃ x, Upper (d e.src) x ∧ x+e.weight ≤ c := by
  induction es with
  | nil => simp [exactStep]
  | cons e es ih =>
    by_cases h : e.dst = v
    · have equiv : Upper (extend (d e.src) e.weight) c ↔
          ∃ x, Upper (d e.src) x ∧ x+e.weight ≤ c := by
        cases eq : d e.src with
        | none => simp [extend]
        | some z =>
          simp [extend]
          constructor
          · intro hz
            exact ⟨z,le_rfl,hz⟩
          · rintro ⟨x,hx,xw⟩
            omega
      simp only [exactStep,List.foldr_cons,if_pos h,upper_best,equiv,List.mem_cons] at *
      aesop
    · simp only [exactStep,List.foldr_cons,if_neg h,List.mem_cons] at *
      aesop

theorem exactLabels_correct (es : List (Arc n)) (s v : Fin n) (k : ℕ) (c : ℤ) :
    Upper (exactLabels es s k v) c ↔ ∃ z ≤ c, Walk es s v z k := by
  induction k generalizing v c with
  | zero =>
    by_cases h : s = v
    · subst v
      constructor
      · intro le
        exact ⟨0,by simpa [exactLabels,initial] using le,.zero⟩
      · rintro ⟨_,le,p⟩
        cases p
        simpa [exactLabels,initial] using le
    · constructor
      · simp [exactLabels,initial,h]
      · rintro ⟨_,_,p⟩
        cases p
        contradiction
  | succ k ih =>
    rw [exactLabels,exactStep_bound]
    constructor
    · rintro ⟨e,em,rfl,x,h,le⟩
      obtain ⟨z,zx,p⟩ := (ih _ _).mp h
      exact ⟨z+e.weight,by omega,.step em p⟩
    · rintro ⟨z,le,p⟩
      cases p with
      | @step e w l em q => exact ⟨e,em,rfl,w,(ih _ _).mpr ⟨w,le_rfl,q⟩,le⟩

def exactTable (es : List (Arc n)) (s : Fin n) : ℕ → List (Labels n)
  | 0 => [initial s]
  | k+1 =>
    let table := exactTable es s k
    exactStep es (table.head?.getD (initial s)) :: table

theorem exactTable_head (es : List (Arc n)) (s : Fin n) (k : ℕ) :
    (exactTable es s k).head? = some (exactLabels es s k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [exactTable,exactLabels,ih]

theorem exactTable_length (es : List (Arc n)) (s : Fin n) (k : ℕ) :
    (exactTable es s k).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [exactTable,ih]

def maximumRat (xs : List Rat) : Option Rat :=
  xs.foldr (fun a b => some (b.elim a (max a))) none

def minimumRat (xs : List Rat) : Option Rat :=
  xs.foldr (fun a b => some (b.elim a (min a))) none

/-- Evaluate Karp's min–max expression. Undefined exact-length cells
contribute no candidate to the inner maximum. -/
def karp (es : List (Arc n)) (s : Fin n) : Option Rat :=
  let rows := exactTable es s n
  let final := rows.head?.getD (initial s)
  let earlier := rows.tail.zipIdx
  minimumRat ((List.finRange n).filterMap fun v => do
    let x ← final v
    maximumRat (earlier.filterMap fun (row,k) =>
      (row v).map fun y => ((x-y : ℤ) : Rat) / ((k+1 : ℕ) : Rat)))

/-- Zero-cost complementary segments force tightness of a shortest
potential along either segment. -/
theorem zero_cycle_tight {es : List (Arc n)} {s u v : Fin n} {a b x y : ℤ} {i j : ℕ}
    (hu : Shortest es s u a) (hv : Shortest es s v b)
    (out : Walk es u v x i) (back : Walk es v u y j) (zero : x+y = 0) :
    b = a+x := by
  obtain ⟨ku,pu⟩ := hu.1
  obtain ⟨kv,pv⟩ := hv.1
  have ub := hv.2 _ _ (pu.append out)
  have ua := hu.2 _ _ (pv.append back)
  omega

/-- Exact-length minima change by the length times a uniform weight shift. -/
def shiftArc (t : ℤ) (e : Arc n) : Arc n := {e with weight := e.weight+t}

theorem shift_walk {es : List (Arc n)} {s v : Fin n} {c : ℤ} {k : ℕ} (t : ℤ)
    (w : Walk es s v c k) :
    Walk (es.map (shiftArc t)) s v (c+(k:ℤ)*t) k := by
  induction w with
  | zero => simp [Walk.zero]
  | @step e x k em path ih =>
    have p := Walk.step (List.mem_map.mpr ⟨e,em,rfl⟩) ih
    simpa [shiftArc,Int.natCast_succ,Int.add_mul,Int.add_assoc,Int.add_comm,
      Int.add_left_comm] using p

end CLRS.ShortestPaths.Karp
