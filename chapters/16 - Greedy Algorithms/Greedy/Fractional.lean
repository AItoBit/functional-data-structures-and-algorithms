import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Ring

namespace CLRS.Greedy.Fractional

structure Item (R : Type*) where
  supply : R
  density : R
  deriving Repr

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def Good (xs : List (Item R)) :=
  ∀ a ∈ xs, 0 ≤ a.supply ∧ 0 ≤ a.density

def Fits (xs : List (Item R)) (ys : List R) :=
  List.Forall₂ (fun a y => 0 ≤ y ∧ y ≤ a.supply) xs ys

def Profit (p : R) : List (Item R) → List R → R
  | a::xs, y::ys => (a.density-p)*y + Profit p xs ys
  | _, _ => 0

def Value (xs : List (Item R)) (ys : List R) := Profit 0 xs ys

def Saturates (p : R) (xs : List (Item R)) (ys : List R) :=
  List.Forall₂ (fun a y => 0 ≤ y ∧ y ≤ a.supply ∧
    (p < a.density → y = a.supply) ∧ (a.density < p → y = 0)) xs ys

def fill (cap : R) : List (Item R) → List R
  | [] => []
  | a::as =>
    let used := min cap a.supply
    used :: fill (cap-used) as

omit [IsStrictOrderedRing R] in
theorem shift (p : R) {xs : List (Item R)} {ys : List R} (h : Fits xs ys) :
    Value xs ys = Profit p xs ys + p*ys.sum := by
  induction h with
  | nil => simp [Value, Profit]
  | cons h ht ih =>
    simp only [Value, Profit, sub_zero, List.sum_cons] at *
    rw [ih]
    ring

omit [IsStrictOrderedRing R] in
theorem saturates_fits {p : R} {xs : List (Item R)} {ys : List R} (h : Saturates p xs ys) :
    Fits xs ys := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons ⟨h.1,h.2.1⟩ ih

theorem maximize_shift (p : R) {xs : List (Item R)} {greedy other : List R}
    (h : Saturates p xs greedy) (f : Fits xs other) :
    Profit p xs other ≤ Profit p xs greedy := by
  induction h generalizing other with
  | nil => cases f; exact le_rfl
  | @cons a y xs ys hy ht ih =>
    cases f with
    | @cons _ z _ zs hz rest =>
      have compare : (a.density-p)*z ≤ (a.density-p)*y := by
        rcases lt_trichotomy a.density p with lo | eq | hi
        · rw [hy.2.2.2 lo]
          simpa using mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr lo.le) hz.1
        · simp [eq]
        · rw [hy.2.2.1 hi]
          exact mul_le_mul_of_nonneg_left hz.2 (sub_nonneg.mpr hi.le)
      exact add_le_add compare (ih rest)

theorem certificate (cap p : R) {xs : List (Item R)} {best other : List R}
    (pnonneg : 0 ≤ p) (h : Saturates p xs best) (fb : p = 0 ∨ best.sum = cap)
    (f : Fits xs other) (hc : other.sum ≤ cap) : Value xs other ≤ Value xs best := by
  rw [shift p f, shift p (saturates_fits h)]
  apply add_le_add (maximize_shift p h f)
  rcases fb with rfl | e
  · simp
  · rw [e]
    exact mul_le_mul_of_nonneg_left hc pnonneg

omit [IsStrictOrderedRing R] in
theorem fill_zero (xs : List (Item R)) (good : Good xs) :
    fill 0 xs = List.replicate xs.length 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ah := (good a (by simp)).1
    have gh : Good xs := fun x hx => good x (List.mem_cons_of_mem _ hx)
    simp [fill, min_eq_left ah, ih gh, List.replicate_succ]

omit [IsStrictOrderedRing R] in
theorem zero_saturates (p : R) (xs : List (Item R)) (good : Good xs)
    (small : ∀ a ∈ xs, a.density ≤ p) :
    Saturates p xs (List.replicate xs.length 0) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    refine .cons ⟨le_rfl, (good a (by simp)).1, fun h => ?_, fun _ => rfl⟩
      (ih (fun x hx => good x (List.mem_cons_of_mem _ hx))
        (fun x hx => small x (List.mem_cons_of_mem _ hx)))
    exact (not_lt_of_ge (small a (by simp)) h).elim

theorem fill_certificate (cap : R) (xs : List (Item R)) (nonneg : 0 ≤ cap) (good : Good xs)
    (ordered : xs.Pairwise (fun a b => b.density ≤ a.density)) :
    ∃ p, 0 ≤ p ∧ (p = 0 ∨ ∃ a ∈ xs, p = a.density) ∧
      Saturates p xs (fill cap xs) ∧ (fill cap xs).sum ≤ cap ∧ (p = 0 ∨ (fill cap xs).sum = cap) := by
  induction xs generalizing cap with
  | nil =>
    exact ⟨0,le_rfl,Or.inl rfl,.nil,nonneg,Or.inl rfl⟩
  | cons a xs ih =>
    have ah := good a (by simp)
    have gh : Good xs := fun x hx => good x (List.mem_cons_of_mem _ hx)
    have ord := List.pairwise_cons.mp ordered
    by_cases h : a.supply ≤ cap
    · obtain ⟨p,hp,origin,hs,budget,complement⟩ := ih (cap-a.supply) (sub_nonneg.mpr h) gh ord.2
      have le : p ≤ a.density := by
        rcases origin with e | ⟨b,hb,e⟩
        · exact e.symm ▸ ah.2
        · exact e.symm ▸ ord.1 b hb
      refine ⟨p,hp,origin.imp_right (fun ⟨x,hx,e⟩ => ⟨x,List.mem_cons_of_mem _ hx,e⟩),?_,?_,?_⟩
      · rw [fill,min_eq_right h]
        exact .cons ⟨ah.1,le_rfl,fun _ => rfl,fun h => (not_lt_of_ge le h).elim⟩ hs
      · simp only [fill, min_eq_right h, List.sum_cons]
        exact (add_comm _ _).le.trans (le_sub_iff_add_le.mp budget)
      · refine complement.imp_right (fun eq => ?_)
        simp [fill, min_eq_right h, eq, add_comm, sub_add_cancel]
    · have h' : cap ≤ a.supply := le_of_lt (lt_of_not_ge h)
      have zero : fill (cap-cap) xs = List.replicate xs.length 0 := by rw [sub_self]; exact fill_zero xs gh
      refine ⟨a.density,ah.2,Or.inr ⟨a,by simp,rfl⟩,?_,?_,?_⟩
      · rw [fill,min_eq_left h',zero]
        exact .cons ⟨nonneg,h',fun h => (lt_irrefl _ h).elim,fun h => (lt_irrefl _ h).elim⟩
          (zero_saturates a.density xs gh ord.1)
      · simp [fill,min_eq_left h', fill_zero xs gh]
      · right
        simp [fill,min_eq_left h', fill_zero xs gh]

theorem fill_optimal (cap : R) (xs : List (Item R)) (h : 0 ≤ cap) (good : Good xs)
    (ordered : xs.Pairwise (fun a b => b.density ≤ a.density)) :
    Fits xs (fill cap xs) ∧ (fill cap xs).sum ≤ cap ∧
    ∀ other, Fits xs other → other.sum ≤ cap → Value xs other ≤ Value xs (fill cap xs) := by
  obtain ⟨p,hp,_,cert,budget,compl⟩ := fill_certificate cap xs h good ordered
  exact ⟨saturates_fits cert,budget,fun _ f fits => certificate cap p hp cert compl f fits⟩

end CLRS.Greedy.Fractional
