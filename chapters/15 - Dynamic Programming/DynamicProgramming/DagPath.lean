import DynamicProgramming.LayeredPaths
import Mathlib.Algebra.Order.Monoid.Basic

/-! A DAG is supplied in reverse topological order. Edges out of rank i
target earlier entries. In this representation no dynamic cycle checks
are needed during relaxation. -/
namespace CLRS.DynamicProgramming.Dag

open Layered

abbrev Graph (n : ℕ) (R : Type*) := (i : Fin n) → List (Fin i.val × R)

abbrev Item (n : ℕ) (R : Type*) := R × List (Fin n)

variable [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]

def vertex (i : Fin n) (j : Fin i.val) : Fin n := ⟨j.val, j.isLt.trans i.isLt⟩

def prepend (i : Fin n) (weight : R) (p : Item n R) : Item n R :=
  (weight + p.1, i :: p.2)

inductive Path [Add R] [Zero R] (G : Graph n R) (t : Fin n) : Fin n → Item n R → Prop where
  | stop : Path G t t (0, [t])
  | edge : i ≠ t → (j,w) ∈ G i → Path G t (vertex i j) (c, is) →
      Path G t i (w + c, i :: is)

def relax (G : Graph n R) (t i : Fin n) (r : Vector (Option (Item n R)) i.val) :
    Option (Item n R) :=
  if i = t then some (0,[t]) else
    best ((G i).map fun (j,w) => (r.get j).map (prepend i w))

def build (G : Graph n R) (t : Fin n) : (k : ℕ) → k ≤ n → Vector (Option (Item n R)) k
  | 0, _ => #v[]
  | k+1, h =>
    let r := build G t k (Nat.le_of_succ_le h)
    r.push (relax G t ⟨k,h⟩ r)

def solve (G : Graph n R) (s t : Fin n) : Option (Item n R) :=
  (build G t n le_rfl).get s

theorem relax_correct (G : Graph n R) (t i : Fin n) (r : Vector (Option (Item n R)) i.val)
    (sound : ∀ j v, r.get j = some v → Path G t (vertex i j) v)
    (complete : ∀ j v, Path G t (vertex i j) v →
      ∃ u, r.get j = some u ∧ v.1 ≤ u.1) :
    (∀ v, relax G t i r = some v → Path G t i v) ∧
    (∀ v, Path G t i v → ∃ u, relax G t i r = some u ∧ v.1 ≤ u.1) := by
  constructor
  · intro v hv
    by_cases h : i = t
    · simp [relax,h] at hv
      subst i
      cases hv
      exact .stop
    · rw [relax, if_neg h] at hv
      obtain ⟨⟨j,w⟩,em,hm⟩ := List.mem_map.mp (best_source hv)
      obtain ⟨⟨z,is⟩,he,rfl⟩ := Option.map_eq_some.mp hm
      exact .edge h em (sound j _ he)
  · intro v hv
    cases hv with
    | stop => exact ⟨_,if_pos rfl,le_rfl⟩
    | @edge i j w c is ne em hp =>
      obtain ⟨u,hu,le⟩ := complete _ _ hp
      rw [relax, if_neg ne]
      have hm : some (prepend i w u) ∈
          (G i).map (fun (j,w) => (r.get j).map (prepend i w)) :=
        List.mem_map.mpr ⟨(j,w),em,by simp [hu]⟩
      obtain ⟨v,hv,le'⟩ := best_upper hm
      exact ⟨v,hv,(add_le_add_left le w).trans le'⟩

theorem prefix_spec (G : Graph n R) (t : Fin n) (k : ℕ) (h : k ≤ n)
    (j : Fin k) :
    let i : Fin n := j.castLE h
    let r := build G t k h
    (∀ v, r.get j = some v → Path G t i v) ∧
    (∀ v, Path G t i v → ∃ u, r.get j = some u ∧ v.1 ≤ u.1) := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    by_cases e : j.val = k
    · have eq : j = Fin.last k := Fin.ext e
      subst j
      change _ ∧ _
      simp only [build]
      rw [show (Vector.push (build G t k (Nat.le_of_succ_le h))
        (relax G t ⟨k,h⟩ (build G t k (Nat.le_of_succ_le h)))).get (Fin.last k) =
        relax G t ⟨k,h⟩ (build G t k (Nat.le_of_succ_le h)) by
          change (_ : Vector (Option (Item n R)) (k+1))[k] = _
          simp]
      exact relax_correct G t ⟨k,h⟩ _ (fun j => (ih _ j).1) (fun j => (ih _ j).2)
    · have small : j.val < k := by have := j.isLt; omega
      let q : Fin k := ⟨j.val,small⟩
      have eq : j.castLE h = q.castLE (Nat.le_of_succ_le h) := rfl
      have get : (build G t (k+1) h).get j = (build G t k (Nat.le_of_succ_le h)).get q := by
        simp only [build]
        change (Vector.push _ _)[j.val] = (build G t k _)[q.val]
        rw [Vector.getElem_push_lt small]
      simpa only [get,eq] using ih (Nat.le_of_succ_le h) q

theorem solve_spec (G : Graph n R) (s t : Fin n) :
    (∀ v, solve G s t = some v → Path G t s v) ∧
    (∀ v, Path G t s v → ∃ u, solve G s t = some u ∧ v.1 ≤ u.1) := by
  simpa [solve] using prefix_spec G t n le_rfl s

theorem solve_none (G : Graph n R) (s t : Fin n) :
    solve G s t = none ↔ ¬ ∃ v, Path G t s v := by
  constructor
  · rintro no ⟨v,hv⟩
    obtain ⟨u,hu,_⟩ := (solve_spec G s t).2 v hv
    rw [no] at hu
    contradiction
  · intro no
    cases e : solve G s t with
    | none => rfl
    | some v => exact (no ⟨v,(solve_spec G s t).1 v e⟩).elim

omit [LinearOrder R] [IsOrderedAddMonoid R] in
theorem path_simple {G : Graph n R} {s t : Fin n} {v : Item n R}
    (h : Path G t s v) : v.2.Pairwise (· > ·) ∧ ∀ j ∈ v.2, j ≤ s := by
  induction h with
  | stop => simp
  | @edge i j w c is ne em hp ih =>
    have lt : vertex i j < i := j.isLt
    refine ⟨List.pairwise_cons.mpr ⟨fun k hk => lt_of_le_of_lt (ih.2 k hk) lt,ih.1⟩,?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact le_rfl
    · exact (ih.2 k hk).trans lt.le

open Finset
open scoped BigOperators

/-- Each rank is initialized once and each outgoing arc is charged once. -/
def work (G : Graph n R) : ℕ := n + ∑ i : Fin n, (G i).length

end CLRS.DynamicProgramming.Dag
