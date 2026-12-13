import DynamicProgramming.LayeredPaths
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Algebra.Order.Monoid.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-! Seam carving with arbitrary additive disruption costs.
A layer is one image row and each column has at most three successor columns. -/
namespace CLRS.DynamicProgramming.Seam

open Layered

def left (i : Fin n) : Option (Fin n) :=
  if h : 0 < i.val then some ⟨i.val-1, by have := i.isLt; omega⟩ else none

def right (i : Fin n) : Option (Fin n) :=
  if h : i.val+1 < n then some ⟨i.val+1, h⟩ else none

def neighbors (i : Fin n) : List (Fin n) := i :: (left i).toList ++ (right i).toList

def Adjacent (a b : Fin n) : Prop := a.val ≤ b.val + 1 ∧ b.val ≤ a.val + 1

theorem mem_neighbors (i j : Fin n) : j ∈ neighbors i ↔ Adjacent i j := by
  have bi := i.isLt
  have bj := j.isLt
  by_cases a : 0 < i.val <;> by_cases b : i.val + 1 < n <;>
    simp [neighbors, left, right, a, b, Adjacent, Fin.ext_iff] <;> omega

theorem neighbors_size (i : Fin n) : (neighbors i).length ≤ 3 := by
  unfold neighbors
  cases left i <;> cases right i <;> simp [Option.toList]

variable [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

def layer (d : ℕ → Fin n → R) (row : ℕ) : Layer n R (Fin n) :=
  fun i => (neighbors i).map fun j =>
    ⟨j, i, fun v => -d row i + v, fun _ _ h => add_le_add_left h _⟩

def layers (d : ℕ → Fin n → R) : ℕ → ℕ → List (Layer n R (Fin n))
  | 0, _ => []
  | m+1, r => layer d r :: layers d m (r+1)

inductive Legal (d : ℕ → Fin n → R) :
    ℕ → ℕ → Fin n → R → List (Fin n) → Prop where
  | empty : Legal d 0 row i 0 []
  | cons : Adjacent i j → Legal d m (row+1) j c xs →
      Legal d (m+1) row i (d row i + c) (i::xs)

omit [LinearOrder R] [IsOrderedAddMonoid R] in
theorem legal_length {d : ℕ → Fin n → R} {m row : ℕ} {i : Fin n} {c : R} {xs : List (Fin n)}
    (h : Legal d m row i c xs) : xs.length = m := by
  induction h with
  | empty => rfl
  | cons _ _ ih => simp [ih]

theorem legal_path {d : ℕ → Fin n → R} {m row : ℕ} {i : Fin n} {c : R} {xs : List (Fin n)}
    (h : Legal d m row i c xs) : Path (fun _ => some 0) (layers d m row) i (-c,xs) := by
  induction h with
  | empty =>
    simp only [layers, neg_zero]
    exact .stop rfl
  | @cons i j m row c xs adj _ ih =>
    let a : Arc n R (Fin n) :=
      ⟨j,i,fun v => -d row i + v,fun _ _ h => add_le_add_left h _⟩
    have mem : a ∈ layer d row i :=
      List.mem_map.mpr ⟨j,(mem_neighbors i j).mpr adj,rfl⟩
    have step := Path.edge mem ih
    simpa [layers, prepend, a, neg_add, add_comm] using step

theorem path_legal (d : ℕ → Fin n → R) (m row : ℕ) (i : Fin n) (v : R × List (Fin n))
    (h : Path (fun _ => some 0) (layers d m row) i v) :
    Legal d m row i (-v.1) v.2 := by
  induction m generalizing row i v with
  | zero =>
    cases h with
    | stop h =>
      rw [← Option.some.inj h]
      simpa using (Legal.empty (d:=d) (row:=row) (i:=i))
  | succ m ih =>
    cases h with
    | edge ha hp =>
      obtain ⟨j,hm,rfl⟩ := List.mem_map.mp ha
      have sub := ih _ _ _ hp
      simpa only [prepend, Prod.fst, Prod.snd, neg_add, neg_neg] using
        Legal.cons ((mem_neighbors i j).mp hm) sub

def solve (d : ℕ → Fin n → R) (m : ℕ) : Option (R × List (Fin n)) :=
  let r := table (fun _ => some 0) (layers d m 0)
  (best ((List.finRange n).map (fun i => r.get i))).map (fun v => (-v.1,v.2))

theorem solve_spec (d : ℕ → Fin n → R) (m : ℕ) :
    (∀ c xs, solve d m = some (c,xs) → ∃ i, Legal d m 0 i c xs) ∧
    (∀ i c xs, Legal d m 0 i c xs → ∃ e ys, solve d m = some (e,ys) ∧ e ≤ c) := by
  constructor
  · intro c xs h
    obtain ⟨v,hv,eq⟩ := Option.map_eq_some.mp h
    obtain ⟨i,_,hi⟩ := List.mem_map.mp (best_source hv)
    obtain ⟨he,hx⟩ := Prod.mk.inj eq
    rw [← he, ← hx]
    exact ⟨i,path_legal d m 0 i v (table_sound _ _ _ _ hi)⟩
  · intro i c xs h
    obtain ⟨u,hu,le⟩ := table_complete (legal_path h)
    have mem : some u ∈ (List.finRange n).map
        (fun i => (table (fun _ => some 0) (layers d m 0)).get i) :=
      List.mem_map.mpr ⟨i,List.mem_finRange i,hu⟩
    obtain ⟨v,hv,le'⟩ := best_upper mem
    exact ⟨-v.1,v.2,by simp [solve,hv],by simpa using neg_le_neg (le.trans le')⟩

open Finset
open scoped BigOperators

theorem layers_size (d : ℕ → Fin n → R) (m row : ℕ) : (layers d m row).length = m := by
  induction m generalizing row with
  | zero => rfl
  | succ m ih => simp [layers, ih]

theorem layers_arcs (d : ℕ → Fin n → R) (m row : ℕ) (g : Layer n R (Fin n))
    (h : g ∈ layers d m row) : (∑ i : Fin n, (g i).length) ≤ 3*n := by
  induction m generalizing row with
  | zero => simp [layers] at h
  | succ m ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · calc
        _ ≤ ∑ _ : Fin n, 3 := Finset.sum_le_sum (fun i _ => by simpa [layer] using neighbors_size i)
        _ = _ := by simp [Nat.mul_comm]
    · exact ih _ ht

def solveWork (d : ℕ → Fin n → R) (m : ℕ) : ℕ := work (layers d m 0) + n

theorem solveWork_bound (d : ℕ → Fin n → R) (m : ℕ) :
    solveWork d m ≤ 2*n + m*(4*n) := by
  have w := work_bound (layers d m 0) (3*n) (fun g hg => layers_arcs d m 0 g hg)
  rw [layers_size] at w
  unfold solveWork
  have eq : n + 3*n = 4*n := by omega
  rw [eq] at w
  omega

/-- Two adjacent columns suffice for independent binary choices in every row. -/
def binarySeams (h : 1 < n) : ℕ → List (List (Fin n))
  | 0 => [[]]
  | m+1 =>
    let ss := binarySeams h m
    (ss.map ((⟨0, by omega⟩ : Fin n) :: ·)) ++ ss.map ((⟨1,h⟩ : Fin n) :: ·)

theorem binary_count (h : 1 < n) (m : ℕ) : (binarySeams h m).length = 2^m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [binarySeams, List.length_append, List.length_map, ih, pow_succ]; omega

theorem binary_distinct (h : 1 < n) (m : ℕ) : (binarySeams h m).Nodup := by
  induction m with
  | zero => simp [binarySeams]
  | succ m ih =>
    rw [binarySeams, List.nodup_append]
    refine ⟨List.Nodup.map (fun _ _ h => (List.cons.inj h).2) ih,
      List.Nodup.map (fun _ _ h => (List.cons.inj h).2) ih, ?_⟩
    intro xs xl xr
    obtain ⟨l,hl,e⟩ := List.mem_map.mp xl
    obtain ⟨r,hr,f⟩ := List.mem_map.mp xr
    have e' := (List.cons.inj (e.trans f.symm)).1
    have impossible := congrArg Fin.val e'
    contradiction

omit [LinearOrder R] [IsOrderedAddMonoid R] in
theorem binary_legal (d : ℕ → Fin n → R) (h : 1 < n) (m row : ℕ)
    (xs : List (Fin n)) (hx : xs ∈ binarySeams h m) :
    ∃ (i : Fin n) (c : R), i.val ≤ 1 ∧ Legal d m row i c xs := by
  induction m generalizing row xs with
  | zero =>
    simp [binarySeams] at hx
    subst xs
    exact ⟨⟨0,by omega⟩,0,Nat.zero_le _,.empty⟩
  | succ m ih =>
    rw [binarySeams, List.mem_append] at hx
    rcases hx with hx | hx <;>
      obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hx <;>
      obtain ⟨i,c,hi,legal⟩ := ih (row+1) ys hy
    · refine ⟨⟨0,by omega⟩,_,Nat.zero_le _,.cons ?_ legal⟩
      change 0 ≤ i.val+1 ∧ i.val ≤ 0+1
      omega
    · refine ⟨⟨1,h⟩,_,le_rfl,.cons ?_ legal⟩
      change 1 ≤ i.val+1 ∧ i.val ≤ 1+1
      omega

omit [LinearOrder R] [IsOrderedAddMonoid R] in
/-- At least 2^m distinct seams exist once n is larger than one. -/
theorem exponential (d : ℕ → Fin n → R) (h : 1 < n) (m : ℕ) :
    ∃ family : List (List (Fin n)), family.Nodup ∧ family.length = 2^m ∧
      ∀ xs ∈ family, ∃ i c, Legal d m 0 i c xs :=
  ⟨binarySeams h m,binary_distinct h m,binary_count h m,fun xs hs => by
    obtain ⟨i,c,_,hv⟩ := binary_legal d h m 0 xs hs
    exact ⟨i,c,hv⟩⟩

end CLRS.DynamicProgramming.Seam
