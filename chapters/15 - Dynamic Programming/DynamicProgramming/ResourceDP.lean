import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A layered dynamic program with ordered scores. The table for the next
layer reads only the immediately preceding array. Witness plans are stored
in reverse order so that extending a plan allocates one list cell. -/
namespace CLRS.DynamicProgramming.Resource

open scoped BigOperators

abbrev Scored (A S : Type*) := List A × S

def better [LinearOrder S] (x y : Option (Scored A S)) : Option (Scored A S) :=
  match x, y with
  | none, y => y
  | x, none => x
  | some x, some y => if x.2 ≤ y.2 then some y else some x

def best [LinearOrder S] : List (Option (Scored A S)) → Option (Scored A S)
  | [] => none
  | z :: zs => better z (best zs)

theorem better_sound [LinearOrder S] {x y : Option (Scored A S)} {w : Scored A S}
    (h : better x y = some w) : x = some w ∨ y = some w := by
  cases x <;> cases y <;> simp_all [better]
  split at h <;> simp_all

theorem better_left [LinearOrder S] (x : Scored A S) (y : Option (Scored A S)) :
    ∃ z, better (some x) y = some z ∧ x.2 ≤ z.2 := by
  cases y with
  | none => exact ⟨x, rfl, le_rfl⟩
  | some y =>
    by_cases h : x.2 ≤ y.2
    · exact ⟨y, by simp [better, h], h⟩
    · exact ⟨x, by simp [better, h], le_rfl⟩

theorem better_right [LinearOrder S] (x : Option (Scored A S)) (y : Scored A S) :
    ∃ z, better x (some y) = some z ∧ y.2 ≤ z.2 := by
  cases x with
  | none => exact ⟨y, rfl, le_rfl⟩
  | some x =>
    by_cases h : x.2 ≤ y.2
    · exact ⟨y, by simp [better, h], le_rfl⟩
    · exact ⟨x, by simp [better, h], le_of_lt (lt_of_not_ge h)⟩

theorem best_sound [LinearOrder S] {xs : List (Option (Scored A S))} {w : Scored A S}
    (h : best xs = some w) : some w ∈ xs := by
  induction xs with
  | nil => simp [best] at h
  | cons x xs ih =>
    rcases better_sound h with hx | ht
    · simp [hx]
    · exact List.mem_cons_of_mem _ (ih ht)

theorem best_complete [LinearOrder S] {xs : List (Option (Scored A S))} {w : Scored A S}
    (h : some w ∈ xs) : ∃ z, best xs = some z ∧ w.2 ≤ z.2 := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    change ∃ z, better x (best xs) = some z ∧ _
    rcases List.mem_cons.mp h with he | hm
    · rw [← he]
      exact better_left w _
    · obtain ⟨y, hy, hw⟩ := ih hm
      obtain ⟨z, hz, hyz⟩ := better_right x y
      rw [hy]
      exact ⟨z, hz, hw.trans hyz⟩

/-- Predecessor lists enumerate allowed transitions. The action is retained
in the output witness while the destination state is specified by the cell. -/
structure Problem (N : ℕ) (A S : Type*) where
  start : Fin N → Option S
  preds : ℕ → Fin N → List (A × Fin N)
  step : ℕ → Fin N → A → Fin N → S → S

namespace Problem

variable {N : ℕ} (p : Problem N A S)

/-- The inductive semantics describes all feasible paths, prior to
optimization and independently of the algorithm. -/
inductive Feasible : ℕ → Fin N → List A → S → Prop
  | init {j w} : p.start j = some w → Feasible 0 j [] w
  | extend {i j k a as w} : (a,k) ∈ p.preds i j → Feasible i k as w →
      Feasible (i+1) j (a :: as) (p.step i k a j w)

def extend (i : ℕ) (j : Fin N) (row : Vector (Option (Scored A S)) N)
    (edge : A × Fin N) : Option (Scored A S) :=
  row[edge.2].map (fun q => (edge.1 :: q.1, p.step i edge.2 edge.1 j q.2))

def row [LinearOrder S] : ℕ → Vector (Option (Scored A S)) N
  | 0 => Vector.ofFn fun j => (p.start j).map fun w => ([],w)
  | i+1 =>
      let old := row i
      Vector.ofFn fun j => best ((p.preds i j).map (p.extend i j old))

@[simp] theorem row_zero [LinearOrder S] (j : Fin N) :
    (p.row 0)[j] = (p.start j).map fun w => ([],w) := by
  simp [row]

@[simp] theorem row_succ [LinearOrder S] (i : ℕ) (j : Fin N) :
    (p.row (i+1))[j] = best ((p.preds i j).map (p.extend i j (p.row i))) := by
  simp [row]

theorem row_sound [LinearOrder S] {i : ℕ} {j : Fin N} {w : Scored A S}
    (h : (p.row i)[j] = some w) : p.Feasible i j w.1 w.2 := by
  induction i generalizing j w with
  | zero =>
    rw [row_zero] at h
    obtain ⟨v,hv,he⟩ := Option.map_eq_some_iff.mp h
    subst w
    exact .init hv
  | succ i ih =>
    rw [row_succ] at h
    obtain ⟨⟨a,k⟩,ha,hout⟩ := List.mem_map.mp (best_sound h)
    unfold extend at hout
    obtain ⟨old,hold,he⟩ := Option.map_eq_some_iff.mp hout
    subst w
    exact .extend ha (ih hold)

theorem row_complete [LinearOrder S]
    (mono : ∀ i k a j, Monotone (p.step i k a j))
    {i : ℕ} {j : Fin N} {as : List A} {w : S} (h : p.Feasible i j as w) :
    ∃ z, (p.row i)[j] = some z ∧ w ≤ z.2 := by
  induction h with
  | init h => exact ⟨⟨[],_⟩, by rw [row_zero, h]; rfl, le_rfl⟩
  | @extend i j k a as w he hf ih =>
    obtain ⟨old,hold,hscore⟩ := ih
    rw [row_succ]
    have hm : some (a::old.1,p.step i k a j old.2) ∈
        (p.preds i j).map (p.extend i j (p.row i)) :=
      List.mem_map.mpr ⟨(a,k), he, by simp [extend,hold]⟩
    obtain ⟨z,hz,hbound⟩ := best_complete hm
    exact ⟨z,hz,(mono i k a j hscore).trans hbound⟩

def solve [LinearOrder S] (i : ℕ) (goals : List (Fin N)) : Option (Scored A S) :=
  let frontier := p.row i
  best (goals.map fun j => frontier[j])

theorem solve_sound [LinearOrder S] {i : ℕ} {goals : List (Fin N)} {w : Scored A S}
    (h : p.solve i goals = some w) : ∃ j ∈ goals, p.Feasible i j w.1 w.2 := by
  obtain ⟨j,hj,hrow⟩ := List.mem_map.mp (best_sound h)
  exact ⟨j,hj,p.row_sound hrow⟩

theorem solve_complete [LinearOrder S]
    (mono : ∀ i k a j, Monotone (p.step i k a j)) {i : ℕ} {goals : List (Fin N)}
    {j : Fin N} (hj : j ∈ goals) {as : List A} {w : S} (h : p.Feasible i j as w) :
    ∃ z, p.solve i goals = some z ∧ w ≤ z.2 := by
  obtain ⟨old,hold,hwo⟩ := p.row_complete mono h
  obtain ⟨z,hz,hoz⟩ := best_complete
    (List.mem_map.mpr ⟨j,hj,hold⟩ : some old ∈ goals.map fun k => (p.row i)[k])
  exact ⟨z,hz,hwo.trans hoz⟩

/-- Counts one evaluation per candidate plus one per array cell. In an
instantiation whose predecessor list takes linear work to produce, this is
a bound up to a constant factor on table and candidate operations. -/
def work : ℕ → ℕ
  | 0 => N
  | i+1 => work i + ∑ j : Fin N, ((p.preds i j).length + 1)

theorem work_bound (stages B : ℕ) (h : ∀ i < stages, ∀ j, (p.preds i j).length ≤ B) :
    p.work stages ≤ N + stages * (N * (B+1)) := by
  induction stages with
  | zero => simp [work]
  | succ i ih =>
    have prev := ih (fun k hk => h k (by omega))
    have step : (∑ j : Fin N, ((p.preds i j).length + 1)) ≤ N * (B+1) := by
      calc
        _ ≤ ∑ _j : Fin N, (B+1) := Finset.sum_le_sum (fun j _ => Nat.succ_le_succ (h i (by omega) j))
        _ = _ := by simp
    rw [work, Nat.succ_mul]
    omega

/-- Every surviving new plan extends one stored predecessor by one cell.
The rest of that plan is shared with the predecessor row. -/
theorem witness_link [LinearOrder S] {i : ℕ} {j : Fin N} {w : Scored A S}
    (h : (p.row (i+1))[j] = some w) :
    ∃ a k old, (a,k) ∈ p.preds i j ∧ (p.row i)[k] = some old ∧
      w.1 = a :: old.1 ∧ w.2 = p.step i k a j old.2 := by
  rw [row_succ] at h
  obtain ⟨⟨a,k⟩,ha,hout⟩ := List.mem_map.mp (best_sound h)
  unfold extend at hout
  obtain ⟨old,hold,he⟩ := Option.map_eq_some_iff.mp hout
  subst w
  exact ⟨a,k,old,ha,hold,rfl,rfl⟩

/-- Count a witness cell for every successful destination in each layer.
By witness_link, all list cells retained through sharing come from these
winning states. Temporary candidates for a single destination and the
two frontier arrays are separate working storage. -/
def witnessCells [LinearOrder S] : ℕ → ℕ
  | 0 => 0
  | i+1 => witnessCells i +
      (Finset.univ.filter fun j : Fin N => ((p.row (i+1))[j]).isSome).card

theorem witness_space [LinearOrder S] (n : ℕ) : p.witnessCells n ≤ n*N := by
  induction n with
  | zero => simp [witnessCells]
  | succ n ih =>
    have h := Finset.card_filter_le (Finset.univ : Finset (Fin N))
      (fun j => (((p.row (n+1))[j]).isSome : Prop))
    rw [Finset.card_univ, Fintype.card_fin] at h
    simpa [witnessCells, Nat.succ_mul] using Nat.add_le_add ih h

end Problem

end CLRS.DynamicProgramming.Resource
