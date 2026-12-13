import DynamicProgramming.ResourceDP
import Mathlib.Data.Int.Order.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! Multiple-choice knapsack for Problem 15-12. State j is exact spending
in units of $100,000, so scanning all final states allows unspent budget. -/
namespace CLRS.DynamicProgramming.Baseball

open scoped BigOperators

open Resource

structure Player (Id : Type*) where
  id : Id
  cost : ℕ
  vorp : ℤ
  deriving Repr, DecidableEq

abbrev Pick (Id : Type*) := Option (Player Id)
variable {Id : Type*}

def cost : Pick Id → ℕ
  | none => 0
  | some p => p.cost

def vorp : Pick Id → ℤ
  | none => 0
  | some p => p.vorp

def spend (picks : List (Pick Id)) : ℕ := (picks.map cost).sum

def value (picks : List (Pick Id)) : ℤ := (picks.map vorp).sum

def choices (players : ℕ → List (Player Id)) (i : ℕ) : List (Pick Id) :=
  none :: (players i).map some

/-- Feasibility independent of the table or its budget. Prepending a pick
extends the reverse-chronological roster by one position. -/
inductive Roster (players : ℕ → List (Player Id)) : ℕ → List (Pick Id) → Prop
  | empty : Roster players 0 []
  | next {i a as} : a ∈ choices players i → Roster players i as →
      Roster players (i+1) (a :: as)

def preds (players : ℕ → List (Player Id)) (i : ℕ) (j : Fin (B+1)) :
    List (Pick Id × Fin (B+1)) :=
  ((choices players i).filter (fun a => cost a ≤ j.val)).map
    (fun a => (a,⟨j.val - cost a, (Nat.sub_le ..).trans_lt j.isLt⟩))

theorem mem_preds (players : ℕ → List (Player Id)) (i : ℕ) {j k : Fin (B+1)} {a : Pick Id} :
    (a,k) ∈ preds players i j ↔ a ∈ choices players i ∧ k.val + cost a = j.val := by
  constructor
  · intro hm
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
    have hab : b = a := congrArg Prod.fst he
    subst b
    have hk : j.val - cost a = k.val := congrArg (fun x => x.2.val) he
    have hh := List.mem_filter.mp hb
    exact ⟨hh.1, by have := of_decide_eq_true hh.2; omega⟩
  · rintro ⟨hm,hk⟩
    refine List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨hm, decide_eq_true (by omega)⟩,?_⟩
    exact Prod.ext rfl (Fin.ext (by change j.val - cost a = k.val; omega))

def problem (players : ℕ → List (Player Id)) (B : ℕ) :
    Problem (B+1) (Pick Id) ℤ :=
  ⟨fun j => if j.val = 0 then some 0 else none, preds players,
    fun _ _ a _ w => vorp a + w⟩

theorem step_mono (players : ℕ → List (Player Id)) (B : ℕ) (i k a j) :
    Monotone ((problem players B).step i k a j) :=
  fun _ _ h => add_le_add_left h _

theorem feasible_roster (players : ℕ → List (Player Id)) {i B : ℕ} {j : Fin (B+1)}
    {as : List (Pick Id)} {w : ℤ} (h : (problem players B).Feasible i j as w) :
    Roster players i as ∧ spend as = j.val ∧ value as = w := by
  induction h with
  | @init j w he =>
    have h' : (if j.val = 0 then some (0:ℤ) else none) = some w := he
    split at h' <;> simp_all [spend, value]
    exact .empty
  | @extend i j k a as w he hf ih =>
    obtain ⟨roster,hsk,hvw⟩ := ih
    obtain ⟨hm,hs⟩ := (mem_preds players i).mp he
    exact ⟨.next hm roster, by change cost a + spend as = j.val; omega,
      by change vorp a + value as = vorp a + w; rw [hvw]⟩

theorem roster_feasible (players : ℕ → List (Player Id)) (B : ℕ)
    {i : ℕ} {as : List (Pick Id)} (h : Roster players i as) (hs : spend as ≤ B) :
    (problem players B).Feasible i ⟨spend as,by omega⟩ as (value as) := by
  induction h with
  | empty => exact .init rfl
  | @next i a as he hf ih =>
    have heq : spend (a::as) = cost a + spend as := rfl
    have hs' : spend as ≤ B := by omega
    let j : Fin (B+1) := ⟨spend (a::as), by omega⟩
    let k : Fin (B+1) := ⟨spend as, by omega⟩
    have hp : (a,k) ∈ (problem players B).preds i j :=
      (mem_preds players i).mpr ⟨he,by change spend as + cost a = spend (a::as); omega⟩
    exact .extend hp (ih hs')

def find (players : ℕ → List (Player Id)) (B n : ℕ) : Option (List (Pick Id) × ℤ) :=
  (problem players B).solve n (List.finRange (B+1))

theorem find_sound (players : ℕ → List (Player Id)) {B n : ℕ} {w : List (Pick Id) × ℤ}
    (h : find players B n = some w) :
    Roster players n w.1 ∧ spend w.1 ≤ B ∧ value w.1 = w.2 := by
  obtain ⟨j,_,hj⟩ := (problem players B).solve_sound h
  obtain ⟨hr,hs,hv⟩ := feasible_roster players hj
  exact ⟨hr, by rw [hs]; exact Nat.le_of_lt_succ j.isLt, hv⟩

theorem find_complete (players : ℕ → List (Player Id)) (B n : ℕ)
    {as : List (Pick Id)} (hr : Roster players n as) (hs : spend as ≤ B) :
    ∃ w, find players B n = some w ∧ value as ≤ w.2 := by
  exact (problem players B).solve_complete (step_mono players B) (List.mem_finRange _)
    (roster_feasible players B hr hs)

theorem skip_all (players : ℕ → List (Player Id)) (n : ℕ) :
    Roster players n (List.replicate n none) ∧ spend (List.replicate n (none : Pick Id)) = 0 := by
  induction n with
  | zero => exact ⟨.empty,rfl⟩
  | succ n ih =>
    exact ⟨.next (by simp [choices]) ih.1,
      by change cost none + spend (List.replicate n none) = 0; rw [ih.2]; rfl⟩

theorem optimal_roster (players : ℕ → List (Player Id)) (B n : ℕ) :
    ∃ w, find players B n = some w ∧ Roster players n w.1 ∧ spend w.1 ≤ B ∧
      value w.1 = w.2 ∧
      ∀ as, Roster players n as → spend as ≤ B → value as ≤ w.2 := by
  obtain ⟨hr,hs⟩ := skip_all players n
  obtain ⟨w,hw,_⟩ := find_complete players B n hr (by rw [hs]; omega)
  obtain ⟨hr,hs,hv⟩ := find_sound players hw
  refine ⟨w,hw,hr,hs,hv,?_⟩
  intro as has hb
  obtain ⟨z,hz,hv'⟩ := find_complete players B n has hb
  rw [hw] at hz
  cases hz
  exact hv'

structure Result (Id : Type*) where
  players : List (Player Id)
  expenditure : ℕ
  score : ℤ
  deriving Repr

def dollars (units : ℕ) := 100000 * units

theorem units_equivalent (units X : ℕ) : dollars units ≤ X ↔ units ≤ X / 100000 := by
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 100000)]
  simp [dollars, Nat.mul_comm]

/-- The selected players are output in increasing position order. -/
def sign (players : ℕ → List (Player Id)) (n X : ℕ) : Option (Result Id) :=
  (find players (X / 100000) n).map
    (fun w => ⟨w.1.reverse.filterMap id,dollars (spend w.1),w.2⟩)

theorem sign_spec (players : ℕ → List (Player Id)) (n X : ℕ) :
    ∃ as r, sign players n X = some r ∧ Roster players n as ∧
      r.players = as.reverse.filterMap id ∧ r.expenditure = dollars (spend as) ∧
      r.expenditure ≤ X ∧ r.score = value as ∧
      ∀ bs, Roster players n bs → dollars (spend bs) ≤ X → value bs ≤ r.score := by
  obtain ⟨w,hw,hr,hs,hv,ho⟩ := optimal_roster players (X / 100000) n
  exact ⟨w.1,⟨w.1.reverse.filterMap id,dollars (spend w.1),w.2⟩,
    by simp [sign,hw],hr,rfl,rfl,(units_equivalent _ _).mpr hs,hv.symm,
    fun _ hb hb' => ho _ hb ((units_equivalent _ _).mp hb')⟩

theorem work_bound (players : ℕ → List (Player Id)) (B n P : ℕ)
    (h : ∀ i < n, (players i).length ≤ P) :
    (problem players B).work n ≤ (B+1) + n * ((B+1) * (P+2)) := by
  apply Problem.work_bound
  intro i hi j
  change (preds players i j).length ≤ P+1
  unfold preds
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simpa [choices] using Nat.succ_le_succ (h i hi))

theorem roster_length {players : ℕ → List (Player Id)} {n as} (h : Roster players n as) :
    as.length = n := by
  induction h <;> simp_all

/-- Include the scans that generate feasible candidates, the last-row scan,
and three roster passes for reversal, extraction and expenditure. -/
def totalWork (players : ℕ → List (Player Id)) (B n : ℕ) :=
  (problem players B).work n +
    ∑ i ∈ Finset.range n, (B+1)*((players i).length+1) + (B+1) + 3*n

theorem total_work_bound (players : ℕ → List (Player Id)) (B n P : ℕ)
    (h : ∀ i < n, (players i).length ≤ P) :
    totalWork players B n ≤ 2*(B+1) + n*((B+1)*(2*P+3)+3) := by
  have hw := work_bound players B n P h
  have hs : (∑ i ∈ Finset.range n, (B+1)*((players i).length+1))
      ≤ n*((B+1)*(P+1)) := by
    calc
      _ ≤ ∑ _ ∈ Finset.range n, (B+1)*(P+1) :=
        Finset.sum_le_sum (fun i hi =>
          Nat.mul_le_mul_left _ (Nat.succ_le_succ (h i (Finset.mem_range.mp hi))))
      _ = _ := by simp
  unfold totalWork
  rw [Nat.mul_add n, show 2*P+3 = (P+2)+(P+1) by omega, Nat.mul_add (B+1), Nat.mul_add n]
  omega

theorem winning_witness_space (players : ℕ → List (Player Id)) (B n : ℕ) :
    (problem players B).witnessCells n ≤ n*(B+1) :=
  (problem players B).witness_space n

end CLRS.DynamicProgramming.Baseball
