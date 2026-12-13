import DynamicProgramming.ResourceDP
import Mathlib.Algebra.Order.Ring.Int

/-! Inventory planning for Problem 15-11. The state is ending inventory.
Capping inventory by unpaid future demand shows why a finite table with
states 0 through total demand suffices even for unrestricted production. -/
namespace CLRS.DynamicProgramming.Inventory

open Resource

structure Inputs where
  demands : List ℕ
  regular : ℕ
  overtime : ℤ
  holding : ℕ → ℤ

structure Month where
  made : ℕ
  stock : ℕ
  deriving Repr, DecidableEq

def Inputs.demand (c : Inputs) (i : ℕ) := c.demands[i]?.getD 0

def Inputs.remaining (c : Inputs) (i : ℕ) := (c.demands.drop i).sum

def Inputs.total (c : Inputs) := c.demands.sum

def Inputs.expense (c : Inputs) (m : Month) : ℤ :=
  c.overtime * (↑(m.made - c.regular) : ℤ) + c.holding m.stock

inductive Plan (c : Inputs) : ℕ → List Month → ℕ → ℤ → Prop
  | start : Plan c 0 [] 0 0
  | month {i ms old new made paid} :
      old + made = c.demand i + new →
      Plan c i ms old paid →
      Plan c (i+1) (⟨made,new⟩ :: ms) new (paid + c.expense ⟨made,new⟩)

def Bounded (D : ℕ) (ms : List Month) := ∀ m ∈ ms, m.stock ≤ D

theorem Plan.bound {c : Inputs} {i ms j paid D}
    (h : Plan c i ms j paid) (hb : Bounded D ms) : j ≤ D := by
  cases h with
  | start => exact Nat.zero_le _
  | @month i ms old new made paid he hp => exact hb ⟨made,j⟩ List.mem_cons_self

theorem remaining_succ (c : Inputs) (i : ℕ) (hi : i < c.demands.length) :
    c.remaining i = c.demand i + c.remaining (i+1) := by
  have eq := congrArg List.sum (List.drop_eq_getElem_cons (l:=c.demands) hi)
  simpa only [Inputs.remaining, Inputs.demand, List.getElem?_eq_getElem hi, Option.getD_some, List.sum_cons] using eq

theorem remaining_bound (c : Inputs) (i : ℕ) : c.remaining i ≤ c.total := by
  unfold Inputs.remaining Inputs.total
  have eq := congrArg List.sum (List.take_append_drop i c.demands)
  rw [List.sum_append] at eq
  omega

/-- End-of-month inventory can be capped by the remaining demand. Each
monthly production amount and inventory level weakly decrease. -/
theorem cap_plan (c : Inputs) (overtime : 0 ≤ c.overtime) (holding : Monotone c.holding)
    {i ms j paid} (h : Plan c i ms j paid) (hi : i ≤ c.demands.length) :
    ∃ ms' paid', Plan c i ms' (min j (c.remaining i)) paid' ∧
      Bounded c.total ms' ∧ paid' ≤ paid := by
  induction h with
  | start => exact ⟨[],0,by simpa using Plan.start (c:=c),by simp [Bounded],le_rfl⟩
  | @month i ms old new made paid balance hp ih =>
    obtain ⟨ms',paid',hp',hb',hw⟩ := ih (by omega)
    rw [remaining_succ c i (by omega)] at hp'
    let R := c.remaining (i+1)
    let d := c.demand i
    let o := min old (d + R)
    let s := min new R
    let amount := d + s - o
    have ho : o ≤ d+s := by dsimp [o,s,d,R]; omega
    have ha : amount ≤ made := by dsimp [amount,o,s,d,R]; omega
    have hexp : c.expense ⟨amount,s⟩ ≤ c.expense ⟨made,new⟩ := by
      unfold Inputs.expense
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ overtime
        exact_mod_cast Nat.sub_le_sub_right ha c.regular
      · exact holding (Nat.min_le_left ..)
    refine ⟨⟨amount,s⟩::ms',paid'+c.expense ⟨amount,s⟩,
      Plan.month (by dsimp [amount]; omega) hp', ?_,add_le_add hw hexp⟩
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact (Nat.min_le_right ..).trans (remaining_bound c _)
    · exact hb' _ hm

def incoming (c : Inputs) (i : ℕ) (j : Fin (c.total+1)) :
    List (Month × Fin (c.total+1)) :=
  ((List.finRange (c.total+1)).filter (fun k : Fin (c.total+1) => k.val ≤ c.demand i + j.val)).map
    (fun k => (⟨c.demand i + j.val - k.val,j.val⟩,k))

theorem mem_incoming (c : Inputs) (i : ℕ) {j k : Fin (c.total+1)} {a : Month} :
    (a,k) ∈ incoming c i j ↔ a.stock = j.val ∧ k.val + a.made = c.demand i + j.val := by
  constructor
  · intro hm
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
    have hb' : b = k := congrArg Prod.snd he
    subst b
    have hfit : k.val ≤ c.demand i + j.val := of_decide_eq_true (List.mem_filter.mp hb).2
    have he' : ⟨c.demand i + j.val - k.val,j.val⟩ = a := congrArg Prod.fst he
    subst a
    exact ⟨rfl, by change k.val + (c.demand i + j.val - k.val) = _; omega⟩
  · rintro ⟨stock,eq⟩
    refine List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (by omega)⟩,?_⟩
    have m : (⟨c.demand i + j.val - k.val,j.val⟩ : Month) = a := by
      cases a with
      | mk made stock' =>
        change stock' = j.val at stock
        change k.val + made = c.demand i + j.val at eq
        cases stock
        have g : c.demand i + j.val - k.val = made := by omega
        rw [g]
    exact Prod.ext m rfl

def Inputs.problem (c : Inputs) : Problem (c.total+1) Month ℤ :=
  ⟨fun j => if j.val = 0 then some 0 else none,incoming c,
    fun _ _ a _ w => w - c.expense a⟩

theorem step_mono (c : Inputs) (i k a j) : Monotone (c.problem.step i k a j) :=
  fun _ _ hw => sub_le_sub_right hw _

theorem feasible_plan (c : Inputs) {i ms j w} (h : c.problem.Feasible i j ms w) :
    Plan c i ms j.val (-w) ∧ Bounded c.total ms := by
  induction h with
  | @init j w he =>
    have h' : (if j.val = 0 then some (0:ℤ) else none) = some w := he
    split at h'
    · rename_i h0
      have hw : w = 0 := by simpa [eq_comm] using h'
      subst w
      exact ⟨by simpa [h0] using Plan.start (c:=c),by simp [Bounded]⟩
    · contradiction
  | @extend i j k a as w he hf ih =>
    obtain ⟨hm,hk⟩ := (mem_incoming c i).mp he
    have ⟨plan,hb⟩ := ih
    cases a with
    | mk made stock =>
      change stock = j.val at hm
      subst stock
      refine ⟨?_,?_⟩
      · change Plan c (i+1) (⟨made,j.val⟩::as) j.val (-(w-c.expense ⟨made,j.val⟩))
        rw [neg_sub, sub_eq_add_neg, add_comm (c.expense _) (-w)]
        exact .month hk plan
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact Nat.le_of_lt_succ j.isLt
        · exact hb _ hm

theorem plan_feasible (c : Inputs) {i ms j paid} (h : Plan c i ms j paid)
    (hb : Bounded c.total ms) :
    c.problem.Feasible i ⟨j,Nat.lt_succ_of_le (h.bound hb)⟩ ms (-paid) := by
  induction h with
  | start => exact .init rfl
  | @month i ms old new made paid eq hp ih =>
    have hb' : Bounded c.total ms := fun m hm => hb m (List.mem_cons_of_mem _ hm)
    let j : Fin (c.total+1) := ⟨new, Nat.lt_succ_of_le (hb ⟨made,new⟩ List.mem_cons_self)⟩
    let k : Fin (c.total+1) := ⟨old, Nat.lt_succ_of_le (hp.bound hb')⟩
    have edge : (⟨made,new⟩,k) ∈ c.problem.preds i j :=
      (mem_incoming c i).mpr ⟨rfl,eq⟩
    rw [neg_add']
    exact .extend edge (ih hb')

theorem demand_only (c : Inputs) (i : ℕ) :
    ∃ ms paid, Plan c i ms 0 paid ∧ Bounded c.total ms := by
  induction i with
  | zero => exact ⟨[],0,.start,by simp [Bounded]⟩
  | succ i ih =>
    obtain ⟨ms,paid,plan,hb⟩ := ih
    refine ⟨⟨c.demand i,0⟩::ms,paid+c.expense ⟨c.demand i,0⟩,
      .month (by omega) plan,?_⟩
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact Nat.zero_le _
    · exact hb _ hm

def Inputs.optimize (c : Inputs) : Option (List Month × ℤ) :=
  (c.problem.row c.demands.length)[(0 : Fin (c.total+1))]

def Inputs.production (c : Inputs) : Option (List Month × ℤ) :=
  c.optimize.map fun w => (w.1.reverse,-w.2)

theorem optimal_production (c : Inputs) (overtime : 0 ≤ c.overtime)
    (holding : Monotone c.holding) :
    ∃ schedule paid, c.production = some (schedule.reverse,paid) ∧
      Plan c c.demands.length schedule 0 paid ∧ Bounded c.total schedule ∧
      ∀ ms j cost, Plan c c.demands.length ms j cost → paid ≤ cost := by
  obtain ⟨simple,base,hb,hs⟩ := demand_only c c.demands.length
  obtain ⟨solution,hsln,_⟩ := c.problem.row_complete (step_mono c) (plan_feasible c hb hs)
  have he : c.optimize = some solution := hsln
  have ⟨valid,hb⟩ := feasible_plan c (c.problem.row_sound hsln)
  refine ⟨solution.1,-solution.2,by simp [Inputs.production,he],valid,hb,?_⟩
  intro ms j cost h
  obtain ⟨ms',cost',plan,hbc,hcost⟩ := cap_plan c overtime holding h le_rfl
  have cap : min j (c.remaining c.demands.length) = 0 := by simp [Inputs.remaining]
  rw [cap] at plan
  obtain ⟨w,hw,hbest⟩ := c.problem.row_complete (step_mono c) (plan_feasible c plan hbc)
  have e : c.optimize = some w := hw
  rw [he] at e
  cases e
  omega

theorem polynomial_work (c : Inputs) : c.problem.work c.demands.length ≤
    c.total+1+c.demands.length*((c.total+1)*(c.total+2)) := by
  apply Problem.work_bound
  intro i hi j
  change (incoming c i j).length ≤ c.total+1
  unfold incoming
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem plan_length {c : Inputs} {i ms j paid} (h : Plan c i ms j paid) :
    ms.length = i := by
  induction h <;> simp_all

/-- Generating candidates also scans the entire previous row for each
new stock level, including entries rejected by the demand test. -/
def Inputs.totalWork (c : Inputs) :=
  c.problem.work c.demands.length + c.demands.length*(c.total+1)^2 + c.demands.length

theorem total_work_bound (c : Inputs) :
    c.totalWork ≤ c.total+1 + c.demands.length*((c.total+1)*(2*c.total+3)+1) := by
  have h := polynomial_work c
  unfold Inputs.totalWork
  rw [Nat.mul_add c.demands.length, show 2*c.total+3 = (c.total+2)+(c.total+1) by omega,
    Nat.mul_add (c.total+1), Nat.mul_add c.demands.length, pow_two]
  omega

theorem winning_witness_space (c : Inputs) :
    c.problem.witnessCells c.demands.length ≤ c.demands.length*(c.total+1) :=
  c.problem.witness_space _

end CLRS.DynamicProgramming.Inventory
