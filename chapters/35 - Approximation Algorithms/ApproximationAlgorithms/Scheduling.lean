import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Ring.Unbundled.Rat

open scoped BigOperators
namespace CLRS.ApproximationAlgorithms.Scheduling

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {m : ℕ}

abbrev Machine (m : ℕ) := Fin (m+1)
abbrev Loads (m : ℕ) (R : Type) := Vector R (m+1)

def atLoad (loads : Loads m R) (i : Machine m) : R :=
  loads[i.val]'i.isLt

def leastFrom (f : Machine m → R) : Machine m → List (Machine m) → Machine m
  | best, [] => best
  | best, a::as => leastFrom f (if f best ≤ f a then best else a) as

theorem leastFrom_le (f : Machine m → R) (best : Machine m) (l : List (Machine m)) :
    f (leastFrom f best l) ≤ f best ∧ ∀ a ∈ l, f (leastFrom f best l) ≤ f a := by
  induction l generalizing best with
  | nil => simp [leastFrom]
  | cons a as ih =>
    rw [leastFrom]
    split
    · rename_i h
      exact ⟨(ih best).1,fun j hj => (List.mem_cons.mp hj).elim
        (fun e => e.symm ▸ (ih best).1.trans h) ((ih best).2 j)⟩
    · rename_i h
      exact ⟨(ih a).1.trans (le_of_not_ge h),fun j hj => (List.mem_cons.mp hj).elim
        (fun e => e.symm ▸ (ih a).1) ((ih a).2 j)⟩

def least (f : Machine m → R) : Machine m :=
  leastFrom f 0 (List.finRange (m+1))

theorem least_le (f : Machine m → R) (i : Machine m) : f (least f) ≤ f i :=
  (leastFrom_le f 0 _).2 i (by simp)

def addJob (loads : Loads m R) (i : Machine m) (p : R) : Loads m R :=
  loads.set i.val (atLoad loads i+p) i.isLt

theorem atLoad_addJob (loads : Loads m R) (i j : Machine m) (p : R) :
    atLoad (addJob loads i p) j = atLoad loads j + if j=i then p else 0 := by
  by_cases h : j=i
  · subst j
    simp [atLoad,addJob]
  · have ne : i.val ≠ j.val := fun e => h (Fin.ext e.symm)
    simp [atLoad,addJob,h,ne]

theorem total_addJob (loads : Loads m R) (i : Machine m) (p : R) :
    (∑ j, atLoad (addJob loads i p) j) = (∑ j, atLoad loads j)+p := by
  simp_rw [atLoad_addJob,Finset.sum_add_distrib]
  simp

structure Placement (m : ℕ) (R : Type) where
  machine : Machine m
  start : R
  duration : R
  deriving Repr

def Placement.finish (a : Placement m R) : R := a.start+a.duration

def scheduleFrom (loads : Loads m R) : List R → List (Placement m R) × Loads m R
  | [] => ([],loads)
  | p::ps =>
    let i := least (atLoad loads)
    let start := atLoad loads i
    let tail := scheduleFrom (addJob loads i p) ps
    (⟨i,start,p⟩::tail.1,tail.2)

def schedule (m : ℕ) (jobs : List R) : List (Placement m R) × Loads m R :=
  scheduleFrom (Vector.replicate (m+1) 0) jobs

def makespan (loads : Loads m R) : R :=
  atLoad loads (least (fun i => -atLoad loads i))

theorem load_le_makespan (loads : Loads m R) (i : Machine m) :
    atLoad loads i ≤ makespan loads :=
  neg_le_neg_iff.mp (least_le (fun i => -atLoad loads i) i)

def MachineOrder (a b : Placement m R) : Prop :=
  a.machine = b.machine → a.finish ≤ b.start

theorem scheduleFrom_correct (loads : Loads m R) (jobs : List R)
    (nonneg : ∀ p ∈ jobs, 0 ≤ p) :
    (scheduleFrom loads jobs).1.map Placement.duration = jobs ∧
    (scheduleFrom loads jobs).1.Pairwise MachineOrder ∧
    (∀ a ∈ (scheduleFrom loads jobs).1, atLoad loads a.machine ≤ a.start ∧
      a.finish ≤ atLoad (scheduleFrom loads jobs).2 a.machine) ∧
    (∀ i, atLoad loads i ≤ atLoad (scheduleFrom loads jobs).2 i) := by
  induction jobs generalizing loads with
  | nil => simp [scheduleFrom]
  | cons p ps ih =>
    let i := least (atLoad loads)
    let next := addJob loads i p
    have hp := nonneg p List.mem_cons_self
    have rest := ih next (fun a ha => nonneg a (List.mem_cons_of_mem _ ha))
    have monotone (j : Machine m) : atLoad loads j ≤ atLoad next j := by
      rw [atLoad_addJob]
      by_cases h : j=i <;> simp [h,hp]
    have at_i : atLoad next i = atLoad loads i+p := by simp [next,atLoad_addJob]
    rw [scheduleFrom]
    change (⟨i,atLoad loads i,p⟩ :: (scheduleFrom next ps).1).map Placement.duration = p::ps ∧
      (⟨i,atLoad loads i,p⟩ :: (scheduleFrom next ps).1).Pairwise MachineOrder ∧
      (∀ a ∈ ⟨i,atLoad loads i,p⟩ :: (scheduleFrom next ps).1,
        atLoad loads a.machine ≤ a.start ∧ a.finish ≤ atLoad (scheduleFrom next ps).2 a.machine) ∧
      (∀ j, atLoad loads j ≤ atLoad (scheduleFrom next ps).2 j)
    refine ⟨by simp [rest.1],List.pairwise_cons.mpr ⟨?_,rest.2.1⟩,?_,?_⟩
    · intro a ha e
      change i = a.machine at e
      change atLoad loads i+p ≤ a.start
      rw [← at_i,e]
      exact (rest.2.2.1 a ha).1
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨le_rfl,by rw [Placement.finish,← at_i]; exact rest.2.2.2 i⟩
      · exact ⟨(monotone _).trans (rest.2.2.1 a ha).1,(rest.2.2.1 a ha).2⟩
    · intro j
      exact (monotone j).trans (rest.2.2.2 j)

theorem finalLoad_source (loads : Loads m R) (jobs : List R) (i : Machine m) :
    atLoad (scheduleFrom loads jobs).2 i = atLoad loads i ∨
    ∃ a ∈ (scheduleFrom loads jobs).1, a.machine=i ∧
      a.finish=atLoad (scheduleFrom loads jobs).2 i := by
  induction jobs generalizing loads with
  | nil => exact Or.inl rfl
  | cons p ps ih =>
    let j := least (atLoad loads)
    let next := addJob loads j p
    rw [scheduleFrom]
    change atLoad (scheduleFrom next ps).2 i = atLoad loads i ∨
      ∃ a ∈ ⟨j,atLoad loads j,p⟩ :: (scheduleFrom next ps).1, a.machine=i ∧
        a.finish=atLoad (scheduleFrom next ps).2 i
    rcases ih next with e | ⟨a,ha,am,af⟩
    · by_cases eq : i=j
      · subst i
        refine Or.inr ⟨⟨j,atLoad loads j,p⟩,List.mem_cons_self,rfl,?_⟩
        simp [e,next,Placement.finish,atLoad_addJob]
      · exact Or.inl (by simp [e,next,atLoad_addJob,eq])
    · exact Or.inr ⟨a,List.mem_cons_of_mem _ ha,am,af⟩

theorem load_initial (i : Machine m) :
    atLoad (Vector.replicate (m+1) (0 : R)) i = 0 := by simp [atLoad]

theorem makespan_is_completion (m : ℕ) (jobs : List R) :
    makespan (schedule m jobs).2 = 0 ∨
    ∃ a ∈ (schedule m jobs).1, a.finish=makespan (schedule m jobs).2 := by
  let i := least fun i => -atLoad (schedule m jobs).2 i
  rcases finalLoad_source (Vector.replicate (m+1) 0) jobs i with eq | ⟨a,ha,_,ea⟩
  · exact Or.inl (eq.trans (load_initial i))
  · exact Or.inr ⟨a,ha,ea⟩

/-- Timed schedules listed in processing order on each machine. The list
    may use any interleaving between different machines. -/
def Feasible (placements : List (Placement m R)) (horizon : R) (jobs : List R) : Prop :=
  (placements.map Placement.duration).Perm jobs ∧
  placements.Pairwise MachineOrder ∧
  (∀ a ∈ placements, 0 ≤ a.start ∧ a.finish ≤ horizon) ∧ 0 ≤ horizon

theorem schedule_feasible (m : ℕ) (jobs : List R) (nonneg : ∀ p ∈ jobs, 0 ≤ p) :
    Feasible (schedule m jobs).1 (makespan (schedule m jobs).2) jobs := by
  obtain ⟨eq,ord,times,increasing⟩ := scheduleFrom_correct
    (Vector.replicate (m+1) 0) jobs nonneg
  exact ⟨by simpa [schedule,eq],ord,fun a ha =>
    ⟨(load_initial _).symm.le.trans (times a ha).1,
      (times a ha).2.trans (load_le_makespan _ _)⟩,
    ((load_initial (0 : Machine m)).symm.le.trans (increasing 0)).trans
      (load_le_makespan _ 0)⟩

theorem max_job_lower {placements : List (Placement m R)} {bound : R} {jobs : List R}
    (valid : Feasible placements bound jobs) {p : R} (hp : p ∈ jobs) : p ≤ bound := by
  obtain ⟨a,ha,eq⟩ := List.mem_map.mp (valid.1.mem_iff.mpr hp)
  have time := valid.2.2.1 a ha
  rw [← eq]
  exact (le_add_of_nonneg_left time.1).trans time.2

def machineWork (machine : Machine m) (placements : List (Placement m R)) : R :=
  (placements.map fun a => if a.machine=machine then a.duration else 0).sum

theorem machineWork_bound (machine : Machine m) (ps : List (Placement m R)) {l r : R}
    (lr : l ≤ r) (order : ps.Pairwise MachineOrder)
    (fits : ∀ a ∈ ps, a.machine=machine → l ≤ a.start ∧ a.finish ≤ r) :
    machineWork machine ps ≤ r-l := by
  induction ps generalizing l with
  | nil => simpa [machineWork] using sub_nonneg.mpr lr
  | cons a as ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp order
    by_cases h : a.machine=machine
    · obtain ⟨astart,afin⟩ := fits a List.mem_cons_self h
      have step := ih afin tail (fun b hb eq =>
        ⟨head b hb (h.trans eq.symm),(fits b (List.mem_cons_of_mem _ hb) eq).2⟩)
      change a.start+a.duration ≤ r at afin
      change machineWork machine as ≤ r-(a.start+a.duration) at step
      simp only [machineWork,List.map_cons,List.sum_cons,if_pos h] at step ⊢
      linarith
    · have step := ih lr tail (fun b hb => fits b (List.mem_cons_of_mem _ hb))
      simpa [machineWork,h] using step

theorem sum_machineWork (ps : List (Placement m R)) :
    (∑ i, machineWork i ps) = (ps.map Placement.duration).sum := by
  induction ps with
  | nil => simp [machineWork]
  | cons a as ih =>
    simp only [machineWork,List.map_cons,List.sum_cons] at ih ⊢
    rw [Finset.sum_add_distrib,ih]
    simp

theorem average_lower {placements : List (Placement m R)} {bound : R} {jobs : List R}
    (valid : Feasible placements bound jobs) : jobs.sum ≤ (m+1 : R)*bound := by
  rw [← valid.1.sum_eq,← sum_machineWork]
  have total : (∑ _ : Machine m, bound) = (m+1 : R)*bound := by
    simp [Finset.sum_const,nsmul_eq_mul]
  rw [← total]
  exact Finset.sum_le_sum (s := Finset.univ) (fun i _ => by
      simpa using machineWork_bound i placements valid.2.2.2 valid.2.1
        (fun a ha _ => valid.2.2.1 a ha))

theorem minimum_average (loads : Loads m R) :
    (m+1 : R)*atLoad loads (least (atLoad loads)) ≤ ∑ j, atLoad loads j := by
  simpa [Fintype.card_fin] using Finset.sum_le_sum
    (s := Finset.univ) (fun j _ => least_le (atLoad loads) j)

theorem loaded_bound (jobs : List R) (loads : Loads m R) (cap : R)
    (nonneg : ∀ p ∈ jobs, 0 ≤ p) (each : ∀ p ∈ jobs, p ≤ cap)
    (initial : ∀ i, (m+1 : R)*atLoad loads i ≤ (∑ j, atLoad loads j)+(m : R)*cap) :
    ∀ i, (m+1 : R)*atLoad (scheduleFrom loads jobs).2 i ≤
      (∑ j, atLoad loads j)+jobs.sum+(m : R)*cap := by
  induction jobs generalizing loads with
  | nil => simpa [scheduleFrom] using initial
  | cons p ps ih =>
    let j := least (atLoad loads)
    let next := addJob loads j p
    have hp := nonneg p List.mem_cons_self
    have cp := each p List.mem_cons_self
    have total : (∑ k, atLoad next k) = (∑ k, atLoad loads k)+p := total_addJob loads j p
    have localBound (k : Machine m) :
        (m+1 : R)*atLoad next k ≤ (∑ j, atLoad next j)+(m : R)*cap := by
      have updated := atLoad_addJob loads j k p
      change atLoad next k = _ at updated
      rw [updated,total]
      by_cases eq : k=j
      · subst k
        rw [if_pos rfl,mul_add,add_mul (m : R),one_mul]
        have base := minimum_average loads
        have dt := mul_le_mul_of_nonneg_left cp (by positivity : 0 ≤ (m : R))
        linarith
      · rw [if_neg eq,add_zero]
        exact (initial k).trans (by linarith)
    intro i
    have answer := ih next (fun a ha => nonneg a (List.mem_cons_of_mem _ ha))
      (fun a ha => each a (List.mem_cons_of_mem _ ha)) localBound i
    rw [total] at answer
    simpa [scheduleFrom,next,j,List.sum_cons,add_assoc] using answer

/-- Graham's bound, stronger than the chapter's requested factor two:
    for m+1 machines the factor is 2−1/(m+1). -/
theorem listScheduling_sharp (m : ℕ) (jobs : List R) (nonneg : ∀ p ∈ jobs, 0 ≤ p)
    {optimal : List (Placement m R)} {cap : R} (valid : Feasible optimal cap jobs) :
    (m+1 : R)*makespan (schedule m jobs).2 ≤ ((m+1 : R)+m)*cap := by
  have bound := loaded_bound jobs (Vector.replicate (m+1) 0) cap nonneg
    (fun p hp => max_job_lower valid hp) (by
      intro i
      simpa [load_initial] using mul_nonneg (by positivity : 0 ≤ (m : R)) valid.2.2.2)
  have h := bound (least fun i => -atLoad (schedule m jobs).2 i)
  have total := average_lower valid
  simp only [load_initial,Finset.sum_const_zero,zero_add] at h
  change (m+1 : R)*makespan (schedule m jobs).2 ≤ _ at h
  exact h.trans (by rw [add_mul]; exact add_le_add_right total _)

theorem listScheduling_two (m : ℕ) (jobs : List R) (nonneg : ∀ p ∈ jobs, 0 ≤ p)
    {optimal : List (Placement m R)} {cap : R} (valid : Feasible optimal cap jobs) :
    makespan (schedule m jobs).2 ≤ 2*cap := by
  have b := listScheduling_sharp m jobs nonneg valid
  have pos : (0 : R) < m+1 := by positivity
  apply (mul_le_mul_left pos).mp
  calc
    _ ≤ ((m+1 : R)+m)*cap := b
    _ ≤ (m+1 : R)*(2*cap) := by
      have dif := valid.2.2.2
      nlinarith

theorem listScheduling_average_additive (m : ℕ) (jobs : List R) (cap : R)
    (nonneg : ∀ p ∈ jobs, 0 ≤ p) (each : ∀ p ∈ jobs, p ≤ cap) (cap_nonneg : 0 ≤ cap) :
    makespan (schedule m jobs).2 ≤ jobs.sum/(m+1 : R)+cap := by
  have bound := loaded_bound jobs (Vector.replicate (m+1) 0) cap nonneg each (by
    intro i
    simpa [load_initial] using mul_nonneg (by positivity : 0 ≤ (m : R)) cap_nonneg)
  have h := bound (least fun i => -atLoad (schedule m jobs).2 i)
  simp only [load_initial,Finset.sum_const_zero,zero_add] at h
  change (m+1 : R)*makespan (schedule m jobs).2 ≤ _ at h
  have pos : (0 : R) < m+1 := by positivity
  apply (mul_le_mul_left pos).mp
  calc
    _ ≤ jobs.sum+(m : R)*cap := h
    _ ≤ (m+1 : R)*(jobs.sum/(m+1 : R)+cap) := by
      rw [mul_add,mul_comm (m+1 : R) (jobs.sum/(m+1 : R)),div_mul_cancel₀ _ pos.ne',add_mul]
      nlinarith

/-- A direct machine scan does one load comparison per listed machine per job. -/
def loadComparisonCount (m : ℕ) (jobs : List R) : ℕ :=
  jobs.length * (List.finRange (m+1)).length

theorem loadComparisonCount_eq (m : ℕ) (jobs : List R) :
    loadComparisonCount m jobs = jobs.length*(m+1) := by simp [loadComparisonCount]

theorem listScheduling_factor (m : ℕ) (jobs : List R) (nonneg : ∀ p ∈ jobs, 0 ≤ p)
    {optimal : List (Placement m R)} {cap : R} (valid : Feasible optimal cap jobs) :
    makespan (schedule m jobs).2 ≤ (2 - 1/(m+1 : R))*cap := by
  have pos : (0 : R) < m+1 := by positivity
  apply (mul_le_mul_left pos).mp
  calc
    _ ≤ ((m+1 : R)+m)*cap := listScheduling_sharp m jobs nonneg valid
    _ = _ := by
      have e : (m+1 : R)*(2-1/(m+1 : R)) = (m+1 : R)+m := by
        field_simp [pos.ne']
        <;> ring
      rw [← mul_assoc,e]

/-- Instrumented version of the machine scan. -/
def leastFromCounted (f : Machine m → R) :
    Machine m → List (Machine m) → Machine m × ℕ
  | best, [] => (best,0)
  | best, a::as =>
    let step := leastFromCounted f (if f best ≤ f a then best else a) as
    (step.1,step.2+1)

theorem leastFromCounted_eq (f : Machine m → R) (best : Machine m) (l : List (Machine m)) :
    leastFromCounted f best l = (leastFrom f best l,l.length) := by
  induction l generalizing best with
  | nil => rfl
  | cons a as ih => simp [leastFromCounted,leastFrom,ih]

def scheduleCounted (loads : Loads m R) :
    List R → (List (Placement m R) × Loads m R) × ℕ
  | [] => (([],loads),0)
  | p::ps =>
    let choice := leastFromCounted (atLoad loads) 0 (List.finRange (m+1))
    let start := atLoad loads choice.1
    let tail := scheduleCounted (addJob loads choice.1 p) ps
    ((⟨choice.1,start,p⟩ :: tail.1.1,tail.1.2),choice.2+tail.2)

theorem scheduleCounted_eq (loads : Loads m R) (jobs : List R) :
    scheduleCounted loads jobs = (scheduleFrom loads jobs,jobs.length*(m+1)) := by
  induction jobs generalizing loads with
  | nil => simp [scheduleCounted,scheduleFrom]
  | cons p ps ih =>
    simp [scheduleCounted,scheduleFrom,leastFromCounted_eq,least,ih,Nat.add_mul,Nat.add_comm]

/-- info: 12 -/
#guard_msgs in
#eval makespan (schedule 1 ([2,12,4,5] : List ℚ)).2

end CLRS.ApproximationAlgorithms.Scheduling
