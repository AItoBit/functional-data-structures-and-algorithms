import ShortestPaths.Properties
import Mathlib.Data.Nat.Log

namespace CLRS.ShortestPaths.Gabow

open Bellman Properties

def exposed (w hidden : ℕ) : ℕ := w / 2^hidden

theorem next_bit (w hidden : ℕ) :
    exposed w hidden = 2*exposed w (hidden+1) + exposed w hidden % 2 := by
  have e := Nat.mod_add_div (exposed w hidden) 2
  have step : exposed w hidden / 2 = exposed w (hidden+1) := by
    unfold exposed
    rw [Nat.div_div_eq_div_mul,Nat.pow_succ]
  rw [step] at e
  omega

def reweight (p : Fin n → ℤ) (e : Arc n) : Arc n :=
  {e with weight := e.weight + p e.src - p e.dst}

theorem reweight_walk (p : Fin n → ℤ) {es : List (Arc n)} {s v : Fin n}
    {c : ℤ} {k : ℕ} (h : Walk es s v c k) :
    Walk (es.map (reweight p)) s v (c+p s-p v) k := by
  induction h with
  | zero => simpa using Walk.zero (es:=es.map (reweight p)) (s:=s)
  | @step e c k em h ih =>
    have q := Walk.step (e:=reweight p e) (List.mem_map.mpr ⟨e,em,rfl⟩) ih
    have eq : c+p s-p e.src + (reweight p e).weight =
        c+e.weight+p s-p e.dst := by simp [reweight]; omega
    exact eq ▸ q

theorem reweight_involutive (p : Fin n → ℤ) (e : Arc n) :
    reweight (fun v => -p v) (reweight p e) = e := by
  cases e
  simp [reweight]
  omega

theorem reweight_iff (p : Fin n → ℤ) {es : List (Arc n)} {s v : Fin n}
    {c : ℤ} {k : ℕ} :
    Walk (es.map (reweight p)) s v (c+p s-p v) k ↔ Walk es s v c k := by
  refine ⟨fun h => ?_, reweight_walk p⟩
  have q := reweight_walk (fun v => -p v) h
  have eq : c+p s-p v + -p s - -p v = c := by omega
  have ls : (es.map (reweight p)).map (reweight fun v => -p v) = es := by
    simp [List.map_map,Function.comp_def,reweight_involutive]
  rw [ls,eq] at q
  exact q

theorem reweight_shortest (p : Fin n → ℤ) {es : List (Arc n)} {s v : Fin n} {c : ℤ} :
    Shortest es s v c ↔ Shortest (es.map (reweight p)) s v (c+p s-p v) := by
  constructor
  · intro h
    obtain ⟨k,path⟩ := h.1
    refine ⟨⟨k,reweight_walk p path⟩,?_⟩
    intro w k r
    have eq : w = (w-p s+p v)+p s-p v := by omega
    rw [eq] at r
    have b := h.2 _ _ ((reweight_iff p).mp r)
    omega
  · intro h
    obtain ⟨k,path⟩ := h.1
    refine ⟨⟨k,(reweight_iff p).mp path⟩,?_⟩
    intro w k r
    have b := h.2 _ _ (reweight_walk p r)
    omega

structure BitArc (n : ℕ) where
  old : Arc n
  bit : Bool

def liftEdge (e : BitArc n) : Arc n :=
  {e.old with weight := 2*e.old.weight + (if e.bit then 1 else 0)}

def liftStage (xs : List (BitArc n)) (p : Fin n → ℤ) : List (Arc n) :=
  xs.map ((reweight fun v => 2*p v) ∘ liftEdge)

theorem lifted_nonnegative (xs : List (BitArc n)) (p : Fin n → ℤ)
    (feasible : ∀ a ∈ xs, p a.old.dst ≤ p a.old.src + a.old.weight) :
    ∀ e ∈ liftStage xs p, 0 ≤ e.weight := by
  intro e mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  have bound := feasible x hx
  cases h : x.bit <;> simp [Function.comp_def,reweight,liftEdge,h] <;> omega

/-- Executable reference for one refinement stage. Use the earlier
potential to make the lifted arc weights nonnegative, solve on those
weights, then restore the original scale. -/
def refineStage (xs : List (BitArc n)) (p : Fin n → ℤ) (s : Fin n) : Labels n :=
  let d := (Bellman.run (liftStage xs p) s).1
  fun v => (d v).map fun w => w-2*p s+2*p v

theorem nonnegative_walk {es : List (Arc n)} (nn : ∀ e ∈ es, 0 ≤ e.weight)
    {s v : Fin n} {c : ℤ} {k : ℕ} (h : Walk es s v c k) : 0 ≤ c := by
  induction h with
  | zero => decide
  | step mem path ih =>
    have e := nn _ mem
    omega

theorem refineStage_correct (xs : List (BitArc n)) (p : Fin n → ℤ) (s v : Fin n)
    (feasible : ∀ a ∈ xs, p a.old.dst ≤ p a.old.src + a.old.weight) :
    (∀ c, refineStage xs p s v = some c → Shortest (xs.map liftEdge) s v c) ∧
    (refineStage xs p s v = none ↔ Unreachable (xs.map liftEdge) s v) := by
  have nn : NoNegative (liftStage xs p) s :=
    fun _ _ _ _ path => nonnegative_walk (lifted_nonnegative xs p feasible) path
  have ok := (success_iff _ _).mpr nn
  obtain ⟨dist,missing⟩ := success_exact (liftStage xs p) s v ok
  have graph : liftStage xs p = (xs.map liftEdge).map (reweight fun x => 2*p x) := by
    simp [liftStage,List.map_map]
  refine ⟨?_,?_⟩
  · intro c result
    change ((Bellman.run (liftStage xs p) s).1 v).map
      (fun w : ℤ => w-2*p s+2*p v) = some c at result
    cases eq : (Bellman.run (liftStage xs p) s).1 v with
    | none => simp [eq] at result
    | some w =>
      try rw [eq] at result
      change some (w-2*p s+2*p v) = some c at result
      have arithmetic := Option.some.inj result
      have cert : Shortest (liftStage xs p) s v w := dist w eq
      rw [graph] at cert
      have e : w = c+2*p s-2*p v := by omega
      rw [e] at cert
      exact (reweight_shortest (fun x => 2*p x)).mpr cert
  · have no : refineStage xs p s v = none ↔ (Bellman.run (liftStage xs p) s).1 v = none := by
      unfold refineStage
      cases (Bellman.run (liftStage xs p) s).1 v <;> simp
    rw [no,missing,graph]
    constructor
    · intro absent c k path
      exact absent ⟨_,k,reweight_walk (fun x => 2*p x) path⟩
    · rintro notReach ⟨w,k,path⟩
      have eq : w = (w-2*p s+2*p v)+2*p s-2*p v := by omega
      rw [eq] at path
      exact notReach _ k ((reweight_iff (fun x => 2*p x)).mp path)

theorem lifted_distance_bounds {old new : ℤ} {k : ℕ} {bitTotal : ℤ}
    (weight : new = 2*old+bitTotal) (bits : 0 ≤ bitTotal ∧ bitTotal ≤ k) :
    2*old ≤ new ∧ new ≤ 2*old+k := by omega

theorem stage_count_budget (m w : ℕ) :
    Nat.clog 2 (w+1) * m ≤ (Nat.log 2 (w+1)+1)*m := by
  apply Nat.mul_le_mul_right
  apply (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp
  exact (Nat.lt_pow_succ_log_self (by decide) _).le

end CLRS.ShortestPaths.Gabow
