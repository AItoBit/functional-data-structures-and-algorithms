import LinearProgramming.Modeling

open Matrix
namespace CLRS.LinearProgramming.Networks

variable {V E C K : Type} [Fintype V] [Fintype E] [Fintype C] [DecidableEq V]
  [DecidableEq E] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def differenceConstraints (weight : V → V → K) (edge : V → V → Prop) (d : V → K) :=
  ∀ u v, edge u v → d v - d u ≤ weight u v

inductive Walk (weight : V → V → K) (edge : V → V → Prop) (s : V) : V → K → Prop
  | start : Walk weight edge s s 0
  | step {u v w} : Walk weight edge s u w → edge u v → Walk weight edge s v (w + weight u v)

theorem shortest_path_bound {weight : V → V → K} {edge : V → V → Prop} {d : V → K}
    (h : differenceConstraints weight edge d) {s t : V} {w : K} (path : Walk weight edge s t w) :
    d t - d s ≤ w := by
  induction path with
  | start => simp
  | @step u v w path e ih => linarith [h u v e]

theorem shortest_path_optimum {weight : V → V → K} {edge : V → V → Prop} {d : V → K}
    (h : differenceConstraints weight edge d) {s t : V} {w : K}
    (path : Walk weight edge s t w) (tight : d t - d s = w) :
    ∀ z, differenceConstraints weight edge z → z t-z s ≤ d t-d s := by
  intro z hz
  rw [tight]
  exact shortest_path_bound hz path

def incidence (src dst : E → V) : Matrix V E K :=
  fun i e => (if src e = i then 1 else 0) - (if dst e = i then 1 else 0)

def flowProgram (src dst : E → V) (cap : E → K) (demand : V → K) (cost : E → K) :
    Program (E ⊕ (V ⊕ V)) E K :=
  ⟨fun i e => Sum.elim (fun j => (1 : Matrix E E K) j e)
    (Sum.elim (fun v => incidence src dst v e) (fun v => -incidence src dst v e)) i,
    Sum.elim cap (Sum.elim demand (-demand)), -cost⟩

theorem flow_program_feasible (src dst : E → V) (cap : E → K) (demand : V → K)
    (cost x : E → K) : (flowProgram src dst cap demand cost).Feasible x ↔
    0 ≤ x ∧ x ≤ cap ∧ incidence src dst *ᵥ x = demand := by
  have capRow (e : E) :
      ((flowProgram src dst cap demand cost).A *ᵥ x) (Sum.inl e) = x e :=
    congrFun (one_mulVec x) e
  have positiveRow (v : V) :
      ((flowProgram src dst cap demand cost).A *ᵥ x) (Sum.inr (Sum.inl v)) =
      (incidence src dst *ᵥ x) v := rfl
  have negativeRow (v : V) :
      ((flowProgram src dst cap demand cost).A *ᵥ x) (Sum.inr (Sum.inr v)) =
      -(incidence src dst *ᵥ x) v := congrFun (neg_mulVec x (incidence src dst)) v
  constructor
  · intro h
    refine ⟨h.1,fun e => capRow e ▸ h.2 (Sum.inl e),funext fun v => le_antisymm ?_ ?_⟩
    · exact positiveRow v ▸ h.2 (Sum.inr (Sum.inl v))
    · exact neg_le_neg_iff.mp (negativeRow v ▸ h.2 (Sum.inr (Sum.inr v)))
  · rintro ⟨nonneg,capBound,bal⟩
    refine ⟨nonneg,?_⟩
    intro i
    rcases i with e | v | v
    · exact (capRow e).symm ▸ capBound e
    · rw [positiveRow,bal]
      exact le_rfl
    · rw [negativeRow,bal]
      exact le_rfl

theorem zero_circulation_unique (cost x : E → K) (hp : ∀ e, 0 < cost e) (hx : 0 ≤ x)
    (h : cost ⬝ᵥ x ≤ 0) : x = 0 := by
  funext e
  have bound := Finset.single_le_sum (f := fun i => cost i*x i)
    (fun i _ => mul_nonneg (hp i).le (hx i)) (Finset.mem_univ e)
  change cost e*x e ≤ cost ⬝ᵥ x at bound
  exact (mul_eq_zero.mp (le_antisymm (bound.trans h) (mul_nonneg (hp e).le (hx e)))).resolve_left
    (hp e).ne'

end CLRS.LinearProgramming.Networks
