import SpanningTrees.Bottleneck
import Mathlib.Data.Nat.Log

namespace CLRS.SpanningTrees.Problems

/-- Contract the components obtained from the low-weight edges. The
remaining edges carry their original weight. -/
def thresholdContract (n : ℕ) (low high : List Edge) : ℕ × List Edge :=
  let classes := components n low
  let vertices := classes.toList.eraseDups
  (vertices.length,high.filterMap fun e =>
    let p := vertices.idxOf (label classes e.src)
    let q := vertices.idxOf (label classes e.dst)
    if p = q then none else some ⟨p,q,e.weight⟩)

/-- Reference for the median-and-contraction algorithm. A three-way split
handles repeated weights. Sorted selection and array-label component
discovery are used here; the linear recurrence applies to modeled
linear-time median, component, and contraction primitives. -/
def bottleneckMedian : ℕ → ℕ → List Edge → Option ℤ
  | 0, _, _ => none
  | k+1, n, es =>
    match (es.mergeSort fun a b => a.weight ≤ b.weight)[es.length/2]? with
    | none => none
    | some med =>
      let low := es.filter fun e => e.weight < med.weight
      let middle := es.filter fun e => e.weight ≤ med.weight
      if connected n low then bottleneckMedian k n low
      else if connected n middle then some med.weight
      else
        let high := es.filter fun e => med.weight < e.weight
        let (r,rest) := thresholdContract n middle high
        bottleneckMedian k r rest

def medianExample : Option ℤ :=
  bottleneckMedian 3 3 triangle

/-- If median processing costs at most c per edge, any halving recursion
costs at most twice that linear charge. -/
inductive Halving (c : ℕ) : ℕ → ℕ → Prop
  | done : Halving c 0 0
  | step {n m work localWork : ℕ} : m ≤ n / 2 → localWork ≤ c*n → Halving c m work →
      Halving c n (localWork+work)

theorem halving_linear {c n w : ℕ} (h : Halving c n w) : w ≤ 2*c*n := by
  induction h with
  | done => omega
  | @step n m work localWork half cost tail ih =>
    have two : m*2 ≤ n := by omega
    have bill := Nat.mul_le_mul_left c two
    rw [← Nat.mul_assoc,Nat.mul_comm (c*m) 2] at bill
    rw [Nat.mul_assoc] at ih
    rw [Nat.mul_assoc,Nat.two_mul]
    omega

end CLRS.SpanningTrees.Problems
