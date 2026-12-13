import Mathlib.Data.List.Basic

namespace CLRS.FibHeap.Cascade

def marks : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + marks bs

/-- Process the ancestors below the root, starting at the first node that
lost a child. Detached nodes become unmarked roots. -/
def cascade : List Bool → List Bool × ℕ
  | [] => ([],0)
  | false :: bs => (true :: bs,0)
  | true :: bs =>
    let (others,cuts) := cascade bs
    (false :: others,cuts+1)

theorem cascade_credit (path : List Bool) :
    (cascade path).2 + marks (cascade path).1 ≤ marks path + 1 := by
  induction path with
  | nil => decide
  | cons b path ih => cases b <;> simp [cascade,marks] <;> omega

theorem cascade_size (path : List Bool) : (cascade path).1.length = path.length := by
  induction path with
  | nil => rfl
  | cons b path ih => cases b <;> simp [cascade,ih]

/-- Initial child cut plus cascading cuts. Costs are scaled so one visit/cut
has unit cost after absorbing a fixed constant into the potential. -/
def step (doCut : Bool) (roots : ℕ) (path : List Bool) : ℕ × List Bool × ℕ :=
  if doCut then (roots + (cascade path).2 + 1, (cascade path).1, (cascade path).2 + 2)
  else (roots,path,1)

def potential (roots : ℕ) (path : List Bool) : ℕ := roots + 2 * marks path

theorem amortized_decrease (doCut : Bool) (roots : ℕ) (path : List Bool) :
    (step doCut roots path).2.2 +
      potential (step doCut roots path).1 (step doCut roots path).2.1 ≤
        potential roots path + 5 := by
  have h := cascade_credit path
  cases doCut <;> simp [step,potential] <;> omega

/-- The accounting is compositional even when separate decreases traverse
different paths, provided each event accounts for the unchanged marks. -/
inductive Decreases : ℕ → ℕ → ℕ → ℕ → Prop
  | nil : Decreases p p 0 0
  | cons (doCut : Bool) (roots otherMarks : ℕ) (path : List Bool)
      (tail : Decreases (potential (step doCut roots path).1 (step doCut roots path).2.1 + 2*otherMarks)
        final count actual) :
      Decreases (potential roots path + 2*otherMarks)
        final (count+1) (actual + (step doCut roots path).2.2)

theorem aggregate {p q n work : ℕ} (h : Decreases p q n work) :
    work + q ≤ p + 5*n := by
  induction h with
  | nil => omega
  | cons b roots other path tail ih =>
    have hstep := amortized_decrease b roots path
    omega

/-- A promoted child may retain its mark. Linking it as a child clears it,
so such a mark can only help pay for a later consolidate step. -/
theorem clear_root_mark (t m : ℕ) : t + 2*m ≤ t + 2*(m+1) := by omega

/-- The non-minimum branch of Pisano deletion must reset one parent pointer
for every promoted child. Its amortized charge is linear in that degree. -/
theorem pisano_charge (roots degree c oldMarks newMarks : ℕ)
    (fr : 1 ≤ roots + c + 1 + degree)
    (hm : newMarks + c ≤ oldMarks + 1) :
    (degree + c + 3) + ((roots+c+1+degree-1) + 2*newMarks) ≤
      roots + 2*oldMarks + 2*degree + 5 := by omega

end CLRS.FibHeap.Cascade
