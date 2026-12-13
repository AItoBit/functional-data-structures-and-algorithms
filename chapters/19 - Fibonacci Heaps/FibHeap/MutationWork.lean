import FibHeap.Cascade
import FibHeap.DegreeBridge
import FibHeap.CoreConsolidate
import Mathlib.Data.Nat.Log

namespace CLRS.FibHeap.MutationWork

/-- Each child has its own explicit parent field. A pointer write may change
one field at any position and may set it to any value. -/
inductive PointerWrite : List (Option ℕ) → List (Option ℕ) → Prop
  | here (old new : Option ℕ) (rest : List (Option ℕ)) :
      PointerWrite (old::rest) (new::rest)
  | later (v : Option ℕ) : PointerWrite before after →
      PointerWrite (v::before) (v::after)

inductive PointerTrace : List (Option ℕ) → List (Option ℕ) → ℕ → Prop
  | done : PointerTrace cells cells 0
  | step : PointerWrite before middle → PointerTrace middle after n →
      PointerTrace before after (n+1)

def occupied : List (Option ℕ) → ℕ
  | [] => 0
  | p :: ps => (if p.isSome then 1 else 0) + occupied ps

theorem PointerWrite.pending {a b : List (Option ℕ)} (h : PointerWrite a b) :
    occupied a ≤ occupied b + 1 := by
  induction h with
  | here old new rest => cases old <;> cases new <;> simp [occupied] <;> omega
  | later v _ ih => simp only [occupied]; omega

theorem PointerTrace.pending {a b : List (Option ℕ)} {n : ℕ} (h : PointerTrace a b n) :
    occupied a ≤ occupied b + n := by
  induction h with
  | done => omega
  | step write _ ih => have zero := write.pending; omega

theorem PointerTrace.prefix (v : Option ℕ) {a b : List (Option ℕ)} {n : ℕ}
    (h : PointerTrace a b n) : PointerTrace (v::a) (v::b) n := by
  induction h with
  | done => exact .done
  | step write trace ih => exact .step (.later v write) ih

@[simp] theorem occupied_replicate_nil (n : ℕ) :
    occupied (List.replicate n none) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, occupied, ih]

@[simp] theorem occupied_replicate_some (n id : ℕ) :
    occupied (List.replicate n (some id)) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, occupied, ih, Nat.add_comm]

/-- An executable promotion scan writes one null parent per promoted child. -/
def reset : List (Option ℕ) → List (Option ℕ) × ℕ
  | [] => ([],0)
  | _::rest =>
    let (cells,work) := reset rest
    (none::cells,work+1)

theorem reset_trace (a : List (Option ℕ)) : PointerTrace a (reset a).1 (reset a).2 := by
  induction a with
  | nil => exact .done
  | cons p rest ih => exact .step (.here p none rest) (ih.prefix none)

theorem reset_exact (a : List (Option ℕ)) :
    reset a = (List.replicate a.length none, a.length) := by
  induction a with
  | nil => rfl
  | cons p rest ih => simp [reset,ih,List.replicate_succ]

/-- Problem 19-1(a). Even when root-list splicing itself is constant time,
every implementation using single-field writes has this lower bound. -/
theorem promotion_write_lower (p : Tree α) {work : ℕ}
    (h : PointerTrace (List.replicate p.degree (some p.id))
      (List.replicate p.degree none) work) : p.degree ≤ work := by
  simpa using h.pending

theorem promotion_write_exact (p : Tree α) :
    PointerTrace (List.replicate p.degree (some p.id)) (List.replicate p.degree none) p.degree := by
  simpa [reset_exact] using reset_trace (List.replicate p.degree (some p.id))

structure PotentialState where
  roots : ℕ
  marks : ℕ

def PotentialState.credit (s : PotentialState) : ℕ := s.roots + 2*s.marks

/-- The non-minimum, nonroot case has one initial cut, one removal, and so
many promotions as children. A marked promoted child may retain its mark. -/
def pisanoNonroot (roots otherMarks degree : ℕ) (path : List Bool) :
    PotentialState × PotentialState × ℕ :=
  let (updated,cuts) := Cascade.cascade path
  let before := PotentialState.mk roots (otherMarks + Cascade.marks path)
  let after := PotentialState.mk (roots + cuts + degree) (otherMarks + Cascade.marks updated)
  (before,after,degree + cuts + 3)

theorem pisano_actual_and_potential (roots otherMarks degree : ℕ) (path : List Bool) :
    let (before,after,actual) := pisanoNonroot roots otherMarks degree path
    let calls := (Cascade.cascade path).2 + 1
    actual = degree + calls + 2 ∧
      after.credit + calls ≤ before.credit + degree + 3 := by
  have hm := Cascade.cascade_credit path
  cases hc : Cascade.cascade path with
  | mk updated cuts =>
    simp [hc] at hm
    simp [pisanoNonroot,PotentialState.credit,hc]
    omega

theorem pisano_amortized (roots otherMarks degree : ℕ) (path : List Bool) :
    let (before,after,actual) := pisanoNonroot roots otherMarks degree path
    actual + after.credit ≤ before.credit + 2*degree + 5 := by
  have spec := pisano_actual_and_potential roots otherMarks degree path
  cases e : pisanoNonroot roots otherMarks degree path with
  | mk before afterAndWork =>
    obtain ⟨after,work⟩ := afterAndWork
    simp [e] at spec ⊢
    omega

/-- When deleting an unmarked root, the procedure splices in its children
and leaves all remaining marks unchanged. The potential makes the lower
bound stronger on this family. -/
def pisanoRoot (roots marks degree : ℕ) : PotentialState × PotentialState × ℕ :=
  (⟨roots,marks⟩, ⟨roots-1+degree,marks⟩, degree+2)

theorem pisano_root_charge (roots marks degree : ℕ) (hr : 0 < roots) :
    let (before,after,actual) := pisanoRoot roots marks degree
    actual + after.credit = before.credit + (2*degree+1) := by
  simp [pisanoRoot,PotentialState.credit]
  omega

/-- Standard pointer-machine implementation of change-key. Equality leaves
the heap alone; decrease runs its cut/cascade; increase runs ordinary
delete followed by singleton insertion. This theorem only charges the
three elementary operations on that machine. -/
inductive KeyOperation where
  | same | decrease | increase
  deriving DecidableEq, Repr

def classify [LinearOrder α] (old new : α) : KeyOperation :=
  if new = old then .same else if new < old then .decrease else .increase

theorem classify_same [LinearOrder α] {old new : α} (e : new = old) :
    classify old new = .same := by simp [classify, e]

theorem classify_decrease [LinearOrder α] {old new : α} (e : new < old) :
    classify old new = .decrease := by simp [classify, ne_of_lt e, e]

theorem classify_increase [LinearOrder α] {old new : α} (e : old < new) :
    classify old new = .increase := by simp [classify, ne_of_gt e, not_lt_of_ge e.le]

/-- A boxed extraction budget can use twice the ordinary potential; use
the same scaling for all three branches of change-key. -/
def charge (before after : ℕ) (actual : ℕ) (budget : ℕ) : Prop :=
  actual + 2*after ≤ 2*before + budget

theorem charge_sequence {a b c w₁ w₂ B₁ B₂ : ℕ}
    (h₁ : charge a b w₁ B₁) (h₂ : charge b c w₂ B₂) :
    charge a c (w₁+w₂) (B₁+B₂) := by unfold charge at *; omega

theorem same_charge (p : ℕ) : charge p p 1 1 := by unfold charge; omega

theorem decrease_charge (doCut : Bool) (roots : ℕ) (path : List Bool) :
    charge (Cascade.potential roots path)
      (Cascade.potential (Cascade.step doCut roots path).1 (Cascade.step doCut roots path).2.1)
      ((Cascade.step doCut roots path).2.2+1) 11 := by
  have h := Cascade.amortized_decrease doCut roots path
  dsimp only [charge]
  omega

/-- Increasing a key uses two constant-charge stages plus extract-min.
The named bounds cover the maximum degree and the number of degree slots
remaining after consolidation. -/
theorem increase_charge {before lowered extracted work D d : ℕ}
    {doCut : Bool} {roots : ℕ} {path : List Bool}
    (b : before = Cascade.potential roots path)
    (l : lowered = Cascade.potential (Cascade.step doCut roots path).1
      (Cascade.step doCut roots path).2.1)
    (ex : charge lowered extracted work (3*d+2*D+2)) :
    charge before (extracted+1) ((Cascade.step doCut roots path).2.2 + 1 + work + 1)
      (3*d+2*D+16) := by
  have hd := decrease_charge doCut roots path
  rw [← b, ← l] at hd
  unfold charge at *
  omega

theorem charge_extractMin [LinearOrder α] (h out : Heap α) (z : Tree α) (work D : ℕ)
    (ex : h.extractWithWork = some (z,out,work)) (hr : out.roots.length ≤ D+1) :
    charge h.potential out.potential work (3*z.degree+2*D+2) :=
  Heap.extract_amortized h out z work D ex hr


/-- Full binomial-rank trees produced by pairing identical-rank trees.
The two recursive constructions use disjoint ID intervals. -/
def promotionWitness (base : ℕ) : ℕ → Tree ℕ
  | 0 => .node base 1 false []
  | k+1 =>
    (promotionWitness base k).attach (promotionWitness (base+2^k) k)

theorem promotionWitness_key (base k : ℕ) : (promotionWitness base k).key = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem promotionWitness_ordered (k base : ℕ) : (promotionWitness base k).Ordered := by
  induction k generalizing base with
  | zero =>
    apply Tree.Ordered.node
    · simp
    · simp
  | succ k ih =>
    apply Tree.attach_ordered _ _ (ih _) (ih _)
    simp only [promotionWitness_key,le_refl]

theorem promotionWitness_degree (base k : ℕ) : (promotionWitness base k).degree = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [promotionWitness, Tree.attach_degree, ih]

theorem promotionWitness_size (base k : ℕ) : (promotionWitness base k).keys.length = 2^k := by
  induction k generalizing base with
  | zero => simp [promotionWitness,Tree.keys,Tree.forestKeys]
  | succ k ih =>
    rw [promotionWitness, (Tree.attach_keys _ _).length_eq, List.length_append, ih, ih, pow_succ]
    omega

theorem promotionWitness_marks (base k : ℕ) : (promotionWitness base k).marks = 0 := by
  induction k generalizing base with
  | zero => simp [promotionWitness,Tree.marks,Tree.forestMarks]
  | succ k ih =>
    have h := Tree.attach_marks (promotionWitness base k) (promotionWitness (base+2^k) k)
    rw [ih,ih] at h
    exact Nat.eq_zero_of_le_zero h

/-- The extra singleton is strictly smaller than the high-degree root,
and so choosing that root takes Pisano's non-minimum branch. -/
def lowerHeap (k : ℕ) : Heap ℕ :=
  some (.node (2^k) 0 false [], .single (promotionWitness 0 k))

theorem lowerHeap_valid (k : ℕ) : (lowerHeap k).Valid := by
  refine ⟨?_,?_⟩
  · intro x hx
    simp [lowerHeap, Roots.flatten] at hx
    subst x
    exact Nat.zero_le _
  · intro x hx
    simp [lowerHeap, Heap.roots, Roots.flatten] at hx
    rcases hx with rfl | rfl
    · exact .node (by simp) (by simp)
    · exact promotionWitness_ordered _ _

theorem lowerHeap_size (k : ℕ) : (lowerHeap k).keys.length = 2^k + 1 := by
  simp [lowerHeap, Heap.keys, Heap.roots, Roots.flatten, Tree.keys, Tree.forestKeys, Nat.add_comm,
    promotionWitness_size]

theorem lowerHeap_nonmin (k : ℕ) :
    ∃ z, (lowerHeap k).minimum = some z ∧ z.key < (promotionWitness 0 k).key :=
  ⟨_,rfl,by rw [promotionWitness_key]; exact Nat.zero_lt_one⟩

theorem lowerHeap_potential (k : ℕ) : (lowerHeap k).potential = 2 := by
  simp [lowerHeap,Heap.potential,Heap.roots,Heap.marks,Roots.flatten,Tree.marks,Tree.forestMarks,
    promotionWitness_marks]

/-- Problem 19-1(d). An infinite family of valid heaps forces actual and
amortized work of logarithmic size, even though the target is a non-minimum
root and no cascading cuts occur. -/
theorem pisano_lower_family (k : ℕ) :
    let h := lowerHeap k
    let x := promotionWitness 0 k
    h.Valid ∧
    (∃ z, h.minimum = some z ∧ z.key < x.key) ∧
    h.keys.length = 2^k+1 ∧
    (∀ work, PointerTrace (List.replicate x.degree (some x.id))
      (List.replicate x.degree none) work → k ≤ work) ∧
    (let (before,after,work) := pisanoRoot h.roots.length h.marks x.degree
     work + after.credit = before.credit + (2*k+1)) := by
  refine ⟨lowerHeap_valid _, lowerHeap_nonmin _, lowerHeap_size _, ?_, ?_⟩
  · intro work trace
    simpa [promotionWitness_degree] using promotion_write_lower (promotionWitness 0 k) trace
  · simp only [promotionWitness_degree]
    exact pisano_root_charge _ _ _ (by simp [lowerHeap, Heap.roots, Roots.flatten])

theorem pisano_log_upper (x : Tree α) (newestFirst : Bool)
    (valid : Degree.Shape.Valid 2 (x.shape newestFirst)) (n : ℕ)
    (count : x.keys.length ≤ n) (roots marks : ℕ) (path : List Bool) :
    let (before,after,work) := pisanoNonroot roots marks x.degree path
    (work : ℝ) + after.credit ≤ (before.credit : ℝ) + 2 * Real.logb goldenRatio n + 5 := by
  have bound := Tree.log_degree x newestFirst valid count
  have ch := pisano_amortized roots marks x.degree path
  cases e : pisanoNonroot roots marks x.degree path with
  | mk before afterAndWork =>
    obtain ⟨after,work⟩ := afterAndWork
    simp only [e] at ch ⊢
    calc
      (work : ℝ) + after.credit ≤ (before.credit : ℝ) + 2 * x.degree + 5 := by exact_mod_cast ch
      _ ≤ _ := by
        exact add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_left bound (by positivity)) _) _

end CLRS.FibHeap.MutationWork
