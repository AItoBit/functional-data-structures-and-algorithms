import Quick.Core
import Mathlib.Data.Nat.Log

/-! # Tail recursion and stack depth

The procedures work on positive one-based indices, including empty ranges.
The Boolean flag permits the textbook left-first policy or smaller-first
policy. The second branch in each case is a tail call. -/
namespace CLRS.Quick.Stack

open Core
variable {α : Type*} [LinearOrder α]

def len (p r : ℕ) := r+1-p

def smallRight (shorter : Bool) (p q r : ℕ) :=
  shorter && decide (r-q < q-p)

/-- Charge only the first call as a new stack frame. The second call
continues the current frame. The extra fields count the greatest absolute
frame depth and sum of the partition comparison budgets. -/
structure Report (α : Type*) where
  out : Arr α
  depth : ℕ
  cost : ℕ

/-- The nonrecursive continuation is in tail position. Depth and comparison
counters are passed through that call without an extra continuation. -/
def run (shorter : Bool) (p r : ℕ) (A : Arr α) (frame peak cost : ℕ) : Report α :=
  if h : 0 < p ∧ p < r then
    let z := partition p r A
    have hz := (partition_spec p r A h.2.le).1
    if smallRight shorter p z.1 r then
      let B := run shorter (z.1+1) r z.2 (frame+1) (max peak (frame+1)) (cost+r-p)
      run shorter p (z.1-1) B.out frame B.depth B.cost
    else
      let B := run shorter p (z.1-1) z.2 (frame+1) (max peak (frame+1)) (cost+r-p)
      run shorter (z.1+1) r B.out frame B.depth B.cost
  else ⟨A,peak,cost⟩
termination_by len p r
decreasing_by all_goals unfold len; have := hz.1; have := hz.2.1; omega

def tailRecursive (p r : ℕ) (A : Arr α) := run false p r A 1 1 0
def smallerFirst (p r : ℕ) (A : Arr α) := run true p r A 1 1 0

def Ordered (p r : ℕ) (A : Arr α) : Prop :=
  ∀ i j, p ≤ i → i ≤ j → j ≤ r → A i ≤ A j

theorem glue {p q r : ℕ} {A B C : Arr α}
    (hp : 0 < p) (h : Parted p q r A)
    (b : Permutes p (q-1) A B) (c : Permutes (q+1) r B C)
    (bl : Ordered p (q-1) B) (cr : Ordered (q+1) r C) :
    Ordered p r C := by
  obtain ⟨pq,qr,lo,hi⟩ := h
  have bq : B q = A q := b.fixed (by omega)
  have cq : C q = A q := (c.fixed (by omega)).trans bq
  have cle (i : ℕ) (ip : p ≤ i) (iq : i < q) : C i ≤ A q := by
    obtain ⟨t,t₂,t₃,e⟩ := b.image ip (by omega : i ≤ q-1)
    rw [c.fixed (by omega),e]
    exact lo t t₂ (by omega)
  have cge (i : ℕ) (iq : q < i) (ir : i ≤ r) : A q ≤ C i := by
    obtain ⟨t,t₂,t₃,e⟩ := c.image (by omega : q+1 ≤ i) ir
    rw [e,b.fixed (by omega)]
    exact (hi t (by omega) t₃).le
  intro i j ip ij jr
  rcases Nat.lt_trichotomy j q with jl|je|jg
  · rw [c.fixed (by omega : i < q+1 ∨ r < i),c.fixed (by omega : j < q+1 ∨ r < j)]
    exact bl i j ip ij (by omega)
  · subst j
    rw [cq]
    by_cases h : i = q
    · simp [h,cq]
    · exact cle i ip (by omega)
  · rcases Nat.lt_trichotomy i q with il|ie|ig
    · exact (cle i ip il).trans (cge j jg jr)
    · subst i
      rw [cq]
      exact cge j jg jr
    · exact cr i j (by omega) ij jr

/-- Either execution order gives the same separated-interval reasoning. -/
theorem glue_right {p q r : ℕ} {A B C : Arr α}
    (hp : 0 < p) (h : Parted p q r A)
    (b : Permutes (q+1) r A B) (c : Permutes p (q-1) B C)
    (br : Ordered (q+1) r B) (cl : Ordered p (q-1) C) :
    Ordered p r C := by
  obtain ⟨pq,qr,lo,hi⟩ := h
  have cq : C q = A q :=
    (c.fixed (by omega)).trans (b.fixed (by omega))
  have cle (i : ℕ) (ip : p ≤ i) (iq : i < q) : C i ≤ A q := by
    obtain ⟨t,t₂,t₃,e⟩ := c.image ip (by omega : i ≤ q-1)
    rw [e,b.fixed (by omega)]
    exact lo t t₂ (by omega)
  have cge (i : ℕ) (iq : q < i) (ir : i ≤ r) : A q ≤ C i := by
    obtain ⟨t,t₂,t₃,e⟩ := b.image (by omega : q+1 ≤ i) ir
    rw [c.fixed (by omega),e]
    exact (hi t (by omega) t₃).le
  intro i j ip ij jr
  rcases Nat.lt_trichotomy j q with jl|je|jg
  · exact cl i j ip ij (by omega)
  · subst j
    rw [cq]
    by_cases h : i = q
    · simp [h,cq]
    · exact cle i ip (by omega)
  · rcases Nat.lt_trichotomy i q with il|ie|ig
    · exact (cle i ip il).trans (cge j jg jr)
    · subst i
      rw [cq]
      exact cge j jg jr
    · rw [c.fixed (by omega : i < p ∨ q-1 < i),c.fixed (by omega : j < p ∨ q-1 < j)]
      exact br i j (by omega) ij jr

theorem run_spec (shorter : Bool) (p r : ℕ) (hp : 0 < p) (A : Arr α)
    (frame peak cost : ℕ) :
    let B := run shorter p r A frame peak cost
    Ordered p r B.out ∧ Permutes p r A B.out := by
  rw [run]
  split
  · rename_i h
    let z := partition p r A
    obtain ⟨part,_,per⟩ := partition_spec p r A h.2.le
    have zp := part.1
    have zr := part.2.1
    change p ≤ z.1 at zp
    change z.1 ≤ r at zr
    dsimp only
    split
    · let B := run shorter (z.1+1) r z.2 (frame+1) (max peak (frame+1)) (cost+r-p)
      obtain ⟨o,b⟩ := run_spec shorter (z.1+1) r (by omega) z.2
        (frame+1) (max peak (frame+1)) (cost+r-p)
      obtain ⟨u,c⟩ := run_spec shorter p (z.1-1) hp B.out frame B.depth B.cost
      exact ⟨glue_right hp part b c o u, per.trans ((b.mono (by omega) le_rfl).trans
        (c.mono le_rfl (by omega)))⟩
    · let B := run shorter p (z.1-1) z.2 (frame+1) (max peak (frame+1)) (cost+r-p)
      obtain ⟨o,b⟩ := run_spec shorter p (z.1-1) hp z.2
        (frame+1) (max peak (frame+1)) (cost+r-p)
      obtain ⟨u,c⟩ := run_spec shorter (z.1+1) r (by omega) B.out frame B.depth B.cost
      exact ⟨glue hp part b c o u, per.trans ((b.mono le_rfl (by omega)).trans
        (c.mono (by omega) le_rfl))⟩
  · rename_i h
    refine ⟨fun i j a b c => ?_,Permutes.refl p r A⟩
    have : i = j := by omega
    subst j
    exact le_rfl
termination_by len p r
decreasing_by all_goals unfold len; omega

end CLRS.Quick.Stack
