import Mathlib.Data.Real.GoldenRatio
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace CLRS.FibHeap.Degree

inductive Shape where
  | node (children : List Shape)
  deriving Repr

namespace Shape

def children : Shape → List Shape
  | .node cs => cs

def degree (s : Shape) := s.children.length

def size : Shape → ℕ
  | .node cs => 1 + (cs.map size).sum
termination_by s => sizeOf s
decreasing_by exact Nat.lt_trans (List.sizeOf_lt_of_mem ‹_ ∈ _›) (by simp)

theorem size_pos (s : Shape) : 0 < s.size := by
  cases s
  rw [size]
  omega

/-- At the time of linkage the parent already held every older child
still present today. The degrees were equal. Since linkage, the child
has lost fewer than `k` children. Indices start at zero. -/
def LinkHistory (k older current : ℕ) : Prop :=
  ∃ parentAtLink childAtLink lost : ℕ,
    older ≤ parentAtLink ∧ parentAtLink = childAtLink ∧
      childAtLink ≤ current + lost ∧ lost < k

theorem child_degree {k i d : ℕ} (h : LinkHistory k i d) : i + 1 ≤ d + k := by
  obtain ⟨parent,child,lost,older,eq,remain,limit⟩ := h
  omega

/-- Local evidence for all current edges, ordered by link time. -/
def Valid (k : ℕ) : Shape → Prop
  | .node cs =>
    (∀ i (hi : i < cs.length), LinkHistory k i (cs[i]'hi).degree) ∧
      ∀ c ∈ cs, Valid k c
termination_by s => sizeOf s
decreasing_by exact Nat.lt_trans (List.sizeOf_lt_of_mem ‹_ ∈ _›) (by simp)

/-- A new edge created by an equal-degree link is the youngest edge.
Existing edges keep their local evidence. -/
theorem append_youngest (cs : List Shape) (child : Shape) (k : ℕ) (hk : 0 < k)
    (degree_eq : child.degree = cs.length)
    (vp : Valid k (.node cs)) (vc : Valid k child) :
    Valid k (.node (cs ++ [child])) := by
  rw [Valid] at vp ⊢
  constructor
  · intro i hi
    by_cases old : i < cs.length
    · simpa only [List.getElem_append_left old] using vp.1 i old
    · have eq : i = cs.length := by simpa using (show i = cs.length by simp at hi; omega)
      subst i
      rw [List.getElem_append_right (Nat.le_refl _)]
      refine ⟨cs.length,cs.length,0,Nat.le_refl _,rfl,?_,hk⟩
      simpa using (Nat.le_of_eq degree_eq.symm)
  · intro c hc
    rcases List.mem_append.mp hc with hm | hm
    · exact vp.2 c hm
    · rw [List.mem_singleton.mp hm]
      exact vc

/-- Lemma 19.2, using a half-open range for the Fibonacci sum. -/
theorem fib_sum (k : ℕ) :
    Nat.fib (k+2) = 1 + ((List.range (k+1)).map Nat.fib).sum := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_cons,
      List.sum_nil, Nat.add_zero, Nat.fib_add_two, ih]
    omega

private theorem fib_sum_lower (cs : List α) (w : α → ℕ) (start : ℕ)
    (b : ∀ i (hi : i < cs.length), Nat.fib (start+i+1) ≤ w (cs[i]'hi)) :
    Nat.fib (start+cs.length+2) ≤ (cs.map w).sum + Nat.fib (start+2) := by
  induction cs generalizing start with
  | nil => simp
  | cons c cs ih =>
    have root := b 0 (by simp)
    have tail := ih (start+1) (fun i hi => by
      have h := b (i+1) (by simpa using hi)
      simpa [Nat.add_comm 1 i, Nat.add_assoc, Nat.add_left_comm] using h)
    have eq := Nat.fib_add_two (n := start+1)
    simp only [Nat.zero_eq, Nat.add_zero,List.getElem_cons_zero] at root
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    rw [show start+(cs.length+1)+2 = start+1+cs.length+2 by omega]
    rw [show start+1+1 = start+2 by omega] at eq
    omega

/-- The subtree Fibonacci bound uses only linkage history and counts
all descendants, regardless of key values. -/
theorem fib_size (s : Shape) (v : Valid 2 s) : Nat.fib (s.degree+2) ≤ s.size := by
  cases hs : s with
  | node cs =>
    rw [hs,Valid] at v
    rw [size]
    change Nat.fib (cs.length+2) ≤ _
    have bound : ∀ i (hi : i < cs.length), Nat.fib (0+i+1) ≤ size (cs[i]'hi) := by
      intro i hi
      let c := cs[i]'hi
      have hmem : c ∈ cs := List.getElem_mem hi
      have l := child_degree (v.1 i hi)
      have hd : i+1 ≤ c.degree+2 := l
      have rec := fib_size c (v.2 c hmem)
      simpa only [Nat.zero_add] using (Nat.fib_mono hd).trans rec
    have e := fib_sum_lower cs size 0 bound
    simp at e
    simpa [Nat.add_comm] using e
termination_by sizeOf s
decreasing_by
  rw [hs]
  exact Nat.lt_trans (List.sizeOf_lt_of_mem hmem) (by simp_wf)

/-- Lemma 19.3. -/
theorem gold_le_fib (k : ℕ) : goldenRatio^k ≤ (Nat.fib (k+2) : ℝ) := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [Nat.fib]
  | one => simpa [Nat.fib] using gold_lt_two.le
  | more k ih1 ih2 =>
    rw [Nat.fib_add_two, Nat.cast_add]
    have eq := sub_eq_iff_eq_add.mp (gold_pow_sub_gold_pow k)
    rw [eq]
    exact add_le_add ih1 (by simpa only [Nat.add_comm 2 1,Nat.add_assoc] using ih2)

theorem gold_size (s : Shape) (v : Valid 2 s) : goldenRatio^s.degree ≤ (s.size : ℝ) :=
  (gold_le_fib s.degree).trans (by exact_mod_cast fib_size s v)

theorem log_degree (s : Shape) (v : Valid 2 s) (n : ℕ) (sub : s.size ≤ n) :
    (s.degree : ℝ) ≤ Real.logb goldenRatio n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (size_pos s).trans_le sub
  apply (Real.le_logb_iff_rpow_le one_lt_gold hn).2
  rw [Real.rpow_natCast]
  exact (gold_size s v).trans (by exact_mod_cast sub)

end Shape
end CLRS.FibHeap.Degree
