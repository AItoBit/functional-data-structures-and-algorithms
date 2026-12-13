import ComputationalGeometry.Closest
import Mathlib.Algebra.Order.Ring.Abs

namespace CLRS.ComputationalGeometry.Closest

variable {α : Type}

theorem mem_pairs_cons {x a b : α} {l : List α} :
    (a,b) ∈ pairs (x::l) ↔ (a=x ∧ b∈l) ∨ (a,b) ∈ pairs l := by
  simp [pairs,List.mem_map,Prod.mk.injEq,eq_comm (a:=x) (b:=a),and_comm]

theorem pairs_sublist {l : List α} {a b : α} :
    (a,b) ∈ pairs l ↔ List.Sublist [a,b] l := by
  induction l with
  | nil => simp [pairs]
  | cons h t ih =>
    rw [mem_pairs_cons,ih,List.sublist_cons_iff]
    simp only [List.cons.injEq]
    constructor
    · rintro (⟨rfl,hb⟩|hh)
      · exact Or.inr ⟨[b],⟨rfl,rfl⟩,List.singleton_sublist.mpr hb⟩
      · exact Or.inl hh
    · rintro (hh|⟨u,⟨rfl,rfl⟩,hb⟩)
      · exact Or.inr hh
      · exact Or.inl ⟨rfl,List.singleton_sublist.mp hb⟩

def UnorderedIn (xs : List α) (c : α × α) : Prop :=
  c ∈ pairs xs ∨ c.swap ∈ pairs xs

theorem unordered_perm {xs ys : List α} (perm : xs.Perm ys) (c : α × α) :
    UnorderedIn xs c ↔ UnorderedIn ys c := by
  obtain ⟨a,b⟩ := c
  let R (x y : α) := ¬ (x=a ∧ y=b) ∧ ¬ (x=b ∧ y=a)
  have no (l : List α) : ¬ UnorderedIn l (a,b) ↔ l.Pairwise R := by
    rw [List.pairwise_iff_forall_sublist]
    unfold UnorderedIn
    simp only [Prod.swap,pairs_sublist,not_or]
    constructor
    · rintro ⟨na,nb⟩ x y h
      constructor
      · rintro ⟨rfl,rfl⟩
        exact na h
      · rintro ⟨rfl,rfl⟩
        exact nb h
    · intro h
      exact ⟨fun p => (h p).1 ⟨rfl,rfl⟩,fun p => (h p).2 ⟨rfl,rfl⟩⟩
  rw [← not_iff_not,no,no]
  apply perm.pairwise_iff
  intro x y h
  exact ⟨fun ⟨a,b⟩ => h.2 ⟨b,a⟩,fun ⟨a,b⟩ => h.1 ⟨b,a⟩⟩

theorem selects_unordered {V : Type} [LinearOrder V] {cost : α × α → V}
    {xs : List α} {out : Option (α × α)}
    (sym : ∀ c, cost c.swap = cost c)
    (h : Selects cost out (· ∈ pairs xs)) : Selects cost out (UnorderedIn xs) := by
  refine ⟨fun _ ha => Or.inl (h.1 _ ha),fun a ha => ?_⟩
  rcases ha with ha|ha
  · exact h.2 a ha
  · simpa only [sym] using h.2 a.swap ha

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem horizontal_bounds {a b cut : K} (ha : a ≤ cut) (hb : cut ≤ b) :
    |a-cut| ≤ |a-b| ∧ |b-cut| ≤ |a-b| := by
  rw [abs_of_nonpos (sub_nonpos.mpr ha),abs_of_nonneg (sub_nonneg.mpr hb),
    abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]
  constructor <;> linarith

def euclidean : Metric K where
  cost c := distanceSq c.1 c.2
  width x := x^2
  strip := by
    intro a b cut d ha hb h
    obtain ⟨al,bl⟩ := horizontal_bounds ha hb
    have ax := sq_le_sq.mpr al
    have bx := sq_le_sq.mpr bl
    change distanceSq a b < d at h
    unfold distanceSq at h
    have byNonnegative : 0 ≤ (a.2-b.2)^2 := sq_nonneg _
    constructor <;> linarith

def manhattan : Metric K where
  cost c := |c.1.1-c.2.1|+|c.1.2-c.2.2|
  width := abs
  strip := by
    intro a b cut d ha hb h
    obtain ⟨al,bl⟩ := horizontal_bounds ha hb
    have v := abs_nonneg (a.2-b.2)
    change |a.1-b.1|+|a.2-b.2| < d at h
    constructor <;> linarith

def chebyshev : Metric K where
  cost c := max |c.1.1-c.2.1| |c.1.2-c.2.2|
  width := abs
  strip := by
    intro a b cut d ha hb h
    obtain ⟨al,bl⟩ := horizontal_bounds ha hb
    have mx : |a.1-b.1| ≤ max |a.1-b.1| |a.2-b.2| := le_max_left _ _
    change max |a.1-b.1| |a.2-b.2| < d at h
    exact ⟨(al.trans mx).trans_lt h,(bl.trans mx).trans_lt h⟩

theorem euclidean_symmetric (c : Candidate K) :
    euclidean.cost c.swap = euclidean.cost c :=
  distanceSq_swap c.2 c.1

theorem manhattan_symmetric (c : Candidate K) :
    manhattan.cost c.swap = manhattan.cost c := by
  change |c.2.1-c.1.1|+|c.2.2-c.1.2| = _
  rw [abs_sub_comm c.2.1 c.1.1,abs_sub_comm c.2.2 c.1.2]
  rfl

theorem chebyshev_symmetric (c : Candidate K) :
    chebyshev.cost c.swap = chebyshev.cost c := by
  change max |c.2.1-c.1.1| |c.2.2-c.1.2| = _
  rw [abs_sub_comm c.2.1 c.1.1,abs_sub_comm c.2.2 c.1.2]
  rfl

def sortX (xs : List (Point K)) : List (Point K) :=
  xs.mergeSort fun a b => decide (a.1 ≤ b.1)

theorem sortX_ordered (xs : List (Point K)) :
    (sortX xs).Pairwise (fun a b => a.1 ≤ b.1) := by
  simpa only [sortX,decide_eq_true_eq] using
    (List.sorted_mergeSort (le:=fun (a b : Point K) => decide (a.1 ≤ b.1))
      (fun a b c ab bc => decide_eq_true (of_decide_eq_true ab |>.trans (of_decide_eq_true bc)))
      (fun a b => by simpa using le_total a.1 b.1) xs)

def run (metric : Metric K) (xs : List (Point K)) : Option (Candidate K) :=
  divideSorted metric (sortX xs)

theorem run_correct (metric : Metric K) (sym : ∀ p : Candidate K, metric.cost p.swap = metric.cost p)
    (xs : List (Point K)) : Selects metric.cost (run metric xs) (UnorderedIn xs) := by
  have P : (sortX xs).Perm xs := List.mergeSort_perm _ _
  have g := selects_unordered sym (divideSorted_correct metric (sortX xs) (sortX_ordered xs))
  exact ⟨fun a h => (unordered_perm P a).mp (g.1 a h),
    fun a h => g.2 a ((unordered_perm P a).mpr h)⟩

end CLRS.ComputationalGeometry.Closest
