import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace CLRS.ApproximationAlgorithms.Knapsack

variable {ι : Type} [DecidableEq ι]

abbrev total (f : ι → ℚ) (s : Finset ι) := ∑ i ∈ s, f i

def density (w v : ι → ℚ) (i : ι) : ℚ := v i / w i

def order {n : ℕ} (w v : Fin n → ℚ) (items : Finset (Fin n)) : List (Fin n) :=
  ((List.finRange n).filter (fun i => decide (i ∈ items))).mergeSort (fun a b => decide (density w v b ≤ density w v a))

theorem order_set {n : ℕ} (w v : Fin n → ℚ) (items : Finset (Fin n)) : (order w v items).toFinset = items := by
  ext i
  simp [order]

theorem order_nodup {n : ℕ} (w v : Fin n → ℚ) (items : Finset (Fin n)) : (order w v items).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr ((List.nodup_finRange n).filter _)

theorem order_sorted {n : ℕ} (w v : Fin n → ℚ) (items : Finset (Fin n)) :
    (order w v items).Pairwise (fun a b => density w v b ≤ density w v a) := by
  unfold order
  simpa only [decide_eq_true_eq] using List.sorted_mergeSort
    (le:=fun a b => decide (density w v b ≤ density w v a))
    (fun _ _ _ ab bc => decide_eq_true ((of_decide_eq_true bc).trans (of_decide_eq_true ab)))
    (fun a b => by simpa using le_total (density w v b) (density w v a)) ((List.finRange n).filter (fun i => decide (i ∈ items)))

structure Prefix (ι : Type) where
  chosen : List ι
  suffix : List ι
  spare : ℚ

/-- Fill the density-ordered prefix with whole items. Its next item, if any,
is the sole fractional item, and `spare` is the available fraction's weight. -/
def takePrefix (w : ι → ℚ) (cap : ℚ) : List ι → Prefix ι
  | [] => ⟨[],[],cap⟩
  | i::is =>
    if w i ≤ cap then
      let r := takePrefix w (cap-w i) is
      ⟨i::r.chosen,r.suffix,r.spare⟩
    else ⟨[],i::is,cap⟩

theorem takePrefix_spec (w : ι → ℚ) (cap : ℚ) (items : List ι) (hc : 0 ≤ cap) :
    let r := takePrefix w cap items
    items = r.chosen ++ r.suffix ∧
    cap = (r.chosen.map w).sum + r.spare ∧
    0 ≤ r.spare ∧ ∀ i, r.suffix.head? = some i → r.spare < w i := by
  induction items generalizing cap with
  | nil => simp [takePrefix,hc]
  | cons i is ih =>
    rw [takePrefix]
    split
    · rename_i h
      obtain ⟨split,eq,nonneg,stop⟩ := ih (cap-w i) (sub_nonneg.mpr h)
      refine ⟨?_,?_,nonneg,stop⟩
      · exact congrArg (i::·) split
      · simp only [List.map_cons,List.sum_cons]
        linarith
    · rename_i h
      refine ⟨rfl,by simp,hc,fun a e => ?_⟩
      obtain rfl := Option.some.inj e
      exact lt_of_not_ge h

def allocatedValue (v : ι → ℚ) (items : Finset ι) (f : ι → ℚ) :=
  ∑ i ∈ items, v i*f i

def allocatedWeight (w : ι → ℚ) (items : Finset ι) (f : ι → ℚ) :=
  ∑ i ∈ items, w i*f i

/-- A direct dual inequality for the fractional problem, valid for every
feasible assignment of fractions. -/
theorem prefix_dual (w v : ι → ℚ) (all chosen : Finset ι) (sub : chosen ⊆ all)
    (cap r : ℚ) (hr : 0 ≤ r)
    (pos : ∀ i ∈ chosen, 0 ≤ v i-r*w i)
    (neg : ∀ i ∈ all, i ∉ chosen → v i-r*w i ≤ 0)
    (f : ι → ℚ) (frac : ∀ i ∈ all, 0 ≤ f i ∧ f i ≤ 1)
    (fit : allocatedWeight w all f ≤ cap) :
    allocatedValue v all f ≤ total v chosen+r*(cap-total w chosen) := by
  have point (i : ι) (hi : i ∈ all) :
      v i*f i ≤ (if i ∈ chosen then v i-r*w i else 0)+r*(w i*f i) := by
    by_cases h : i ∈ chosen
    · rw [if_pos h]
      have pp := mul_le_mul_of_nonneg_left (frac i hi).2 (pos i h)
      linarith only [show (v i-r*w i)*f i ≤ (v i-r*w i) from (by simpa using pp)]
    · rw [if_neg h]
      have pp := mul_nonpos_of_nonpos_of_nonneg (neg i hi h) (frac i hi).1
      linarith only [pp]
  have sum := Finset.sum_le_sum point
  have ind :
      (∑ i ∈ all, if i ∈ chosen then v i-r*w i else 0) = ∑ i ∈ chosen, (v i-r*w i) := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨sub h,h⟩⟩
  rw [Finset.sum_add_distrib,ind,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at sum
  have x := mul_le_mul_of_nonneg_left fit hr
  unfold allocatedValue allocatedWeight at *
  linarith only [sum,x]

/-- Whole items in the prefix and at most one fractional item after it. -/
def fraction (w : ι → ℚ) (r : Prefix ι) (i : ι) : ℚ :=
  if i ∈ r.chosen then 1
  else if r.suffix.head? = some i then r.spare/w i else 0

def rounded {n : ℕ} (w v : Fin n → ℚ) (cap : ℚ) (s : Finset (Fin n)) : Finset (Fin n) :=
  (takePrefix w cap (order w v s)).chosen.toFinset

/-- The dropped fraction contributes no more than the highest-value item,
already mandatory in the corresponding restricted instance. -/
theorem rounding_bound {whole fractionValue mandatory upper : ℚ}
    (mandatoryIncluded : mandatory ≤ whole) (loss : fractionValue ≤ mandatory)
    (optimal : upper ≤ whole+fractionValue) : upper ≤ 2*whole := by linarith

end CLRS.ApproximationAlgorithms.Knapsack

namespace CLRS.ApproximationAlgorithms.Knapsack

variable {n : ℕ} (w v : Fin n → ℚ) (hp : ∀ i, 0 < w i) (hv : ∀ i, 0 ≤ v i)

include hp in
theorem density_mul (i : Fin n) : density w v i * w i = v i :=
  div_mul_cancel₀ _ (hp i).ne'

include hv in
theorem val_bound_all (items : Finset (Fin n)) (f : Fin n → ℚ)
    (frac : ∀ i ∈ items, f i ≤ 1) :
    allocatedValue v items f ≤ total v items := by
  apply Finset.sum_le_sum
  intro i hi
  simpa using mul_le_mul_of_nonneg_left (frac i hi) (hv i)

include hp hv in
/-- The only discarded value is bounded by the value of the first unchosen item. -/
theorem rounded_spec (cap : ℚ) (hc : 0 ≤ cap) (items : Finset (Fin n)) :
    let r := takePrefix w cap (order w v items)
    let chosen := rounded w v cap items
    chosen ⊆ items ∧ total w chosen ≤ cap ∧
    ∀ f : Fin n → ℚ, (∀ i ∈ items, 0 ≤ f i ∧ f i ≤ 1) →
      allocatedWeight w items f ≤ cap →
      allocatedValue v items f ≤ total v chosen+(r.suffix.head?.map v).getD 0 := by
  let xs := order w v items
  let r := takePrefix w cap xs
  let chosen := r.chosen.toFinset
  obtain ⟨decomp,cap_eq,nonneg,stop⟩ := takePrefix_spec w cap xs hc
  change xs = r.chosen++r.suffix at decomp
  have nd := order_nodup w v items
  change xs.Nodup at nd
  have ndc : r.chosen.Nodup := by rw [decomp,List.nodup_append] at nd; exact nd.1
  have cap_split : cap = total w chosen + r.spare := by
    change cap = (r.chosen.map w).sum + r.spare at cap_eq
    simpa [chosen,List.sum_toFinset w ndc] using cap_eq
  have all : xs.toFinset = items := order_set w v items
  have hsub : chosen ⊆ items := by
    intro i hi
    rw [← all,List.mem_toFinset,decomp]
    exact List.mem_append_left _ (List.mem_toFinset.mp hi)
  change chosen ⊆ items ∧ total w chosen ≤ cap ∧ _
  refine ⟨hsub,by linarith,?_⟩
  intro f frac fit
  change allocatedValue v items f ≤ total v chosen+(r.suffix.head?.map v).getD 0
  cases rs : r.suffix with
  | nil =>
    have eq : chosen = items := by
      rw [decomp,rs,List.append_nil] at all
      exact all
    simp [rs,eq]
    exact val_bound_all v hv items f (fun i hi => (frac i hi).2)
  | cons p tail =>
    let ratio := density w v p
    have rpos : 0 ≤ ratio := div_nonneg (hv p) (hp p).le
    have sorted := order_sorted w v items
    change xs.Pairwise (fun a b => density w v b ≤ density w v a) at sorted
    rw [decomp,rs] at sorted
    have low (i : Fin n) (hi : i ∈ chosen) : 0 ≤ v i-ratio*w i := by
      have hh := sorted.rel_of_mem_append (List.mem_toFinset.mp hi)
        (by simp : p ∈ p::tail)
      have := mul_le_mul_of_nonneg_right hh (hp i).le
      rw [density_mul w v hp i] at this
      exact sub_nonneg.mpr this
    have high (i : Fin n) (hi : i ∈ items) (ni : i ∉ chosen) : v i-ratio*w i ≤ 0 := by
      have sx : i ∈ p::tail := by
        have h : i ∈ xs := List.mem_toFinset.mp (all ▸ hi)
        rw [decomp,rs] at h
        exact (List.mem_append.mp h).resolve_left (fun h => ni (List.mem_toFinset.mpr h))
      have hh : density w v i ≤ ratio := by
        rcases List.mem_cons.mp sx with rfl|st
        · exact le_rfl
        · exact (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 _ st
      have := mul_le_mul_of_nonneg_right hh (hp i).le
      rw [density_mul w v hp i] at this
      exact sub_nonpos.mpr this
    have fracUpper := prefix_dual w v items chosen hsub cap ratio rpos low high f frac fit
    have pstop := stop p (by change r.suffix.head? = some p; simp [rs])
    have lost : ratio*(cap-total w chosen) ≤ v p := by
      have eq : cap-total w chosen = r.spare := by linarith
      rw [eq,← density_mul w v hp p]
      exact mul_le_mul_of_nonneg_left pstop.le rpos
    simp only [rs,List.head?_cons,Option.map_some',Option.getD_some]
    linarith

end CLRS.ApproximationAlgorithms.Knapsack

namespace CLRS.ApproximationAlgorithms.Knapsack

variable {n : ℕ}

def allowed (j : Fin n) : Finset (Fin n) := Finset.univ.filter (j<·)

def restricted (w v : Fin n → ℚ) (cap : ℚ) (j : Fin n) : Finset (Fin n) :=
  insert j (rounded w v (cap-w j) (allowed j))

theorem mem_allowed {i j : Fin n} : i ∈ allowed j ↔ j<i := by simp [allowed]

theorem indicator_total (f : Fin n → ℚ) (S A : Finset (Fin n)) (h : S ⊆ A) :
    allocatedValue f A (fun i => if i ∈ S then 1 else 0) = total f S := by
  unfold allocatedValue
  simp only [mul_ite,mul_one,mul_zero,← Finset.sum_filter]
  congr 1
  ext i
  exact ⟨fun m => (Finset.mem_filter.mp m).2,fun m => Finset.mem_filter.mpr ⟨h m,m⟩⟩

theorem restricted_feasible (w v : Fin n → ℚ) (hp : ∀ i, 0 < w i) (hv : ∀ i, 0 ≤ v i)
    (cap : ℚ) (j : Fin n) (fit : w j ≤ cap) :
    total w (restricted w v cap j) ≤ cap := by
  obtain ⟨S,le,_⟩ := rounded_spec w v hp hv (cap-w j) (sub_nonneg.mpr fit) (allowed j)
  unfold restricted total
  rw [Finset.sum_insert (fun h => (lt_irrefl j) (mem_allowed.mp (S h)))]
  linarith

theorem restricted_ratio (w v : Fin n → ℚ) (hp : ∀ i, 0 < w i) (hv : ∀ i, 0 ≤ v i)
    (rank : ∀ i j, i≤j → v j≤v i)
    (cap : ℚ) (j : Fin n) (fits : w j ≤ cap) (S : Finset (Fin n))
    (sj : j ∈ S) (first : ∀ i ∈ S, j≤i) (feasible : total w S ≤ cap) :
    total v S ≤ 2*total v (restricted w v cap j) := by
  let c := cap-w j
  let A := allowed j
  let xs := order w v A
  let r := takePrefix w c xs
  let C := rounded w v c A
  let R := restricted w v cap j
  let T := S.erase j
  have hc : 0 ≤ c := sub_nonneg.mpr fits
  have subset : T ⊆ A := by
    intro i hi
    obtain ⟨ne,inS⟩ := Finset.mem_erase.mp hi
    exact mem_allowed.mpr (lt_of_le_of_ne (first i inS) (Ne.symm ne))
  have nw : total w T + w j = total w S := Finset.sum_erase_add _ _ sj
  have nv : total v T + v j = total v S := Finset.sum_erase_add _ _ sj
  obtain ⟨Cs,_,est⟩ := rounded_spec w v hp hv c hc A
  change C ⊆ A at Cs
  have own : total v R = v j+total v C := by
    unfold R restricted
    change total v (insert j C) = _
    unfold total
    rw [Finset.sum_insert (fun h => (lt_irrefl j) (mem_allowed.mp (Cs h)))]
  let f (i : Fin n) : ℚ := if i∈T then 1 else 0
  have ffit : allocatedWeight w A f ≤ c := by
    change allocatedValue w A f ≤ c
    rw [indicator_total w T A subset]
    dsimp [c]
    linarith
  have upper := est f (fun i _ => by by_cases h : i ∈ T <;> simp [f,h]) ffit
  rw [show allocatedValue v A f = total v T from indicator_total v T A subset] at upper
  have loss : (r.suffix.head?.map v).getD 0 ≤ v j := by
    cases e : r.suffix with
    | nil => simpa [e] using hv j
    | cons i is =>
      obtain ⟨same,_,_,_⟩ := takePrefix_spec w c xs hc
      change xs = r.chosen++r.suffix at same
      have mi : i ∈ xs := by rw [same,e]; simp
      have isin : i ∈ A := (order_set w v A) ▸ List.mem_toFinset.mpr mi
      simpa [e] using rank j i (mem_allowed.mp isin).le
  have jwhole : v j ≤ total v R := by
    rw [own]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hv i)
  change total v T ≤ total v C + (r.suffix.head?.map v).getD 0 at upper
  apply rounding_bound jwhole loss
  linarith

def bestCandidate (v : Fin n → ℚ) : List (Finset (Fin n)) → Finset (Fin n)
  | [] => ∅
  | s::ss =>
    let t := bestCandidate v ss
    if total v t ≤ total v s then s else t

theorem bestCandidate_mem (v : Fin n → ℚ) (l : List (Finset (Fin n))) :
    bestCandidate v l = ∅ ∨ bestCandidate v l ∈ l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons s ss ih =>
    rw [bestCandidate]
    split
    · exact Or.inr (List.mem_cons_self ..)
    · exact ih.elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem _ h))

theorem bestCandidate_ge (v : Fin n → ℚ) (l : List (Finset (Fin n))) (s : Finset (Fin n))
    (mem : s ∈ l) : total v s ≤ total v (bestCandidate v l) := by
  induction l with
  | nil => simp at mem
  | cons t ts ih =>
    rw [bestCandidate]
    split
    · rename_i h
      rcases List.mem_cons.mp mem with rfl|hs
      · exact le_rfl
      · exact (ih hs).trans h
    · rename_i h
      rcases List.mem_cons.mp mem with rfl|hs
      · exact le_of_not_ge h
      · exact ih hs

/-- Try every highest-valued included item and return the most valuable
rounded solution. Enumeration and density sorting are executable on rational
weights and values. -/
def solve (w v : Fin n → ℚ) (cap : ℚ) : Finset (Fin n) :=
  bestCandidate v ((List.finRange n).map (restricted w v cap))

theorem solve_feasible (w v : Fin n → ℚ) (hp : ∀ i, 0 < w i) (hv : ∀ i, 0 ≤ v i)
    (cap : ℚ) (capNonneg : 0 ≤ cap) (fit : ∀ j, w j≤cap) :
    total w (solve w v cap) ≤ cap := by
  rcases bestCandidate_mem v ((List.finRange n).map (restricted w v cap)) with empty|mem
  · simpa [solve,empty] using capNonneg
  · obtain ⟨j,_,e⟩ := List.mem_map.mp mem
    rw [solve,← e]
    exact restricted_feasible w v hp hv cap j (fit j)

theorem solve_ratio (w v : Fin n → ℚ) (hp : ∀ i, 0 < w i) (hv : ∀ i, 0 ≤ v i)
    (rank : ∀ i j, i≤j → v j≤v i)
    (cap : ℚ) (fit : ∀ j, w j≤cap) (S : Finset (Fin n)) (feasible : total w S≤cap) :
    total v S ≤ 2*total v (solve w v cap) := by
  by_cases ne : S.Nonempty
  · let j := S.min' ne
    have mem : j ∈ S := Finset.min'_mem _ _
    have least (i : Fin n) (hi : i ∈ S) : j≤i := Finset.min'_le _ _ hi
    have half := restricted_ratio w v hp hv rank cap j (fit j) S mem least feasible
    have best := bestCandidate_ge v ((List.finRange n).map (restricted w v cap))
      (restricted w v cap j) (List.mem_map.mpr ⟨j,by simp,rfl⟩)
    exact half.trans (mul_le_mul_of_nonneg_left best (by norm_num))
  · have e := Finset.not_nonempty_iff_eq_empty.mp ne
    rw [e]
    simp only [total,Finset.sum_empty]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => hv j)

end CLRS.ApproximationAlgorithms.Knapsack
