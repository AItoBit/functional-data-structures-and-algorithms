import ComputationalGeometry.Core
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

namespace CLRS.ComputationalGeometry.Closest

/-- All pairs of different occurrences, oriented by list order. Coincident
coordinates are allowed. -/
def pairs : List α → List (α × α)
  | [] => []
  | a::as => as.map (a,·) ++ pairs as

def across (l r : List α) : List (α × α) :=
  l.flatMap fun a => r.map (a,·)

theorem mem_across {l r : List α} {a b : α} :
    (a,b) ∈ across l r ↔ a ∈ l ∧ b ∈ r := by
  simp [across, List.mem_flatMap, List.mem_map, Prod.mk.injEq, and_comm,
    and_left_comm, and_assoc]

theorem mem_pairs_split {l r : List α} {v : α × α} :
    v ∈ pairs (l++r) ↔ v ∈ pairs l ∨ v ∈ pairs r ∨ v ∈ across l r := by
  obtain ⟨a,b⟩ := v
  induction l with
  | nil => simp [pairs,across]
  | cons x xs ih =>
    simp only [List.cons_append,pairs,List.mem_append,ih,mem_across,List.mem_cons,
      List.map_append]
    simp only [List.mem_map,Prod.mk.injEq,exists_eq_right_right, or_and_right]
    tauto

theorem mem_pairs_coordinates {l : List α} {a b : α} (h : (a,b) ∈ pairs l) :
    a ∈ l ∧ b ∈ l := by
  induction l with
  | nil => simp [pairs] at h
  | cons x xs ih =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨y,hy,eq⟩ := List.mem_map.mp h
      cases eq
      exact ⟨List.mem_cons_self ..,List.mem_cons_of_mem _ hy⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1,List.mem_cons_of_mem _ (ih h).2⟩

variable {α V : Type} [LinearOrder V]

def Selects (cost : α → V) (out : Option α) (candidates : α → Prop) : Prop :=
  (∀ a, out = some a → candidates a) ∧
  ∀ c, candidates c → ∃ a, out = some a ∧ cost a ≤ cost c

def minimum (cost : α → V) (a b : Option α) : Option α :=
  match a, b with
  | none, r => r
  | l, none => l
  | some l, some r => if cost l ≤ cost r then some l else some r

theorem minimum_selects (cost : α → V) {a b : Option α} {p q : α → Prop}
    (A : Selects cost a p) (B : Selects cost b q) :
    Selects cost (minimum cost a b) (fun c => p c ∨ q c) := by
  cases a with
  | none =>
    have e : minimum cost none b = b := by cases b <;> rfl
    rw [e]
    refine ⟨fun c h => Or.inr (B.1 c h),fun c h => ?_⟩
    rcases h with h | h
    · obtain ⟨_,hf,_⟩ := A.2 c h
      cases hf
    · exact B.2 c h
  | some i =>
    cases b with
    | none =>
      refine ⟨fun c h => Or.inl (A.1 c h),fun c h => ?_⟩
      rcases h with h | h
      · exact A.2 c h
      · obtain ⟨_,hf,_⟩ := B.2 c h
        cases hf
    | some j =>
      have ai (c) (h : p c) : cost i ≤ cost c := by
        obtain ⟨v,hv,le⟩ := A.2 c h
        cases hv
        exact le
      have bj (c) (h : q c) : cost j ≤ cost c := by
        obtain ⟨v,hv,le⟩ := B.2 c h
        cases hv
        exact le
      change Selects cost (if cost i ≤ cost j then some i else some j) _
      split
      · rename_i h
        exact ⟨fun c hc => Or.inl (A.1 c hc),fun c hc =>
          ⟨i,rfl,hc.elim (ai c) (fun q => h.trans (bj c q))⟩⟩
      · rename_i h
        exact ⟨fun c hc => Or.inr (B.1 c hc),fun c hc =>
          ⟨j,rfl,hc.elim (fun p => (le_of_not_ge h).trans (ai c p)) (bj c)⟩⟩

def select (cost : α → V) : List α → Option α
  | [] => none
  | a::as => minimum cost (some a) (select cost as)

theorem select_correct (cost : α → V) (l : List α) :
    Selects cost (select cost l) (· ∈ l) := by
  induction l with
  | nil => simp [Selects,select]
  | cons x xs ih =>
    have lone : Selects cost (some x) (fun c => c=x) := by
      exact ⟨fun c h => (Option.some.inj h).symm,fun c h => ⟨x,rfl,h ▸ le_rfl⟩⟩
    simpa only [select,List.mem_cons] using minimum_selects cost lone ih

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

abbrev Candidate (K : Type) := Point K × Point K

/-- The only metric-specific fact needed for the strip reduction is that the
horizontal displacement gives a lower bound. -/
structure Metric (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  cost : Candidate K → K
  width : K → K
  strip : ∀ {a b : Point K} {cut d : K}, a.1 ≤ cut → cut ≤ b.1 → cost (a,b) < d →
    width (a.1-cut) < d ∧ width (b.1-cut) < d

def inStrip (metric : Metric K) (cut : K) (best : Option (Candidate K)) (p : Point K) : Bool :=
  match best with
  | none => true
  | some v => decide (metric.width (p.1-cut) < metric.cost v)

def combine (metric : Metric K) (cut : K) (best : Option (Candidate K)) (l r : List (Point K)) :=
  minimum metric.cost best
    (select metric.cost (across (l.filter (inStrip metric cut best)) (r.filter (inStrip metric cut best))))

theorem combine_correct (metric : Metric K) (cut : K) (l r : List (Point K))
    (best : Option (Candidate K))
    (h : Selects metric.cost best (fun c => c ∈ pairs l ∨ c ∈ pairs r))
    (hl : ∀ p ∈ l, p.1 ≤ cut) (hr : ∀ p ∈ r, cut ≤ p.1) :
    Selects metric.cost (combine metric cut best l r) (· ∈ pairs (l++r)) := by
  let ls := l.filter (inStrip metric cut best)
  let rs := r.filter (inStrip metric cut best)
  have both := minimum_selects metric.cost h (select_correct metric.cost (across ls rs))
  constructor
  · intro c hc
    have H := both.1 c hc
    rw [mem_pairs_split]
    rcases H with (a|b)|cross
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · obtain ⟨a,b⟩ := c
      obtain ⟨ha,hb⟩ := mem_across.mp cross
      exact Or.inr (Or.inr (mem_across.mpr ⟨List.mem_of_mem_filter ha,List.mem_of_mem_filter hb⟩))
  · intro c hc
    rw [mem_pairs_split] at hc
    rcases hc with hleft|hright|cross
    · exact both.2 c (Or.inl (Or.inl hleft))
    · exact both.2 c (Or.inl (Or.inr hright))
    · obtain ⟨a,b⟩ := c
      obtain ⟨ha,hb⟩ := mem_across.mp cross
      cases e : best with
      | none =>
        rw [← e]
        apply both.2 (a,b) ∘ Or.inr ∘ mem_across.mpr
        exact ⟨List.mem_filter.mpr ⟨ha,by simp [inStrip,e]⟩,
          List.mem_filter.mpr ⟨hb,by simp [inStrip,e]⟩⟩
      | some v =>
        rw [← e]
        by_cases close : metric.cost (a,b) < metric.cost v
        · have e' := metric.strip (hl a ha) (hr b hb) close
          apply both.2 (a,b) ∘ Or.inr ∘ mem_across.mpr
          exact ⟨List.mem_filter.mpr ⟨ha,by simpa [inStrip,e] using e'.1⟩,
            List.mem_filter.mpr ⟨hb,by simpa [inStrip,e] using e'.2⟩⟩
        · obtain ⟨ans,he,le⟩ := both.2 v (Or.inl (h.1 v e))
          exact ⟨ans,he,le.trans (le_of_not_gt close)⟩

def medianCut (xs : List (Point K)) (k : ℕ) : K :=
  (((xs.drop k).head?).map Prod.fst).getD 0

def divideSorted (metric : Metric K) (xs : List (Point K)) : Option (Candidate K) :=
  if h : xs.length ≤ 3 then select metric.cost (pairs xs)
  else
    let k := (xs.length+1)/2
    let l := xs.take k
    let r := xs.drop k
    let best := minimum metric.cost (divideSorted metric l) (divideSorted metric r)
    combine metric (medianCut xs k) best l r
termination_by xs.length
decreasing_by all_goals simp only [List.length_take,List.length_drop]; omega

theorem cut_bounds {xs : List (Point K)} {k : ℕ} (hk : k < xs.length)
    (hx : xs.Pairwise (fun a b => a.1 ≤ b.1)) :
    (∀ p ∈ xs.take k, p.1 ≤ medianCut xs k) ∧
    (∀ p ∈ xs.drop k, medianCut xs k ≤ p.1) := by
  cases h : xs.drop k with
  | nil =>
    have n : (xs.drop k).length = 0 := by rw [h]; rfl
    simp only [List.length_drop] at n
    omega
  | cons p ys =>
    have c : medianCut xs k = p.1 := by simp [medianCut,h]
    constructor
    · intro a ha
      rw [c]
      exact hx.rel_of_mem_take_of_mem_drop ha (by rw [h]; simp)
    · intro a ha
      have hh := hx.drop (i:=k)
      rw [h,List.pairwise_cons] at hh
      rw [c]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact le_rfl
      · exact hh.1 a ha

theorem divideSorted_correct (metric : Metric K) (xs : List (Point K))
    (hx : xs.Pairwise (fun a b => a.1 ≤ b.1)) :
    Selects metric.cost (divideSorted metric xs) (· ∈ pairs xs) := by
  rw [divideSorted]
  split
  · exact select_correct _ _
  · rename_i h
    let k := (xs.length+1)/2
    let l := xs.take k
    let r := xs.drop k
    have kl : k < xs.length := by dsimp [k]; omega
    have lr : 0 < k := by dsimp [k]; omega
    have lt_l : l.length < xs.length := by dsimp [l]; rw [List.length_take]; omega
    have lt_r : r.length < xs.length := by dsimp [r]; rw [List.length_drop]; omega
    have A := divideSorted_correct metric l (hx.take (i:=k))
    have B := divideSorted_correct metric r (hx.drop (i:=k))
    have cut := cut_bounds kl hx
    have goal := combine_correct metric (medianCut xs k) l r _ (minimum_selects _ A B) cut.1 cut.2
    simpa only [l,r,List.take_append_drop] using goal
termination_by xs.length
decreasing_by
  all_goals simp only [List.length_take,List.length_drop]; omega

end CLRS.ComputationalGeometry.Closest
