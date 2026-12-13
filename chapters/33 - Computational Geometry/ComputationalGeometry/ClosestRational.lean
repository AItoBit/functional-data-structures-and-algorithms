import ComputationalGeometry.ClosestFast
import Mathlib.Data.Rat.Cast.Order

namespace CLRS.ComputationalGeometry.Closest

def liftPoint (p : Point ℚ) : Point ℝ := (p.1,p.2)
def liftPair (p : Candidate ℚ) : Candidate ℝ := (liftPoint p.1,liftPoint p.2)
def liftTag (p : TaggedPoint ℚ) : TaggedPoint ℝ := (p.1,liftPoint p.2)

theorem liftPoint_injective : Function.Injective liftPoint := by
  intro a b h
  exact Prod.ext (Rat.cast_injective (congrArg Prod.fst h))
    (Rat.cast_injective (congrArg Prod.snd h))

theorem liftPair_injective : Function.Injective liftPair := by
  intro a b h
  exact Prod.ext (liftPoint_injective (congrArg Prod.fst h))
    (liftPoint_injective (congrArg Prod.snd h))

@[simp] theorem liftPoint_x (p : Point ℚ) : (liftPoint p).1 = (p.1 : ℝ) := rfl
@[simp] theorem liftPoint_y (p : Point ℚ) : (liftPoint p).2 = (p.2 : ℝ) := rfl

@[simp] theorem lift_cost (c : Candidate ℚ) :
    euclidean.cost (liftPair c) = ((euclidean (K:=ℚ)).cost c : ℝ) := by
  simp [euclidean,liftPair,distanceSq]

theorem map_pairs (f : α → β) (l : List α) :
    (pairs l).map (fun c => (f c.1,f c.2)) = pairs (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [pairs,List.map_append,List.map_map,Function.comp_def,ih]

theorem map_followingSeven (f : α → β) (l : List α) :
    (followingSeven l).map (fun c => (f c.1,f c.2)) = followingSeven (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [followingSeven,List.map_append,List.map_map,Function.comp_def,ih,← List.map_take]

theorem map_minimum (p q : Option (Candidate ℚ)) :
    (minimum euclidean.cost p q).map liftPair =
      minimum euclidean.cost (p.map liftPair) (q.map liftPair) := by
  cases p with
  | none => cases q <;> rfl
  | some a =>
    cases q with
    | none => rfl
    | some b =>
      simp only [minimum,Option.map_some',lift_cost]
      by_cases good : euclidean.cost a ≤ euclidean.cost b
      · have realGood : ((euclidean.cost a : ℚ) : ℝ) ≤ ((euclidean.cost b : ℚ) : ℝ) :=
          Rat.cast_le.mpr good
        rw [if_pos good,if_pos realGood]; rfl
      · have realBad : ¬ ((euclidean.cost a : ℚ) : ℝ) ≤ ((euclidean.cost b : ℚ) : ℝ) :=
          fun b => good (Rat.cast_le.mp b)
        rw [if_neg good,if_neg realBad]; rfl

theorem map_select (l : List (Candidate ℚ)) :
    (select euclidean.cost l).map liftPair = select euclidean.cost (l.map liftPair) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [select,List.map_cons,map_minimum,Option.map_some',ih]

theorem map_mergedTags (l r : List (Point ℚ)) :
    (mergedTags l r).map liftTag = mergedTags (l.map liftPoint) (r.map liftPoint) := by
  unfold mergedTags
  rw [List.map_merge (s:=fun a b : TaggedPoint ℝ => tagOrder a b)]
  · simp [List.map_map,Function.comp_def,liftTag]
  · intro a _ b _
    simp [tagOrder,yOrder,liftTag]

theorem map_taggedStrip (cut d : ℚ) (l r : List (Point ℚ)) :
    (taggedStrip cut d l r).map liftTag = taggedStrip (cut : ℝ) (d : ℝ) (l.map liftPoint) (r.map liftPoint) := by
  unfold taggedStrip
  rw [← map_mergedTags,List.filter_map]
  have hh : (fun a : TaggedPoint ℚ => decide ((a.2.1-cut)^2 < d)) =
      (fun a : TaggedPoint ℝ => decide ((a.2.1-(cut : ℝ))^2 < (d : ℝ))) ∘ liftTag := by
    funext a
    change decide ((a.2.1-cut)^2 < d) = decide ((((a.2.1 : ℚ) : ℝ)-(cut : ℝ))^2 < (d : ℝ))
    apply Bool.eq_iff_iff.mpr
    simp [← Rat.cast_sub,← Rat.cast_pow]
  rw [hh]

theorem map_candidates (cut d : ℚ) (l r : List (Point ℚ)) :
    (candidatesSeven cut d l r).map liftPair =
      candidatesSeven (cut : ℝ) (d : ℝ) (l.map liftPoint) (r.map liftPoint) := by
  unfold candidatesSeven
  rw [← map_taggedStrip,← map_followingSeven]
  simp [List.map_map,Function.comp_def,liftTag,liftPair]

theorem map_combine (cut : ℚ) (p : Option (Candidate ℚ)) (l r : List (Point ℚ)) :
    (combineSeven cut p l r).map liftPair =
      combineSeven (cut : ℝ) (p.map liftPair) (l.map liftPoint) (r.map liftPoint) := by
  cases p with
  | none =>
    simp only [combineSeven,Option.map_none',map_select, ← List.map_append]
    rw [← map_pairs liftPoint]
    rfl
  | some a =>
    simp only [combineSeven,map_minimum,map_select,Option.map_some',map_candidates,lift_cost]

theorem map_cut (xs : List (Point ℚ)) (k : ℕ) :
    ((medianCut (K:=ℚ) xs k : ℚ) : ℝ) = medianCut (xs.map liftPoint) k := by
  unfold medianCut
  rw [← List.map_drop]
  cases xs.drop k <;> simp [liftPoint]

theorem map_byY (l r : List (Point ℚ)) :
    (((mergedTags l r).map Prod.snd).map liftPoint) =
      (mergedTags (l.map liftPoint) (r.map liftPoint)).map Prod.snd := by
  rw [← map_mergedTags]
  simp [List.map_map,Function.comp_def,liftTag]

theorem divideFast_lift (xs : List (Point ℚ)) :
    (divideFast (xs.map liftPoint)).byY = (divideFast xs).byY.map liftPoint ∧
    (divideFast (xs.map liftPoint)).pair = (divideFast xs).pair.map liftPair := by
  rw [divideFast,divideFast]
  simp only [List.length_map]
  split
  · simp only [Result.byY,Result.pair,map_select]
    constructor
    · symm
      apply List.map_mergeSort
      intro a _ b _
      simp [yOrder]
    · rw [← map_pairs liftPoint]
      rfl
  · rename_i h
    let k := (xs.length+1)/2
    let l := xs.take k
    let r := xs.drop k
    have llt : l.length < xs.length := by dsimp [l,k]; rw [List.length_take]; omega
    have rlt : r.length < xs.length := by dsimp [r,k]; rw [List.length_drop]; omega
    obtain ⟨hl,pl⟩ := divideFast_lift l
    obtain ⟨hr,pr⟩ := divideFast_lift r
    simp only [← List.map_take,← List.map_drop,Result.byY,Result.pair,← map_cut]
    change ((mergedTags (divideFast (l.map liftPoint)).byY (divideFast (r.map liftPoint)).byY).map Prod.snd) = _ ∧ _
    rw [hl,hr,← map_byY]
    constructor
    · rfl
    · rw [pl,pr,← map_minimum,← map_combine]
termination_by xs.length
decreasing_by all_goals simp only [List.length_take,List.length_drop]; omega

theorem runFast_lift (xs : List (Point ℚ)) :
    runFast (xs.map liftPoint) = (runFast xs).map liftPair := by
  have P : (sortX xs).map liftPoint = sortX (xs.map liftPoint) := by
    unfold sortX
    apply List.map_mergeSort
    intro a _ b _
    simp
  rw [runFast,← P, (divideFast_lift _).2]
  rfl

theorem lifted_pair_back {xs : List (Point ℚ)} {a b : Point ℚ}
    (h : (liftPoint a,liftPoint b) ∈ pairs (xs.map liftPoint)) :
    (a,b) ∈ pairs xs := by
  change liftPair (a,b) ∈ pairs (xs.map liftPoint) at h
  rw [← map_pairs liftPoint] at h
  obtain ⟨c,hc,e⟩ := List.mem_map.mp h
  have e' : liftPair c = liftPair (a,b) := e
  exact (liftPair_injective e') ▸ hc

theorem runFast_rat_correct (xs : List (Point ℚ)) :
    Selects euclidean.cost (runFast xs) (UnorderedIn xs) := by
  have H := runFast_correct (xs.map liftPoint)
  rw [runFast_lift] at H
  constructor
  · intro c e
    have h := H.1 (liftPair c) (by rw [e]; rfl)
    obtain ⟨a,b⟩ := c
    exact h.elim (fun h => Or.inl (lifted_pair_back h)) (fun h => Or.inr (lifted_pair_back h))
  · intro c h
    have h' : UnorderedIn (xs.map liftPoint) (liftPair c) := by
      obtain ⟨a,b⟩ := c
      exact h.elim (fun h => Or.inl (mem_pairs_map liftPoint h))
        (fun h => Or.inr (mem_pairs_map liftPoint h))
    obtain ⟨a,e,le⟩ := H.2 (liftPair c) h'
    cases R : runFast xs with
    | none => simp [R] at e
    | some v =>
      simp only [R,Option.map_some',Option.some.injEq] at e
      subst a
      rw [lift_cost,lift_cost,Rat.cast_le] at le
      exact ⟨v,rfl,le⟩

end CLRS.ComputationalGeometry.Closest
