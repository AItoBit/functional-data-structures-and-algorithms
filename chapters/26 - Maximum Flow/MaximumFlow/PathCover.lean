import MaximumFlow.Matching
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Image

namespace CLRS.MaximumFlow.PathCover

open Matching

abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)

def Forward (m : Edges n) : Prop := ∀ p ∈ m, p.1.val < p.2.val

def next (m : Edges n) (u : Fin n) : Option (Fin n) :=
  (List.finRange n).find? fun v => decide ((u,v) ∈ m)

def previous (m : Edges n) (u : Fin n) : Option (Fin n) :=
  (List.finRange n).find? fun v => decide ((v,u) ∈ m)

theorem next_sound {m : Edges n} {u v : Fin n} (e : next m u = some v) : (u,v) ∈ m :=
  of_decide_eq_true (List.find?_some (p:=fun w => decide ((u,w) ∈ m)) e)

theorem previous_sound {m : Edges n} {u v : Fin n} (e : previous m u = some v) : (v,u) ∈ m :=
  of_decide_eq_true (List.find?_some (p:=fun w => decide ((w,u) ∈ m)) e)

theorem next_complete {m : Edges n} (good : IsMatching m) {u v : Fin n} (h : (u,v) ∈ m) :
    next m u = some v := by
  cases e : next m u with
  | none =>
    have none := List.find?_eq_none.mp (show (List.finRange n).find?
      (fun w => decide ((u,w) ∈ m)) = none from e)
    exact (none v (List.mem_finRange v) (decide_eq_true h)).elim
  | some z =>
    have eq := congrArg Prod.snd (good _ (next_sound e) _ h (.inl rfl))
    simpa [eq]

theorem previous_complete {m : Edges n} (good : IsMatching m) {u v : Fin n} (h : (v,u) ∈ m) :
    previous m u = some v := by
  cases e : previous m u with
  | none =>
    have none := List.find?_eq_none.mp (show (List.finRange n).find?
      (fun w => decide ((w,u) ∈ m)) = none from e)
    exact (none v (List.mem_finRange v) (decide_eq_true h)).elim
  | some z =>
    have eq := congrArg Prod.fst (good _ (previous_sound e) _ h (.inr rfl))
    simpa [eq]

inductive Reaches (m : Edges n) : Fin n → Fin n → Prop
  | refl (u : Fin n) : Reaches m u u
  | step : (a,b) ∈ m → Reaches m b c → Reaches m a c

def headOf (m : Edges n) (ord : Forward m) (u : Fin n) : Fin n :=
  match h : previous m u with
  | none => u
  | some v => headOf m ord v
termination_by u.val
decreasing_by exact ord _ (previous_sound h)

def chain (m : Edges n) (ord : Forward m) (u : Fin n) : List (Fin n) :=
  u :: (match h : next m u with
    | none => []
    | some v => chain m ord v)
termination_by n-u.val
decreasing_by have lt : u.val < v.val := ord _ (next_sound h); have := v.isLt; omega

theorem chain_iff {m : Edges n} (ord : Forward m) (good : IsMatching m) (u v : Fin n) :
    v ∈ chain m ord u ↔ Reaches m u v := by
  rw [chain.eq_def]
  cases h : next m u with
  | none =>
    constructor
    · simp [h]
      intro e
      subst v
      exact .refl _
    · intro p
      cases p with
      | refl => simp
      | step arc _ => have bad := next_complete good arc; rw [h] at bad; contradiction
  | some w =>
    simp only [h, List.mem_cons]
    rw [chain_iff ord good w v]
    constructor
    · rintro (rfl | reach)
      · exact .refl _
      · exact .step (next_sound h) reach
    · intro p
      cases p with
      | refl => exact .inl rfl
      | step arc tail =>
        have e := next_complete good arc
        rw [h] at e
        cases e
        exact .inr tail
termination_by n-u.val
decreasing_by have lt : u.val < w.val := ord _ (next_sound h); have := w.isLt; omega

theorem head_step {m : Edges n} (ord : Forward m) (good : IsMatching m)
    {a b : Fin n} (arc : (a,b) ∈ m) : headOf m ord b = headOf m ord a := by
  rw [headOf,previous_complete good arc]

theorem head_along {m : Edges n} (ord : Forward m) (good : IsMatching m)
    {a b : Fin n} (r : Reaches m a b) : headOf m ord b = headOf m ord a := by
  induction r with
  | refl => rfl
  | step arc _ ih => exact ih.trans (head_step ord good arc)

theorem Reaches.trans {m : Edges n} {a b c : Fin n} (l : Reaches m a b)
    (r : Reaches m b c) : Reaches m a c := by
  induction l with
  | refl => exact r
  | step e _ ih => exact .step e (ih r)

theorem head_spec {m : Edges n} (ord : Forward m) (u : Fin n) :
    previous m (headOf m ord u) = none ∧ Reaches m (headOf m ord u) u := by
  rw [headOf]
  cases h : previous m u with
  | none => exact ⟨h,.refl _⟩
  | some v =>
    obtain ⟨stop,reach⟩ := head_spec ord v
    exact ⟨stop, reach.trans (.step (previous_sound h) (.refl _))⟩
termination_by u.val
decreasing_by exact ord _ (previous_sound h)

def starters (m : Edges n) : List (Fin n) :=
  (List.finRange n).filter fun u => (previous m u).isNone

def cover (m : Edges n) (ord : Forward m) : List (List (Fin n)) :=
  (starters m).map (chain m ord)

theorem cover_exact {m : Edges n} (ord : Forward m) (good : IsMatching m) (v : Fin n) :
    ∃! root, root ∈ starters m ∧ v ∈ chain m ord root := by
  obtain ⟨stop, reach⟩ := head_spec ord v
  refine ⟨headOf m ord v, ⟨by simp [starters,stop], (chain_iff ord good _ _).mpr reach⟩, ?_⟩
  rintro r ⟨hr, hv⟩
  have eq := head_along ord good ((chain_iff ord good _ _).mp hv)
  have no : previous m r = none := by simpa [starters] using hr
  conv_rhs at eq => rw [headOf,no]
  exact eq.symm

def startSet (m : Edges n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)) \ m.image Prod.snd

theorem startSet_exact {m : Edges n} (good : IsMatching m) :
    (starters m).toFinset = startSet m := by
  ext u
  constructor
  · intro h
    have no : previous m u = none := by simpa [starters] using h
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    rintro e
    obtain ⟨⟨a,b⟩, mem, val⟩ := Finset.mem_image.mp e
    change b = u at val
    subst b
    have := previous_complete good mem
    rw [no] at this
    contradiction
  · intro h
    simp only [List.mem_toFinset,starters,List.mem_filter,List.mem_finRange,true_and]
    cases e : previous m u with
    | none => rfl
    | some v =>
      exact ((Finset.mem_sdiff.mp h).2 (Finset.mem_image.mpr
        ⟨(v,u), previous_sound e, rfl⟩)).elim

theorem count_exact {m : Edges n} (ord : Forward m) (good : IsMatching m) :
    (cover m ord).length = n-m.card := by
  have nodup : (starters m).Nodup := (List.nodup_finRange n).filter _
  rw [cover,List.length_map,← List.toFinset_card_of_nodup nodup,startSet_exact good,
    startSet, Finset.card_sdiff (Finset.subset_univ _),
    Finset.card_image_of_injOn (fun a ha b hb eq => good a ha b hb (.inr eq))]
  simp

/-- A maximum matching gives the fewest chains among all covers obtained
by choosing compatible graph edges. -/
theorem minimum_cover {g m c : Edges n} (forward : Forward g)
    (opt : Maximum g m) (sub : c ⊆ g) (good : IsMatching c) :
    (cover m (fun e h => forward e (opt.1 h))).length ≤
      (cover c (fun e h => forward e (sub h))).length := by
  rw [count_exact _ opt.2.1, count_exact _ good]
  have h := opt.2.2 c sub good
  omega

/-- Solve path cover for a graph whose vertices are supplied in topological order. -/
def solveCover (g : List (Fin n × Fin n)) (ord : Forward g.toFinset) : List (List (Fin n)) :=
  cover (solve g) (fun e he => ord e ((solve_maximum g).1 he))

theorem solveCover_minimum (g : List (Fin n × Fin n)) (ord : Forward g.toFinset)
    {c : Edges n} (sub : c ⊆ g.toFinset) (good : IsMatching c) :
    (solveCover g ord).length ≤ (cover c (fun e he => ord e (sub he))).length :=
  minimum_cover ord (solve_maximum g) sub good

end CLRS.MaximumFlow.PathCover
