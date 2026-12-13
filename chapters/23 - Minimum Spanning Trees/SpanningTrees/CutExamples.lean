import SpanningTrees.CutDecrease
import Mathlib.Tactic.FinCases

namespace CLRS.SpanningTrees.Triangle

def ends (e : Fin 3) : Fin 3 × Fin 3 :=
  if e=0 then (0,1) else if e=1 then (1,2) else (0,2)

def graph : Finset (Fin 3) := {0,1,2}
def t01 : Finset (Fin 3) := {0,1}
def t02 : Finset (Fin 3) := {0,2}
def t12 : Finset (Fin 3) := {1,2}

theorem connected01 : Connected ends t01 := by
  have a : Reach ends t01 0 1 := Reach.edge (e:=0) (by decide) (.inl rfl)
  have b : Reach ends t01 1 2 := Reach.edge (e:=1) (by decide) (.inl rfl)
  intro x y
  fin_cases x <;> fin_cases y <;> first | exact Reach.refl _ _ _ | exact a | exact b | exact a.symm | exact b.symm | exact a.trans b | exact b.symm.trans a.symm

theorem connected02 : Connected ends t02 := by
  have a : Reach ends t02 0 1 := Reach.edge (e:=0) (by decide) (.inl rfl)
  have b : Reach ends t02 0 2 := Reach.edge (e:=2) (by decide) (.inl rfl)
  intro x y
  fin_cases x <;> fin_cases y <;> first | exact Reach.refl _ _ _ | exact a | exact b | exact a.symm | exact b.symm | exact a.symm.trans b | exact b.symm.trans a

theorem connected12 : Connected ends t12 := by
  have a : Reach ends t12 1 2 := Reach.edge (e:=1) (by decide) (.inl rfl)
  have b : Reach ends t12 0 2 := Reach.edge (e:=2) (by decide) (.inl rfl)
  intro x y
  fin_cases x <;> fin_cases y <;> first | exact Reach.refl _ _ _ | exact a | exact b | exact a.symm | exact b.symm | exact b.trans a.symm | exact a.trans b.symm

theorem connected_cases (q : Finset (Fin 3)) (c : Connected ends q) :
    t01 ⊆ q ∨ t02 ⊆ q ∨ t12 ⊆ q := by
  have incident (v u : Fin 3) (ne : u ≠ v) : ∃ f ∈ q, Crosses ends (fun x => x=v) f :=
    reach_cross (c v u) rfl ne
  obtain ⟨f,hf,cf⟩ := incident 0 1 (by decide)
  obtain ⟨g,hg,cg⟩ := incident 1 0 (by decide)
  obtain ⟨h,hh,ch⟩ := incident 2 0 (by decide)
  fin_cases f <;> fin_cases g <;> fin_cases h <;>
    simp_all [t01,t02,t12,Finset.insert_subset_iff,Crosses,ends]

theorem tree01 : Tree ends t01 := by
  refine ⟨connected01,?_⟩
  intro e he h
  have q := connected_cases (t01.erase e) h
  have bad : ∀ f : Fin 3, f ∈ t01 → ¬ (t01 ⊆ t01.erase f ∨ t02 ⊆ t01.erase f ∨ t12 ⊆ t01.erase f) := by
    intro f
    fin_cases f <;> decide
  exact bad e he q

theorem all_trees (q : Finset (Fin 3)) (t : Tree ends q) :
    q=t01 ∨ q=t02 ∨ q=t12 := by
  rcases connected_cases q t.1 with h|h|h
  · exact .inl (tree_subset_eq t connected01 h).symm
  · exact .inr (.inl (tree_subset_eq t connected02 h).symm)
  · exact .inr (.inr (tree_subset_eq t connected12 h).symm)

def strictWeights (e : Fin 3) : ℤ := e.val+1
def tiedWeights (e : Fin 3) : ℤ := if e=2 then 2 else 1

theorem strict_optimal : Optimal ends strictWeights graph t01 := by
  refine ⟨by decide,tree01,?_⟩
  intro q sub t
  rcases all_trees q t with rfl|rfl|rfl <;> decide

theorem tied_unique (q : Finset (Fin 3)) (opt : Optimal ends tiedWeights graph q) : q=t01 := by
  have le := opt.2.2 t01 (by decide) tree01
  rcases all_trees q opt.2.1 with rfl|rfl|rfl
  · rfl
  · exact (by decide : ¬ weight tiedWeights t02 ≤ weight tiedWeights t01) le |>.elim
  · exact (by decide : ¬ weight tiedWeights t12 ≤ weight tiedWeights t01) le |>.elim

/-- Exercise 23.1-2: a safe edge can be heavier than another crossing edge. -/
theorem safe_not_light :
    Safe ends strictWeights graph ∅ 1 ∧ Crosses ends (fun x => x=1) 1 ∧
      ¬ Light ends strictWeights graph (fun x => x=1) 1 := by
  refine ⟨⟨t01,strict_optimal,by decide⟩,by unfold Crosses; decide,?_⟩
  intro h
  exact (by decide : ¬ strictWeights 1 ≤ strictWeights 0) (h.2.2 0 (by decide) (by unfold Crosses; decide))

theorem graph_not_tree : ¬ Tree ends graph := by
  intro ht
  exact (by decide : t01 ≠ graph) (tree_subset_eq ht connected01 (by decide))

/-- Exercise 23.1-4: with uniform weights every triangle edge is light on
some cut, but their union is cyclic. -/
theorem union_of_light_not_tree :
    (∀ e ∈ graph, ∃ side, Light ends (fun _ => 1) graph side e) ∧ ¬ Tree ends graph := by
  refine ⟨?_,graph_not_tree⟩
  intro e em
  have ne : (ends e).1 ≠ (ends e).2 := by fin_cases e <;> decide
  exact ⟨fun x => x=(ends e).1,em,.inl ⟨rfl,Ne.symm ne⟩,fun _ _ _ => le_rfl⟩

/-- Exercise 23.1-6 converse: a unique optimum can still have a tied cut. -/
theorem unique_with_tied_cut :
    Optimal ends tiedWeights graph t01 ∧
      (∀ q, Optimal ends tiedWeights graph q → q=t01) ∧
      Light ends tiedWeights graph (fun x => x=1) 0 ∧
      Light ends tiedWeights graph (fun x => x=1) 1 := by
  refine ⟨?_, tied_unique, ⟨by decide,by unfold Crosses; decide,?_⟩,⟨by decide,by unfold Crosses; decide,?_⟩⟩
  · refine ⟨by decide,tree01,?_⟩
    intro q sub t
    rcases all_trees q t with rfl|rfl|rfl <;> decide
  · intro f _ _
    fin_cases f <;> decide
  · intro f _ _
    fin_cases f <;> decide

/-- Exercise 23.1-7 counterexample: the three zero-weight edges together
are minimum among connected spanning edge sets but are not a tree. -/
theorem zero_weight_min_connected_not_tree :
    Connected ends graph ∧ (∀ q : Finset (Fin 3), weight (fun _ : Fin 3 => 0) graph ≤ weight (fun _ => 0) q) ∧
      ¬ Tree ends graph :=
  ⟨fun x y => (connected01 x y).mono (by decide),fun q => by simp [weight],graph_not_tree⟩

end CLRS.SpanningTrees.Triangle
