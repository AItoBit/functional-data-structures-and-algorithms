import OrderStats.ExercisesCut
import OrderStats.ExercisesPipeline
import Mathlib.Data.Prod.Lex

/-! # Closest wells and the optimal pipeline

The first selection finds a median. A second selection uses absolute
distance as the first part of its key, so all ties are admissible.
-/
namespace CLRS.OrderStats.Exercises

def pipeline (sel : Selector ℝ) (ys : List ℝ) : Option ℝ :=
  sel.run ys (ys.length/2)

theorem pipeline_select (sel : Selector ℝ) (ys : List ℝ) (h : 0 < ys.length) :
    ∃ m, pipeline sel ys = some m ∧ ∀ t, distance m ys ≤ distance t ys := by
  let c := sel.cut ys (ys.length/2) (by omega)
  let m := c.pivot
  have E := c.lowLength
  have F := c.highLength
  have H := sel.valid ys (ys.length/2) (by omega)
  obtain ⟨x,hx,_⟩ := H
  have eq : c.pivot = x := by simp [c,Selector.cut,hx]
  refine ⟨m,by simpa [m,eq,pipeline] using hx,?_⟩
  exact pipeline_optimal c.perm c.lowOrder c.highOrder ⟨by omega,by omega⟩

abbrev DistKey := ℝ ×ₗ ℝ

def decorate (m y : ℝ) : DistKey := toLex (|y-m|,y)

theorem decorate_fst {m x y : ℝ} (h : decorate m x ≤ decorate m y) :
    |x-m| ≤ |y-m| := Prod.Lex.monotone_fst _ _ h

noncomputable def closest (sel : Selector ℝ) (ds : Selector DistKey) (ys : List ℝ) (k : ℕ)
    (hk : 0 < k) (hle : k ≤ ys.length) : ℝ × List ℝ × List ℝ :=
  let m := (sel.cut ys (ys.length/2) (by omega)).pivot
  let xy := ys.map (decorate m)
  let c := ds.cut xy (k-1) (by simp [xy]; omega)
  (m,(c.low ++ [c.pivot]).map (fun a => (ofLex a).2),c.high.map (fun a => (ofLex a).2))

theorem closest_spec (sel : Selector ℝ) (ds : Selector DistKey) (ys : List ℝ) (k : ℕ)
    (hk : 0 < k) (hle : k ≤ ys.length) :
    let z := closest sel ds ys k hk hle
    (∀ t, distance z.1 ys ≤ distance t ys) ∧ z.2.1.length = k ∧
      (z.2.1 ++ z.2.2).Perm ys ∧
      (∀ a ∈ z.2.1, ∀ b ∈ z.2.2, |a-z.1| ≤ |b-z.1|) := by
  let med := sel.cut ys (ys.length/2) (by omega)
  let m := med.pivot
  let xy := ys.map (decorate m)
  let c := ds.cut xy (k-1) (by simp [xy]; omega)
  let back := fun a : DistKey => (ofLex a).2
  change (∀ t, distance m ys ≤ distance t ys) ∧
    ((c.low ++ [c.pivot]).map back).length = k ∧
    ((c.low ++ [c.pivot]).map back ++ c.high.map back).Perm ys ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · have E := med.lowLength
    have F := med.highLength
    exact pipeline_optimal med.perm med.lowOrder med.highOrder ⟨by omega,by omega⟩
  · simp [c.lowLength]; omega
  · simpa [back,xy,decorate,List.map_map,Function.comp_def,List.append_assoc] using c.perm.map back
  · intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    have e : x ≤ y := by
      rcases List.mem_append.mp hx with hx|hx
      · exact (c.lowOrder x hx).trans (c.highOrder y hy)
      · rw [List.mem_singleton.mp hx]; exact c.highOrder y hy
    have q := Prod.Lex.monotone_fst x y e
    have HX : x ∈ xy := c.perm.mem_iff.mp (by
      have H := List.mem_append_left c.high hx
      simpa only [List.append_assoc,List.singleton_append] using H)
    have HY : y ∈ xy := c.perm.mem_iff.mp (List.mem_append_right _ (List.mem_cons_of_mem _ hy))
    obtain ⟨jx,_,rfl⟩ := List.mem_map.mp HX
    obtain ⟨jy,_,rfl⟩ := List.mem_map.mp HY
    exact q

end CLRS.OrderStats.Exercises
