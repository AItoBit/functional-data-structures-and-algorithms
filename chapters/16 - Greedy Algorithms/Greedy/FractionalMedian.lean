import Greedy.FractionalLinear
import OrderStats.DetCost

namespace CLRS.Greedy.Fractional

variable {R : Type*} [Zero R] [LinearOrder R]

open OrderStats in
def medianDensity (xs : List (Item R)) : R :=
  (Det.select 5 (xs.map Item.density) (xs.length / 2)).getD 0

open OrderStats in
theorem median_rank (a : Item R) (xs : List (Item R)) :
    Det.IsRank ((a::xs).map Item.density) ((a::xs).length / 2) (medianDensity (a::xs)) := by
  obtain ⟨p,e,h⟩ := (Det.select_five ((a::xs).map Item.density)
    (i := (a::xs).length / 2) (by simp; omega)).1
  unfold medianDensity
  rw [e]
  exact h

open OrderStats in
def byFive : Median R where
  pick := medianDensity
  charge xs := (Det.run 5 (xs.map Item.density) (xs.length / 2)).2
  unit := 200
  member a xs := by
    obtain ⟨x,hx,e⟩ := List.mem_map.mp (Det.rank_mem (median_rank a xs))
    exact ⟨x,hx,e.symm⟩
  high a xs := by
    have h := (median_rank a xs).2
    have eq := Det.split_length (medianDensity (a::xs)) ((a::xs).map Item.density)
    simp only [Det.high,List.filter_map,List.length_map,Function.comp_def,List.length_cons] at eq
    simp only [List.length_cons] at h
    omega
  low a xs := by
    have h := (median_rank a xs).1
    rw [Det.countLT_eq] at h
    simp only [Det.low,List.filter_map,List.length_map,Function.comp_def,List.length_cons] at h
    omega
  charge_bound xs := by
    simpa only [List.length_map] using
      Det.run_linear 5 (Or.inl rfl) (xs.map Item.density) (xs.length / 2)

end CLRS.Greedy.Fractional
