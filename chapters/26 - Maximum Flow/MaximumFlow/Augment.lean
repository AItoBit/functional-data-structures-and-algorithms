import MaximumFlow.Network
import MaximumFlow.AugmentPath

namespace CLRS.MaximumFlow

open scoped BigOperators
variable {V R : Type*} [Fintype V] [DecidableEq V] [AddCommGroup R]
  [LinearOrder R] [IsOrderedAddMonoid R]

/-- Unused forward capacity plus the cancellable flow in the reverse direction. -/
def residual (c f : Matrix V R) (u v : V) : R := c u v - f u v + f v u

def change (c f : Matrix V R) (d : R) (arcs : List (V × V)) (x y : V) : R :=
  if (x,y) ∈ arcs then min d (c x y - f x y)
  else if (y,x) ∈ arcs then -(d - min d (c y x - f y x))
  else 0

def augment (c f : Matrix V R) (d : R) (arcs : List (V × V)) : Matrix V R :=
  fun x y => f x y + change c f d arcs x y

def orientedShift (d : R) (arcs : List (V × V)) (x y : V) : R :=
  if (x,y) ∈ arcs then d else 0

omit [DecidableEq V] in
theorem residual_nonneg {c f : Matrix V R} {s t : V} (h : Feasible c f s t) (u v : V) :
    0 ≤ residual c f u v := add_nonneg (sub_nonneg.mpr (h.capacity u v)) (h.nonneg v u)

theorem augment_box {c f : Matrix V R} {d : R} {arcs : List (V × V)} {s t : V}
    (h : Feasible c f s t) (nonneg : 0 ≤ d)
    (bound : ∀ u v, (u,v) ∈ arcs → d ≤ residual c f u v) (u v : V) :
    0 ≤ augment c f d arcs u v ∧ augment c f d arcs u v ≤ c u v := by
  by_cases uv : (u,v) ∈ arcs
  · have hroom := sub_nonneg.mpr (h.capacity u v)
    have hmin : 0 ≤ min d (c u v - f u v) := le_min nonneg hroom
    have le : min d (c u v - f u v) ≤ c u v - f u v := min_le_right _ _
    simp only [augment,change,if_pos uv]
    exact ⟨add_nonneg (h.nonneg _ _) hmin, le_sub_iff_add_le'.mp le⟩
  · by_cases vu : (v,u) ∈ arcs
    · have hmin : min d (c v u - f v u) ≤ d := min_le_left _ _
      have b : d ≤ c v u - f v u + f u v := bound _ _ vu
      have remain : d - min d (c v u - f v u) ≤ f u v := by
        by_cases le : d ≤ c v u - f v u
        · rw [min_eq_left le, sub_self]
          exact h.nonneg _ _
        · rw [min_eq_right (le_of_not_ge le)]
          exact sub_le_iff_le_add'.mpr b
      have hc := h.capacity u v
      simp only [augment,change,if_neg uv,if_pos vu]
      rw [← sub_eq_add_neg]
      exact ⟨sub_nonneg.mpr remain, (sub_le_self _ (sub_nonneg.mpr hmin)).trans hc⟩
    · simpa [augment,change,uv,vu] using And.intro (h.nonneg u v) (h.capacity u v)

omit [Fintype V] [IsOrderedAddMonoid R] in
theorem antisym_change (c f : Matrix V R) (d : R) (arcs : List (V × V))
    (noRev : ∀ u v, (u,v) ∈ arcs → (v,u) ∉ arcs) (x y : V) :
    change c f d arcs x y - change c f d arcs y x =
      orientedShift d arcs x y - orientedShift d arcs y x := by
  by_cases xy : (x,y) ∈ arcs
  · have yx := noRev _ _ xy
    simp [change, orientedShift, xy, yx]
  · by_cases yx : (y,x) ∈ arcs
    · simp [change, orientedShift, xy, yx]
    · simp [change, orientedShift, xy, yx]

def pulse (d : R) (u v x y : V) : R :=
  if x = u ∧ y = v then d else 0

omit [Fintype V] [LinearOrder R] [IsOrderedAddMonoid R] in
theorem orientedShift_cons (d : R) {p : List (V × V)} {u v : V} (fresh : (u,v) ∉ p) (x y : V) :
    orientedShift d ((u,v)::p) x y = orientedShift d p x y + pulse d u v x y := by
  by_cases eq : x = u ∧ y = v
  · obtain ⟨rfl,rfl⟩ := eq
    simp [orientedShift,pulse,fresh]
  · simp [orientedShift, pulse, eq]

omit [LinearOrder R] [IsOrderedAddMonoid R] in
theorem net_pulse (d : R) (u v w : V) :
    net (pulse d u v) w = (if w = u then d else 0) - (if w = v then d else 0) := by
  have single (a : V) : (∑ x : V, if x = a then d else 0) = d := by
    calc
      _ = (if a = a then d else 0) := Finset.sum_eq_single a
        (fun b _ ne => if_neg ne) (fun h => (h (Finset.mem_univ _)).elim)
      _ = _ := if_pos rfl
  have row : (∑ x, pulse d u v w x) = if w = u then d else 0 := by
    by_cases h : w = u
    · simpa only [pulse, h, true_and, if_true] using single v
    · simp [pulse,h]
  have col : (∑ x, pulse d u v x w) = if w = v then d else 0 := by
    by_cases h : w = v
    · simpa only [pulse, h, and_true, if_true] using single u
    · simp [pulse,h]
  rw [net_eq_sub,row,col]

omit [LinearOrder R] [IsOrderedAddMonoid R] in
theorem net_orientedShift (d : R) {u : V} {xs : List V} (nd : (u::xs).Nodup) (w : V) :
    net (orientedShift d (pathArcs u xs)) w =
      (if w = u then d else 0) - (if w = pathEnd u xs then d else 0) := by
  induction xs generalizing u with
  | nil => simp [net, pathArcs, pathEnd, orientedShift]
  | cons v xs ih =>
    have eq : orientedShift d (pathArcs u (v::xs)) =
        fun a b => orientedShift d (pathArcs v xs) a b + pulse d u v a b := by
      exact funext fun a => funext (orientedShift_cons d (pathArcs_head_fresh nd) a)
    rw [eq,net_add,ih nd.tail,net_pulse]
    simp only [pathEnd]
    abel

theorem augment_net (c f : Matrix V R) (d : R) {u : V} {xs : List V}
    (nd : (u::xs).Nodup) (w : V) :
    net (augment c f d (pathArcs u xs)) w =
      net f w + ((if w = u then d else 0) - if w = pathEnd u xs then d else 0) := by
  unfold augment
  rw [net_add, ← net_orientedShift d nd w]
  congr 1
  unfold net
  exact Finset.sum_congr rfl fun v _ =>
    antisym_change c f d _ (fun _ _ h => pathArcs_noReverse nd h) w v

/-- Augmenting a simple residual path preserves feasibility and raises
the value by its positive bottleneck. -/
theorem augment_correct {c f : Matrix V R} {s t : V} (terminals : s ≠ t)
    (h : Feasible c f s t) {xs : List V} (finish : pathEnd s xs = t) (nd : (s::xs).Nodup)
    {d : R} (dn : 0 ≤ d) (bound : ∀ u v, (u,v) ∈ pathArcs s xs → d ≤ residual c f u v) :
    Feasible c (augment c f d (pathArcs s xs)) s t ∧
      value (augment c f d (pathArcs s xs)) s = value f s + d := by
  refine ⟨⟨fun u v => (augment_box h dn bound u v).1,
    fun u v => (augment_box h dn bound u v).2, ?_⟩, ?_⟩
  · intro w ws wt
    simp [augment_net c f d nd,finish,ws,wt,h.conserve w ws wt]
  · simp [value,augment_net c f d nd,finish,terminals]

/-- The nonexistence of a residual augmenting path yields the canonical
reachable-side cut certificate. -/
theorem residual_cut {c f : Matrix V R} {s t : V} (h : Feasible c f s t)
    (blocked : ¬ ResidualReach (fun u v => 0 < residual c f u v) s t) :
    ∃ S : Finset V, s ∈ S ∧ t ∉ S ∧ value f s = cutCapacity c S ∧ Maximum c f s t ∧
      ∀ T : Finset V, s ∈ T → t ∉ T → cutCapacity c S ≤ cutCapacity c T := by
  classical
  let S : Finset V := Finset.univ.filter fun u =>
    ResidualReach (fun u v => 0 < residual c f u v) s u
  have sm : s ∈ S := by simpa [S] using (ResidualReach.refl (P:=fun u v => 0 < residual c f u v) s)
  have tm : t ∉ S := by simpa [S] using blocked
  have sat (u v : V) (hu : u ∈ S) (hv : v ∉ S) : residual c f u v = 0 := by
    have reach : ResidualReach (fun u v => 0 < residual c f u v) s u := by simpa [S] using hu
    have missing : ¬ ResidualReach (fun u v => 0 < residual c f u v) s v := by simpa [S] using hv
    have le : residual c f u v ≤ 0 := le_of_not_gt (fun pos =>
      missing (reach.append (.prepend pos (.refl _))))
    exact le_antisymm le (residual_nonneg h u v)
  obtain ⟨eq,opt,minCut⟩ := saturated_certificate h sm tm
    (fun u hu v hv => by
      have room : c u v - f u v ≤ residual c f u v := le_add_of_nonneg_right (h.nonneg _ _)
      rw [sat u v hu hv] at room
      exact le_antisymm (h.capacity u v) (sub_nonpos.mp room))
    (fun u hu v hv => by
      have back : f v u ≤ residual c f u v := le_add_of_nonneg_left (sub_nonneg.mpr (h.capacity _ _))
      rw [sat u v hu hv] at back
      exact le_antisymm back (h.nonneg _ _))
  exact ⟨S,sm,tm,eq,opt,minCut⟩

end CLRS.MaximumFlow
