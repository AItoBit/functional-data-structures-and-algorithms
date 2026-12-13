import ComputationalGeometry.GrahamTurns
import Mathlib.Data.List.Perm.Subperm

namespace CLRS.ComputationalGeometry.Graham

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private def tangentGap (a : K) (q : Point K) : K := q.2-2*a*q.1+a^2

private theorem tangentGap_mix (a s t : K) (u v : Point K) (sum : s+t=1) :
    tangentGap a (s • u+t • v) = s*tangentGap a u+t*tangentGap a v := by
  obtain rfl : t=1-s := by linarith
  change (s*u.2+(1-s)*v.2)-2*a*(s*u.1+(1-s)*v.1)+a^2 = _
  unfold tangentGap
  ring

private theorem tangentFace_convex (a : K) :
    Convex K {q : Point K | 0 ≤ tangentGap a q ∧ (tangentGap a q = 0 → q=parabola a)} := by
  intro u hu v hv s t hs ht sum
  change (0 ≤ tangentGap a u ∧ _) at hu
  change (0 ≤ tangentGap a v ∧ _) at hv
  change 0 ≤ tangentGap a (s • u+t • v) ∧ _
  rw [tangentGap_mix _ _ _ _ _ sum]
  refine ⟨add_nonneg (mul_nonneg hs hu.1) (mul_nonneg ht hv.1),fun zero => ?_⟩
  have both := (add_eq_zero_iff_of_nonneg (mul_nonneg hs hu.1) (mul_nonneg ht hv.1)).mp zero
  rcases mul_eq_zero.mp both.1 with zs | zu
  · have e : t=1 := by linarith
    have zv : tangentGap a v = 0 := by simpa [e] using both.2
    simpa [zs,e] using hv.2 zv
  rcases mul_eq_zero.mp both.2 with zt | zv
  · have e : s=1 := by linarith
    simpa [zt,e] using hu.2 zu
  rw [hu.2 zu,hv.2 zv,← add_smul,sum,one_smul]

theorem parabola_extreme (l : List K) {a : K} (ha : a ∈ l) :
    parabola a ∈ (hull (l.map parabola)).extremePoints K := by
  have incl : hull (l.map parabola) ⊆
      {q : Point K | 0 ≤ tangentGap a q ∧ (tangentGap a q = 0 → q=parabola a)} := by
    apply hull_min (tangentFace_convex a)
    intro q hq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hq
    have gap : tangentGap a (parabola x)=(x-a)^2 := by unfold tangentGap parabola; dsimp; ring
    change 0 ≤ tangentGap a (parabola x) ∧ _
    rw [gap]
    refine ⟨sq_nonneg _,fun zero => ?_⟩
    have e : x=a := sub_eq_zero.mp (pow_eq_zero zero)
    exact congrArg parabola e
  rw [mem_extremePoints_iff_left]
  refine ⟨hull_mem_of_mem (List.mem_map_of_mem ha),fun u hu v hv h => ?_⟩
  obtain ⟨s,t,hs,ht,sum,eq⟩ := h
  have e := tangentGap_mix a s t u v sum
  have za : tangentGap a (parabola a)=0 := by unfold tangentGap parabola; dsimp; ring
  rw [eq,za] at e
  have a0 := (incl hu).1
  have b0 := (incl hv).1
  have x := (add_eq_zero_iff_of_nonneg (mul_nonneg hs.le a0) (mul_nonneg ht.le b0)).mp e.symm
  exact (incl hu).2 ((mul_eq_zero.mp x.1).resolve_left hs.ne')

/-- All distinct inputs survive the parabola hull reduction. -/
theorem parabola_hull_perm (l : List K) (nd : l.Nodup) :
    (run (l.map parabola)).Perm (l.map parabola) := by
  have runNd := (run_shape (l.map parabola)).1
  have injective : Function.Injective (parabola (K:=K)) := fun _ _ e => congrArg Prod.fst e
  apply (List.perm_ext_iff_of_nodup runNd (nd.map injective)).mpr
  intro q
  refine ⟨fun h => run_subset _ q h,fun h => ?_⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  exact (run_vertices _ _).mpr (parabola_extreme l ha)

/-- For nonnegative parabola points, bottom-left order is exactly abscissa order. -/
private theorem parabola_key_order {a b : K} (an : 0 ≤ a) (bn : 0 ≤ b)
    (h : bottomKey (parabola a) ≤ bottomKey (parabola b)) : a≤b := by
  rcases Prod.Lex.toLex_le_toLex.mp h with sq | ⟨_,le⟩
  · change a^2 < b^2 at sq
    by_contra! h
    have s := mul_nonneg (sub_nonneg.mpr h.le) (add_nonneg an bn)
    nlinarith
  · exact le

theorem parabola_hull_sorted (l : List K) (nonneg : ∀ x ∈ l, 0 ≤ x) :
    (run (l.map parabola)).Pairwise (fun a b => a.1 ≤ b.1) := by
  have sub := run_subset (l.map parabola)
  have old := sortBy_sorted bottomKey (l.map parabola)
  have perm := sortBy_perm bottomKey (l.map parabola)
  have all := run_ccw (l.map parabola)
  have nd := (run_shape (l.map parabola)).1
  cases eq : sortBy bottomKey (l.map parabola) with
  | nil => simp [run,eq]
  | cons p rest =>
    simp only [eq] at old perm
    let tail := (scanFrom [] (prepare p rest)).reverse
    have runEq : run (l.map parabola) = p::tail := by simp [run,eq,scanSorted,tail]
    rw [runEq] at sub all nd ⊢
    obtain ⟨a,ha,hpa⟩ := List.mem_map.mp (sub p (by simp))
    have reduced : ∀ q ∈ tail, ∃ b ∈ l, q=parabola b ∧ a<b := by
      intro q hq
      obtain ⟨b,hb,hbq⟩ := List.mem_map.mp (sub q (by simp [hq]))
      have neq := (List.nodup_cons.mp nd).1
      have n : p≠q := fun e => neq (e.symm ▸ hq)
      have key : bottomKey p ≤ bottomKey q := by
        rcases List.mem_cons.mp (perm.mem_iff.mpr (sub q (by simp [hq]))) with v | v
        · exact False.elim (n v.symm)
        · exact (List.pairwise_cons.mp old).1 q v
      rw [← hpa,← hbq] at key n
      refine ⟨b,hb,hbq.symm,lt_of_le_of_ne (parabola_key_order (nonneg a ha) (nonneg b hb) key) ?_⟩
      exact fun qeq => n (congrArg parabola qeq)
    have rays : tail.Pairwise (fun u v => 0 < orient p u v) :=
      List.pairwise_reverse.mp ((allTurns_append_last tail.reverse p).mp (by simpa using all)).1
    apply List.pairwise_cons.mpr
    refine ⟨?_,?_⟩
    · intro q h
      obtain ⟨b,_,rfl,lt⟩ := reduced q h
      exact hpa ▸ lt.le
    · apply List.pairwise_iff_getElem.mpr
      intro i j hi hj lt
      have turn := List.pairwise_iff_getElem.mp rays i j hi hj lt
      obtain ⟨x,_,hx,ax⟩ := reduced _ (List.getElem_mem hi)
      obtain ⟨y,_,hy,ay⟩ := reduced _ (List.getElem_mem hj)
      rw [hx,hy,← hpa,parabola_turn] at turn
      rw [hx,hy]
      exact (sub_pos.mp (pos_of_mul_pos_right turn (mul_pos (sub_pos.mpr ax) (sub_pos.mpr ay)).le)).le

/-- Sorting by an ordered convex hull of lifted distinct nonnegative keys. -/
def sortViaHull (l : List K) : List K := (run (l.map parabola)).map Prod.fst

theorem sortViaHull_correct (l : List K) (nd : l.Nodup) (nonneg : ∀ x ∈ l, 0 ≤ x) :
    (sortViaHull l).Perm l ∧ (sortViaHull l).Pairwise (· ≤ ·) := by
  unfold sortViaHull
  have perm := (parabola_hull_perm l nd).map Prod.fst
  refine ⟨?_,List.pairwise_map.mpr (parabola_hull_sorted l nonneg)⟩
  simpa [List.map_map,Function.comp_def,parabola] using perm

end CLRS.ComputationalGeometry.Graham
