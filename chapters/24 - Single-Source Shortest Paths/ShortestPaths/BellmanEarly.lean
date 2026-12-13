import ShortestPaths.BellmanExercises

namespace CLRS.ShortestPaths.Bellman

private def watchStep (p : Labels n × Bool) (e : Arc n) :=
  (relax p.1 e, p.2 || improves p.1 e)

private theorem watched_flag_mono (es : List (Arc n)) (d : Labels n) (b : Bool) :
    (es.foldl watchStep (d,b)).2 = false → b = false := by
  induction es generalizing d b with
  | nil => exact id
  | cons e es ih =>
    intro h
    change (es.foldl watchStep (relax d e,b || improves d e)).2 = false at h
    exact (Bool.or_eq_false_iff.mp (ih _ _ h)).1

theorem watched_false_stable (es : List (Arc n)) (d : Labels n)
    (h : (watchedPass es d).2 = false) :
    Stable es d := by
  induction es with
  | nil => intro e em; simp at em
  | cons e es ih =>
    change (es.foldl watchStep (relax d e,false || improves d e)).2 = false at h
    have result : improves d e = false := by
      simpa using watched_flag_mono es _ _ h
    have edge : ∀ c, Upper (d e.src) c → Upper (d e.dst) (c+e.weight) := by
      intro c hu
      have eq : relax d e e.dst = d e.dst := by simpa [improves] using result
      rw [← eq,relax,if_pos rfl]
      exact (upper_best _ _ _).mpr (.inr ((upper_extend _ _ _).mpr hu))
    rw [relax_of_stable edge,result] at h
    intro a am
    rcases List.mem_cons.mp am with rfl | m
    · exact edge
    · exact ih h _ m

theorem stable_iterate (es : List (Arc n)) (d : Labels n) (m : ℕ) (h : Stable es d) :
    (List.replicate m ()).foldl (fun x _ => pass es x) d = d := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ,List.foldl_cons,pass_of_stable h,ih]

/-- Early stopping preserves the full run's distance labels for any
supplied scan limit. -/
theorem early_first (es : List (Arc n)) (d : Labels n) (m : ℕ) :
    (early es m d).1 = (List.replicate m ()).foldl (fun x _ => pass es x) d := by
  induction m generalizing d with
  | zero => rfl
  | succ m ih =>
    cases h : watchedPass es d with
    | mk a changed =>
      have eq := watched_pass_first es d false
      change (watchedPass es d).1 = pass es d at eq
      rw [h] at eq
      change a = pass es d at eq
      rw [List.replicate_succ,List.foldl_cons,← eq]
      cases changed with
      | false =>
        have st := watched_false_stable es d (by simp [h])
        have aa : a = d := eq.trans (pass_of_stable st)
        subst a
        simp [early,h,aa,stable_iterate es d m st]
      | true =>
        simp only [early,h,if_true]
        exact ih a

theorem early_standard (es : List (Arc n)) (s : Fin n) (fuel : ℕ) :
    (early es fuel (initial s)).1 = labels es s fuel := by
  rw [early_first]
  change (List.replicate fuel ()).foldl _ (labels es s 0) = _
  rw [accumulated_labels,Nat.zero_add]

end CLRS.ShortestPaths.Bellman
