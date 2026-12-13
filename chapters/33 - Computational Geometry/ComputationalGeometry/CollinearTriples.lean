import ComputationalGeometry.PolarSort

namespace CLRS.ComputationalGeometry

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Orient an undirected line into the upper half-plane, using the positive
horizontal ray for horizontal lines. -/
def upperRay (u : Point K) : Point K :=
  if 0 < u.2 ∨ u.2 = 0 ∧ 0 < u.1 then u else (-u.1,-u.2)

private theorem upperRay_good (u : Point K) (h : u ≠ (0,0)) :
    0 < (upperRay u).2 ∨ (upperRay u).2 = 0 ∧ 0 < (upperRay u).1 := by
  unfold upperRay
  split
  · assumption
  · rename_i hn
    simp only [Prod.fst,Prod.snd,neg_pos,neg_eq_zero]
    by_cases hz : u.2 = 0
    · have hnx : u.1 ≠ 0 := fun hx => h (Prod.ext hx hz)
      exact Or.inr ⟨hz,lt_of_le_of_ne (le_of_not_gt (fun hp => hn (Or.inr ⟨hz,hp⟩))) hnx⟩
    · exact Or.inl (lt_of_le_of_ne (le_of_not_gt (fun hp => hn (Or.inl hp))) hz)

private theorem upperRay_sector {u : Point K}
    (h : 0 < u.2 ∨ u.2 = 0 ∧ 0 < u.1) :
    (polarSector u = 0 ∧ 0 < u.1 ∧ 0 ≤ u.2) ∨
    (polarSector u = 1 ∧ u.1 ≤ 0 ∧ 0 < u.2) := by
  by_cases hx : 0 < u.1
  · have hy : 0 ≤ u.2 := h.elim le_of_lt (fun e => le_of_eq e.1.symm)
    exact Or.inl ⟨by simp [polarSector,hx,hy],hx,hy⟩
  · have hy : 0 < u.2 := h.resolve_right (fun e => hx e.2)
    exact Or.inr ⟨by simp [polarSector,hx,hy],le_of_not_gt hx,hy⟩

private theorem upperRay_collinear (u v : Point K) :
    orient (0,0) (upperRay u) (upperRay v) = 0 ↔ orient (0,0) u v = 0 := by
  unfold upperRay
  split <;> split <;> simp [orient] <;> (constructor <;> intro h <;> linarith)

private theorem centered_orient (o p q : Point K) :
    orient (0,0) (centered o p) (centered o q) = orient o p q := by
  simp [centered,orient]

def lineRays (o p : Point K) : Point K := upperRay (centered o p)

private theorem lineRays_good {o p : Point K} (ne : p ≠ o) :
    0 < (lineRays o p).2 ∨ (lineRays o p).2 = 0 ∧ 0 < (lineRays o p).1 := by
  apply upperRay_good
  intro eq
  apply ne
  exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst eq)) (sub_eq_zero.mp (congrArg Prod.snd eq))

def lineRayLE (o p q : Point K) : Prop := polarLE (lineRays o p) (lineRays o q)

instance (o p q : Point K) : Decidable (lineRayLE o p q) :=
  inferInstanceAs (Decidable (polarLE _ _))

theorem lineRayLE_total (o p q : Point K) : lineRayLE o p q ∨ lineRayLE o q p :=
  polarLE_total _ _

theorem lineRayLE_trans {o p q r : Point K} (h : lineRayLE o p q) (g : lineRayLE o q r) :
    lineRayLE o p r := polarLE_trans h g

private theorem cross_different_upper {u v : Point K}
    (ux : 0 < u.1) (uy : 0 ≤ u.2) (vx : v.1 ≤ 0) (vy : 0 < v.2) :
    0 < orient (0,0) u v := by
  unfold orient
  simp only [sub_zero]
  linarith [mul_pos ux vy,mul_nonpos_of_nonneg_of_nonpos uy vx]

theorem lineRayLE_tie {o p q : Point K} (hp : p ≠ o) (hq : q ≠ o) :
    (lineRayLE o p q ∧ lineRayLE o q p) ↔ orient o p q = 0 := by
  have zero : orient (0,0) (lineRays o p) (lineRays o q) = 0 ↔ orient o p q = 0 := by
    unfold lineRays
    rw [upperRay_collinear,centered_orient]
  constructor
  · rintro ⟨a,b⟩
    apply zero.mp
    have swapped := orient_swap (0,0) (lineRays o p) (lineRays o q)
    rcases a with lt | ⟨eq,a⟩
    · rcases b with gt | ⟨eq,_⟩
      · omega
      · omega
    · rcases b with gt | ⟨_,b⟩
      · omega
      · rw [swapped] at b
        linarith
  · intro eq
    have e := zero.mpr eq
    have sector : polarSector (lineRays o p) = polarSector (lineRays o q) := by
      rcases upperRay_sector (lineRays_good hp) with ⟨p0,px,py⟩ | ⟨p1,px,py⟩ <;>
        rcases upperRay_sector (lineRays_good hq) with ⟨q0,qx,qy⟩ | ⟨q1,qx,qy⟩
      · exact p0.trans q0.symm
      · have sign := cross_different_upper px py qx qy
        linarith
      · have sign := cross_different_upper qx qy px py
        rw [orient_swap] at sign
        linarith
      · exact p1.trans q1.symm
    refine ⟨Or.inr ⟨sector,by rw [e]⟩,Or.inr ⟨sector.symm,?_⟩⟩
    rw [orient_swap,e,neg_zero]

def lineRaySort (o : Point K) (pts : List (Point K)) : List (Point K) :=
  pts.mergeSort (fun p q => decide (lineRayLE o p q))

theorem lineRaySort_perm (o : Point K) (pts : List (Point K)) :
    (lineRaySort o pts).Perm pts := List.mergeSort_perm _ _

theorem lineRaySort_sorted (o : Point K) (pts : List (Point K)) :
    (lineRaySort o pts).Pairwise (lineRayLE o) := by
  have h := List.sorted_mergeSort
    (le := fun (p q : Point K) => decide (lineRayLE o p q))
    (fun p q r hp hq => decide_eq_true (lineRayLE_trans (of_decide_eq_true hp) (of_decide_eq_true hq)))
    (fun p q => by simpa using lineRayLE_total o p q) pts
  simpa only [lineRaySort,decide_eq_true_eq] using h

/-- Sorting puts any equal-key pair next to another equal-key pair. -/
def adjacentTie (o : Point K) : List (Point K) → Bool
  | p::q::pts => decide (lineRayLE o q p) || adjacentTie o (q::pts)
  | _ => false

private theorem adjacentTie_iff (o : Point K) (pts : List (Point K))
    (sorted : pts.Pairwise (lineRayLE o)) (nodup : pts.Nodup) :
    adjacentTie o pts = true ↔ ∃ p ∈ pts, ∃ q ∈ pts, p ≠ q ∧ lineRayLE o p q ∧ lineRayLE o q p := by
  induction pts with
  | nil => simp [adjacentTie]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [adjacentTie,Bool.false_eq_true,List.mem_singleton]
      exact ⟨False.elim,fun ⟨p,hp,q,hq,hn,_,_⟩ => hn (hp.trans hq.symm)⟩
    | cons b tail =>
      have s := List.pairwise_cons.mp sorted
      have nd := List.nodup_cons.mp nodup
      rw [adjacentTie,Bool.or_eq_true,decide_eq_true_eq,ih s.2 nd.2]
      constructor
      · rintro (hb | ⟨p,pm,q,qm,pq,u,v⟩)
        · exact ⟨a,by simp,b,by simp,fun eq => nd.1 (by simp [eq]),s.1 b (by simp),hb⟩
        · exact ⟨p,List.mem_cons_of_mem _ pm,q,List.mem_cons_of_mem _ qm,pq,u,v⟩
      · rintro ⟨p,pm,q,qm,pq,u,v⟩
        rcases (List.mem_cons.mp pm) with ep | hp
        · subst p
          rcases (List.mem_cons.mp qm) with eq | hq
          · subst q
            contradiction
          · left
            rcases (List.mem_cons.mp hq) with e | h
            · simpa [e] using v
            · exact lineRayLE_trans ((List.pairwise_cons.mp s.2).1 _ h) v
        · rcases (List.mem_cons.mp qm) with eq | hq
          · subst q
            left
            rcases (List.mem_cons.mp hp) with e | h
            · simpa [e] using u
            · exact lineRayLE_trans ((List.pairwise_cons.mp s.2).1 _ h) u
          · exact Or.inr ⟨p,hp,q,hq,pq,u,v⟩

def collinearWith (pts : List (Point K)) (o : Point K) : Bool :=
  adjacentTie o (lineRaySort o (pts.filter fun p => decide (p ≠ o)))

def hasCollinearTriple (pts : List (Point K)) : Bool :=
  pts.any (collinearWith pts)

theorem hasCollinearTriple_correct (pts : List (Point K)) (nd : pts.Nodup) :
    hasCollinearTriple pts = true ↔
      ∃ o ∈ pts, ∃ p ∈ pts, ∃ q ∈ pts, p ≠ o ∧ q ≠ o ∧ p ≠ q ∧ orient o p q = 0 := by
  unfold hasCollinearTriple
  rw [List.any_eq_true]
  apply exists_congr
  intro o
  apply and_congr_right
  intro _
  unfold collinearWith
  let candidates := pts.filter fun p => decide (p ≠ o)
  have perm := lineRaySort_perm o candidates
  have sorted := lineRaySort_sorted o candidates
  have nd' : candidates.Nodup := nd.filter _
  change adjacentTie o (lineRaySort o candidates) = true ↔ _
  rw [adjacentTie_iff o _ sorted (perm.nodup_iff.mpr nd')]
  simp_rw [perm.mem_iff]
  simp only [candidates,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨p,⟨pm,hp⟩,q,⟨qm,hq⟩,pq,le,ge⟩
    exact ⟨p,pm,q,qm,hp,hq,pq,(lineRayLE_tie hp hq).mp ⟨le,ge⟩⟩
  · rintro ⟨p,pm,q,qm,hp,hq,pq,eq⟩
    obtain ⟨le,ge⟩ := (lineRayLE_tie hp hq).mpr eq
    exact ⟨p,⟨pm,hp⟩,q,⟨qm,hq⟩,pq,le,ge⟩

end CLRS.ComputationalGeometry
