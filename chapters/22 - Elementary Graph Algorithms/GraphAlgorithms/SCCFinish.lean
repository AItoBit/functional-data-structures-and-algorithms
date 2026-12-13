import GraphAlgorithms.TopoDFS

namespace CLRS.GraphAlgorithms.SCC

open DFS Topo
open scoped Classical

theorem white_append {adj : Fin n → List (Fin n)} {s : Finset (Fin n)} {a b c : Fin n}
    (p : WhitePath adj s a b) (q : WhitePath adj s b c) : WhitePath adj s a c := by
  induction p with
  | here => exact q
  | step h e _ ih => exact .step h e (ih q)

theorem white_same {adj : Fin n → List (Fin n)} {s : Finset (Fin n)} {r a b : Fin n}
    (white : ∀ x, Same (ofAdj adj) r x → x ∉ s)
    (path : Reach (ofAdj adj) a b) (ha : Same (ofAdj adj) r a)
    (hb : Same (ofAdj adj) r b) : WhitePath adj s a b := by
  induction path with
  | refl a => exact .here (white a ha)
  | edge h =>
    exact .step (white _ ha) (of_decide_eq_true h) (.here (white _ hb))
  | trans hm p q ip iq =>
    have w : Same (ofAdj adj) r _ :=
      ⟨reach_trans ha.1 p, reach_trans q hb.2⟩
    exact white_append (ip ha w) (iq w hb)

theorem white_across {adj : Fin n → List (Fin n)} {s : Finset (Fin n)} {a b u v x y : Fin n}
    (wa : ∀ z, Same (ofAdj adj) a z → z ∉ s)
    (wb : ∀ z, Same (ofAdj adj) b z → z ∉ s)
    (ha : Same (ofAdj adj) a u) (hb : Same (ofAdj adj) b v)
    (edge : v ∈ adj u) (hx : Same (ofAdj adj) a x) (hy : Same (ofAdj adj) b y) :
    WhitePath adj s x y :=
  white_append
    (white_same wa (reach_trans hx.2 ha.1) hx ha)
    (.step (wa _ ha) edge (white_same wb (reach_trans hb.2 hy.1) hb hy))

def Hit (edge : Digraph (Fin n)) (a : Fin n) (xs : List (Fin n)) : Prop :=
  ∃ x ∈ xs, Same edge a x

def firstClass (edge : Digraph (Fin n)) (a : Fin n) (xs : List (Fin n)) : ℕ :=
  xs.findIdx (connected edge a)

theorem firstClass_hit (edge : Digraph (Fin n)) (a : Fin n) (xs : List (Fin n)) :
    firstClass edge a xs < xs.length ↔ Hit edge a xs := by
  rw [firstClass,List.findIdx_lt_length]
  simp [Hit, connected_correct]

theorem firstClass_append (edge : Digraph (Fin n)) (a : Fin n) (xs ys : List (Fin n)) :
    firstClass edge a (xs++ys) =
      if Hit edge a xs then firstClass edge a xs else firstClass edge a ys + xs.length := by
  classical
  by_cases h : Hit edge a xs
  · have l := (firstClass_hit edge a xs).mpr h
    simp [firstClass,List.findIdx_append,h,show xs.findIdx (connected edge a) < xs.length from l]
  · have l := mt (firstClass_hit edge a xs).mp h
    simp [firstClass,List.findIdx_append,h,show ¬ xs.findIdx (connected edge a) < xs.length from l]

theorem firstClass_cons (edge : Digraph (Fin n)) (a v : Fin n) (xs : List (Fin n)) :
    firstClass edge a (v::xs) =
      if Same edge a v then 0 else firstClass edge a xs + 1 := by
  classical
  by_cases h : Same edge a v
  · simp [firstClass,List.findIdx_cons, (connected_correct edge a v).mpr h,h]
  · have q : connected edge a v = false :=
      Bool.eq_false_iff.mpr (mt (connected_correct edge a v).mp h)
    simp [firstClass,List.findIdx_cons,q,h]

theorem hit_perm {edge : Digraph (Fin n)} {a : Fin n} {xs ys : List (Fin n)}
    (p : xs.Perm ys) : Hit edge a xs ↔ Hit edge a ys := by
  simp [Hit,p.mem_iff]

theorem hit_append {edge : Digraph (Fin n)} {a : Fin n} {xs ys : List (Fin n)} :
    Hit edge a (xs++ys) ↔ Hit edge a xs ∨ Hit edge a ys := by
  unfold Hit
  simp only [List.mem_append]
  constructor
  · rintro ⟨x,h,q⟩
    exact h.elim (fun h => .inl ⟨x,h,q⟩) (fun h => .inr ⟨x,h,q⟩)
  · rintro (⟨x,h,q⟩ | ⟨x,h,q⟩)
    · exact ⟨x,.inl h,q⟩
    · exact ⟨x,.inr h,q⟩

theorem hit_cons {edge : Digraph (Fin n)} {a v : Fin n} {xs : List (Fin n)} :
    Hit edge a (v::xs) ↔ Same edge a v ∨ Hit edge a xs := by
  unfold Hit
  simp only [List.mem_cons]
  constructor
  · rintro ⟨x,rfl | h,q⟩
    · exact .inl q
    · exact .inr ⟨x,h,q⟩
  · rintro (h | ⟨x,h,q⟩)
    · exact ⟨v,.inl rfl,h⟩
    · exact ⟨x,.inr h,q⟩

theorem cohort_child {adj : Fin n → List (Fin n)} {v a : Fin n}
    {s t : Finset (Fin n)} {cs : Forest (Fin n)}
    (child : Explore adj (adj v) (insert v s) t cs)
    (white : ∀ x, Same (ofAdj adj) a x → x ∉ s)
    (hit : Hit (ofAdj adj) a (v :: preorder cs)) :
    ∀ x, Same (ofAdj adj) a x → x ∈ t := by
  intro x hx
  by_cases root : Same (ofAdj adj) a v
  · have p := white_same white (reach_trans root.2 hx.1) root hx
    have q := child.visit_white_path p
    rcases List.mem_cons.mp (show x ∈ v :: preorder cs from by simpa using q) with rfl | q
    · exact child.monotone (Finset.mem_insert_self _ _)
    · exact (child.mem_iff x).mpr (.inr q)
  · obtain ⟨y,hy,ry⟩ := (hit_cons.mp hit).resolve_left root
    have w : ∀ x, Same (ofAdj adj) a x → x ∉ insert v s := by
      intro q hq h
      rcases Finset.mem_insert.mp h with rfl | hs
      · exact root hq
      · exact white _ hq hs
    have p := white_same w (reach_trans ry.2 hx.1) ry hx
    have q := child.white_path p ((child.mem_iff y).mpr (.inr hy))
    exact (child.mem_iff x).mpr (.inr q)

theorem cohort_across_child {adj : Fin n → List (Fin n)} {x a b u v : Fin n}
    {s t : Finset (Fin n)} {cs : Forest (Fin n)}
    (child : Explore adj (adj x) (insert x s) t cs)
    (wa : ∀ y, Same (ofAdj adj) a y → y ∉ s)
    (wb : ∀ y, Same (ofAdj adj) b y → y ∉ s)
    (au : Same (ofAdj adj) a u) (bv : Same (ofAdj adj) b v) (edge : v ∈ adj u)
    (hit : Hit (ofAdj adj) a (x :: preorder cs)) :
    ∀ y, Same (ofAdj adj) b y → y ∈ t := by
  intro y byy
  have up := cohort_child child wa hit u au
  have vp : v ∈ t := by
    rcases (child.mem_iff u).mp up with us | um
    · rcases Finset.mem_insert.mp us with rfl | us
      · exact child.candidates _ edge
      · exact (wa _ au us).elim
    · exact child.closed _ um _ edge
  have incl {p q : Fin n} (w : WhitePath adj s p q) (mp : p ∈ t) : q ∈ t := by
    induction w with
    | here => exact mp
    | step white e _ ih =>
      apply ih
      rcases (child.mem_iff _).mp mp with r | r
      · rcases Finset.mem_insert.mp r with rfl | r
        · exact child.candidates _ e
        · exact (white r).elim
      · exact child.closed _ r _ e
  exact incl (white_same wb (reach_trans bv.2 byy.1) bv byy) vp

/-- Lemma 22.14 in reverse-finish order. The first occurrence of a
component is its latest-finishing vertex. -/
theorem firstClass_order {adj : Fin n → List (Fin n)} {a b u v : Fin n}
    (distinct : ¬ Same (ofAdj adj) a b)
    (au : Same (ofAdj adj) a u) (bv : Same (ofAdj adj) b v) (edge : v ∈ adj u)
    {xs : List (Fin n)} {s t : Finset (Fin n)} {ts : Forest (Fin n)}
    (e : Explore adj xs s t ts)
    (wa : ∀ y, Same (ofAdj adj) a y → y ∉ s)
    (wb : ∀ y, Same (ofAdj adj) b y → y ∉ s)
    (hitA : Hit (ofAdj adj) a (preorder ts))
    (hitB : Hit (ofAdj adj) b (preorder ts)) :
    firstClass (ofAdj adj) a (revPost ts) < firstClass (ofAdj adj) b (revPost ts) := by
  classical
  induction e with
  | nil => simp [Hit] at hitA
  | skip _ e ih => exact ih wa wb hitA hitB
  | @visit s x t cs xs r ts hx child tail ic it =>
    let g := ofAdj adj
    have classDistinct {z : Fin n} (az : Same g a z) (bz : Same g b z) : False :=
      distinct (same_trans az (same_symm bz))
    have noLater {z : Fin n} (all : ∀ y, Same g z y → y ∈ t) :
        ¬ Hit g z (revPost ts) := by
      rintro ⟨y,hy,hzy⟩
      exact tail.fresh y ((revPost_perm ts).mem_iff.mp hy) (all _ hzy)
    rw [revPost_cons,firstClass_append,firstClass_append]
    simp only [preorder_cons,Tree.preorder_node,hit_append] at hitA hitB
    by_cases ha : Hit g a (x :: preorder cs)
    · have hna := noLater (cohort_child child wa ha)
      have hnb := noLater (cohort_across_child child wa wb au bv edge ha)
      simp only [g] at hna hnb
      rw [if_neg hna, if_neg hnb, firstClass_cons, firstClass_cons]
      by_cases ra : Same g a x
      · have rb : ¬ Same g b x := fun h => classDistinct ra h
        simp only [g] at ra rb
        simp [ra,rb]
      · have rb : ¬ Same g b x := by
          intro rb
          obtain ⟨y,hy,ay⟩ := (hit_cons.mp ha).resolve_left ra
          obtain ⟨q,hq,p⟩ := explore_reaches child y hy
          have xy := reach_trans (.edge (decide_eq_true hq)) p
          have xa := reach_trans xy ay.2
          have ax := reach_trans au.1 (reach_trans (.edge (decide_eq_true edge)) (reach_trans bv.2 rb.1))
          exact classDistinct ⟨ax,xa⟩ rb
        have ca := (hit_cons.mp ha).resolve_left ra
        have cb := (hit_cons.mp (hitB.resolve_right (mt (hit_perm (revPost_perm ts)).mpr hnb))).resolve_left rb
        have nwA : ∀ y, Same g a y → y ∉ insert x s := by
          intro y h hy
          exact (Finset.mem_insert.mp hy).elim (fun eq => ra (eq ▸ h)) (wa y h)
        have nwB : ∀ y, Same g b y → y ∉ insert x s := by
          intro y h hy
          exact (Finset.mem_insert.mp hy).elim (fun eq => rb (eq ▸ h)) (wb y h)
        have lt := ic nwA nwB ca cb
        simp only [g] at ra rb
        simp only [if_neg ra,if_neg rb]
        omega
    · have lastA := hitA.resolve_left ha
      have ha' := (hit_perm (revPost_perm ts)).mpr lastA
      simp only [g] at ha'
      rw [if_pos ha']
      by_cases hb : Hit g b (x :: preorder cs)
      · have no := noLater (cohort_child child wb hb)
        simp only [g] at no
        rw [if_neg no]
        have lt := (firstClass_hit g a (revPost ts)).mpr ha'
        simp only [g] at lt
        omega
      · have lastB := hitB.resolve_left hb
        have hb' := (hit_perm (revPost_perm ts)).mpr lastB
        simp only [g] at hb'
        rw [if_pos hb']
        have nextWhite {z : Fin n}
            (white : ∀ y, Same g z y → y ∉ s)
            (miss : ¬ Hit g z (x :: preorder cs)) : ∀ y, Same g z y → y ∉ t := by
          intro y h ht
          rcases (child.mem_iff y).mp ht with h | h
          · rcases Finset.mem_insert.mp h with rfl | h
            · exact miss ⟨y,List.mem_cons_self, ‹Same g z y›⟩
            · exact white y ‹Same g z y› h
          · exact miss ⟨y,List.mem_cons_of_mem _ h, ‹Same g z y›⟩
        exact it (nextWhite wa ha) (nextWhite wb hb) lastA lastB

end CLRS.GraphAlgorithms.SCC
