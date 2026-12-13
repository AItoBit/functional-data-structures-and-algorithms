import ComputationalGeometry.SweepGeometry
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Nodup

namespace CLRS.ComputationalGeometry.Sweep

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Consecutive pairs of a sweep status or an endpoint schedule. -/
def neighbors : List α → List (α × α)
  | a::b::xs => (a,b) :: neighbors (b::xs)
  | _ => []

theorem neighbors_mem {l : List α} {a b : α} (h : (a,b) ∈ neighbors l) :
    a ∈ l ∧ b ∈ l := by
  induction l with
  | nil => simp [neighbors] at h
  | cons p xs ih =>
    cases xs with
    | nil => simp [neighbors] at h
    | cons q qs =>
      simp only [neighbors,List.mem_cons] at h
      rcases h with e | e
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        simp
      · obtain ⟨hl,hr⟩ := ih e
        exact ⟨List.mem_cons_of_mem _ hl,List.mem_cons_of_mem _ hr⟩

theorem pairwise_neighbor {l : List α} {r : α → α → Prop}
    (h : l.Pairwise r) {a b : α} (hm : (a,b) ∈ neighbors l) : r a b := by
  induction l with
  | nil => simp [neighbors] at hm
  | cons p xs ih =>
    cases xs with
    | nil => simp [neighbors] at hm
    | cons q qs =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
      simp only [neighbors,List.mem_cons] at hm
      rcases hm with e | hm
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact head _ List.mem_cons_self
      · exact ih tail hm

theorem pairwise_of_neighbors (r : α → α → Prop)
    (ht : ∀ a b c, r a b → r b c → r a c) (l : List α)
    (h : ∀ a b, (a,b) ∈ neighbors l → r a b) : l.Pairwise r := by
  induction l with
  | nil => exact .nil
  | cons p xs ih =>
    cases xs with
    | nil => simp
    | cons q qs =>
      have atHead : r p q := h p q (by simp [neighbors])
      have tail : (q::qs).Pairwise r := ih (fun a b hm =>
        h a b (List.mem_cons_of_mem _ hm))
      refine List.pairwise_cons.mpr ⟨?_,tail⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact atHead
      · exact ht _ _ _ atHead ((List.pairwise_cons.mp tail).1 _ hc)

theorem separated {f : α → K} {l : List α} (h : l.Pairwise fun a b => f a < f b)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (distinct : a ≠ b) : f a ≠ f b := by
  induction l with
  | nil => simp at ha
  | cons p xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    by_cases ap : a = p
    · subst a
      exact (head _ ((List.mem_cons.mp hb).resolve_left (Ne.symm distinct))).ne
    · have ha' := (List.mem_cons.mp ha).resolve_left ap
      by_cases bp : b = p
      · subst b
        exact (head _ ha').ne.symm
      · exact ih tail ha' ((List.mem_cons.mp hb).resolve_left bp)

def endpoints (ss : List (Segment K)) : List K :=
  ss.flatMap fun s => [s.left.1,s.right.1]

def schedule (ss : List (Segment K)) : List K :=
  (endpoints ss).mergeSort fun x y => decide (x ≤ y)

theorem sorted_schedule (ss : List (Segment K)) : (schedule ss).Pairwise (· ≤ ·) := by
  simpa [schedule] using List.sorted_mergeSort
    (le := fun (x y : K) => decide (x ≤ y))
    (fun x y z => by simpa using (fun (h : x≤y) (h' : y≤z) => h.trans h'))
    (fun x y => by simpa using le_total x y) (endpoints ss)

theorem endpoints_in_schedule {ss : List (Segment K)} {s : Segment K} (h : s ∈ ss) :
    s.left.1 ∈ schedule ss ∧ s.right.1 ∈ schedule ss := by
  simp only [schedule,List.mem_mergeSort,endpoints,List.mem_flatMap]
  exact ⟨⟨s,h,by simp⟩,⟨s,h,by simp⟩⟩

/-- A degenerate closed slab handles contacts exactly on endpoint lines. -/
def slabs (xs : List K) : List (K × K) :=
  (xs.map fun x => (x,x)) ++ neighbors xs

/-- Away from endpoint lines, the two immediate bounds enclose the query with
    no event strictly between them. -/
theorem open_neighbor_cover (xs : List K) (sorted : xs.Pairwise (· ≤ ·))
    {u v x : K} (hu : u ∈ xs) (hv : v ∈ xs) (ux : u ≤ x) (xv : x ≤ v)
    (not_event : x ∉ xs) :
    ∃ a b, (a,b) ∈ neighbors xs ∧ a < x ∧ x < b ∧
      ∀ z ∈ xs, a < z → z < b → False := by
  induction xs generalizing u v with
  | nil => simp at hu
  | cons p rest ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    have ne : x ≠ p := fun e => not_event (List.mem_cons.mpr (Or.inl e))
    have hx : p < x := by
      have pu : p ≤ u := (List.mem_cons.mp hu).elim (fun e => e ▸ le_rfl) (head _)
      exact lt_of_le_of_ne (pu.trans ux) (Ne.symm ne)
    have hvr : v ∈ rest := (List.mem_cons.mp hv).resolve_left (fun e => (not_le_of_gt hx) (e ▸ xv))
    cases rest with
    | nil => simp at hvr
    | cons q qs =>
      by_cases boundary : x < q
      · refine ⟨p,q,by simp [neighbors],hx,boundary,?_⟩
        intro z hz pz zq
        rcases List.mem_cons.mp hz with rfl | hz
        · exact (lt_irrefl _) pz
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact (lt_irrefl _) zq
          · exact (not_le_of_gt zq) ((List.pairwise_cons.mp tail).1 _ hz)
      · obtain ⟨a,b,nab,ax,xb,none⟩ :=
          ih tail (List.mem_cons_self : q ∈ q::qs) hvr (le_of_not_gt boundary) xv
            (fun h => not_event (List.mem_cons_of_mem _ h))
        refine ⟨a,b,List.mem_cons_of_mem _ nab,ax,xb,?_⟩
        intro z hz az zb
        rcases List.mem_cons.mp hz with rfl | hz
        · exact (not_le_of_gt az) (head _ (neighbors_mem nab).1)
        · exact none z hz az zb

def active (ss : List (Segment K)) (l r : K) : List (Segment K) :=
  ss.filter fun s => decide (s.Supports l ∧ s.Supports r)

def status (ss : List (Segment K)) (l r : K) : List (Segment K) :=
  (active ss l r).mergeSort fun s t => decide (s.height l ≤ t.height l)

theorem mem_status {ss : List (Segment K)} {l r : K} {s : Segment K} :
    s ∈ status ss l r ↔ s ∈ ss ∧ s.Supports l ∧ s.Supports r := by
  simp [status,active]

theorem sorted_status (ss : List (Segment K)) (l r : K) :
    (status ss l r).Pairwise (fun s t => s.height l ≤ t.height l) := by
  simpa [status] using List.sorted_mergeSort
    (le := fun (s t : Segment K) => decide (s.height l ≤ t.height l))
    (fun s t u => by simpa using (fun (h : s.height l ≤ t.height l)
      (h' : t.height l ≤ u.height l) => h.trans h'))
    (fun s t => by simpa using le_total (s.height l) (t.height l)) (active ss l r)

def slabHit (ss : List (Segment K)) (l r : K) : Bool :=
  (neighbors (status ss l r)).any fun p => meetTest p.1 p.2

def anySlabIntersect (ss : List (Segment K)) : Bool :=
  (slabs (schedule ss)).any fun p => slabHit ss p.1 p.2

def HasIntersection (ss : List (Segment K)) : Prop :=
  ∃ s ∈ ss, ∃ t ∈ ss, s ≠ t ∧ Meet s t

theorem slabHit_sound {ss : List (Segment K)} (distinct : ss.Nodup) {l r : K}
    (h : slabHit ss l r = true) : HasIntersection ss := by
  obtain ⟨⟨s,t⟩,hn,hp⟩ := List.any_eq_true.mp h
  obtain ⟨sact,tact⟩ := neighbors_mem hn
  have nodup : (status ss l r).Nodup := by
    exact (List.mergeSort_perm _ _).nodup_iff.mpr (distinct.filter _)
  exact ⟨s,(mem_status.mp sact).1,t,(mem_status.mp tact).1,
    pairwise_neighbor nodup hn,(meetTest_correct _ _).mp hp⟩

theorem support_between {s : Segment K} {l x r : K} (hl : s.Supports l) (hr : s.Supports r)
    (lx : l ≤ x) (xr : x ≤ r) : s.Supports x :=
  ⟨hl.1.trans lx,xr.trans hr.2⟩

theorem slabHit_complete {ss : List (Segment K)} {l x r : K} (lx : l ≤ x) (xr : x ≤ r)
    {s t : Segment K} (hs : s ∈ status ss l r) (ht : t ∈ status ss l r)
    (ne : s ≠ t) (eq : s.height x = t.height x) : slabHit ss l r = true := by
  by_contra miss
  have all : ∀ a b, (a,b) ∈ neighbors (status ss l r) → a.height x < b.height x := by
    intro a b h
    obtain ⟨ha,hb⟩ := neighbors_mem h
    obtain ⟨_,al,ar⟩ := mem_status.mp ha
    obtain ⟨_,bl,br⟩ := mem_status.mp hb
    have clear : ¬ Meet a b := fun m => miss (List.any_eq_true.mpr ⟨(a,b),h,(meetTest_correct _ _).mpr m⟩)
    exact height_strict_preserved al bl (support_between al ar lx xr)
      (support_between bl br lx xr) (pairwise_neighbor (sorted_status ss l r) h) clear
  apply separated (f := fun a => a.height x) _ hs ht ne eq
  exact pairwise_of_neighbors (fun a b : Segment K => a.height x < b.height x)
    (fun _ _ _ => lt_trans) _ all

theorem anySlabIntersect_correct (ss : List (Segment K)) (distinct : ss.Nodup) :
    anySlabIntersect ss = true ↔ HasIntersection ss := by
  constructor
  · intro h
    obtain ⟨⟨l,r⟩,_,hit⟩ := List.any_eq_true.mp h
    exact slabHit_sound distinct hit
  · rintro ⟨s,hs,t,ht,ne,x,sx,tx,eq⟩
    by_cases event : x ∈ schedule ss
    · refine List.any_eq_true.mpr ⟨(x,x),?_,?_⟩
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨x,event,rfl⟩)
      · exact slabHit_complete le_rfl le_rfl (mem_status.mpr ⟨hs,sx,sx⟩)
          (mem_status.mpr ⟨ht,tx,tx⟩) ne eq
    · obtain ⟨l,r,slab,lx,xr,none⟩ :=
        open_neighbor_cover (schedule ss) (sorted_schedule ss)
          (endpoints_in_schedule hs).1 (endpoints_in_schedule hs).2 sx.1 sx.2 event
      have supports {u : Segment K} (hu : u ∈ ss) (ux : u.Supports x) :
          u.Supports l ∧ u.Supports r := by
        have left : u.left.1 ≤ l := by
          apply le_of_not_gt
          exact fun h => none _ (endpoints_in_schedule hu).1 h (ux.1.trans_lt xr)
        have right : r ≤ u.right.1 := by
          apply le_of_not_gt
          exact fun h => none _ (endpoints_in_schedule hu).2 (lx.trans_le ux.2) h
        exact ⟨⟨left,lx.le.trans (xr.le.trans right)⟩,⟨left.trans (lx.le.trans xr.le),right⟩⟩
      refine List.any_eq_true.mpr ⟨(l,r),List.mem_append_right _ slab,?_⟩
      exact slabHit_complete lx.le xr.le (mem_status.mpr ⟨hs,supports hs sx⟩)
        (mem_status.mpr ⟨ht,supports ht tx⟩) ne eq

end CLRS.ComputationalGeometry.Sweep
