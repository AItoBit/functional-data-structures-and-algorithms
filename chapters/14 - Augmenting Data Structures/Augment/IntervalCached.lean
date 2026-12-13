import Augment.Cache
import Augment.IntervalQueries

namespace CLRS.Augment.Interval

abbrev Key (α : Type*) := α ×ₗ α
abbrev Cached (α : Type*) := CLRS.Augment.Tree (Key α) (Option α)

def entry (p : Key α) : Entry α := ⟨(ofLex p).1,(ofLex p).2⟩

@[simp] theorem key_entry (p : Key α) : key (entry p) = p := by
  cases p
  rfl

@[simp] theorem entry_key (x : Entry α) : entry (key x) = x := by cases x; rfl

def bound [LinearOrder α] (l : Option α) (x : Entry α) (r : Option α) : α :=
  max (max x.high (l.getD x.high)) (r.getD x.high)

def intervalSpec [LinearOrder α] : CLRS.Augment.Spec (Key α) (Option α) :=
  ⟨none, fun l k r => some (bound l (entry k) r)⟩

def cacheMaximum (t : Cached α) : Option α :=
  match t with
  | .empty => none
  | .node _ _ k _ m => some (m.getD (entry k).high)

/-- Proof view erases colors and changes the key encoding, preserving cached
read operations. Executable search recurses directly on the cached tree. -/
def view : Cached α → Tree α
  | .empty => .nil
  | .node _ l x r v => .branch (view l) (entry x) (v.getD (entry x).high) (view r)

@[simp] theorem maximum_view (t : Cached α) : maximum (view t) = cacheMaximum t := by
  cases t <;> rfl

@[simp] theorem cacheMaximum_eq [LinearOrder α] {t : Cached α}
    (h : CLRS.Augment.Consistent intervalSpec t) :
    cacheMaximum t = CLRS.Augment.summary intervalSpec t := by
  cases t with
  | empty => rfl
  | node c l x r v =>
    change some (v.getD (entry x).high) = v
    rw [h.2.2]
    rfl

@[simp] theorem inorder_view (t : Cached α) :
    inorder (view t) = (CLRS.RedBlack.inorder (CLRS.Augment.forget t)).map entry := by
  induction t with
  | empty => rfl
  | node c l x r v il ir => simp [view,inorder,CLRS.Augment.forget,CLRS.RedBlack.inorder,il,ir]

@[simp] theorem height_view (t : Cached α) : height (view t) = CLRS.RedBlack.height (CLRS.Augment.forget t) := by
  induction t with
  | empty => rfl
  | node c l x r v il ir => simp [view,height,CLRS.Augment.forget,CLRS.RedBlack.height,il,ir]

theorem child_high [LinearOrder α] {t : Tree α} (cert : Certified t) (default : α)
    {x : Entry α} (hm : x ∈ inorder t) : x.high ≤ (maximum t).getD default := by
  cases h : maximum t with
  | none =>
    have he : inorder t = [] := by simpa [Certified,h] using cert
    simp [he] at hm
  | some a =>
    exact (show (∀ y ∈ inorder t, y.high ≤ a) ∧ ∃ y ∈ inorder t, y.high = a from
      by simpa [Certified,h] using cert).1 x hm

theorem child_witness [LinearOrder α] {t : Tree α} (cert : Certified t) (default : α) :
    (maximum t).getD default = default ∨
      ∃ x ∈ inorder t, x.high = (maximum t).getD default := by
  cases h : maximum t with
  | none => exact Or.inl rfl
  | some a =>
    have H : (∀ y ∈ inorder t, y.high ≤ a) ∧ ∃ y ∈ inorder t, y.high = a := by
      simpa [Certified,h] using cert
    exact Or.inr H.2

theorem bound_cert [LinearOrder α] {l r : Tree α} (x : Entry α)
    (hl : Certified l) (hr : Certified r) :
    Certified (.branch l x (bound (maximum l) x (maximum r)) r) := by
  change (∀ y ∈ inorder (.branch l x (bound (maximum l) x (maximum r)) r),
      y.high ≤ bound (maximum l) x (maximum r)) ∧
    ∃ y ∈ inorder (.branch l x (bound (maximum l) x (maximum r)) r),
      y.high = bound (maximum l) x (maximum r)
  constructor
  · intro y hy
    rcases mem_branch.mp hy with hy | rfl | hy
    · exact (child_high hl _ hy).trans ((le_max_right ..).trans (le_max_left ..))
    · exact (le_max_left ..).trans (le_max_left ..)
    · exact (child_high hr _ hy).trans (le_max_right ..)
  · unfold bound
    rw [max_def]
    split
    · rcases child_witness hr x.high with w | ⟨y,hy,hw⟩
      · exact ⟨x,mem_branch.mpr (Or.inr (Or.inl rfl)),w.symm⟩
      · exact ⟨y,mem_branch.mpr (Or.inr (Or.inr hy)),hw⟩
    · rw [max_def]
      split
      · rcases child_witness hl x.high with w | ⟨y,hy,hw⟩
        · exact ⟨x,mem_branch.mpr (Or.inr (Or.inl rfl)),w.symm⟩
        · exact ⟨y,mem_branch.mpr (Or.inl hy),hw⟩
      · exact ⟨x,mem_branch.mpr (Or.inr (Or.inl rfl)), rfl⟩

theorem view_valid [LinearOrder α] (t : Cached α)
    (h : CLRS.Augment.Consistent intervalSpec t)
    (ord : (CLRS.RedBlack.inorder (CLRS.Augment.forget t)).Pairwise (· ≤ ·)) :
    Valid (view t) := by
  induction t with
  | empty => exact .nil
  | node c l x r v il ir =>
    have o : (CLRS.RedBlack.inorder (CLRS.Augment.forget l) ++
          x :: CLRS.RedBlack.inorder (CLRS.Augment.forget r)).Pairwise (· ≤ ·) := ord
    have vl := il h.1 (List.pairwise_append.mp o).1
    have vr := ir h.2.1 (List.pairwise_cons.mp (List.pairwise_append.mp o).2.1).2
    have ov : Ordered (view (.node c l x r v)) := by
      unfold Ordered
      rw [inorder_view,List.pairwise_map]
      exact ord.imp (fun e => key_low (by simpa using e))
    change Valid (.branch (view l) (entry x) (v.getD (entry x).high) (view r))
    have ev : v.getD (entry x).high = bound (maximum (view l)) (entry x) (maximum (view r)) := by
      rw [h.2.2,maximum_view,maximum_view,cacheMaximum_eq h.1,cacheMaximum_eq h.2.1]
      rfl
    exact .branch vl vr ov (ev.symm ▸ bound_cert (entry x) vl.cert vr.cert)

def CachedReach [LE α] [LT α] (mode : Mode) (q : Entry α) (t : Cached α) :=
  ∃ m, cacheMaximum t = some m ∧ Reaches mode q.low m

instance [LinearOrder α] (mode : Mode) (q : Entry α) (t : Cached α) :
    Decidable (CachedReach mode q t) :=
  match h : cacheMaximum t with
  | none => isFalse (fun ⟨m, hm, _⟩ => by rw [h] at hm; contradiction)
  | some m => decidable_of_iff (Reaches mode q.low m) ⟨fun hm => ⟨m,h,hm⟩,
      fun ⟨n, hn, hr⟩ => Option.some.inj (h.symm.trans hn) ▸ hr⟩

@[simp] theorem reach_view [LinearOrder α] (mode : Mode) (q : Entry α) (t : Cached α) :
    MayReach mode q (view t) ↔ CachedReach mode q t := by
  simp [MayReach,CachedReach]

def cachedSearch [LinearOrder α] (mode : Mode) (q : Entry α) :
    Cached α → Option (Entry α) × Nat
  | .empty => (none,0)
  | .node _ l x r _ =>
    if Overlap mode q (entry x) then (some (entry x),1)
    else let ans := if CachedReach mode q l then cachedSearch mode q l else cachedSearch mode q r
         (ans.1,ans.2+1)

theorem cachedSearch_view [LinearOrder α] (mode : Mode) (q : Entry α) (t : Cached α) :
    cachedSearch mode q t = search mode q (view t) := by
  induction t with
  | empty => rfl
  | node c l x r v il ir =>
    simp [cachedSearch, view, search, il, ir, reach_view]

theorem cachedSearch_spec [LinearOrder α] (mode : Mode) (q : Entry α) {t : Cached α}
    (h : CLRS.Augment.Consistent intervalSpec t)
    (ord : (CLRS.RedBlack.inorder (CLRS.Augment.forget t)).Pairwise (· ≤ ·)) :
    ((cachedSearch mode q t).1 = none ↔
      ¬ ∃ x ∈ CLRS.RedBlack.inorder (CLRS.Augment.forget t), Overlap mode q (entry x)) ∧
    (∀ y, (cachedSearch mode q t).1 = some y →
      key y ∈ CLRS.RedBlack.inorder (CLRS.Augment.forget t) ∧ Overlap mode q y) ∧
    (cachedSearch mode q t).2 ≤ CLRS.RedBlack.height (CLRS.Augment.forget t) := by
  rw [cachedSearch_view]
  have sp := search_spec mode q (view_valid t h ord)
  rw [height_view] at sp
  have E : HasHit mode q (view t) ↔
      ∃ x ∈ CLRS.RedBlack.inorder (CLRS.Augment.forget t), Overlap mode q (entry x) := by
    simp only [HasHit,inorder_view,List.mem_map]
    constructor
    · rintro ⟨y, ⟨x,hx,rfl⟩, hov⟩
      exact ⟨x,hx,hov⟩
    · rintro ⟨x,hx,hov⟩
      exact ⟨entry x,⟨x,hx,rfl⟩,hov⟩
  refine ⟨sp.1.trans (not_congr E), ?_, sp.2.2⟩
  intro y hy
  obtain ⟨hm,hv⟩ := sp.2.1 y hy
  rw [inorder_view,List.mem_map] at hm
  obtain ⟨x,hx,rfl⟩ := hm
  exact ⟨by simpa using hx,hv⟩

theorem cachedSearch_log [LinearOrder α] (mode : Mode) (q : Entry α) {t : Cached α}
    (h : CLRS.Augment.Consistent intervalSpec t)
    (redblack : CLRS.RedBlack.Valid (CLRS.Augment.forget t)) :
    (cachedSearch mode q t).2 ≤ 2 * Nat.log 2 (CLRS.RedBlack.size (CLRS.Augment.forget t) + 1) :=
  (cachedSearch_spec mode q h (redblack.1.imp (fun e => le_of_lt e))).2.2.trans
    (CLRS.RedBlack.height_bound redblack)

end CLRS.Augment.Interval
