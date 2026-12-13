import Augment.IntervalCached

namespace CLRS.Augment.Interval

/-- Only the two pivots need new cached maxima. Grandchild subtrees and
their cached values are reused. The second component counts cache writes. -/
def cachedRotateLeft [LinearOrder α] : Cached α → Cached α × Nat
  | .node c l x (.node d b y r _) _ =>
    (CLRS.Augment.mk intervalSpec d (CLRS.Augment.mk intervalSpec c l x b) y r,2)
  | t => (t,0)

theorem cachedRotateLeft_spec [LinearOrder α] (t : Cached α)
    (h : CLRS.Augment.Consistent intervalSpec t) :
    CLRS.Augment.Consistent intervalSpec (cachedRotateLeft t).1 ∧
    CLRS.RedBlack.inorder (CLRS.Augment.forget (cachedRotateLeft t).1) =
      CLRS.RedBlack.inorder (CLRS.Augment.forget t) ∧ (cachedRotateLeft t).2 ≤ 2 := by
  cases t with
  | empty => exact ⟨h,rfl,by simp [cachedRotateLeft]⟩
  | node c a x r m =>
    cases r with
    | empty => exact ⟨h,rfl,by simp [cachedRotateLeft]⟩
    | node d b y e u =>
      refine ⟨?_,?_,by simp [cachedRotateLeft]⟩
      · exact (CLRS.Augment.consistent_mk ..).mpr
          ⟨(CLRS.Augment.consistent_mk ..).mpr ⟨h.1,h.2.1.1⟩,h.2.1.2.1⟩
      · simp [cachedRotateLeft,CLRS.Augment.forget,CLRS.RedBlack.inorder,List.append_assoc]

theorem cachedRotateLeft_summary [LinearOrder α] (t : Cached α)
    (h : CLRS.Augment.Consistent intervalSpec t)
    (ord : (CLRS.RedBlack.inorder (CLRS.Augment.forget t)).Pairwise (· ≤ ·)) :
    cacheMaximum (cachedRotateLeft t).1 = cacheMaximum t := by
  obtain ⟨c,e,_⟩ := cachedRotateLeft_spec t h
  have ord' : (CLRS.RedBlack.inorder (CLRS.Augment.forget (cachedRotateLeft t).1)).Pairwise (· ≤ ·) :=
    e.symm ▸ ord
  have cert := (view_valid t h ord).cert
  have cert' := (view_valid _ c ord').cert
  have E : inorder (view (cachedRotateLeft t).1) = inorder (view t) := by simp [e]
  unfold Certified at cert cert'
  rw [E] at cert'
  rw [← maximum_view,← maximum_view]
  cases A : maximum (view (cachedRotateLeft t).1) <;> cases B : maximum (view t)
  · rfl
  · have hn : inorder (view t) = [] := by simpa [A] using cert'
    simp [B,hn] at cert
  · have hn : inorder (view t) = [] := by simpa [B] using cert
    simp [A,hn] at cert'
  · rename_i a b
    rw [A] at cert'
    rw [B] at cert
    obtain ⟨x,hx,ex⟩ := cert'.2
    obtain ⟨y,hy,ey⟩ := cert.2
    have le := cert.1 x hx
    have ge := cert'.1 y hy
    rw [ex] at le
    rw [ey] at ge
    exact congrArg some (le_antisymm le ge)

def cachedFirst [LinearOrder α] (mode : Mode) (q : Entry α) :
    Cached α → Option (Entry α) × Nat
  | .empty => (none,0)
  | .node _ l x r _ =>
    if CachedReach mode q l then
      let ans := cachedFirst mode q l
      (ans.1,ans.2+1)
    else if Overlap mode q (entry x) then (some (entry x),1)
    else
      let ans := cachedFirst mode q r
      (ans.1,ans.2+1)

theorem cachedFirst_view [LinearOrder α] (mode : Mode) (q : Entry α) (t : Cached α) :
    cachedFirst mode q t = first mode q (view t) := by
  induction t with
  | empty => rfl
  | node c l x r m il ir => simp [cachedFirst, view, first, il, ir, reach_view]

theorem cachedFirst_spec [LinearOrder α] (mode : Mode) (q : Entry α) {t : Cached α}
    (h : CLRS.Augment.Consistent intervalSpec t)
    (ord : (CLRS.RedBlack.inorder (CLRS.Augment.forget t)).Pairwise (· ≤ ·)) :
    ((cachedFirst mode q t).1 = none ↔ ¬ HasHit mode q (view t)) ∧
    (cachedFirst mode q t).2 ≤ CLRS.RedBlack.height (CLRS.Augment.forget t) ∧
    ∀ x, (cachedFirst mode q t).1 = some x → x ∈ inorder (view t) ∧ Overlap mode q x ∧
      ∀ y ∈ inorder (view t), Overlap mode q y → x.low ≤ y.low := by
  simpa only [cachedFirst_view,height_view] using first_spec mode q (view_valid t h ord)

def cachedReportInto [LinearOrder α] (mode : Mode) (q : Entry α) :
    Cached α → List (Entry α) → List (Entry α) × Nat
  | .empty, out => (out,0)
  | .node _ l x r m, out =>
    if ¬ Reaches mode q.low (m.getD (entry x).high) then (out,0)
    else if Reaches mode (entry x).low q.high then
      let right := cachedReportInto mode q r out
      let ans := cachedReportInto mode q l (visit mode q (entry x) ++ right.1)
      (ans.1,ans.2+right.2+1)
    else
      let ans := cachedReportInto mode q l out
      (ans.1,ans.2+1)

def cachedReport [LinearOrder α] (mode : Mode) (q : Entry α) (t : Cached α) :=
  cachedReportInto mode q t []

theorem cachedReportInto_view [LinearOrder α] (mode : Mode) (q : Entry α)
    (t : Cached α) (out : List (Entry α)) :
    cachedReportInto mode q t out = reportInto mode q (view t) out := by
  induction t generalizing out with
  | empty => rfl
  | node c l x r m il ir => simp [cachedReportInto,view,reportInto,il,ir]

@[simp] theorem size_view (t : Cached α) : size (view t) = CLRS.RedBlack.size (CLRS.Augment.forget t) := by
  induction t with
  | empty => rfl
  | node c l x r m il ir => simp [view,size,CLRS.Augment.forget,CLRS.RedBlack.size,il,ir]

theorem cachedReport_spec [LinearOrder α] (mode : Mode) (q : Entry α) {t : Cached α}
    (h : CLRS.Augment.Consistent intervalSpec t)
    (rb : CLRS.RedBlack.Valid (CLRS.Augment.forget t)) :
    (cachedReport mode q t).1 = hits mode q (view t) ∧
    (cachedReport mode q t).2 ≤ CLRS.RedBlack.size (CLRS.Augment.forget t) ∧
    (cachedReport mode q t).2 ≤ ((cachedReport mode q t).1.length+1) *
      (2 * Nat.log 2 (CLRS.RedBlack.size (CLRS.Augment.forget t) + 1)) := by
  have vv := view_valid t h (rb.1.imp (fun e => le_of_lt e))
  have hs : (cachedReport mode q t).1 = hits mode q (view t) := by
    simpa [cachedReport,cachedReportInto_view] using report_spec_into mode q vv []
  have hc := report_cost mode q vv []
  refine ⟨hs, ?_, ?_⟩
  · simpa only [cachedReport,cachedReportInto_view,size_view] using hc.1
  · rw [hs]
    exact (by simpa only [cachedReport,cachedReportInto_view,height_view] using hc.2.1 :
      (cachedReport mode q t).2 ≤ _ * CLRS.RedBlack.height (CLRS.Augment.forget t)).trans
        (Nat.mul_le_mul_left _ (CLRS.RedBlack.height_bound rb))

def cachedExact [LinearOrder α] (q : Entry α) : Cached α → Option (Entry α) × Nat
  | .empty => (none,0)
  | .node _ l x r _ =>
    if key q = x then (some (entry x),1)
    else
      let a := if key q < x then cachedExact q l else cachedExact q r
      (a.1,a.2+1)

theorem cachedExact_value [LinearOrder α] (q : Entry α) (t : Cached α) :
    ∀ x, (cachedExact q t).1 = some x → x = q := by
  induction t with
  | empty => simp [cachedExact]
  | node c l y r m il ir =>
    rw [cachedExact]
    split
    · rename_i h
      intro x hx
      cases hx
      rw [← h,entry_key]
    · split
      · exact il
      · exact ir

theorem cachedExact_view [LinearOrder α] (q : Entry α) (t : Cached α) :
    ((cachedExact q t).1.isSome,(cachedExact q t).2) = exactSearch q (view t) := by
  induction t with
  | empty => rfl
  | node c l x r m il ir =>
    rw [cachedExact,view,exactSearch,key_entry]
    split
    · rfl
    · split
      · simp only [← il]
      · simp only [← ir]

theorem cachedExact_spec [LinearOrder α] (q : Entry α) (t : Cached α)
    (ord : (CLRS.RedBlack.inorder (CLRS.Augment.forget t)).Pairwise (· ≤ ·)) :
    ((cachedExact q t).1 = some q ↔ key q ∈ CLRS.RedBlack.inorder (CLRS.Augment.forget t)) ∧
    (cachedExact q t).2 ≤ CLRS.RedBlack.height (CLRS.Augment.forget t) := by
  have ov : (inorder (view t)).Pairwise (fun a b => key a ≤ key b) := by
    rw [inorder_view,List.pairwise_map]
    simpa only [key_entry] using ord
  have eq := exactSearch_spec q (view t) ov
  rw [← cachedExact_view,height_view,inorder_view,List.mem_map] at eq
  refine ⟨?_,eq.2⟩
  have mem : (∃ x ∈ CLRS.RedBlack.inorder (CLRS.Augment.forget t), entry x = q) ↔
      key q ∈ CLRS.RedBlack.inorder (CLRS.Augment.forget t) := by
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa using hx
    · intro h
      exact ⟨key q,h,entry_key q⟩
  change ((cachedExact q t).1.isSome = true ↔ _) ∧ _ at eq
  rw [mem] at eq
  constructor
  · intro h
    exact eq.1.mp (by simp [h])
  · intro h
    have e := eq.1.mpr h
    cases hv : (cachedExact q t).1 with
    | none => simp [hv] at e
    | some x => exact congrArg some (cachedExact_value q t x hv)

end CLRS.Augment.Interval
