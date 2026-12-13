import FibHeap.Heap234Union

namespace CLRS.FibHeap.Heap234

/-- Deletion may leave the original height, lower it by one, or empty a leaf. -/
inductive Residual (α : Type) : Nat → Type where
  | fit : Tree α h → Residual α h
  | shrunk : Tree α h → Residual α (h+1)
  | gone : Residual α 0

def residualKeys : Residual α h → List α
  | .fit t | .shrunk t => keys t
  | .gone => []

def ResidualValid [LinearOrder α] : Residual α h → Prop
  | .fit t | .shrunk t => Valid t
  | .gone => True

/-- Merge a shortened child with a two-child sibling, or borrow from a
larger sibling. The repaired children have the common original height. -/
def refill [LinearOrder α] (a : Tree α h) : Tree α (h+1) → Up α (h+1)
  | .two _ b c => .fit (three a b c)
  | .three _ b c d => .pair (two a b) (two c d)
  | .four _ b c d e => .pair (two a b) (three c d e)

theorem refill_valid [LinearOrder α] (a : Tree α h) (b : Tree α (h+1))
    (ha : Valid a) (hb : Valid b) : UpValid (refill a b) := by
  cases b <;> simp [Valid] at hb <;> simp [refill, UpValid,ha,hb]

theorem refill_keys [LinearOrder α] (a : Tree α h) (b : Tree α (h+1)) :
    upKeys (refill a b) = keys a ++ keys b := by
  cases b <;> simp [refill,upKeys,keys,List.append_assoc]

def repairTwo [LinearOrder α] (r : Residual α h) (b : Tree α h) : Residual α (h+1) :=
  match r with
  | .fit a => .fit (two a b)
  | .gone => .shrunk b
  | .shrunk a =>
    match refill a b with
    | .fit e => .shrunk e
    | .pair e f => .fit (two e f)

def repairThree [LinearOrder α] (r : Residual α h) (b c : Tree α h) : Residual α (h+1) :=
  match r with
  | .fit a => .fit (three a b c)
  | .gone => .fit (two b c)
  | .shrunk a =>
    match refill a b with
    | .fit e => .fit (two e c)
    | .pair e f => .fit (three e f c)

def repairFour [LinearOrder α] (r : Residual α h) (b c d : Tree α h) : Residual α (h+1) :=
  match r with
  | .fit a => .fit (four a b c d)
  | .gone => .fit (three b c d)
  | .shrunk a =>
    match refill a b with
    | .fit e => .fit (three e c d)
    | .pair e f => .fit (four e f c d)

theorem repairTwo_valid [LinearOrder α] (r : Residual α h) (b : Tree α h)
    (hr : ResidualValid r) (hb : Valid b) : ResidualValid (repairTwo r b) := by
  cases r with
  | fit a => simpa [repairTwo,ResidualValid,hb] using hr
  | gone => exact hb
  | shrunk a =>
    have hv := refill_valid a b hr hb
    cases e : refill a b <;> simpa [repairTwo,e,ResidualValid,UpValid] using hv

theorem repairThree_valid [LinearOrder α] (r : Residual α h) (b c : Tree α h)
    (hr : ResidualValid r) (hb : Valid b) (hc : Valid c) : ResidualValid (repairThree r b c) := by
  cases r with
  | fit a => simpa [repairThree,ResidualValid,hb,hc] using hr
  | gone => simp [repairThree,ResidualValid,hb,hc]
  | shrunk a =>
    have hv := refill_valid a b hr hb
    cases e : refill a b <;> simpa [repairThree,e,ResidualValid,UpValid,hc] using hv

theorem repairFour_valid [LinearOrder α] (r : Residual α h) (b c d : Tree α h)
    (hr : ResidualValid r) (hb : Valid b) (hc : Valid c) (hd : Valid d) :
    ResidualValid (repairFour r b c d) := by
  cases r with
  | fit a => simpa [repairFour,ResidualValid,hb,hc,hd] using hr
  | gone => simp [repairFour,ResidualValid,hb,hc,hd]
  | shrunk a =>
    have hv := refill_valid a b hr hb
    cases e : refill a b <;> simpa [repairFour,e,ResidualValid,UpValid,hc,hd] using hv

@[simp] theorem repairTwo_keys [LinearOrder α] (r : Residual α h) (b : Tree α h) :
    residualKeys (repairTwo r b) = residualKeys r ++ keys b := by
  cases r with
  | fit a => rfl
  | gone => rfl
  | shrunk a =>
    have hv := refill_keys a b
    cases e : refill a b <;> simpa [repairTwo,e,residualKeys,upKeys] using hv

@[simp] theorem repairThree_keys [LinearOrder α] (r : Residual α h) (b c : Tree α h) :
    residualKeys (repairThree r b c) = residualKeys r ++ keys b ++ keys c := by
  cases r with
  | fit a => rfl
  | gone => rfl
  | shrunk a =>
    have hv := congrArg (· ++ keys c) (refill_keys a b)
    cases e : refill a b <;> simpa [repairThree,e,residualKeys,upKeys] using hv

@[simp] theorem repairFour_keys [LinearOrder α] (r : Residual α h) (b c d : Tree α h) :
    residualKeys (repairFour r b c d) = residualKeys r ++ keys b ++ keys c ++ keys d := by
  cases r with
  | fit a => rfl
  | gone => rfl
  | shrunk a =>
    have hv := congrArg (fun ks => ks ++ keys c ++ keys d) (refill_keys a b)
    cases e : refill a b <;> simpa [repairFour,e,residualKeys,upKeys] using hv

/-- Delete by handle, rebalancing along one path. Since heaps impose no
leaf order, the repaired subtree can be placed first among its siblings. -/
def dropAt [LinearOrder α] : Tree α h → Handle → Option (Residual α h)
  | .leaf _, [] => some .gone
  | .two _ a b, 0::p => (dropAt a p).map (fun r => repairTwo r b)
  | .two _ a b, 1::p => (dropAt b p).map (fun r => repairTwo r a)
  | .three _ a b c, 0::p => (dropAt a p).map (fun r => repairThree r b c)
  | .three _ a b c, 1::p => (dropAt b p).map (fun r => repairThree r a c)
  | .three _ a b c, 2::p => (dropAt c p).map (fun r => repairThree r a b)
  | .four _ a b c d, 0::p => (dropAt a p).map (fun r => repairFour r b c d)
  | .four _ a b c d, 1::p => (dropAt b p).map (fun r => repairFour r a c d)
  | .four _ a b c d, 2::p => (dropAt c p).map (fun r => repairFour r a b d)
  | .four _ a b c d, 3::p => (dropAt d p).map (fun r => repairFour r a b c)
  | _, _ => none

theorem dropAt_spec [LinearOrder α] (t : Tree α h) (ht : Valid t) (p : Handle) (old : α)
    (e : read t p = some old) :
    ∃ r, dropAt t p = some r ∧ ResidualValid r ∧ (old :: residualKeys r).Perm (keys t) := by
  induction t generalizing p with
  | leaf a =>
    cases p with
    | nil =>
      simp [read] at e
      subst old
      exact ⟨.gone,rfl,trivial,List.Perm.refl _⟩
    | cons i p => cases i <;> simp [read] at e
  | two m a b ia ib =>
    obtain ⟨_,va,vb⟩ := ht
    cases p with
    | nil => simp [read] at e
    | cons i p =>
      cases i with
      | zero =>
        have e' : read a p = some old := e
        obtain ⟨r,rep,v,perm⟩ := ia va p e'
        refine ⟨repairTwo r b,?_,repairTwo_valid r b v vb,?_⟩
        · rw [dropAt,rep]; rfl
        · simp only [repairTwo_keys,keys]
          have perm := perm.append_right (keys b)
          exact perm
      | succ i =>
        cases i with
        | zero =>
          have e' : read b p = some old := e
          obtain ⟨r,rep,v,perm⟩ := ib vb p e'
          refine ⟨repairTwo r a,?_,repairTwo_valid r a v va,?_⟩
          · rw [dropAt,rep]; rfl
          · simp only [repairTwo_keys,keys]
            have perm := perm.append_right (keys a)
            have swap : (keys b ++ (keys a)).Perm ((keys a) ++ keys b) := List.perm_append_comm
            exact (by simpa only [List.append_assoc] using perm.trans (by simpa only [List.append_assoc] using swap))
        | succ i =>
          simp [read] at e
  | three m a b c ia ib ic =>
    obtain ⟨_,va,vb,vc⟩ := ht
    cases p with
    | nil => simp [read] at e
    | cons i p =>
      cases i with
      | zero =>
        have e' : read a p = some old := e
        obtain ⟨r,rep,v,perm⟩ := ia va p e'
        refine ⟨repairThree r b c,?_,repairThree_valid r b c v vb vc,?_⟩
        · rw [dropAt,rep]; rfl
        · simp only [repairThree_keys,keys]
          have perm := perm.append_right (keys b)
          have perm := perm.append_right (keys c)
          exact perm
      | succ i =>
        cases i with
        | zero =>
          have e' : read b p = some old := e
          obtain ⟨r,rep,v,perm⟩ := ib vb p e'
          refine ⟨repairThree r a c,?_,repairThree_valid r a c v va vc,?_⟩
          · rw [dropAt,rep]; rfl
          · simp only [repairThree_keys,keys]
            have perm := perm.append_right (keys a)
            have perm := perm.append_right (keys c)
            have swap : (keys b ++ (keys a)).Perm ((keys a) ++ keys b) := List.perm_append_comm
            have swap := swap.append_right (keys c)
            exact (by simpa only [List.append_assoc] using perm.trans (by simpa only [List.append_assoc] using swap))
        | succ i =>
          cases i with
          | zero =>
            have e' : read c p = some old := e
            obtain ⟨r,rep,v,perm⟩ := ic vc p e'
            refine ⟨repairThree r a b,?_,repairThree_valid r a b v va vb,?_⟩
            · rw [dropAt,rep]; rfl
            · simp only [repairThree_keys,keys]
              have perm := perm.append_right (keys a)
              have perm := perm.append_right (keys b)
              have swap : (keys c ++ (keys a ++ keys b)).Perm ((keys a ++ keys b) ++ keys c) := List.perm_append_comm
              exact (by simpa only [List.append_assoc] using perm.trans (by simpa only [List.append_assoc] using swap))
          | succ i =>
            simp [read] at e
  | four m a b c d ia ib ic id =>
    obtain ⟨_,va,vb,vc,vd⟩ := ht
    cases p with
    | nil => simp [read] at e
    | cons i p =>
      cases i with
      | zero =>
        have e' : read a p = some old := e
        obtain ⟨r,rep,v,perm⟩ := ia va p e'
        refine ⟨repairFour r b c d,?_,repairFour_valid r b c d v vb vc vd,?_⟩
        · rw [dropAt,rep]; rfl
        · simp only [repairFour_keys,keys]
          have perm := perm.append_right (keys b)
          have perm := perm.append_right (keys c)
          have perm := perm.append_right (keys d)
          exact perm
      | succ i =>
        cases i with
        | zero =>
          have e' : read b p = some old := e
          obtain ⟨r,rep,v,perm⟩ := ib vb p e'
          refine ⟨repairFour r a c d,?_,repairFour_valid r a c d v va vc vd,?_⟩
          · rw [dropAt,rep]; rfl
          · simp only [repairFour_keys,keys]
            have perm := perm.append_right (keys a)
            have perm := perm.append_right (keys c)
            have perm := perm.append_right (keys d)
            have swap : (keys b ++ (keys a)).Perm ((keys a) ++ keys b) := List.perm_append_comm
            have swap := swap.append_right (keys c ++ keys d)
            exact (by simpa only [List.append_assoc] using perm.trans (by simpa only [List.append_assoc] using swap))
        | succ i =>
          cases i with
          | zero =>
            have e' : read c p = some old := e
            obtain ⟨r,rep,v,perm⟩ := ic vc p e'
            refine ⟨repairFour r a b d,?_,repairFour_valid r a b d v va vb vd,?_⟩
            · rw [dropAt,rep]; rfl
            · simp only [repairFour_keys,keys]
              have perm := perm.append_right (keys a)
              have perm := perm.append_right (keys b)
              have perm := perm.append_right (keys d)
              have swap : (keys c ++ (keys a ++ keys b)).Perm ((keys a ++ keys b) ++ keys c) := List.perm_append_comm
              have swap := swap.append_right (keys d)
              exact (by simpa only [List.append_assoc] using perm.trans (by simpa only [List.append_assoc] using swap))
          | succ i =>
            cases i with
            | zero =>
              have e' : read d p = some old := e
              obtain ⟨r,rep,v,perm⟩ := id vd p e'
              refine ⟨repairFour r a b c,?_,repairFour_valid r a b c v va vb vc,?_⟩
              · rw [dropAt,rep]; rfl
              · simp only [repairFour_keys,keys]
                have perm := perm.append_right (keys a)
                have perm := perm.append_right (keys b)
                have perm := perm.append_right (keys c)
                have swap : (keys d ++ (keys a ++ keys b ++ keys c)).Perm ((keys a ++ keys b ++ keys c) ++ keys d) := List.perm_append_comm
                exact (by simpa only [List.append_assoc] using perm.trans (by simpa only [List.append_assoc] using swap))
            | succ i =>
              simp [read] at e

def finishDelete : Residual α h → Heap α
  | .gone => none
  | .fit t | .shrunk t => some ⟨_,t⟩

theorem finishDelete_valid [LinearOrder α] (r : Residual α h) (v : ResidualValid r) :
    HeapValid (finishDelete r) := by cases r <;> exact v

theorem finishDelete_keys (r : Residual α h) : heapKeys (finishDelete r) = residualKeys r := by
  cases r <;> rfl

def delete [LinearOrder α] (p : Handle) : Heap α → Option (Heap α)
  | none => none
  | some t => (dropAt t.2 p).map finishDelete

theorem delete_spec [LinearOrder α] (t : Packed α) (v : Valid t.2)
    (p : Handle) (k : α) (e : read t.2 p = some k) :
    ∃ u, delete p (some t) = some u ∧ HeapValid u ∧
      (k :: heapKeys u).Perm (keys t.2) := by
  obtain ⟨u,eu,vu,pu⟩ := dropAt_spec t.2 v p k e
  refine ⟨finishDelete u,?_,finishDelete_valid u vu,?_⟩
  · rw [delete,eu]
    rfl
  · simpa only [finishDelete_keys] using pu

def extractMin [LinearOrder α] : Heap α → Option ((Handle × α) × Heap α)
  | none => none
  | some t =>
    let m := minimum t.2
    (delete m.1 (some t)).map (fun result => (m,result))

theorem extractMin_spec [LinearOrder α] (t : Packed α) (v : Valid t.2) :
    ∃ p k u, extractMin (some t) = some ((p,k),u) ∧ HeapValid u ∧
      (k :: heapKeys u).Perm (keys t.2) ∧ ∀ x ∈ keys t.2, k ≤ x := by
  have ⟨r,e,_⟩ := minimum_spec t.2 v
  obtain ⟨u,eu,vu,pu⟩ := dropAt_spec t.2 v _ _ r
  refine ⟨(minimum t.2).1,(minimum t.2).2,finishDelete u,?_,finishDelete_valid u vu,?_,?_⟩
  · unfold extractMin delete
    simp only [eu]
    rfl
  · simpa only [finishDelete_keys] using pu
  · intro x hx
    rw [e]
    exact small_le v hx

end CLRS.FibHeap.Heap234
