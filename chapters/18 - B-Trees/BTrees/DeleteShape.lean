import BTrees.Delete

namespace CLRS.BTrees.Deletion

/-- All pages have at most (2t-1) keys, all child pages have at least (t-1)
keys, and all leaves are at the displayed depth. The bound at the top page is
tracked separately, so a deletion can pass through an empty internal root. -/
inductive Shape {α : Type} (t : Nat) : Nat → Tree α → Prop
  | leaf (bound : xs.length ≤ 2*t-1) : Shape t 0 (.leaf xs)
  | branch (bound : cs.length ≤ 2*t-1) (head : Shape t h c)
      (headMin : t-1 ≤ c.keyCount)
      (tail : ∀ p ∈ cs, Shape t h p.2)
      (tailMin : ∀ p ∈ cs, t-1 ≤ p.2.keyCount) :
      Shape t (h+1) (.branch c cs)

theorem Shape.bound {t h : Nat} {x : Tree α} (e : Shape t h x) :
    x.keyCount ≤ 2*t-1 := by cases e <;> assumption

theorem Shape.merge_exists {t h : Nat} {l r : Tree α} {k : α}
    (hl : Shape t h l) (hr : Shape t h r) : ∃ u, merge l k r = some u := by
  cases hl with
  | leaf => cases hr; exact ⟨_,rfl⟩
  | branch => cases hr; exact ⟨_,rfl⟩

theorem Shape.merge_shape {t h : Nat} {l r u : Tree α} {k : α}
    (hl : Shape t h l) (hr : Shape t h r)
    (bound : l.keyCount + 1 + r.keyCount ≤ 2*t-1)
    (he : merge l k r = some u) : Shape t h u := by
  cases hl with
  | leaf h =>
    cases hr
    simp [merge] at he
    subst u
    apply Shape.leaf
    simpa [Tree.keyCount, add_assoc, add_comm, add_left_comm] using bound
  | branch a l lm ls lms =>
    cases hr with
    | branch b r rm rs rms =>
      simp [merge] at he
      subst u
      refine Shape.branch ?_ l lm ?_ ?_
      · simpa [Tree.keyCount, add_assoc, add_comm, add_left_comm] using bound
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact ls _ hp
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact r
          · exact rs _ hp
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact lms _ hp
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact rm
          · exact rms _ hp

theorem unsnoc_of_ne_nil {xs : List α} (h : xs ≠ []) : ∃ pre v, unsnoc xs = some (pre,v) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨[],x,rfl⟩
    | cons y ys =>
      obtain ⟨pre,v,e⟩ := ih (by simp)
      exact ⟨x::pre,v,by simp [unsnoc,e]⟩

theorem Shape.borrowLeft_exists {t h : Nat} {l r : Tree α} {k : α}
    (hl : Shape t h l) (hr : Shape t h r) (ht : 0 < l.keyCount) :
    ∃ l' k' r', borrowLeft l k r = some (l',k',r') := by
  cases hl with
  | @leaf ls bound =>
    cases hr with
    | @leaf rs _ =>
      obtain ⟨pre,v,he⟩ := unsnoc_of_ne_nil (xs := ls) (fun e => by simp [e,Tree.keyCount] at ht)
      exact ⟨.leaf pre,v,.leaf (k::rs),by simp [borrowLeft,he]⟩
  | @branch h c cs bound head headMin tail tailMin =>
    cases hr with
    | @branch _ r rs _ _ _ _ _ =>
      obtain ⟨pre,v,he⟩ := unsnoc_of_ne_nil (xs := cs) (fun e => by simp [e,Tree.keyCount] at ht)
      obtain ⟨v,x⟩ := v
      exact ⟨.branch c pre,v,.branch x ((k,r)::rs),by simp [borrowLeft,he]⟩

theorem Shape.borrowRight_exists {t h : Nat} {l r : Tree α} {k : α}
    (hl : Shape t h l) (hr : Shape t h r) (ht : 0 < r.keyCount) :
    ∃ l' k' r', borrowRight l k r = some (l',k',r') := by
  cases hr with
  | @leaf rs bound =>
    cases hl
    cases rs with
    | nil => simp [Tree.keyCount] at ht
    | cons => exact ⟨_,_,_,rfl⟩
  | @branch h r rs bound head headMin tail tailMin =>
    cases hl
    cases rs with
    | nil => simp [Tree.keyCount] at ht
    | cons p rs =>
      cases p
      exact ⟨_,_,_,rfl⟩

theorem Shape.borrowLeft_shape {t h : Nat} {l r l' r' : Tree α} {k k' : α}
    (hl : Shape t h l) (hr : Shape t h r)
    (room : r.keyCount + 1 ≤ 2*t-1)
    (e : borrowLeft l k r = some (l',k',r')) : Shape t h l' ∧ Shape t h r' := by
  obtain ⟨_,dl,dr⟩ := borrowLeft_spec e
  have lu := hl.bound
  have l'u : l'.keyCount ≤ 2*t-1 := by omega
  have r'u : r'.keyCount ≤ 2*t-1 := by omega
  cases hl with
  | @leaf ls _ =>
    cases hr with
    | @leaf rs _ =>
      cases he : unsnoc ls with
      | none => simp [borrowLeft,he] at e
      | some p =>
        obtain ⟨pre,v⟩ := p
        simp [borrowLeft,he] at e
        rcases e with ⟨rfl,rfl,rfl⟩
        exact ⟨.leaf l'u,.leaf r'u⟩
  | @branch h l ls _ head headMin tail tailMin =>
    cases hr with
    | @branch _ r rs _ rhead rmin rtail rtailMin =>
      cases he : unsnoc ls with
      | none => simp [borrowLeft,he] at e
      | some p =>
        obtain ⟨pre,v,c⟩ := p
        simp [borrowLeft,he] at e
        rcases e with ⟨rfl,rfl,rfl⟩
        have all : ∀ p ∈ pre ++ [(v,c)], Shape t h p.2 :=
          unsnoc_spec he ▸ tail
        have allMin : ∀ p ∈ pre ++ [(v,c)], t-1 ≤ p.2.keyCount :=
          unsnoc_spec he ▸ tailMin
        refine ⟨.branch l'u head headMin ?_ ?_,
          .branch r'u (all (v,c) (by simp)) (allMin (v,c) (by simp)) ?_ ?_⟩
        · exact fun p hp => all p (List.mem_append_left _ hp)
        · exact fun p hp => allMin p (List.mem_append_left _ hp)
        · exact fun p hp => (List.mem_cons.mp hp).elim (fun he => he.symm ▸ rhead) (rtail p)
        · exact fun p hp => (List.mem_cons.mp hp).elim (fun he => he.symm ▸ rmin) (rtailMin p)

theorem Shape.borrowRight_shape {t h : Nat} {l r l' r' : Tree α} {k k' : α}
    (hl : Shape t h l) (hr : Shape t h r)
    (room : l.keyCount + 1 ≤ 2*t-1)
    (e : borrowRight l k r = some (l',k',r')) : Shape t h l' ∧ Shape t h r' := by
  obtain ⟨_,dl,dr⟩ := borrowRight_spec e
  have ru := hr.bound
  have l'u : l'.keyCount ≤ 2*t-1 := by omega
  have r'u : r'.keyCount ≤ 2*t-1 := by omega
  cases hr with
  | @leaf rs _ =>
    cases hl with
    | @leaf ls _ =>
      cases rs with
      | nil => simp [borrowRight] at e
      | cons v rest =>
        simp [borrowRight] at e
        rcases e with ⟨rfl,rfl,rfl⟩
        exact ⟨.leaf l'u,.leaf r'u⟩
  | @branch h r rs _ head headMin tail tailMin =>
    cases hl with
    | @branch _ l ls _ lhead lmin ltail ltailMin =>
      cases rs with
      | nil => simp [borrowRight] at e
      | cons p rs =>
        obtain ⟨v,c⟩ := p
        simp [borrowRight] at e
        rcases e with ⟨rfl,rfl,rfl⟩
        refine ⟨.branch l'u lhead lmin ?_ ?_,
          .branch r'u (tail (v,c) (by simp)) (tailMin (v,c) (by simp)) ?_ ?_⟩
        · intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · exact ltail p hp
          · rcases List.mem_singleton.mp hp with rfl
            exact head
        · intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · exact ltailMin p hp
          · rcases List.mem_singleton.mp hp with rfl
            exact headMin
        · exact fun p hp => tail p (List.mem_cons_of_mem _ hp)
        · exact fun p hp => tailMin p (List.mem_cons_of_mem _ hp)

end CLRS.BTrees.Deletion
