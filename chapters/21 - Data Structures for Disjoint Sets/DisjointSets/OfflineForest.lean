import DisjointSets.Offline
import DisjointSets.Forest

namespace CLRS.DisjointSets.Offline

/-- Each component contains a run of retired slots followed by its next
available slot. The last slot is a sentinel; it is never filled. -/
structure Slots (m : ℕ) where
  forest : Forest.State (m+1)
  available : Fin (m+1) → Fin (m+1)

def Slots.empty (m : ℕ) : Slots m := ⟨Forest.make (m+1),id⟩

def Slots.consume (s : Slots m) (key : Arrival) :
    Option (Slots m × Option (ℕ × ℕ) × ℕ) := do
  let i : Fin (m+1) := ⟨min key.time m, by omega⟩
  let (t,r,c₁) ← s.forest.find i
  let j := s.available r
  if h : j.val < m then
    let j' : Fin (m+1) := ⟨j.val+1,by omega⟩
    let (u,q,c₂) ← t.find j'
    let next := s.available q
    let winner := u.winner r q
    let labels := fun x => if x = winner then next else s.available x
    some (⟨u.link r q,labels⟩,some (j.val,key.key),c₁+c₂+1)
  else
    some (⟨t,s.available⟩,none,c₁)

theorem consume_total (s : Slots m) (key : Arrival) (v : s.forest.Valid) :
    ∃ t hit c, s.consume key = some (t,hit,c) ∧ t.forest.Valid := by
  let i : Fin (m+1) := ⟨min key.time m, by omega⟩
  obtain ⟨t,r,c₁,f₁⟩ := Forest.find_total s.forest v i
  obtain ⟨vt,rr,_,_,inv₁⟩ := Forest.find_spec v f₁
  let j := s.available r
  by_cases h : j.val < m
  · let jp : Fin (m+1) := ⟨j.val+1,by omega⟩
    obtain ⟨u,q,c₂,f₂⟩ := Forest.find_total t vt jp
    obtain ⟨vu,rq,_,_,inv₂⟩ := Forest.find_spec vt f₂
    have rr' := (inv₂ i r).mpr ((inv₁ i r).mpr rr)
    have rq' := (inv₂ jp q).mpr rq
    obtain ⟨_,wr⟩ := rr'
    obtain ⟨_,wq⟩ := rq'
    let labels := fun x => if x = u.winner r q then s.available q else s.available x
    refine ⟨⟨u.link r q,labels⟩,some (j.val,key.key),c₁+c₂+1,?_,
      Forest.link_valid vu wr.root_eq wq.root_eq⟩
    simp [Slots.consume,show (⟨min key.time m, _⟩ : Fin (m+1)) = i from rfl,
      f₁,show s.available r = j from rfl,h,show (⟨j.val+1,_⟩ : Fin (m+1)) = jp from rfl,f₂,labels]
  · refine ⟨⟨t,s.available⟩,none,c₁,?_,vt⟩
    simp [Slots.consume,show (⟨min key.time m,_⟩ : Fin (m+1)) = i from rfl,f₁,
      show s.available r = j from rfl,h]

/-- The slot stored at a representative belongs to its component. -/
def Slots.Labelled (s : Slots m) : Prop :=
  ∀ x r, Forest.Reach s.forest.parent x r →
    Forest.Reach s.forest.parent (s.available r) r

theorem labels_initial (m : ℕ) : (Slots.empty m).Labelled := by
  intro x r hr
  obtain ⟨_,walk⟩ := hr
  exact ⟨[], Forest.Walk.root walk.root_eq⟩

theorem latest_unique (s : Slots m) (h : s.Labelled) {x y r q : Fin (m+1)}
    (rx : Forest.Reach s.forest.parent x r) (ry : Forest.Reach s.forest.parent y q) :
    s.available r = s.available q ↔ r = q := by
  constructor
  · intro e
    obtain ⟨_,a⟩ := h x r rx
    obtain ⟨_,b⟩ := h y q ry
    rw [e] at a
    exact a.unique b
  · intro e
    rw [e]

/-- At each successful allocation, the rank-selected representative has
the label of the component immediately after the consumed slot. -/
theorem merge_label_exact {n : ℕ} (u : Forest.State n)
    (a b : Fin n) (lab : Fin n → Fin n) {x r : Fin n}
    (ha : u.parent a = a) (hb : u.parent b = b)
    (hr : Forest.Reach u.parent x r)
    (hlabel : ∀ y q, Forest.Reach u.parent y q → Forest.Reach u.parent (lab q) q) :
    let f := fun y => if y = u.winner a b then lab b else lab y
    ∃ r', Forest.Reach (u.link a b).parent x r' ∧
      f r' = if lab r = lab a then lab b else lab r := by
  let k := u.winner a b
  let f := fun y => if y = k then lab b else lab y
  have move := Forest.link_reach ha hb hr
  refine ⟨_,move,?_⟩
  have ea : lab r = lab a ↔ r = a := by
    constructor
    · intro e
      obtain ⟨_,t⟩ := hlabel x r hr
      obtain ⟨_,v⟩ := hlabel a a ⟨[],Forest.Walk.root ha⟩
      rw [e] at t
      exact t.unique v
    · intro e
      rw [e]
  change f (Forest.mergedLabel u a b r) = _
  simp only [ea]
  by_cases ra : r = a
  · simp [Forest.mergedLabel,ra,f,k]
  · by_cases rb : r = b
    · simp [Forest.mergedLabel,ra,rb,f,k]
    · have hkw : r ≠ k := by
        unfold k Forest.State.winner
        split <;> assumption
      simp [Forest.mergedLabel,ra,rb,f,hkw]

def Slots.run (s : Slots m) : List Arrival → Option (Output × ℕ)
  | [] => some ([],0)
  | a :: as => do
    let (t,assignment,c) ← s.consume a
    let (rest,work) ← t.run as
    some (assignment.toList ++ rest,c+work)

theorem run_total (s : Slots m) (keys : List Arrival) (v : s.forest.Valid) :
    ∃ out work, s.run keys = some (out,work) := by
  induction keys generalizing s with
  | nil => exact ⟨[],0,rfl⟩
  | cons a as ih =>
    obtain ⟨t,slot,charge,e,valid⟩ := consume_total s a v
    obtain ⟨rest,w,f⟩ := ih t valid
    exact ⟨slot.toList ++ rest, charge+w, by simp [Slots.run,e,f]⟩

def solveForest (batches : List (List ℕ)) (m : ℕ) : Option (Output × ℕ) :=
  let keys := (batches.zipIdx).flatMap fun (xs,t) => xs.map (fun x => Arrival.mk x t)
  (Slots.empty m).run (keys.mergeSort fun x y => x.key ≤ y.key)

def exampleForest := (solveForest [[4,8],[3],[9,2,6],[],[],[1,7],[5]] 6).map
  fun (pairs,work) => (pairs.mergeSort (fun a b => a.1 ≤ b.1),work)

#eval exampleForest

end CLRS.DisjointSets.Offline
