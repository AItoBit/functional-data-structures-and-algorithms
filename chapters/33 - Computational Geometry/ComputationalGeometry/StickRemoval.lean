import ComputationalGeometry.Sticks
import Mathlib.Data.List.Basic

namespace CLRS.ComputationalGeometry.Sticks

namespace Removal

variable {α : Type} [DecidableEq α]
local instance : BEq (α × ℕ) := instBEqOfDecidableEq

def CountOK (blocks : α → α → Bool) (rows : List (α × ℕ)) : Prop :=
  ∀ r ∈ rows, r.2 = (rows.map Prod.fst).countP (fun a => blocks a r.1)

def remove (blocks : α → α → Bool) (r : α × ℕ) (rows : List (α × ℕ)) : List (α × ℕ) :=
  (rows.erase r).map (fun v => (v.1,v.2-(blocks r.1 v.1).toNat))

private theorem remove_labels (blocks : α → α → Bool) (r : α × ℕ) (rows : List (α × ℕ)) :
    (remove blocks r rows).map Prod.fst = (rows.erase r).map Prod.fst := by
  simp [remove,List.map_map,Function.comp_def]

private theorem label_perm (blocks : α → α → Bool) {r : α × ℕ} {rows : List (α × ℕ)}
    (mem : r ∈ rows) : (rows.map Prod.fst).Perm (r.1::(remove blocks r rows).map Prod.fst) := by
  rw [remove_labels]
  simpa only [List.map_cons] using (List.perm_cons_erase mem).map Prod.fst

private theorem remove_count_ok (blocks : α → α → Bool) {r : α × ℕ} {rows : List (α × ℕ)}
    (mem : r ∈ rows) (valid : CountOK blocks rows) : CountOK blocks (remove blocks r rows) := by
  intro v hv
  obtain ⟨entry,he,rfl⟩ := List.mem_map.mp hv
  have old := valid entry (List.erase_subset he)
  have counts := (label_perm blocks mem).countP_eq (fun a => blocks a entry.1)
  simp only [List.countP_cons] at counts
  change entry.2-(blocks r.1 entry.1).toNat =
    ((remove blocks r rows).map Prod.fst).countP (fun a => blocks a entry.1)
  rw [old,counts]
  cases h : blocks r.1 entry.1 <;> simp [h]

private theorem zero_ready (blocks : α → α → Bool) {r : α × ℕ} {rows : List (α × ℕ)}
    (mem : r ∈ rows) (valid : CountOK blocks rows) (zero : r.2=0) :
    ∀ a ∈ rows.map Prod.fst, blocks a r.1 = false := by
  have h := List.countP_eq_zero.mp ((valid r mem).symm.trans zero)
  intro a ha
  exact Bool.eq_false_of_not_eq_true (h a ha)

/-- Repeatedly remove a zero-indegree row and decrement its outgoing neighbors. -/
def search (blocks : α → α → Bool) : ℕ → List (α × ℕ) → Option (List α)
  | _, [] => some []
  | 0, _::_ => none
  | fuel+1, current@(_::_) =>
    match current.find? (fun r => r.2 == 0) with
    | none => none
    | some r => (search blocks fuel (remove blocks r current)).map (r.1::·)

def Legal (blocks : α → α → Bool) (inputs order : List α) : Prop :=
  order.Perm inputs ∧ order.Pairwise (fun a b => blocks b a = false)

theorem search_sound (blocks : α → α → Bool) (fuel : ℕ) (rows : List (α × ℕ))
    (ok : CountOK blocks rows) {order : List α} (e : search blocks fuel rows = some order) :
    Legal blocks (rows.map Prod.fst) order := by
  induction fuel generalizing rows order with
  | zero =>
    cases rows with
    | nil =>
      simp [search] at e
      subst order
      exact ⟨List.Perm.nil,List.Pairwise.nil⟩
    | cons a rs => simp [search] at e
  | succ fuel ih =>
    cases rows with
    | nil =>
      simp [search] at e
      subst order
      exact ⟨List.Perm.nil,List.Pairwise.nil⟩
    | cons a rs =>
      let rows := a::rs
      change search blocks (fuel+1) rows = some order at e
      rw [search] at e
      cases chosen : rows.find? (fun r => r.2 == 0) with
      | none => simp [rows,chosen] at e
      | some r =>
        have mem := List.mem_of_find?_eq_some chosen
        have zero : r.2=0 := by simpa using List.find?_some chosen
        have ready := zero_ready blocks mem ok zero
        rw [chosen] at e
        change (search blocks fuel (remove blocks r rows)).map (r.1::·) = some order at e
        cases tail : search blocks fuel (remove blocks r rows) with
        | none => simp [tail] at e
        | some rest =>
          simp [tail] at e
          subst order
          obtain ⟨perm,pairs⟩ := ih _ (remove_count_ok blocks mem ok) tail
          refine ⟨(perm.cons r.1).trans (label_perm blocks mem).symm,List.pairwise_cons.mpr ⟨?_,pairs⟩⟩
          intro b hb
          apply ready b
          have seen := perm.mem_iff.mp hb
          rw [remove_labels] at seen
          obtain ⟨q,hq,rfl⟩ := List.mem_map.mp seen
          exact List.mem_map_of_mem (List.erase_subset hq)

theorem search_complete (blocks : α → α → Bool) (irr : ∀ a, blocks a a = false)
    (fuel : ℕ) (rows : List (α × ℕ)) (enough : rows.length ≤ fuel)
    (ok : CountOK blocks rows) (possible : ∃ order, Legal blocks (rows.map Prod.fst) order) :
    ∃ order, search blocks fuel rows = some order := by
  induction fuel generalizing rows with
  | zero =>
    cases rows with
    | nil => exact ⟨[],rfl⟩
    | cons a rs => simp at enough
  | succ fuel ih =>
    cases rows with
    | nil => exact ⟨[],rfl⟩
    | cons a rs =>
      let rows := a::rs
      obtain ⟨order,perm,pairs⟩ := possible
      have chosenExists : ∃ r, rows.find? (fun r => r.2 == 0) = some r := by
        cases choice : rows.find? (fun r => r.2 == 0) with
        | some r => exact ⟨r,rfl⟩
        | none =>
          exfalso
          cases order with
          | nil => simpa [rows] using perm.length_eq
          | cons first rest =>
            have firstMem : first ∈ rows.map Prod.fst := perm.mem_iff.mp (by simp)
            obtain ⟨r,mem,key⟩ := List.mem_map.mp firstMem
            have all : ∀ b ∈ rows.map Prod.fst, ¬ blocks b r.1 = true := by
              intro b hb
              have hb' := perm.mem_iff.mpr hb
              rcases List.mem_cons.mp hb' with eq | tail
              · rw [eq,key,irr]
                decide
              · rw [key,(List.pairwise_cons.mp pairs).1 _ tail]
                decide
            have z : r.2 = 0 := (ok r mem).trans (List.countP_eq_zero.mpr all)
            exact (List.find?_eq_none.mp choice r mem) (by simp [z])
      obtain ⟨r,chosen⟩ := chosenExists
      have mem := List.mem_of_find?_eq_some chosen
      have pair := label_perm blocks mem
      have restEnough : (remove blocks r rows).length ≤ fuel := by
        have len := pair.length_eq
        simp only [List.length_map,List.length_cons] at len
        change rows.length ≤ fuel+1 at enough
        omega
      have pickMem : r.1 ∈ order := (perm.trans pair).mem_iff.mpr (by simp)
      have restLegal : Legal blocks ((remove blocks r rows).map Prod.fst) (order.erase r.1) := by
        have same := (List.perm_cons_erase pickMem).symm.trans (perm.trans pair)
        exact ⟨same.cons_inv,List.Pairwise.sublist List.erase_sublist pairs⟩
      obtain ⟨res,tail⟩ := ih _ restEnough (remove_count_ok blocks mem ok) ⟨_,restLegal⟩
      refine ⟨r.1::res,?_⟩
      change search blocks (fuel+1) rows = _
      rw [search,chosen]
      change (search blocks fuel (remove blocks r rows)).map (r.1::·) = _
      rw [tail]
      rfl

def build (blocks : α → α → Bool) (inputs : List α) : List (α × ℕ) :=
  inputs.map (fun v => (v,inputs.countP (fun a => blocks a v)))

@[simp] theorem build_labels (blocks : α → α → Bool) (inputs : List α) :
    (build blocks inputs).map Prod.fst = inputs := by
  simp [build,List.map_map,Function.comp_def]

theorem build_count_ok (blocks : α → α → Bool) (inputs : List α) :
    CountOK blocks (build blocks inputs) := by
  intro r hr
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
  rw [build_labels]

def topologicalRemoval (blocks : α → α → Bool) (inputs : List α) : Option (List α) :=
  search blocks inputs.length (build blocks inputs)

theorem topologicalRemoval_sound (blocks : α → α → Bool) (inputs : List α) {order : List α}
    (h : topologicalRemoval blocks inputs = some order) : Legal blocks inputs order := by
  simpa only [build_labels] using
    (search_sound blocks inputs.length (build blocks inputs) (build_count_ok blocks inputs) h)

theorem topologicalRemoval_complete (blocks : α → α → Bool) (irr : ∀ a, blocks a a = false)
    (inputs : List α) (possible : ∃ order, Legal blocks inputs order) :
    ∃ order, topologicalRemoval blocks inputs = some order := by
  exact search_complete blocks irr inputs.length (build blocks inputs)
    (by simp [build]) (build_count_ok blocks inputs) (by rwa [build_labels])

end Removal

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem aboveTest_self (s : Stick K) : aboveTest s s = false := by
  cases h : aboveTest s s
  · rfl
  · obtain ⟨p,_,_,contra⟩ := (aboveTest_correct s s).mp h
    exact (lt_irrefl _ contra).elim

def pickup {n : ℕ} (sticks : Fin n → Stick K) : Option (List (Fin n)) :=
  Removal.topologicalRemoval (fun a b => aboveTest (sticks a) (sticks b)) (List.finRange n)

def PickupLegal {n : ℕ} (sticks : Fin n → Stick K) (order : List (Fin n)) : Prop :=
  order.Perm (List.finRange n) ∧ order.Pairwise (fun a b => ¬ Above (sticks b) (sticks a))

theorem pickup_sound {n : ℕ} (sticks : Fin n → Stick K) (order : List (Fin n))
    (eq : pickup sticks = some order) : PickupLegal sticks order := by
  obtain ⟨perm,h⟩ := Removal.topologicalRemoval_sound _ _ eq
  refine ⟨perm,h.imp (fun {_ _} test => ?_)⟩
  rw [← aboveTest_correct]
  intro isTrue
  exact Bool.false_ne_true (test.symm.trans isTrue)

theorem pickup_complete {n : ℕ} (sticks : Fin n → Stick K)
    (h : ∃ order, PickupLegal sticks order) : ∃ order, pickup sticks = some order := by
  apply Removal.topologicalRemoval_complete _ (fun a => aboveTest_self (sticks a))
  obtain ⟨order,perm,pairs⟩ := h
  exact ⟨order,perm,pairs.imp (fun {_ _} apart =>
    Bool.eq_false_of_not_eq_true ((aboveTest_correct _ _).not.mpr apart))⟩

end CLRS.ComputationalGeometry.Sticks
