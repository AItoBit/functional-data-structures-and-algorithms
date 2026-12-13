import DisjointSets.LCA

namespace CLRS.DisjointSets.LCA

def pairKnown (q : Query) (black : List Address) : ℕ :=
  if q.1 ∈ black ∧ q.2 ∈ black then 1 else 0

def fire (q : Query) (u : Address) (black : List Address) : ℕ :=
  if u = q.1 then (if q.2 ∈ u::black then 1 else 0)
  else if u = q.2 then (if q.1 ∈ u::black then 1 else 0)
  else 0

theorem fire_ticket (q : Query) (u : Address) (black : List Address) (fresh : u ∉ black) :
    fire q u black + pairKnown q black = pairKnown q (u::black) := by
  obtain ⟨a,b⟩ := q
  by_cases ea : u = a
  · subst a
    by_cases eb : u = b
    · subst b
      simp [fire,pairKnown,fresh]
    · simp [fire,pairKnown,fresh,Ne.symm eb]
  · by_cases eb : u = b
    · subst b
      simp [fire,pairKnown,fresh,Ne.symm ea,ea]
    · simp [fire,pairKnown,Ne.symm ea,Ne.symm eb,ea,eb]

def finishGate (q : Query) (black : List Address) : List Address → ℕ
  | [] => 0
  | u::us => fire q u black + finishGate q (u::black) us

theorem gate_telescope (q : Query) (black todo : List Address)
    (nodup : (black ++ todo).Nodup) :
    finishGate q black todo + pairKnown q black = pairKnown q (black ++ todo) := by
  induction todo generalizing black with
  | nil => simp [finishGate]
  | cons u us ih =>
    have p : (u :: (black ++ us)).Perm (black ++ (u::us)) := List.perm_middle.symm
    have nd : (u::(black++us)).Nodup := p.nodup_iff.mpr nodup
    have fresh := (List.nodup_cons.mp nd).1
    have nf : u ∉ black := fun h => fresh (List.mem_append_left _ h)
    have nd' : ((u::black)++us).Nodup := nd
    have h := ih (u::black) nd'
    have one := fire_ticket q u black nf
    have eq : pairKnown q ((u::black)++us) = pairKnown q (black ++ (u::us)) := by
      unfold pairKnown
      change (if q.1 ∈ u::(black++us) ∧ q.2 ∈ u::(black++us) then _ else _) = _
      simp only [p.mem_iff]
    rw [eq] at h
    simp only [finishGate]
    omega

/-- Part (a) under the DFS precondition that each node becomes black
once. A pair is printed when its second endpoint becomes black. This
also handles self-pairs, which are printed at their single endpoint. -/
theorem answer_once (q : Query) (finishOrder : List Address)
    (distinct : finishOrder.Nodup) (a : q.1 ∈ finishOrder) (b : q.2 ∈ finishOrder) :
    finishGate q [] finishOrder = 1 := by
  have step := gate_telescope q [] finishOrder (by simpa using distinct)
  simpa [pairKnown,a,b] using step

theorem label_exists (q : Address) (cs : List Component) :
    (label q cs).isSome = true ↔ ∃ c ∈ cs, q ∈ c.members := by
  induction cs with
  | nil => simp [label]
  | cons c cs ih =>
    by_cases h : q ∈ c.members
    · simp [label,h, List.mem_cons]
    · simp [label,h, List.mem_cons,ih]

/-- At each step of the executable list-component traversal, a query
fires exactly when the corresponding BLACK gate fires, assuming the
flattened black set matches that step's component union. -/
theorem answer_gate (q : Query) (u : Address) (black : List Address) (cs : List Component)
    (seen : ∀ a, a ∈ u::black ↔ ∃ c ∈ cs, a ∈ c.members) :
    (answerAt u cs q).isSome = true ↔ fire q u black = 1 := by
  have mapped : ∀ a, ((label a cs).map fun t => Answer.mk q t).isSome = (label a cs).isSome := by
    intro a
    cases label a cs <;> rfl
  unfold answerAt fire
  by_cases ha : u = q.1
  · rw [if_pos ha,if_pos ha]
    rw [mapped,label_exists,← seen]
    by_cases h : q.2 ∈ u::black <;> simp [h]
  · rw [if_neg ha,if_neg ha]
    by_cases hb : u = q.2
    · rw [if_pos hb,if_pos hb]
      rw [mapped,label_exists,← seen]
      by_cases h : q.1 ∈ u::black <;> simp [h]
    · simp [hb]

end CLRS.DisjointSets.LCA
