import NPCompleteness.CircuitPadding

namespace CLRS.NPCompleteness.CircuitSAT

def renameLit (f : A → B) (l : Literal A) : Literal B := (f l.1,l.2)

def renameCNF (f : A → B) (cs : CNF A) : CNF B :=
  cs.map (List.map (renameLit f))

@[simp] theorem renameClause_holds (f : A → B) (g : B → Bool) (cs : Clause A) :
    Clause.Holds g (cs.map (renameLit f)) ↔ Clause.Holds (g ∘ f) cs := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [renameLit,Function.comp_def,ih]

@[simp] theorem renameCNF_holds (f : A → B) (g : B → Bool) (cs : CNF A) :
    (renameCNF f cs).Holds g ↔ cs.Holds (g ∘ f) := by
  induction cs with
  | nil => simp [renameCNF]
  | cons c cs ih => simp only [renameCNF,List.map_cons,cnf_cons,renameClause_holds] at ih ⊢
                    rw [ih]

theorem CNF.append_holds (a : V → Bool) (p q : CNF V) :
    (p++q).Holds a ↔ p.Holds a ∧ q.Holds a := by
  simp [CNF.Holds,List.mem_append,or_imp,forall_and]

theorem CNF.flatMap_holds (a : V → Bool) (f : A → CNF V) (l : List A) :
    CNF.Holds a (l.flatMap f) ↔ ∀ i ∈ l, (f i).Holds a := by
  constructor
  · intro h i hi cl hcl
    exact h cl (List.mem_flatMap.2 ⟨i,hi,hcl⟩)
  · intro h cl hcl
    obtain ⟨i,hi,hcl⟩ := List.mem_flatMap.1 hcl
    exact h i hi cl hcl

def Circuit.internals (c : Circuit I) : CNF (Wire I) :=
  (List.ofFn fun i : Fin c.gates.length => gateCNF i.val (c.gates.get i)).flatten

theorem Circuit.internals_holds (c : Circuit I) (a : I → Bool) (w : ℕ → Bool) :
    c.internals.Holds (wireAssign a w) ↔
      (∀ i : Fin c.gates.length, w i.val = (c.gates.get i).eval a w) := by
  constructor
  · intro h i
    apply (gateCNF_local i.val (c.gates.get i) a w).mp
    intro cl hcl
    exact h cl (List.mem_flatten.2 ⟨_,List.mem_ofFn.2 ⟨i,rfl⟩,hcl⟩)
  · intro h cl hcl
    obtain ⟨cs,hcs,member⟩ := List.mem_flatten.1 hcl
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 hcs
    exact (gateCNF_local i.val (c.gates.get i) a w).mpr (h i) cl member

theorem Circuit.internals_len (c : Circuit I) : c.internals.length ≤ 3*c.gates.length := by
  have b := c.toCNF_clauses
  change (c.internals.length+1) ≤ _ at b
  omega

theorem Circuit.internals_width (c : Circuit I) (cl : Clause (Wire I)) (h : cl ∈ c.internals) :
    cl.length ≤ 3 := (c.toCNF_width (List.mem_cons_of_mem _ h)).2

/-- A distinguished input is hardwired, the remaining inputs are certificate bits. -/
inductive Seed (cert : ℕ) where
  | fixed (b : Bool)
  | witness (i : Fin cert)
deriving DecidableEq

def Seed.eval (w : Fin cert → Bool) : Seed cert → Bool
  | .fixed b => b
  | .witness i => w i

/-- A bounded-step Boolean hardware verifier. The circuits have a common input vector
representing the preceding configuration. A halting verifier can use a self-loop to
preserve its answer until the specified time bound. -/
structure Hardware (width cert : ℕ) where
  initial : Fin width → Seed cert
  next : Fin width → Circuit (Fin width)
  answer : Fin width

def Hardware.step (m : Hardware width cert) (s : Fin width → Bool) : Fin width → Bool :=
  fun i => (m.next i).eval s

def Hardware.run (m : Hardware width cert) (w : Fin cert → Bool) : ℕ → Fin width → Bool
  | 0 => fun i => (m.initial i).eval w
  | k+1 => m.step (m.run w k)

def Hardware.Accepts (m : Hardware width cert) (time : ℕ) : Prop :=
  ∃ w, m.run w time m.answer = true

/-- Names match the layered acyclic structure of the unrolled hardware. -/
inductive TableauVar (width cert : ℕ)
  | witness (i : Fin cert)
  | state (t : ℕ) (i : Fin width)
  | gate (t : ℕ) (i : Fin width) (j : ℕ)
deriving DecidableEq

def wireEqual (x y : V) : CNF V :=
  [[(x,true),(y,false)],[(x,false),(y,true)]]

theorem wireEqual_holds (a : V → Bool) (x y : V) :
    (wireEqual x y).Holds a ↔ a x = a y := by
  cases hx : a x <;> cases hy : a y <;> simp [wireEqual,hx,hy]

def Hardware.initialCNF (m : Hardware width cert) (i : Fin width) :
    CNF (TableauVar width cert) :=
  match m.initial i with
  | .fixed b => [[(.state 0 i,b)]]
  | .witness j => wireEqual (.state 0 i) (.witness j)

theorem Hardware.initialCNF_holds (m : Hardware width cert)
    (a : TableauVar width cert → Bool) (i : Fin width) :
    (m.initialCNF i).Holds a ↔
      a (.state 0 i) = (m.initial i).eval (fun j => a (.witness j)) := by
  cases e : m.initial i <;> simp [Hardware.initialCNF,Seed.eval,wireEqual_holds,e]

def layerName (t : ℕ) (i : Fin width) : Wire (Fin width) → TableauVar width cert
  | .inl j => .state t j
  | .inr j => .gate t i j

def Hardware.localCNF (m : Hardware width cert) (t : ℕ) (i : Fin width) :
    CNF (TableauVar width cert) :=
  renameCNF (layerName t i) (m.next i).internals ++
    wireEqual (.state (t+1) i) (.gate t i (m.next i).output.val)

theorem Hardware.localCNF_holds (m : Hardware width cert)
    (a : TableauVar width cert → Bool) (t : ℕ) (i : Fin width) :
    (m.localCNF t i).Holds a ↔
      (∀ j : Fin (m.next i).gates.length, a (.gate t i j.val) =
        ((m.next i).gates.get j).eval (fun k => a (.state t k)) (fun k => a (.gate t i k))) ∧
      a (.state (t+1) i) = a (.gate t i (m.next i).output.val) := by
  rw [Hardware.localCNF,CNF.append_holds,wireEqual_holds,renameCNF_holds]
  have e : a ∘ layerName t i = wireAssign (fun j => a (.state t j)) (fun j => a (.gate t i j)) := by
    funext j
    cases j <;> rfl
  rw [e,Circuit.internals_holds]

/-- Every step and gate is written once; later layers reference the named wires. -/
def Hardware.tableau (m : Hardware width cert) (time : ℕ) : CNF (TableauVar width cert) :=
  [[(.state time m.answer,true)]] ++
  (List.ofFn fun i => m.initialCNF i).flatten ++
  (List.range time).flatMap (fun t => (List.ofFn fun i => m.localCNF t i).flatten)

theorem Hardware.tableau_holds (m : Hardware width cert)
    (a : TableauVar width cert → Bool) (time : ℕ) :
    (m.tableau time).Holds a ↔
      a (.state time m.answer) = true ∧
      (∀ i, (m.initialCNF i).Holds a) ∧
      (∀ t < time, ∀ i, (m.localCNF t i).Holds a) := by
  rw [Hardware.tableau,CNF.append_holds,CNF.append_holds,CNF.flatMap_holds]
  have flat (f : Fin width → CNF (TableauVar width cert)) :
      CNF.Holds a (List.ofFn f).flatten ↔ ∀ i, (f i).Holds a := by
    constructor
    · intro h i cl hc
      exact h cl (List.mem_flatten.2 ⟨_,List.mem_ofFn.2 ⟨i,rfl⟩,hc⟩)
    · intro h cl hc
      obtain ⟨cs,hcs,hc⟩ := List.mem_flatten.1 hc
      obtain ⟨i,rfl⟩ := List.mem_ofFn.1 hcs
      exact h i cl hc
  simp only [cnf_cons,clause_cons,cnf_nil,clause_nil,or_false,and_true,List.mem_range]
  simp_rw [flat]
  tauto

theorem Hardware.tableau_correct (m : Hardware width cert) (time : ℕ) :
    (m.tableau time).Sat ↔ m.Accepts time := by
  constructor
  · rintro ⟨a,ok⟩
    obtain ⟨ans,start,next⟩ := (m.tableau_holds a time).mp ok
    let w : Fin cert → Bool := fun i => a (.witness i)
    have induct (t : ℕ) (b : t ≤ time) : ∀ i, a (.state t i) = m.run w t i := by
      induction t with
      | zero => intro i; exact (m.initialCNF_holds a i).mp (start i)
      | succ t ih =>
        intro i
        obtain ⟨eq,link⟩ := (m.localCNF_holds a t i).mp (next t (by omega) i)
        have state : (fun j => a (.state t j)) = m.run w t := funext (ih (by omega))
        rw [state] at eq
        exact link.trans ((m.next i).wire_unique (m.run w t) (fun j => a (.gate t i j)) eq _ (m.next i).output.isLt)
    exact ⟨w,(induct time (by omega) m.answer).symm.trans ans⟩
  · rintro ⟨w,wok⟩
    let a : TableauVar width cert → Bool
      | .witness i => w i
      | .state t i => m.run w t i
      | .gate t i j => ((m.next i).values (m.run w t))[j]?.getD false
    refine ⟨a,(m.tableau_holds a time).mpr ⟨wok,?_,?_⟩⟩
    · intro i
      exact (m.initialCNF_holds a i).mpr rfl
    · intro t _ i
      exact (m.localCNF_holds a t i).mpr ⟨(m.next i).values_gate _,rfl⟩

private theorem flatMap_count (l : List A) (f : A → List B) (k : ℕ)
    (bound : ∀ a ∈ l, (f a).length ≤ k) :
    (l.flatMap f).length ≤ l.length*k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have head := bound a (by simp)
    have tail := ih (fun i hi => bound i (List.mem_cons_of_mem _ hi))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem ofFn_flatten_count {n : ℕ} (f : Fin n → List A) (k : ℕ)
    (h : ∀ i, (f i).length ≤ k) : (List.ofFn f).flatten.length ≤ n*k := by
  have b := flatMap_count (List.ofFn f) id k (fun a ha => by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 ha
    exact h i)
  simpa only [List.flatMap_def,List.map_id,List.length_ofFn] using b

theorem Hardware.tableau_count (m : Hardware width cert) (time g : ℕ)
    (budget : ∀ i, (m.next i).gates.length ≤ g) :
    (m.tableau time).length ≤ 1+width*2+time*(width*(3*g+2)) := by
  have start := ofFn_flatten_count (fun i => m.initialCNF i) 2 (fun i => by
    cases e : m.initial i <;> simp [Hardware.initialCNF,e,wireEqual]
    )
  have layer (t : ℕ) :
      (List.ofFn fun i => m.localCNF t i).flatten.length ≤ width*(3*g+2) :=
    ofFn_flatten_count _ _ (fun i => by
      have b := (m.next i).internals_len.trans (Nat.mul_le_mul_left 3 (budget i))
      simp [Hardware.localCNF,renameCNF,wireEqual]
      omega)
  have steps := flatMap_count (List.range time) (fun t => (List.ofFn fun i => m.localCNF t i).flatten)
    (width*(3*g+2)) (fun t _ => layer t)
  simp only [List.length_range] at steps
  simp only [Hardware.tableau,List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
  omega

theorem Hardware.tableau_width (m : Hardware width cert) (time : ℕ)
    (cl : Clause (TableauVar width cert)) (h : cl ∈ m.tableau time) : cl.length ≤ 3 := by
  simp only [Hardware.tableau,List.mem_append,List.mem_singleton] at h
  rcases h with (rfl | init) | later
  · simp
  · obtain ⟨l,hl,hr⟩ := List.mem_flatten.1 init
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 hl
    cases e : m.initial i with
    | fixed b =>
      simp [Hardware.initialCNF,e] at hr
      subst cl
      simp
    | witness j =>
      simp [Hardware.initialCNF,e,wireEqual] at hr
      rcases hr with rfl | rfl <;> simp
  · obtain ⟨t,_,ht⟩ := List.mem_flatMap.1 later
    obtain ⟨l,hl,hr⟩ := List.mem_flatten.1 ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 hl
    rw [Hardware.localCNF,List.mem_append] at hr
    rcases hr with inside | wire
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.1 inside
      simpa using (m.next i).internals_width c hc
    · simp [wireEqual] at wire
      rcases wire with rfl | rfl <;> simp

/-- Bounded hardware acceptance reduces to a formula of exactly three distinct
literals per clause, and the number of copies is linear in the time bound. -/
theorem Hardware.tableau_pad (m : Hardware width cert) (time g : ℕ)
    (budget : ∀ i, (m.next i).gates.length ≤ g) :
    ((m.tableau time).pad.Sat ↔ m.Accepts time) ∧
    (∀ c ∈ (m.tableau time).pad, c.length = 3 ∧ c.Nodup) ∧
    (m.tableau time).pad.length ≤ 8*(1+width*2+time*(width*(3*g+2))) :=
  ⟨(m.tableau time).pad_sat.trans (m.tableau_correct time),
    (m.tableau time).pad_width (m.tableau_width time),
    ((m.tableau time).pad_size).trans (Nat.mul_le_mul_left 8 (m.tableau_count time g budget))⟩

end CLRS.NPCompleteness.CircuitSAT
