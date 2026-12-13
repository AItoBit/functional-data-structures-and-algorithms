import NPCompleteness.Circuit
import Mathlib.Data.List.OfFn

namespace CLRS.NPCompleteness.CircuitSAT

abbrev Literal (V : Type) := V × Bool
abbrev Clause (V : Type) := List (Literal V)
abbrev CNF (V : Type) := List (Clause V)

def Clause.Holds (a : V → Bool) (c : Clause V) : Prop :=
  ∃ l ∈ c, a l.1 = l.2

def CNF.Holds (a : V → Bool) (f : CNF V) : Prop :=
  ∀ c ∈ f, Clause.Holds a c

def CNF.Sat (f : CNF V) : Prop := ∃ a : V → Bool, f.Holds a

def evalClause (a : V → Bool) (c : Clause V) : Bool :=
  c.any (fun l => a l.1 == l.2)

def evalCNF (a : V → Bool) (f : CNF V) : Bool :=
  f.all (evalClause a)

theorem evalClause_ok (a : V → Bool) (c : Clause V) :
    evalClause a c = true ↔ Clause.Holds a c := by
  simp [evalClause,Clause.Holds,List.any_eq_true]

theorem evalCNF_ok (a : V → Bool) (f : CNF V) :
    evalCNF a f = true ↔ f.Holds a := by
  simp [evalCNF,CNF.Holds,List.all_eq_true,evalClause_ok]

/-- Variables are primary inputs or the fresh output wire of a gate. -/
abbrev Wire (I : Type) := I ⊕ ℕ

private def gateLit (j : ℕ) (b : Bool) : Literal (Wire I) := (Sum.inr j,b)
private def inputLit (i : I) (b : Bool) : Literal (Wire I) := (Sum.inl i,b)

def wireAssign (a : I → Bool) (w : ℕ → Bool) : Wire I → Bool := Sum.elim a w

/-- A constant number of small clauses expresses each gate's defining equation. -/
def gateCNF (j : ℕ) : Gate I → CNF (Wire I)
  | .input i => [[gateLit j false,inputLit i true],[gateLit j true,inputLit i false]]
  | .constant b => [[gateLit j b]]
  | .neg u => [[gateLit j false,gateLit u false],[gateLit j true,gateLit u true]]
  | .conj u v => [[gateLit j false,gateLit u true],[gateLit j false,gateLit v true],
                 [gateLit j true,gateLit u false,gateLit v false]]
  | .disj u v => [[gateLit j true,gateLit u false],[gateLit j true,gateLit v false],
                 [gateLit j false,gateLit u true,gateLit v true]]

@[simp] theorem clause_nil (a : V → Bool) : ¬ Clause.Holds a [] := by simp [Clause.Holds]

@[simp] theorem clause_cons (a : V → Bool) (x : Literal V) (xs : Clause V) :
    Clause.Holds a (x::xs) ↔ a x.1 = x.2 ∨ Clause.Holds a xs := by
  constructor
  · intro h
    obtain ⟨l,hl,e⟩ := h
    rcases List.mem_cons.1 hl with rfl | hl
    · exact Or.inl e
    · exact Or.inr ⟨l,hl,e⟩
  · rintro (eq | ⟨l,hl,e⟩)
    · exact ⟨x,by simp,eq⟩
    · exact ⟨l,List.mem_cons_of_mem _ hl,e⟩

@[simp] theorem cnf_nil (a : V → Bool) : CNF.Holds a [] := by simp [CNF.Holds]

@[simp] theorem cnf_cons (a : V → Bool) (c : Clause V) (f : CNF V) :
    CNF.Holds a (c::f) ↔ Clause.Holds a c ∧ CNF.Holds a f := by
  simp [CNF.Holds,List.forall_mem_cons]

theorem gateCNF_local (j : ℕ) (g : Gate I) (a : I → Bool) (w : ℕ → Bool) :
    (gateCNF j g).Holds (wireAssign a w) ↔ w j = g.eval a w := by
  cases g with
  | input i => cases hw : w j <;> cases ha : a i <;>
      simp [gateCNF,wireAssign,gateLit,inputLit,Gate.eval,hw,ha]
  | constant b => simp [gateCNF,wireAssign,gateLit,Gate.eval]
  | neg u => cases hw : w j <;> cases hu : w u <;>
      simp [gateCNF,wireAssign,gateLit,Gate.eval,hw,hu]
  | conj u v => cases hw : w j <;> cases hu : w u <;> cases hv : w v <;>
      simp [gateCNF,wireAssign,gateLit,Gate.eval,hw,hu,hv]
  | disj u v => cases hw : w j <;> cases hu : w u <;> cases hv : w v <;>
      simp [gateCNF,wireAssign,gateLit,Gate.eval,hw,hu,hv]

def Circuit.toCNF (c : Circuit I) : CNF (Wire I) :=
  [gateLit c.output.val true] ::
    (List.ofFn fun i : Fin c.gates.length => gateCNF i.val (c.gates.get i)).flatten

private theorem toCNF_local (c : Circuit I) (a : I → Bool) (w : ℕ → Bool) :
    c.toCNF.Holds (wireAssign a w) ↔
      w c.output.val = true ∧ (∀ i : Fin c.gates.length, w i.val = (c.gates.get i).eval a w) := by
  unfold Circuit.toCNF CNF.Holds
  rw [List.forall_mem_cons]
  simp only [Clause.Holds,List.mem_singleton,exists_eq_left,gateLit,wireAssign,Sum.elim_inr]
  change ((w c.output.val = true) ∧ _) ↔ _
  rw [and_congr_right_iff]
  intro _
  constructor
  · intro h i
    apply (gateCNF_local i.val (c.gates.get i) a w).mp
    intro cl hcl
    exact h cl (List.mem_flatten.2 ⟨_,List.mem_ofFn.2 ⟨i,rfl⟩,hcl⟩)
  · intro h cl hcl
    obtain ⟨gs,hgs,hcl'⟩ := List.mem_flatten.1 hcl
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 hgs
    exact (gateCNF_local i.val (c.gates.get i) a w).mpr (h i) cl hcl'

theorem Circuit.toCNF_correct (c : Circuit I) : c.Sat ↔ c.toCNF.Sat := by
  constructor
  · rintro ⟨a,ok⟩
    refine ⟨wireAssign a (fun i => (c.values a)[i]?.getD false),
      (toCNF_local c _ _).mpr ⟨ok,c.values_gate a⟩⟩
  · rintro ⟨f,ok⟩
    let a : I → Bool := fun i => f (.inl i)
    let w : ℕ → Bool := fun i => f (.inr i)
    have h : wireAssign a w = f := by funext i; cases i <;> rfl
    obtain ⟨out,eq⟩ := (toCNF_local c a w).mp (h.symm ▸ ok)
    refine ⟨a,?_⟩
    exact (c.wire_unique a w eq c.output.val c.output.isLt).symm.trans out

theorem gate_width {j : ℕ} {g : Gate I} {cl : Clause (Wire I)} (h : cl ∈ gateCNF j g) :
    0 < cl.length ∧ cl.length ≤ 3 := by
  cases g with
  | input i => simp [gateCNF] at h; rcases h with rfl | rfl <;> simp
  | constant b => have eq : cl = [gateLit j b] := by simpa [gateCNF] using h
                  subst cl
                  simp
  | neg u => simp [gateCNF] at h; rcases h with rfl | rfl <;> simp
  | conj u v | disj u v => simp [gateCNF] at h; rcases h with rfl | rfl | rfl <;> simp

theorem Circuit.toCNF_width (c : Circuit I) {cl : Clause (Wire I)} (h : cl ∈ c.toCNF) :
    0 < cl.length ∧ cl.length ≤ 3 := by
  rcases List.mem_cons.1 h with h | h
  · simp [h]
  · obtain ⟨gs,hgs,hcl⟩ := List.mem_flatten.1 h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 hgs
    exact gate_width hcl

private theorem gate_clauses (j : ℕ) (g : Gate I) : (gateCNF j g).length ≤ 3 := by cases g <;> simp [gateCNF]

private theorem flatten_bound (l : List (List α)) (k : ℕ)
    (bound : ∀ a ∈ l, a.length ≤ k) : l.flatten.length ≤ k*l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := bound a (by simp)
    have ht := ih (fun q h => bound q (List.mem_cons_of_mem _ h))
    simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem Circuit.toCNF_clauses (c : Circuit I) : c.toCNF.length ≤ 3*c.gates.length+1 := by
  unfold Circuit.toCNF
  have b := flatten_bound (List.ofFn fun i : Fin c.gates.length => gateCNF i.val (c.gates.get i))
    3 (fun _ hl => by obtain ⟨i,rfl⟩ := List.mem_ofFn.1 hl; exact gate_clauses _ _)
  simpa only [List.length_cons,List.length_ofFn] using Nat.add_le_add_right b 1

end CLRS.NPCompleteness.CircuitSAT
