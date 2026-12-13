import Mathlib.Data.List.Basic
import Mathlib.Data.Fin.Basic

namespace CLRS.NPCompleteness.CircuitSAT

/-- Gate references are indices in a topologically sorted list. -/
inductive Gate (I : Type) where
  | input (i : I)
  | constant (b : Bool)
  | neg (u : ℕ)
  | conj (u v : ℕ)
  | disj (u v : ℕ)
deriving Repr, DecidableEq

def Gate.eval (a : I → Bool) (g : ℕ → Bool) : Gate I → Bool
  | .input i => a i
  | .constant b => b
  | .neg u => !g u
  | .conj u v => g u && g v
  | .disj u v => g u || g v

def Gate.Valid (k : ℕ) : Gate I → Prop
  | .input _ | .constant _ => True
  | .neg u => u < k
  | .conj u v | .disj u v => u < k ∧ v < k

theorem Gate.eval_congr {g : Gate I} {k : ℕ} (h : g.Valid k) (a : I → Bool)
    {u v : ℕ → Bool} (eq : ∀ i < k, u i = v i) :
    g.eval a u = g.eval a v := by
  cases g <;> simp only [Gate.Valid,Gate.eval] at *
  case neg i => rw [eq i h]
  case conj i j => rw [eq i h.1,eq j h.2]
  case disj i j => rw [eq i h.1,eq j h.2]

/-- A circuit includes an output wire, allowing unused gates. -/
structure Circuit (I : Type) where
  gates : List (Gate I)
  output : Fin gates.length
  valid : ∀ i : Fin gates.length, (gates.get i).Valid i.val

/-- Evaluate every gate in order. The accumulator is stored in gate order. -/
def evalGates (a : I → Bool) (initial : Array Bool) : List (Gate I) → Array Bool
  | [] => initial
  | g::gs => evalGates a (initial.push (g.eval a (fun i => initial[i]?.getD false))) gs

def Circuit.values (c : Circuit I) (a : I → Bool) : Array Bool := evalGates a #[] c.gates

def Circuit.eval (c : Circuit I) (a : I → Bool) : Bool := (c.values a)[c.output.val]?.getD false

def Circuit.Sat (c : Circuit I) : Prop := ∃ a : I → Bool, c.eval a = true

private theorem evalGates_size (a : I → Bool) (s : Array Bool) (gs : List (Gate I)) :
    (evalGates a s gs).size = s.size + gs.length := by
  induction gs generalizing s with
  | nil => simp [evalGates]
  | cons g gs ih => simp [evalGates,ih,Nat.add_assoc,Nat.add_comm 1]

theorem Circuit.values_size (c : Circuit I) (a : I → Bool) :
    (c.values a).size = c.gates.length := by
  simp [Circuit.values,evalGates_size]

private theorem evalGates_preserves (a : I → Bool) (s : Array Bool) (gs : List (Gate I))
    (i : ℕ) (h : i < s.size) : (evalGates a s gs)[i]? = s[i]? := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    rw [evalGates,ih _ (by simpa using Nat.lt_succ_of_lt h)]
    simp [Array.getElem?_push,h,ne_of_lt h]

private theorem evalGates_gate (a : I → Bool) (s : Array Bool) (gs : List (Gate I))
    (j : Fin gs.length) (valid : ∀ i : Fin gs.length, (gs.get i).Valid (s.size+i.val)) :
    (evalGates a s gs)[s.size+j.val]?.getD false =
      (gs.get j).eval a (fun i => (evalGates a s gs)[i]?.getD false) := by
  induction gs generalizing s with
  | nil => exact Fin.elim0 j
  | cons g gs ih =>
    let next := s.push (g.eval a fun i => s[i]?.getD false)
    refine Fin.cases ?_ (fun j => ?_) j
    · change (evalGates a next gs)[s.size]?.getD false =
        g.eval a (fun i => (evalGates a next gs)[i]?.getD false)
      rw [evalGates_preserves _ next _ _ (by simp [next])]
      have valid0 : g.Valid s.size := by
        simpa using valid ⟨0,by simp⟩
      have eq : ∀ i < s.size, (next[i]?.getD false) = (s[i]?.getD false) := by
        intro i hi
        simp [next,Array.getElem?_push,hi,ne_of_lt hi]
      have eq' : ∀ i < s.size, (evalGates a next gs)[i]?.getD false = s[i]?.getD false := by
        intro i hi
        rw [evalGates_preserves _ next _ _ (by simpa [next] using Nat.lt_succ_of_lt hi)]
        exact eq i hi
      have e : next[s.size]?.getD false = g.eval a (fun i => s[i]?.getD false) := by
        simp [next,Array.getElem?_push]
      rw [e,Gate.eval_congr valid0 a eq']
    · change (evalGates a next gs)[s.size+(j.val+1)]?.getD false =
        (gs.get j).eval a (fun i => (evalGates a next gs)[i]?.getD false)
      have next_size : next.size = s.size + 1 := by simp [next]
      have h := ih next j (fun i => by simpa [next_size,Nat.add_right_comm] using valid i.succ)
      simpa [next_size,Nat.add_right_comm] using h

theorem Circuit.values_gate (c : Circuit I) (a : I → Bool) (i : Fin c.gates.length) :
    (c.values a)[i.val]?.getD false =
      (c.gates.get i).eval a (fun j => (c.values a)[j]?.getD false) := by
  simpa [Circuit.values] using evalGates_gate a #[] c.gates i (by simpa using c.valid)

/-- Local gate equations uniquely determine all gate wires for a fixed input. -/
theorem Circuit.wire_unique (c : Circuit I) (a : I → Bool) (w : ℕ → Bool)
    (h : ∀ i : Fin c.gates.length, w i.val = (c.gates.get i).eval a w) :
    ∀ i < c.gates.length, w i = (c.values a)[i]?.getD false := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    let j : Fin c.gates.length := ⟨i,hi⟩
    exact (h j).trans ((Gate.eval_congr (c.valid j) a (fun r hr => ih r hr (hr.trans hi))).trans
      (c.values_gate a j).symm)

/-- In an abstract array-access model each evaluation takes one gate step. -/
def gateSteps (gs : List (Gate I)) : ℕ :=
  match gs with
  | [] => 0
  | _::gs => gateSteps gs + 1

theorem gateSteps_eq (gs : List (Gate I)) : gateSteps gs = gs.length := by
  induction gs with
  | nil => rfl
  | cons _ gs ih => simp [gateSteps,ih]

end CLRS.NPCompleteness.CircuitSAT
