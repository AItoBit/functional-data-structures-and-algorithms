import NPCompleteness.CircuitTableau
import NPCompleteness.Complexity

namespace CLRS.NPCompleteness.CircuitSAT

/-- Resource bounds and the correctness specification for a verifier hardware
family. The theorem below bounds emitted clauses. An implementation of the
compiler still has to justify that it constructs the hardware uniformly. -/
structure HardwareFamily (L : Language) where
  width : Word → ℕ
  certificate : Word → ℕ
  clock : Word → ℕ
  machine : ∀ x, Hardware (width x) (certificate x)
  widthBound : Polynomial ℕ
  certificateBound : Polynomial ℕ
  timeBound : Polynomial ℕ
  localGateBound : Polynomial ℕ
  width_le : ∀ x, width x ≤ widthBound.eval x.length
  certificate_le : ∀ x, certificate x ≤ certificateBound.eval x.length
  clock_le : ∀ x, clock x ≤ timeBound.eval x.length
  localGate_le : ∀ x i, ((machine x).next i).gates.length ≤ localGateBound.eval x.length
  witness : ∀ x, L x ↔ (machine x).Accepts (clock x)

def HardwareFamily.constraints {L : Language} (h : HardwareFamily L) (x : Word) :
    CNF (Padded (TableauVar (h.width x) (h.certificate x))) :=
  ((h.machine x).tableau (h.clock x)).pad

theorem HardwareFamily.constraints_correct {L : Language} (h : HardwareFamily L) (x : Word) :
    L x ↔ (h.constraints x).Sat :=
  (h.witness x).trans (((h.machine x).tableau_correct (h.clock x)).symm.trans
    ((h.machine x).tableau (h.clock x)).pad_sat.symm)

theorem HardwareFamily.constraints_size {L : Language} (h : HardwareFamily L) :
    ∃ B : Polynomial ℕ, ∀ x, (h.constraints x).length ≤ B.eval x.length := by
  refine ⟨Polynomial.C 8*(Polynomial.C 1+h.widthBound*Polynomial.C 2+
    h.timeBound*(h.widthBound*(Polynomial.C 3*h.localGateBound+Polynomial.C 2))),fun x => ?_⟩
  have b := ((h.machine x).tableau_pad (h.clock x)
    (h.localGateBound.eval x.length) (h.localGate_le x)).2.2
  have wc := Nat.mul_le_mul_right 2 (h.width_le x)
  have size := Nat.mul_le_mul (h.clock_le x)
    (Nat.mul_le_mul_right (3*h.localGateBound.eval x.length+2) (h.width_le x))
  simp only [HardwareFamily.constraints,Polynomial.eval_mul,Polynomial.eval_add,
    Polynomial.eval_C]
  exact b.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add_left wc 1) size))

private def exampleStep : Circuit (Fin 1) where
  gates := [.input 0,.neg 0]
  output := ⟨1,by decide⟩
  valid i := by
    have e : i.val = 0 ∨ i.val = 1 := by have hi := i.isLt; change i.val < 2 at hi; omega
    rcases e with e | e
    · have h : i = ⟨0,by decide⟩ := Fin.ext e
      subst i
      trivial
    · have h : i = ⟨1,by decide⟩ := Fin.ext e
      subst i
      change 0 < 1
      decide

private def flipMachine : Hardware 1 1 where
  initial _ := .witness 0
  next _ := exampleStep
  answer := 0

example : flipMachine.Accepts 5 := by
  exact ⟨fun _ => false,by decide +kernel⟩

example : ((flipMachine.tableau 5).pad).length ≤ 8*(1+1*2+5*(1*(3*2+2))) :=
  (flipMachine.tableau_pad 5 2 (fun _ => by change 2 ≤ 2; decide)).2.2

end CLRS.NPCompleteness.CircuitSAT
