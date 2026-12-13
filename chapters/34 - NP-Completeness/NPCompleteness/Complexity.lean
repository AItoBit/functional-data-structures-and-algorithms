import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.List.Basic

namespace CLRS.NPCompleteness

abbrev Word := List Bool
abbrev Language := Word → Prop

/-- Composition interface for a polynomial-time programming model.
A concrete instantiation must supply the time and output-size bounds for its
certified programs and prove the indicated combinators. -/
structure Model where
  wordMap : (Word → Word) → Prop
  decision : (Word → Bool) → Prop
  verifier : (Word × Word → Bool) → Prop
  identity : wordMap id
  composition : ∀ {f g : Word → Word}, wordMap f → wordMap g → wordMap (g ∘ f)
  predecision : ∀ {f : Word → Word} {d : Word → Bool},
    wordMap f → decision d → decision (d ∘ f)
  decisionVerifier : ∀ {d : Word → Bool}, decision d → verifier (d ∘ Prod.fst)
  decisionNot : ∀ {d : Word → Bool}, decision d → decision (Bool.not ∘ d)
  decisionAnd : ∀ {a b : Word → Bool}, decision a → decision b →
    decision (fun x => a x && b x)
  decisionOr : ∀ {a b : Word → Bool}, decision a → decision b →
    decision (fun x => a x || b x)
  preVerifier : ∀ {f : Word → Word} {v : Word × Word → Bool},
    wordMap f → verifier v → verifier (fun z => v (f z.1,z.2))
  verifierAnd : ∀ {a b : Word × Word → Bool}, verifier a → verifier b →
    verifier (fun x => a x && b x)
  witnessBound : ∀ q : Polynomial ℕ, verifier
    (fun z => decide (z.2.length ≤ q.eval z.1.length))
  wordLength : ∀ {f : Word → Word}, wordMap f →
    ∃ b : Polynomial ℕ, ∀ x, (f x).length ≤ b.eval x.length

namespace Complexity

variable (M : Model)

def InP (L : Language) : Prop :=
  ∃ A : Word → Bool, M.decision A ∧ ∀ x, L x ↔ A x = true

/-- The witness-length polynomial does not depend on the input word. -/
def InNP (L : Language) : Prop :=
  ∃ V : Word × Word → Bool, M.verifier V ∧ ∃ q : Polynomial ℕ,
    ∀ x, L x ↔ ∃ w, w.length ≤ q.eval x.length ∧ V (x,w) = true

def Reduce (L K : Language) : Prop :=
  ∃ f : Word → Word, M.wordMap f ∧ ∀ x, L x ↔ K (f x)

def Hard (K : Language) : Prop := ∀ L, InNP M L → Reduce M L K

def Complete (K : Language) : Prop := InNP M K ∧ Hard M K

def InCoNP (L : Language) : Prop := InNP M (fun x => ¬L x)

theorem reduce_refl (L : Language) : Reduce M L L :=
  ⟨id,M.identity,fun _ => Iff.rfl⟩

theorem reduce_trans {L K J : Language} (h : Reduce M L K) (h' : Reduce M K J) :
    Reduce M L J := by
  obtain ⟨f,fc,fr⟩ := h
  obtain ⟨g,gc,gr⟩ := h'
  exact ⟨g ∘ f,M.composition fc gc,fun x => (fr x).trans (gr (f x))⟩

theorem reduce_inP {L K : Language} (h : Reduce M L K) (hp : InP M K) : InP M L := by
  obtain ⟨f,fc,fr⟩ := h
  obtain ⟨a,ac,ar⟩ := hp
  exact ⟨a ∘ f,M.predecision fc ac,fun x => (fr x).trans (ar (f x))⟩

theorem inP_inNP {L : Language} (h : InP M L) : InNP M L := by
  obtain ⟨a,ha,ok⟩ := h
  refine ⟨a ∘ Prod.fst,M.decisionVerifier ha,0,fun x => ?_⟩
  constructor
  · intro hx
    exact ⟨[],by simp,(ok x).mp hx⟩
  · rintro ⟨w,_,v⟩
    exact (ok x).mpr v

theorem nat_polynomial_monotone (q : Polynomial ℕ) : Monotone q.eval := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    intro x y le
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add (hp le) (hq le)
  | monomial n a =>
    intro x y le
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le n)

theorem reduce_inNP {L K : Language} (h : Reduce M L K) (hn : InNP M K) : InNP M L := by
  obtain ⟨f,hf,red⟩ := h
  obtain ⟨v,hv,q,ok⟩ := hn
  obtain ⟨p,hp⟩ := M.wordLength hf
  have check : M.verifier (fun z : Word × Word => decide (z.2.length ≤ q.eval z.1.length) && v z) :=
    M.verifierAnd (M.witnessBound q) hv
  refine ⟨fun z => decide (z.2.length ≤ q.eval (f z.1).length) && v (f z.1,z.2),
      M.preVerifier hf check,q.comp p,fun x => ?_⟩
  rw [red x,ok (f x),Polynomial.eval_comp]
  constructor
  · rintro ⟨w,hw,hv⟩
    exact ⟨w,hw.trans ((nat_polynomial_monotone q) (hp x)),by simp [hw,hv]⟩
  · rintro ⟨w,_,v⟩
    simp at v
    exact ⟨w,v.1,v.2⟩

theorem hardness_of_reduction {L K : Language} (h : Hard M L) (r : Reduce M L K) : Hard M K :=
  fun _ j => reduce_trans M (h _ j) r

theorem completeness_of_reduction {L K : Language} (h : Complete M L) (r : Reduce M L K)
    (k : InNP M K) : Complete M K := ⟨k,hardness_of_reduction M h.2 r⟩

theorem collapse {K : Language} (h : Hard M K) (p : InP M K) :
    ∀ L, InP M L ↔ InNP M L := fun L =>
  ⟨inP_inNP M,fun np => reduce_inP M (h L np) p⟩

theorem complete_inP_iff_collapse {K : Language} (h : Complete M K) :
    InP M K ↔ ∀ L, InP M L ↔ InNP M L :=
  ⟨collapse M h.2,fun e => (e K).mpr h.1⟩

theorem complement_reduce {L K : Language} (h : Reduce M L K) :
    Reduce M (fun x => ¬ L x) (fun x => ¬ K x) := by
  obtain ⟨f,hf,eq⟩ := h
  exact ⟨f,hf,fun x => not_congr (eq x)⟩

theorem inP_complement {L : Language} (h : InP M L) : InP M (fun x => ¬ L x) := by
  obtain ⟨a,ha,ok⟩ := h
  refine ⟨Bool.not ∘ a,M.decisionNot ha,fun x => ?_⟩
  change (¬L x) ↔ (!a x) = true
  rw [ok]
  cases a x <;> simp

theorem inP_union {L K : Language} (h₁ : InP M L) (h₂ : InP M K) :
    InP M (fun x => L x ∨ K x) := by
  obtain ⟨a,ha,ok⟩ := h₁
  obtain ⟨b,hb,ok'⟩ := h₂
  exact ⟨fun x => a x || b x,M.decisionOr ha hb,fun x =>
    by simp [ok x,ok' x]⟩

theorem inP_intersection {L K : Language} (h₁ : InP M L) (h₂ : InP M K) :
    InP M (fun x => L x ∧ K x) := by
  obtain ⟨a,ha,ok⟩ := h₁
  obtain ⟨b,hb,ok'⟩ := h₂
  exact ⟨fun x => a x && b x,M.decisionAnd ha hb,fun x =>
    by simp [ok x,ok' x]⟩

def CoHard (K : Language) : Prop := ∀ L, InCoNP M L → Reduce M L K

theorem complement_complete {K : Language} (h : Complete M K) :
    InCoNP M (fun x => ¬ K x) ∧ CoHard M (fun x => ¬ K x) := by
  refine ⟨?_,?_⟩
  · unfold InCoNP
    simpa using h.1
  · intro L hl
    have r := complement_reduce M (h.2 (fun x => ¬ L x) hl)
    obtain ⟨f,hf,ok⟩ := r
    exact ⟨f,hf,fun x => by simpa using ok x⟩

end Complexity
end CLRS.NPCompleteness
