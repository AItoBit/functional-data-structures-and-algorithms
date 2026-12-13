import NPCompleteness.Complexity
import Mathlib.Computability.TMComputable

open Computability Turing

namespace CLRS.NPCompleteness

def wordEncoding : FinEncoding Word where
  Γ := Bool
  ΓFin := inferInstance
  encode := id
  decode := some
  decode_encode _ := rfl

/-- 10 and 11 encode data bits in the first component; 0 starts the witness. -/
def encodeWords (x y : Word) : Word :=
  x.flatMap (fun b => [true,b]) ++ false :: y

def decodeWords : Word → Option (Word × Word)
  | [] => none
  | false::y => some ([],y)
  | [true] => none
  | true::b::s => (decodeWords s).map (fun (x,y) => (b::x,y))

theorem decodeWords_encodeWords (x y : Word) : decodeWords (encodeWords x y) = some (x,y) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    change (decodeWords (encodeWords x y)).map (fun (x,y) => (b::x,y)) = _
    rw [ih]
    rfl

theorem encodeWords_length (x y : Word) : (encodeWords x y).length = 2*x.length+1+y.length := by
  induction x with
  | nil => simp [encodeWords,Nat.add_comm]
  | cons b x ih =>
    change (encodeWords x y).length + 1 + 1 = _
    rw [ih,List.length_cons,Nat.mul_add]
    omega

def wordsEncoding : FinEncoding (Word × Word) where
  Γ := Bool
  ΓFin := inferInstance
  encode x := encodeWords x.1 x.2
  decode := decodeWords
  decode_encode x := decodeWords_encodeWords x.1 x.2

/-- Require every stack alphabet to be finite, including the internal stacks. -/
def TMPoly {A B : Type} (src : FinEncoding A) (dst : FinEncoding B) (f : A → B) : Prop :=
  ∃ h : TM2ComputableInPolyTime src dst f, ∀ k, Finite (h.tm.Γ k)

def TM_P (L : Language) : Prop :=
  ∃ d : Word → Bool, TMPoly wordEncoding finEncodingBoolBool d ∧ ∀ x, L x ↔ d x = true

def TM_NP (L : Language) : Prop :=
  ∃ v : Word × Word → Bool, TMPoly wordsEncoding finEncodingBoolBool v ∧
    ∃ b : Polynomial ℕ, ∀ x, L x ↔ ∃ w, w.length ≤ b.eval x.length ∧ v (x,w) = true

def TM_Reduce (A B : Language) : Prop :=
  ∃ f : Word → Word, TMPoly wordEncoding wordEncoding f ∧ ∀ x, A x ↔ B (f x)

theorem tm_poly_id : TMPoly wordEncoding wordEncoding id := by
  refine ⟨idComputableInPolyTime wordEncoding,fun _ => ?_⟩
  change Finite Bool
  infer_instance

theorem tm_reduce_refl (A : Language) : TM_Reduce A A :=
  ⟨id,tm_poly_id,fun _ => Iff.rfl⟩

/-- All model-independent complexity results apply to the Mathlib machine 
classes once the specific composition, projection, and bounded-witness
subroutines of the interface have been implemented. -/
structure TMInterface where
  model : Model
  wordMap : ∀ f, model.wordMap f ↔ TMPoly wordEncoding wordEncoding f
  decision : ∀ d, model.decision d ↔ TMPoly wordEncoding finEncodingBoolBool d
  verifier : ∀ v, model.verifier v ↔ TMPoly wordsEncoding finEncodingBoolBool v

theorem TMInterface.p_def (h : TMInterface) (A : Language) :
    Complexity.InP h.model A ↔ TM_P A := by
  simp [Complexity.InP,TM_P,h.decision]

theorem TMInterface.np_def (h : TMInterface) (A : Language) :
    Complexity.InNP h.model A ↔ TM_NP A := by
  simp [Complexity.InNP,TM_NP,h.verifier]

theorem TMInterface.reduce_def (h : TMInterface) (A B : Language) :
    Complexity.Reduce h.model A B ↔ TM_Reduce A B := by
  simp [Complexity.Reduce,TM_Reduce,h.wordMap]

end CLRS.NPCompleteness
