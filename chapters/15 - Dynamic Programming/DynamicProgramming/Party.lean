import Mathlib.Algebra.Order.Monoid.Basic
import Mathlib.Data.Real.Basic

namespace CLRS.DynamicProgramming.Party

/-- Left-child/right-sibling representation. The root's right link is empty
when describing a single company. -/
inductive Staff (ι W : Type*) where
  | none
  | person (id : ι) (rating : W) (child sibling : Staff ι W)
  deriving Repr

inductive Plan where
  | none
  | person (comes : Bool) (child sibling : Plan)
  deriving Repr

def Feasible : Bool → Staff ι W → Plan → Prop
  | _, .none, .none => True
  | b, .person _ _ c s, .person yes cp sp =>
    (b = true → yes = false) ∧ Feasible yes c cp ∧ Feasible b s sp
  | _, _, _ => False

def value [AddMonoid W] : Staff ι W → Plan → W
  | .person _ w c s, .person yes cp sp => (if yes then w else 0) + value c cp + value s sp
  | _, _ => 0

def size : Staff ι W → ℕ
  | .none => 0
  | .person _ _ c s => size c + size s + 1

structure Choice (W : Type*) where
  weight : W
  plan : Plan

def join [AddMonoid W] (w : W) (yes : Bool) (child sibling : Choice W) : Choice W :=
  ⟨(if yes then w else 0) + child.weight + sibling.weight, .person yes child.plan sibling.plan⟩

def optimum [LE W] [DecidableLE W] (a b : Choice W) : Choice W :=
  if a.weight ≤ b.weight then b else a

structure Result (W : Type*) where
  blocked : Choice W
  free : Choice W
  visits : ℕ

/-- Solve each child and sibling once. The two states differ only in whether
the immediate supervisor attends. -/
def solve [AddMonoid W] [LE W] [DecidableLE W] : Staff ι W → Result W
  | .none => ⟨⟨0,.none⟩, ⟨0,.none⟩, 0⟩
  | .person _ w c s =>
    let child := solve c
    let sib := solve s
    let blocked := join w false child.free sib.blocked
    let skip := join w false child.free sib.free
    let take := join w true child.blocked sib.free
    ⟨blocked,optimum skip take,child.visits+sib.visits+1⟩

def state (x : Result W) (blocked : Bool) :=
  if blocked then x.blocked else x.free

def Optimal [AddMonoid W] [LE W] (b : Bool) (org : Staff ι W) (ch : Choice W) :=
  Feasible b org ch.plan ∧ value org ch.plan = ch.weight ∧
    ∀ p, Feasible b org p → value org p ≤ ch.weight

variable [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]

theorem joined (id : ι) (w : W) (c s : Staff ι W) (b yes : Bool) (a z : Choice W)
    (allowed : b = true → yes = false) (ha : Optimal yes c a) (hz : Optimal b s z) :
    Feasible b (.person id w c s) (join w yes a z).plan ∧
    value (.person id w c s) (join w yes a z).plan = (join w yes a z).weight ∧
    ∀ cp sp, Feasible b (.person id w c s) (.person yes cp sp) →
      value (.person id w c s) (.person yes cp sp) ≤ (join w yes a z).weight := by
  refine ⟨⟨allowed,ha.1,hz.1⟩, by simp [value, join, ha.2.1, hz.2.1], ?_⟩
  intro cp sp h
  exact add_le_add (add_le_add_left (ha.2.2 _ h.2.1) _) (hz.2.2 _ h.2.2)

theorem solve_spec (org : Staff ι W) (b : Bool) : Optimal b org (state (solve org) b) := by
  induction org generalizing b with
  | none =>
    cases b <;> refine ⟨trivial,rfl,?_⟩
    all_goals
      intro p hp
      cases p with
      | none => exact le_rfl
      | person => contradiction
  | person id w c s hc hs =>
    let a := (solve c).free
    let a' := (solve c).blocked
    let z := (solve s).free
    let z' := (solve s).blocked
    have ca : Optimal false c a := hc false
    have ca' : Optimal true c a' := hc true
    have sa : Optimal false s z := hs false
    have sa' : Optimal true s z' := hs true
    cases b
    · have off := joined id w c s false false a z (by decide) ca sa
      have on := joined id w c s false true a' z (by decide) ca' sa
      change Optimal false (.person id w c s) (optimum (join w false a z) (join w true a' z))
      unfold optimum
      split
      · rename_i h
        refine ⟨on.1,on.2.1,?_⟩
        intro p hp
        cases p with
        | none => contradiction
        | person yes cp sp =>
          cases yes
          · exact (off.2.2 cp sp hp).trans h
          · exact on.2.2 cp sp hp
      · rename_i h
        refine ⟨off.1,off.2.1,?_⟩
        intro p hp
        cases p with
        | none => contradiction
        | person yes cp sp =>
          cases yes
          · exact off.2.2 cp sp hp
          · exact (on.2.2 cp sp hp).trans (le_of_not_ge h)
    · have off := joined id w c s true false a z' (by decide) ca sa'
      refine ⟨off.1,off.2.1,?_⟩
      intro p hp
      cases p with
      | none => contradiction
      | person yes cp sp =>
        have e : yes = false := hp.1 rfl
        subst yes
        exact off.2.2 cp sp hp

omit [IsOrderedAddMonoid W] in
theorem solve_visits (org : Staff ι W) : (solve org).visits = size org := by
  induction org with
  | none => rfl
  | person id w c s hc hs => simp [solve, size, hc, hs]

def guests : Staff ι W → Plan → List ι → List ι
  | .person id _ c s, .person b cp sp, acc =>
    let rest := guests c cp (guests s sp acc)
    if b then id :: rest else rest
  | _, _, acc => acc

omit [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W] in
theorem guest_count (org : Staff ι W) (p : Plan) (acc : List ι) :
    (guests org p acc).length ≤ size org + acc.length := by
  induction org generalizing p acc with
  | none => simp [guests, size]
  | person id w c s il ir =>
    cases p with
    | none => simp [guests]
    | person yes cp sp =>
      have hc := il cp (guests s sp acc)
      have hs := ir sp acc
      cases yes <;> simp [guests, size] <;> omega

def party (org : Staff ι W) : List ι × W :=
  let chosen := (solve org).free
  (guests org chosen.plan [],chosen.weight)

theorem party_optimal (org : Staff ι W) :
    ∃ p, Feasible false org p ∧ (party org).1 = guests org p [] ∧
      (party org).2 = value org p ∧
      ∀ p', Feasible false org p' → value org p' ≤ (party org).2 := by
  have h := solve_spec org false
  exact ⟨_,h.1,rfl,h.2.1.symm,h.2.2⟩

def company : Staff Nat Int :=
  .person 1 7 (.person 2 6 (.person 4 5 .none .none) (.person 3 4 .none .none)) .none

theorem example_party : party company = ([1,4],12) := by decide

end CLRS.DynamicProgramming.Party
