import BTrees.Bounds

namespace CLRS.BTrees.RedBlackView

open Bounds

inductive Tree (α : Type) where
  | empty
  | black (l : Tree α) (key : α) (r : Tree α)
  | red (l : Tree α) (key : α) (r : Tree α)
  deriving Repr

namespace Tree

def count : Tree α → Nat
  | .empty => 0
  | .black l _ r | .red l _ r => l.count+1+r.count

/-- A black-rooted red-black tree, indexed by its black height.
The four nonempty cases enumerate the permitted colors of the two children. -/
inductive Balanced : ℕ → Tree α → Prop
  | empty : Balanced 0 .empty
  | two : Balanced h a → Balanced h b → Balanced (h+1) (.black a x b)
  | threeL : Balanced h a → Balanced h b → Balanced h c →
      Balanced (h+1) (.black (.red a x b) y c)
  | threeR : Balanced h a → Balanced h b → Balanced h c →
      Balanced (h+1) (.black a x (.red b y c))
  | four : Balanced h a → Balanced h b → Balanced h c → Balanced h d →
      Balanced (h+1) (.black (.red a x b) y (.red c z d))

/-- Absorb red children of a black node. Empty sentinels do not occupy a page. -/
def absorb : ℕ → Tree α → Shape
  | 0, _ => .node 0 []
  | h+1, .black (.red a _ b) _ (.red c _ d) =>
      .node 3 (if h = 0 then [] else [absorb h a, absorb h b, absorb h c, absorb h d])
  | h+1, .black (.red a _ b) _ c =>
      .node 2 (if h = 0 then [] else [absorb h a, absorb h b, absorb h c])
  | h+1, .black a _ (.red b _ c) =>
      .node 2 (if h = 0 then [] else [absorb h a, absorb h b, absorb h c])
  | h+1, .black a _ b =>
      .node 1 (if h = 0 then [] else [absorb h a, absorb h b])
  | _, _ => .node 0 []

theorem Balanced.notRed (v : Balanced h s) : ∀ a x b, s ≠ .red a x b := by
  intro a x b e
  cases v <;> cases e

theorem Balanced.zero (v : Balanced 0 s) : s = .empty := by cases v; rfl

theorem Balanced.pos (v : Balanced (h+1) s) : ∃ a x b, s = .black a x b := by
  cases v <;> exact ⟨_,_,_,rfl⟩

theorem contraction (v : Balanced h s) :
    (absorb h s).count = s.count ∧
    ∀ q, h = q+1 → Shape.Valid 2 false q (absorb h s) := by
  induction v with
  | empty =>
    refine ⟨by simp [absorb,count,Shape.count], ?_⟩
    intro q e
    omega
  | @two h a b x va vb ia ib =>
    rw [absorb.eq_5 _ _ _ _ (fun a x b _ _ _ e _ => va.notRed a x b e) va.notRed vb.notRed]
    cases h with
    | zero =>
      rw [Balanced.zero va, Balanced.zero vb]
      simp [count, Shape.count, Shape.Valid]
    | succ h =>
      simp only [Nat.succ_ne_zero, if_false]
      refine ⟨?_, ?_⟩
      · simp only [Shape.count.eq_1,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ia.1,ib.1,count]
        omega
      · intro q e
        have qq : q = h+1 := by omega
        subst q
        simp [Shape.Valid, ia.2 h rfl, ib.2 h rfl]
  | @threeL h a b c x y va vb vc ia ib ic =>
    rw [absorb.eq_3 _ _ _ _ _ _ vc.notRed]
    cases h with
    | zero =>
      rw [Balanced.zero va, Balanced.zero vb, Balanced.zero vc]
      simp [count, Shape.count, Shape.Valid]
    | succ h =>
      simp only [Nat.succ_ne_zero, if_false]
      refine ⟨?_, ?_⟩
      · simp only [Shape.count.eq_1,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ia.1,ib.1,ic.1,count]
        omega
      · intro q e
        have qq : q = h+1 := by omega
        subst q
        simp [Shape.Valid, ia.2 h rfl, ib.2 h rfl, ic.2 h rfl]
  | @threeR h a b c x y va vb vc ia ib ic =>
    rw [absorb.eq_4 _ _ _ _ _ _ va.notRed]
    cases h with
    | zero =>
      rw [Balanced.zero va, Balanced.zero vb, Balanced.zero vc]
      simp [count, Shape.count, Shape.Valid]
    | succ h =>
      simp only [Nat.succ_ne_zero, if_false]
      refine ⟨?_, ?_⟩
      · simp only [Shape.count.eq_1,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ia.1,ib.1,ic.1,count]
        omega
      · intro q e
        have qq : q = h+1 := by omega
        subst q
        simp [Shape.Valid, ia.2 h rfl, ib.2 h rfl, ic.2 h rfl]
  | @four h a b c d x y z va vb vc vd ia ib ic id =>
    rw [absorb.eq_2]
    cases h with
    | zero =>
      rw [Balanced.zero va, Balanced.zero vb, Balanced.zero vc, Balanced.zero vd]
      simp [count, Shape.count, Shape.Valid]
    | succ h =>
      simp only [Nat.succ_ne_zero, if_false]
      refine ⟨?_, ?_⟩
      · simp only [Shape.count.eq_1,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ia.1,ib.1,ic.1,id.1,count]
        omega
      · intro q e
        have qq : q = h+1 := by omega
        subst q
        simp [Shape.Valid, ia.2 h rfl, ib.2 h rfl, ic.2 h rfl, id.2 h rfl]
/-- Exercise 18.1-5. A nonempty black-rooted red-black tree contracts to
the occupancy shape of a 2–3–4 tree, preserving the total number of keys. -/
theorem contracts_to_234 (v : Balanced (h+1) s) :
    Shape.Valid 2 true h (absorb (h+1) s) ∧ (absorb (h+1) s).count = s.count := by
  have ⟨eq, occ⟩ := contraction v
  have hv := occ h rfl
  cases h <;> cases hs : absorb _ s <;> simp_all [Shape.Valid]

end Tree
end CLRS.BTrees.RedBlackView
