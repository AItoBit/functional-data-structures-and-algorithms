import Augment.Cache
import RedBlack.Insertion

namespace CLRS.Augment

open CLRS.RedBlack (Color)
namespace Insert

variable (s : Spec α β)

def leftOuter (a : Tree α β) (u : α) (b : Tree α β) (v : α) (c : Tree α β) (w : α) :
    Tree α β → Tree α β × ℕ
  | .node .red d z e _ =>
    (mk s .red (mk s .black (mk s .red a u b) v c) w (mk s .black d z e), 0)
  | r => (mk s .black (mk s .red a u b) v (mk s .red c w r), 1)

def leftInner (a : Tree α β) (u : α) (b : Tree α β) (v : α) (c : Tree α β) (w : α) :
    Tree α β → Tree α β × ℕ
  | .node .red d z e _ =>
    (mk s .red (mk s .black a u (mk s .red b v c)) w (mk s .black d z e), 0)
  | r => (mk s .black (mk s .red a u b) v (mk s .red c w r), 2)

def rightOuter (w : α) (c : Tree α β) (v : α) (b : Tree α β) (u : α) (a : Tree α β) :
    Tree α β → Tree α β × ℕ
  | .node .red e z d _ =>
    (mk s .red (mk s .black e z d) w (mk s .black c v (mk s .red b u a)), 0)
  | l => (mk s .black (mk s .red l w c) v (mk s .red b u a), 1)

def rightInner (w : α) (c : Tree α β) (v : α) (b : Tree α β) (u : α) (a : Tree α β) :
    Tree α β → Tree α β × ℕ
  | .node .red e z d _ =>
    (mk s .red (mk s .black e z d) w (mk s .black (mk s .red c v b) u a), 0)
  | l => (mk s .black (mk s .red l w c) v (mk s .red b u a), 2)

def repairLeft : Tree α β → α → Tree α β → Tree α β × ℕ
  | .node .red (.node .red a u b _) v c _, w, r => leftOuter s a u b v c w r
  | .node .red a u (.node .red b v c _) _, w, r => leftInner s a u b v c w r
  | l, w, r => (mk s .black l w r, 0)

def repairRight : Tree α β → α → Tree α β → Tree α β × ℕ
  | l, w, .node .red c v (.node .red b u a _) _ => rightOuter s w c v b u a l
  | l, w, .node .red (.node .red c v b _) u a _ => rightInner s w c v b u a l
  | l, w, r => (mk s .black l w r, 0)

def pairRefines (p : Tree α β × ℕ) (u : RedBlack.Tree α × ℕ) :=
  Consistent s p.1 ∧ (forget p.1,p.2) = u

open RedBlack.Insertion in
theorem outerL_spec (a b c r : Tree α β) (u v w : α) (ha : Consistent s a)
    (hb : Consistent s b) (hc : Consistent s c) (hr : Consistent s r) :
    pairRefines s (leftOuter s a u b v c w r)
      (RedBlack.Insertion.leftOuter (forget a) u (forget b) v (forget c) w (forget r)) := by
  cases r with
  | empty => simp [leftOuter, RedBlack.Insertion.leftOuter, pairRefines, forget, Consistent, *]
  | node d l z r h =>
    cases d <;> simp [leftOuter, RedBlack.Insertion.leftOuter, pairRefines, forget, Consistent, *] at *
    all_goals aesop

theorem innerL_spec (a b c r : Tree α β) (u v w : α) (ha : Consistent s a)
    (hb : Consistent s b) (hc : Consistent s c) (hr : Consistent s r) :
    pairRefines s (leftInner s a u b v c w r)
      (RedBlack.Insertion.leftInner (forget a) u (forget b) v (forget c) w (forget r)) := by
  cases r with
  | empty => simp [leftInner, RedBlack.Insertion.leftInner, pairRefines, forget, Consistent, *]
  | node d l z r h =>
    cases d <;> simp [leftInner, RedBlack.Insertion.leftInner, pairRefines, forget, Consistent, *] at *
    all_goals aesop

theorem outerR_spec (c b a l : Tree α β) (w v u : α) (ha : Consistent s a)
    (hb : Consistent s b) (hc : Consistent s c) (hl : Consistent s l) :
    pairRefines s (rightOuter s w c v b u a l)
      (RedBlack.Insertion.rightOuter w (forget c) v (forget b) u (forget a) (forget l)) := by
  cases l with
  | empty => simp [rightOuter, RedBlack.Insertion.rightOuter, pairRefines, forget, Consistent, *]
  | node d l z r h =>
    cases d <;> simp [rightOuter, RedBlack.Insertion.rightOuter, pairRefines, forget, Consistent, *] at *
    all_goals aesop

theorem innerR_spec (c b a l : Tree α β) (w v u : α) (ha : Consistent s a)
    (hb : Consistent s b) (hc : Consistent s c) (hl : Consistent s l) :
    pairRefines s (rightInner s w c v b u a l)
      (RedBlack.Insertion.rightInner w (forget c) v (forget b) u (forget a) (forget l)) := by
  cases l with
  | empty => simp [rightInner, RedBlack.Insertion.rightInner, pairRefines, forget, Consistent, *]
  | node d l z r h =>
    cases d <;> simp [rightInner, RedBlack.Insertion.rightInner, pairRefines, forget, Consistent, *] at *
    all_goals aesop

theorem repairL_spec (l r : Tree α β) (x : α) (hl : Consistent s l) (hr : Consistent s r) :
    pairRefines s (repairLeft s l x r)
      (RedBlack.Insertion.repairLeft (forget l) x (forget r)) := by
  cases l with
  | empty => simpa [repairLeft, RedBlack.Insertion.repairLeft, pairRefines, forget, Consistent]
  | node c l y q v =>
    cases c with
    | black => simp [repairLeft, RedBlack.Insertion.repairLeft, pairRefines, forget, Consistent, hl.1, hl.2.1, hl.2.2, hr]
    | red =>
      cases l <;> cases q
      all_goals try (rename_i c l y r v; cases c)
      all_goals try (rename_i c l y r v; cases c)
      all_goals first
        | exact outerL_spec s _ _ _ _ _ _ _ hl.1.1 hl.1.2.1 hl.2.1 hr
        | exact innerL_spec s _ _ _ _ _ _ _ hl.1 hl.2.1.1 hl.2.1.2.1 hr
        | simp [repairLeft, RedBlack.Insertion.repairLeft, pairRefines, forget, Consistent] at *
          aesop

theorem repairR_spec (l r : Tree α β) (x : α) (hl : Consistent s l) (hr : Consistent s r) :
    pairRefines s (repairRight s l x r)
      (RedBlack.Insertion.repairRight (forget l) x (forget r)) := by
  cases r with
  | empty => simpa [repairRight, RedBlack.Insertion.repairRight, pairRefines, forget, Consistent]
  | node c q y r v =>
    cases c with
    | black => simp [repairRight, RedBlack.Insertion.repairRight, pairRefines, forget, Consistent, hr.1, hr.2.1, hr.2.2, hl]
    | red =>
      cases q <;> cases r
      all_goals try (rename_i c l y r v; cases c)
      all_goals try (rename_i c l y r v; cases c)
      all_goals first
        | exact outerR_spec s _ _ _ _ _ _ _ hr.2.1.2.1 hr.2.1.1 hr.1 hl
        | exact innerR_spec s _ _ _ _ _ _ _ hr.2.1 hr.1.2.1 hr.1.1 hl
        | simp [repairRight, RedBlack.Insertion.repairRight, pairRefines, forget, Consistent] at *
          aesop

structure Result (α β : Type*) where
  tree : Tree α β
  rotations : ℕ
  visits : ℕ

def run [LT α] [DecidableLT α] (k : α) : Tree α β → Result α β
  | .empty => ⟨mk s .red .empty k .empty, 0, 0⟩
  | .node c l x r _ =>
    if k < x then
      let z := run k l
      let a := if c = .black then repairLeft s z.tree x r else (mk s c z.tree x r, 0)
      ⟨a.1, z.rotations + a.2, z.visits + 1⟩
    else
      let z := run k r
      let a := if c = .black then repairRight s l x z.tree else (mk s c l x z.tree, 0)
      ⟨a.1, z.rotations + a.2, z.visits + 1⟩

def Result.project (r : Result α β) : RedBlack.Insertion.Result α :=
  ⟨forget r.tree, r.rotations, r.visits⟩

theorem run_spec [LT α] [DecidableLT α] (k : α) (t : Tree α β) (h : Consistent s t) :
    Consistent s (run s k t).tree ∧ (run s k t).project = RedBlack.Insertion.raw k (forget t) := by
  induction t with
  | empty => simp [run, Result.project, RedBlack.Insertion.raw, forget, Consistent]
  | node c l x r v il ir =>
    have hl := il h.1
    have hr := ir h.2.1
    have hl' := hl.2.symm
    have hr' := hr.2.symm
    rw [forget, RedBlack.Insertion.raw, run, hl', hr']
    by_cases q : k < x
    · simp only [if_pos q, Result.project]
      by_cases hc : c = .black
      · simp only [if_pos hc]
        obtain ⟨ok,eq⟩ := repairL_spec s (run s k l).tree r x hl.1 h.2.1
        rw [← eq]
        exact ⟨ok,rfl⟩
      · simp [if_neg hc, hl.1,h.2.1]
    · simp only [if_neg q, Result.project]
      by_cases hc : c = .black
      · simp only [if_pos hc]
        obtain ⟨ok,eq⟩ := repairR_spec s l (run s k r).tree x h.1 hr.1
        rw [← eq]
        exact ⟨ok,rfl⟩
      · simp [if_neg hc, h.1,hr.1]

end Insert

def insert [LT α] [DecidableLT α] (s : Spec α β) (k : α) (t : Tree α β) :=
  paint .black (Insert.run s k t).tree

theorem insert_refines [LT α] [DecidableLT α] (s : Spec α β) (k : α) (t : Tree α β)
    (h : Consistent s t) : Meets s (insert s k t) (RedBlack.Insertion.insert k (forget t)) := by
  have hr := Insert.run_spec s k t h
  have eq := congrArg RedBlack.Insertion.Result.tree hr.2
  refine ⟨(paint_consistent ..).mpr hr.1, ?_⟩
  rw [RedBlack.Insertion.insert, ← eq]
  unfold insert
  change forget (paint .black (Insert.run s k t).tree) = RedBlack.Insertion.setBlack (forget (Insert.run s k t).tree)
  generalize (Insert.run s k t).tree = u
  cases u <;> rfl

end CLRS.Augment
