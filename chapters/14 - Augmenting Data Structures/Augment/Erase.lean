import Augment.Cache
import RedBlack.Delete

namespace CLRS.Augment

open CLRS.RedBlack (Color)
namespace Erase

variable (s : Spec α β)

structure Result (α β : Type*) where
  tree : Tree α β
  deficit : Bool
  rotations : Nat

def Result.project (r : Result α β) : RedBlack.Delete.Result α :=
  ⟨forget r.tree, r.deficit, r.rotations⟩

def Refines (z : Result α β) (u : RedBlack.Delete.Result α) :=
  Consistent s z.tree ∧ z.project = u

def redView : Tree α β → Option (Tree α β × α × Tree α β)
  | .node .red l x r _ => some (l,x,r)
  | _ => none

def onView (p : Tree α β × α × Tree α β) : RedBlack.Tree α × α × RedBlack.Tree α :=
  (forget p.1,p.2.1,forget p.2.2)

theorem view_project (t : Tree α β) : RedBlack.Delete.redView (forget t) = (redView t).map onView := by
  cases t with
  | empty => rfl
  | node c l x r b => cases c <;> rfl

@[simp] theorem view_red (l r : RedBlack.Tree α) (x : α) :
    RedBlack.Delete.redView (.node .red l x r) = some (l,x,r) := rfl

theorem view_some {t : Tree α β} {l x r} (h : redView t = some (l,x,r)) :
    ∃ b, t = .node .red l x r b := by
  cases t with
  | empty => contradiction
  | node c a y b v =>
    cases c with
    | black => contradiction
    | red => cases h; exact ⟨_,rfl⟩

def fixBlackL (c : Color) (l : Tree α β) (x : α) : Tree α β → Result α β
  | .node .black a y b _ =>
    match redView b with
    | some (e,z,d) => ⟨mk s c (mk s .black l x a) y (mk s .black e z d), false, 1⟩
    | none => match redView a with
      | some (e,z,d) => ⟨mk s c (mk s .black l x e) z (mk s .black d y b), false, 2⟩
      | none => ⟨mk s .black l x (mk s .red a y b), c == .black, 0⟩
  | r => ⟨mk s c l x r, false, 0⟩

def fixBlackR (c : Color) (r : Tree α β) (x : α) : Tree α β → Result α β
  | .node .black a y b _ =>
    match redView a with
    | some (e,z,d) => ⟨mk s c (mk s .black e z d) y (mk s .black b x r), false, 1⟩
    | none => match redView b with
      | some (e,z,d) => ⟨mk s c (mk s .black a y e) z (mk s .black d x r), false, 2⟩
      | none => ⟨mk s .black (mk s .red a y b) x r, c == .black, 0⟩
  | l => ⟨mk s c l x r, false, 0⟩

theorem fixBlackL_spec (c : Color) (l r : Tree α β) (x : α)
    (hl : Consistent s l) (hr : Consistent s r) :
    Refines s (fixBlackL s c l x r) (RedBlack.Delete.fixBlackL c (forget l) x (forget r)) := by
  cases r with
  | empty => simp [fixBlackL, RedBlack.Delete.fixBlackL, Refines, Result.project, forget, Consistent, hl]
  | node d a y b cache =>
    cases d with
    | red => simp [fixBlackL, RedBlack.Delete.fixBlackL, Refines, Result.project, forget, Consistent, hl, hr.1, hr.2.1, hr.2.2]
    | black =>
      cases hb : redView b with
      | none =>
        cases ha : redView a with
        | none =>
          simp [fixBlackL, RedBlack.Delete.fixBlackL, Refines, Result.project, forget, view_project, hb, ha, hl, hr.1, hr.2.1]
        | some z =>
          obtain ⟨e,z,d⟩ := z
          obtain ⟨value,rfl⟩ := view_some ha
          simp [fixBlackL, RedBlack.Delete.fixBlackL, Refines, Result.project, forget, view_project, view_red, hb, ha, onView, hl, hr.1.1, hr.1.2.1, hr.2.1]
      | some z =>
        obtain ⟨e,z,d⟩ := z
        obtain ⟨value,rfl⟩ := view_some hb
        simp [fixBlackL, RedBlack.Delete.fixBlackL, Refines, Result.project, forget, view_project, view_red, hb, onView, hl, hr.1, hr.2.1.1, hr.2.1.2.1]

theorem fixBlackR_spec (c : Color) (l r : Tree α β) (x : α)
    (hl : Consistent s l) (hr : Consistent s r) :
    Refines s (fixBlackR s c r x l) (RedBlack.Delete.fixBlackR c (forget r) x (forget l)) := by
  cases l with
  | empty => simp [fixBlackR, RedBlack.Delete.fixBlackR, Refines, Result.project, forget, Consistent, hr]
  | node d a y b cache =>
    cases d with
    | red => simp [fixBlackR, RedBlack.Delete.fixBlackR, Refines, Result.project, forget, Consistent, hr, hl.1, hl.2.1, hl.2.2]
    | black =>
      cases ha : redView a with
      | none =>
        cases hb : redView b with
        | none =>
          simp [fixBlackR, RedBlack.Delete.fixBlackR, Refines, Result.project, forget, view_project, hb, ha, hr, hl.1, hl.2.1]
        | some z =>
          obtain ⟨e,z,d⟩ := z
          obtain ⟨value,rfl⟩ := view_some hb
          simp [fixBlackR, RedBlack.Delete.fixBlackR, Refines, Result.project, forget, view_project, view_red, hb, ha, onView, hr, hl.1, hl.2.1.1, hl.2.1.2.1]
      | some z =>
        obtain ⟨e,z,d⟩ := z
        obtain ⟨value,rfl⟩ := view_some ha
        simp [fixBlackR, RedBlack.Delete.fixBlackR, Refines, Result.project, forget, view_project, view_red, ha, onView, hr, hl.1.1, hl.1.2.1, hl.2.1]

def fixL (c : Color) (l : Tree α β) (x : α) (r : Tree α β) : Result α β :=
  match r with
  | .node .red a y b _ =>
      let u := fixBlackL s .red l x a
      ⟨mk s .black u.tree y b, false, u.rotations + 1⟩
  | _ => fixBlackL s c l x r

def fixR (c : Color) (l : Tree α β) (x : α) (r : Tree α β) : Result α β :=
  match l with
  | .node .red a y b _ =>
      let u := fixBlackR s .red r x b
      ⟨mk s .black a y u.tree, false, u.rotations + 1⟩
  | _ => fixBlackR s c r x l

theorem fixL_spec (c : Color) (l r : Tree α β) (x : α)
    (hl : Consistent s l) (hr : Consistent s r) :
    Refines s (fixL s c l x r) (RedBlack.Delete.fixL c (forget l) x (forget r)) := by
  cases r with
  | empty => exact fixBlackL_spec s c l .empty x hl hr
  | node d a y b cache =>
    cases d with
    | black => exact fixBlackL_spec s c l (.node .black a y b cache) x hl hr
    | red =>
      obtain ⟨ok,eq⟩ := fixBlackL_spec s .red l a x hl hr.1
      simp only [fixL, forget, RedBlack.Delete.fixL, ← eq]
      simp [Refines, Result.project, ok, hr.2.1]

theorem fixR_spec (c : Color) (l r : Tree α β) (x : α)
    (hl : Consistent s l) (hr : Consistent s r) :
    Refines s (fixR s c l x r) (RedBlack.Delete.fixR c (forget l) x (forget r)) := by
  cases l with
  | empty => exact fixBlackR_spec s c .empty r x hl hr
  | node d a y b cache =>
    cases d with
    | black => exact fixBlackR_spec s c (.node .black a y b cache) r x hl hr
    | red =>
      obtain ⟨ok,eq⟩ := fixBlackR_spec s .red b r x hl.2.1 hr
      simp only [fixR, forget, RedBlack.Delete.fixR, ← eq]
      simp [Refines, Result.project, hl.1, ok]

theorem forget_paint (t : Tree α β) :
    forget (paint .black t) = RedBlack.Delete.blacken (forget t) := by cases t <;> rfl

def cut (c : Color) (t : Tree α β) : Result α β :=
  if c = .red then ⟨t,false,0⟩
  else if color t = .red then ⟨paint .black t,false,0⟩
  else ⟨t,true,0⟩

theorem cut_spec (c : Color) (t : Tree α β) (h : Consistent s t) :
    Refines s (cut c t) (RedBlack.Delete.cut c (forget t)) := by
  unfold cut RedBlack.Delete.cut
  rw [forget_color]
  split <;> (try split) <;> simp [Refines, Result.project, forget_paint, h]

def liftL (c : Color) (u : Result α β) (x : α) (r : Tree α β) : Result α β :=
  if u.deficit then fixL s c u.tree x r else ⟨mk s c u.tree x r,false,u.rotations⟩

def liftR (c : Color) (l : Tree α β) (x : α) (u : Result α β) : Result α β :=
  if u.deficit then fixR s c l x u.tree else ⟨mk s c l x u.tree,false,u.rotations⟩

theorem liftL_spec (c : Color) (u : Result α β) (x : α) (r : Tree α β)
    (hu : Consistent s u.tree) (hr : Consistent s r) :
    Refines s (liftL s c u x r) (RedBlack.Delete.liftL c u.project x (forget r)) := by
  unfold liftL RedBlack.Delete.liftL
  by_cases e : u.deficit
  · simp only [Result.project, if_pos e]
    exact fixL_spec s c u.tree r x hu hr
  · simp [Refines, Result.project, if_neg e, hu, hr]

theorem liftR_spec (c : Color) (l : Tree α β) (x : α) (u : Result α β)
    (hl : Consistent s l) (hu : Consistent s u.tree) :
    Refines s (liftR s c l x u) (RedBlack.Delete.liftR c (forget l) x u.project) := by
  unfold liftR RedBlack.Delete.liftR
  by_cases e : u.deficit
  · simp only [Result.project, if_pos e]
    exact fixR_spec s c l u.tree x hl hu
  · simp [Refines, Result.project, if_neg e, hl, hu]

structure MinResult (α β : Type*) where
  key : α
  residual : Result α β
  visits : Nat

def MinResult.project (r : MinResult α β) : RedBlack.Delete.MinResult α :=
  ⟨r.key, r.residual.project, r.visits⟩

def popMin : Tree α β → Option (MinResult α β)
  | .empty => none
  | .node c l x r _ =>
    match l with
    | .empty => some ⟨x, cut c r, 1⟩
    | .node _ _ _ _ _ => (popMin l).map fun u => ⟨u.key, liftL s c u.residual x r, u.visits+1⟩

theorem popMin_spec (t : Tree α β) (h : Consistent s t) :
    (popMin s t).map MinResult.project = RedBlack.Delete.popMin (forget t) ∧
      ∀ p, popMin s t = some p → Consistent s p.residual.tree := by
  induction t with
  | empty => simp [popMin, RedBlack.Delete.popMin, forget]
  | node c l x r v il ir =>
    have ih := il h.1
    cases l with
    | empty =>
      have ⟨ok,eq⟩ := cut_spec s c r h.2.1
      simp [popMin, RedBlack.Delete.popMin, MinResult.project, forget, ok, eq]
    | node a b d e f =>
      rw [popMin.eq_def, forget, RedBlack.Delete.popMin.eq_def]
      simp only [forget]
      have ihp := ih.1
      simp only [forget] at ihp
      rw [← ihp]
      cases eq : popMin s (.node a b d e f) with
      | none => simp
      | some p =>
        have ⟨ok,ref⟩ := liftL_spec s c p.residual x r (ih.2 _ eq) h.2.1
        simp [MinResult.project, ok, ref]

structure Run (α β : Type*) where
  residual : Result α β
  visits : Nat

def Run.project (r : Run α β) : RedBlack.Delete.Run α :=
  ⟨r.residual.project,r.visits⟩

def run [LinearOrder α] (k : α) : Tree α β → Run α β
  | .empty => ⟨⟨.empty,false,0⟩,0⟩
  | .node c l x r _ =>
    if k < x then
      let u := run k l
      ⟨liftL s c u.residual x r,u.visits+1⟩
    else if x < k then
      let u := run k r
      ⟨liftR s c l x u.residual,u.visits+1⟩
    else match l with
      | .empty => ⟨cut c r,1⟩
      | .node _ _ _ _ _ =>
        match popMin s r with
        | none => ⟨cut c l,1⟩
        | some u => ⟨liftR s c l u.key u.residual,u.visits+1⟩

theorem run_spec [LinearOrder α] (k : α) (t : Tree α β) (h : Consistent s t) :
    Consistent s (run s k t).residual.tree ∧ (run s k t).project = RedBlack.Delete.run k (forget t) := by
  induction t with
  | empty => simp [run, Run.project, Result.project, RedBlack.Delete.run, forget, Consistent]
  | node c l x r v il ir =>
    have hl := il h.1
    have hr := ir h.2.1
    rw [forget, RedBlack.Delete.run.eq_def, run.eq_def]
    dsimp only
    rw [← hl.2, ← hr.2]
    by_cases q : k < x
    · have ⟨ok,eq⟩ := liftL_spec s c (run s k l).residual x r hl.1 h.2.1
      simp [if_pos q, Run.project, ok, eq]
    · by_cases p : x < k
      · have ⟨ok,eq⟩ := liftR_spec s c l x (run s k r).residual h.1 hr.1
        simp [if_neg q, if_pos p, Run.project, ok, eq]
      · simp only [if_neg q, if_neg p]
        cases l with
        | empty =>
          have ⟨ok,eq⟩ := cut_spec s c r h.2.1
          simp [forget, Run.project, ok, eq]
        | node a b d e f =>
          obtain ⟨ref,ok⟩ := popMin_spec s r h.2.1
          cases eq : popMin s r with
          | none =>
            have ⟨ok',eq'⟩ := cut_spec s c (.node a b d e f) h.1
            simp [forget, Run.project, ← ref, eq, ok', eq']
          | some u =>
            have ⟨ok',eq'⟩ := liftR_spec s c (.node a b d e f) u.key u.residual h.1 (ok _ eq)
            simp [forget, Run.project, ← ref, eq, MinResult.project, ok', eq']

end Erase

def erase [LinearOrder α] (s : Spec α β) (k : α) (t : Tree α β) :=
  paint .black (Erase.run s k t).residual.tree

theorem erase_refines [LinearOrder α] (s : Spec α β) (k : α) (t : Tree α β)
    (h : Consistent s t) : Meets s (erase s k t) (RedBlack.Delete.erase k (forget t)) := by
  have hr := Erase.run_spec s k t h
  have eq := congrArg (fun r : RedBlack.Delete.Run α => r.residual.tree) hr.2
  exact ⟨(paint_consistent ..).mpr hr.1, (Erase.forget_paint _).trans (congrArg RedBlack.Delete.blacken eq)⟩

end CLRS.Augment
