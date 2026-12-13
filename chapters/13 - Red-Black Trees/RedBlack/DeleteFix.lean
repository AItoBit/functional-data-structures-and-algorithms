import RedBlack.Core

namespace CLRS.RedBlack

namespace Delete

structure Result (α : Type*) where
  tree : Tree α
  deficit : Bool
  rotations : Nat

def charge (c : Color) : Nat := if c = .black then 1 else 0

def deficitCount (b : Bool) : Nat := if b then 1 else 0

def blacken : Tree α → Tree α
  | .empty => .empty
  | .node _ l x r => .node .black l x r

def redden : Tree α → Tree α
  | .empty => .empty
  | .node _ l x r => .node .red l x r

def mirror : Tree α → Tree α
  | .empty => .empty
  | .node c l x r => .node c (mirror r) x (mirror l)

@[simp] theorem mirror_color (t : Tree α) : color (mirror t) = color t := by
  cases t <;> rfl

@[simp] theorem mirror_inorder (t : Tree α) : inorder (mirror t) = (inorder t).reverse := by
  induction t with
  | empty => rfl
  | node c l x r ihl ihr => simp [mirror, inorder, ihl, ihr, List.reverse_append, List.append_assoc]

theorem mirror_balanced {t : Tree α} {n : Nat} (h : Balanced t n) : Balanced (mirror t) n := by
  induction h with
  | empty => exact .empty
  | red _ _ hl hr ihl ihr => exact .red ihr ihl (by simpa using hr) (by simpa using hl)
  | black _ _ ihl ihr => exact .black ihr ihl

@[simp] theorem blacken_color (t : Tree α) : color (blacken t) = .black := by cases t <;> rfl

@[simp] theorem blacken_inorder (t : Tree α) : inorder (blacken t) = inorder t := by cases t <;> rfl

theorem blacken_red {t : Tree α} {n : Nat} (h : Balanced t n) (hc : color t = .red) :
    Balanced (blacken t) (n+1) := by
  cases h with
  | empty => cases hc
  | red hl hr _ _ => exact .black hl hr
  | black => cases hc

theorem blacken_black {t : Tree α} {n : Nat} (h : Balanced t n) (hc : color t = .black) :
    Balanced (blacken t) n := by
  cases h with
  | empty => exact .empty
  | red => cases hc
  | black hl hr => exact .black hl hr

theorem join_balanced {l r : Tree α} {x : α} {n : Nat} (c : Color)
    (hl : Balanced l n) (hr : Balanced r n)
    (reds : c = .red → color l = .black ∧ color r = .black) :
    Balanced (.node c l x r) (n + charge c) := by
  cases c with
  | red => exact .red hl hr (reds rfl).1 (reds rfl).2
  | black => exact .black hl hr

def redView : Tree α → Option (Tree α × α × Tree α)
  | .node .red l x r => some (l,x,r)
  | _ => none

theorem redView_none (t : Tree α) : redView t = none ↔ color t = .black := by
  cases t with
  | empty => simp [redView, color]
  | node c l x r => cases c <;> simp [redView, color]

theorem redView_some {t : Tree α} {l x r} (h : redView t = some (l,x,r)) :
    t = .node .red l x r := by
  cases t with
  | empty => simp [redView] at h
  | node c a y b =>
    cases c with
    | black => simp [redView] at h
    | red => simpa [redView] using h

/-- Cases 2–4 when the left child is one black short and the sibling is black.
The near-red case combines the rotations of cases 3 and 4. -/
def fixBlackL (c : Color) (l : Tree α) (x : α) : Tree α → Result α
  | .node .black a y b =>
    match redView b with
    | some (e,z,d) => ⟨.node c (.node .black l x a) y (.node .black e z d), false, 1⟩
    | none => match redView a with
      | some (e,z,d) => ⟨.node c (.node .black l x e) z (.node .black d y b), false, 2⟩
      | none => ⟨.node .black l x (.node .red a y b), c == .black, 0⟩
  | r => ⟨.node c l x r, false, 0⟩

/-- Case 1 first exposes a black sibling under a red parent. The inner
repair absorbs the deficit before we return to the outer black root. -/
def fixL (c : Color) (l : Tree α) (x : α) (r : Tree α) : Result α :=
  match r with
  | .node .red a y b =>
      let u := fixBlackL .red l x a
      ⟨.node .black u.tree y b, false, u.rotations + 1⟩
  | _ => fixBlackL c l x r

def fixBlackR (c : Color) (r : Tree α) (x : α) : Tree α → Result α
  | .node .black a y b =>
    match redView a with
    | some (e,z,d) => ⟨.node c (.node .black e z d) y (.node .black b x r), false, 1⟩
    | none => match redView b with
      | some (e,z,d) => ⟨.node c (.node .black a y e) z (.node .black d x r), false, 2⟩
      | none => ⟨.node .black (.node .red a y b) x r, c == .black, 0⟩
  | l => ⟨.node c l x r, false, 0⟩

def fixR (c : Color) (l : Tree α) (x : α) (r : Tree α) : Result α :=
  match l with
  | .node .red a y b =>
      let u := fixBlackR .red r x b
      ⟨.node .black a y u.tree, false, u.rotations + 1⟩
  | _ => fixBlackR c r x l

def mirrorResult (u : Result α) : Result α := ⟨mirror u.tree, u.deficit, u.rotations⟩

theorem mirror_redView (t : Tree α) :
    redView (mirror t) = (redView t).map (fun (l,x,r) => (mirror r,x,mirror l)) := by
  cases t with
  | empty => rfl
  | node c l x r => cases c <;> rfl

theorem fixBlackR_eq (c : Color) (r : Tree α) (x : α) (l : Tree α) :
    fixBlackR c (mirror r) x (mirror l) = mirrorResult (fixBlackL c r x l) := by
  cases l with
  | empty => rfl
  | node co a y b =>
    cases co with
    | red => rfl
    | black =>
      simp only [mirror, fixBlackR, fixBlackL, mirror_redView]
      cases redView b with
      | some s => rcases s with ⟨u,k,v⟩; rfl
      | none =>
        cases redView a with
        | some s => rcases s with ⟨u,k,v⟩; rfl
        | none => rfl

theorem fixR_eq (c : Color) (l : Tree α) (x : α) (r : Tree α) :
    fixR c (mirror r) x (mirror l) = mirrorResult (fixL c l x r) := by
  cases r with
  | empty => exact fixBlackR_eq c l x .empty
  | node co a y b =>
    cases co with
    | black => exact fixBlackR_eq c l x (.node .black a y b)
    | red => simp [fixL, fixR, mirror, fixBlackR_eq, mirrorResult]

/-- The extra black is accounted for in the index. If the repair continues
above this subtree, it has spent no rotations and its root is black. -/
def Repair (u : Result α) (n : Nat) (c : Color) : Prop :=
  (∃ h, Balanced u.tree h ∧ h + deficitCount u.deficit = n) ∧
  (c = .black → color u.tree = .black) ∧
  (u.deficit = true → color u.tree = .black ∧ u.rotations = 0) ∧
  u.rotations ≤ 3

theorem rotated_repair {l r : Tree α} {x : α} {n k : Nat} {c : Color}
    (hl : Balanced l n) (hr : Balanced r n)
    (hlc : color l = .black) (hrc : color r = .black) (hk : k ≤ 2) :
    Repair (⟨.node c l x r, false, k⟩ : Result α) (n + charge c) c :=
  ⟨⟨_, join_balanced c hl hr (fun _ => ⟨hlc,hrc⟩), Nat.add_zero _⟩,
    fun h => by simp [color, h], (fun h => by cases h), by simp; omega⟩

theorem fixBlackL_spec (c : Color) {l r : Tree α} {x : α} {n : Nat}
    (hl : Balanced l n) (hr : Balanced r (n+1)) (hblack : color r = .black) :
    Repair (fixBlackL c l x r) (n+1 + charge c) c ∧
    (fixBlackL c l x r).rotations ≤ 2 ∧
    (c = .red → (fixBlackL c l x r).deficit = false) := by
  cases hr with
  | red => cases hblack
  | black ha hb =>
    rename_i a b y
    simp only [fixBlackL]
    cases hbr : redView b with
    | some z =>
      rcases z with ⟨e,z,d⟩
      have be := redView_some hbr
      subst b
      cases hb with
      | red he hd hec hdc =>
        exact ⟨rotated_repair (.black hl ha) (.black he hd) rfl rfl (by decide), by simp, fun _ => rfl⟩
    | none =>
      cases har : redView a with
      | some z =>
        rcases z with ⟨e,z,d⟩
        have ae := redView_some har
        subst a
        cases ha with
        | red he hd hec hdc =>
          exact ⟨rotated_repair (.black hl he) (.black hd hb) rfl rfl (by decide), by simp, fun _ => rfl⟩
      | none =>
        have aBlack := (redView_none a).mp har
        have bBlack := (redView_none b).mp hbr
        have bal : Balanced (.node .black l x (.node .red a y b)) (n+1) :=
          .black hl (.red ha hb aBlack bBlack)
        cases c with
        | red => exact ⟨⟨⟨_, bal, rfl⟩, fun _ => rfl, fun _ => ⟨rfl,rfl⟩, by simp⟩,
            by simp, fun _ => rfl⟩
        | black => exact ⟨⟨⟨_, bal, rfl⟩, fun _ => rfl, fun _ => ⟨rfl,rfl⟩, by simp⟩,
            by simp, (fun h => by cases h)⟩

theorem fixL_spec (c : Color) {l r : Tree α} {x : α} {n : Nat}
    (hl : Balanced l n) (hr : Balanced r (n+1)) (redParent : c = .red → color r = .black) :
    Repair (fixL c l x r) (n+1 + charge c) c := by
  cases hr with
  | black ha hb => exact (fixBlackL_spec c hl (.black ha hb) rfl).1
  | red ha hb hac hbc =>
    have hc : c = .black := by cases c with
      | black => rfl
      | red => cases redParent rfl
    subst c
    obtain ⟨⟨⟨m, hm, hn⟩, _, _, _⟩, hcost, hd⟩ := fixBlackL_spec .red (x:=x) hl ha hac
    have e : m = n+1 := by rw [hd rfl] at hn; exact hn
    subst m
    unfold fixL
    exact ⟨⟨_, .black hm hb, rfl⟩, fun _ => rfl, (fun h => by cases h),
      by dsimp; omega⟩

@[simp] theorem mirror_twice (t : Tree α) : mirror (mirror t) = t := by
  induction t with
  | empty => rfl
  | node c l x r ihl ihr => simp [mirror, ihl, ihr]

theorem fixR_spec (c : Color) {l r : Tree α} {x : α} {n : Nat}
    (hl : Balanced l (n+1)) (hr : Balanced r n) (redParent : c = .red → color l = .black) :
    Repair (fixR c l x r) (n+1 + charge c) c := by
  have E := fixR_eq c (mirror r) x (mirror l)
  simp only [mirror_twice] at E
  rw [E]
  obtain ⟨⟨m, hm, hn⟩, hbc, hd, hc⟩ := fixL_spec c (x:=x) (mirror_balanced hr) (mirror_balanced hl)
    (by simpa using redParent)
  exact ⟨⟨m, mirror_balanced hm, hn⟩, fun h => by simpa [mirrorResult] using hbc h,
    fun h => by simpa [mirrorResult] using hd h, hc⟩

theorem fixBlackL_keys (c : Color) (l : Tree α) (x : α) (r : Tree α) :
    inorder (fixBlackL c l x r).tree = inorder l ++ x :: inorder r := by
  cases r with
  | empty => rfl
  | node co a y b =>
    cases co with
    | red => rfl
    | black =>
      simp only [fixBlackL]
      cases hbr : redView b with
      | some z =>
        rcases z with ⟨e,z,d⟩
        have be := redView_some hbr
        simp [be, inorder, List.append_assoc]
      | none =>
        cases har : redView a with
        | some z =>
          rcases z with ⟨e,z,d⟩
          have ae := redView_some har
          simp [ae, inorder, List.append_assoc]
        | none => rfl

theorem fixL_keys (c : Color) (l : Tree α) (x : α) (r : Tree α) :
    inorder (fixL c l x r).tree = inorder l ++ x :: inorder r := by
  cases r with
  | empty => rfl
  | node co a y b => cases co <;> simp [fixL, fixBlackL_keys, inorder, List.append_assoc]

theorem fixR_keys (c : Color) (l : Tree α) (x : α) (r : Tree α) :
    inorder (fixR c l x r).tree = inorder l ++ x :: inorder r := by
  have E := fixR_eq c (mirror r) x (mirror l)
  simp only [mirror_twice] at E
  simp [E, mirrorResult, fixL_keys, List.reverse_append, List.append_assoc]

end Delete
end CLRS.RedBlack
