import RedBlack.Insertion
import RedBlack.Delete
import RedBlack.ExamplesProperties
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! # Amortized red-black restructuring

The potential model charges node creation, node removal, rotations, and
recolorings. It does not charge searching for a key or copying persistent
representations of unchanged nodes. -/
namespace CLRS.Amortized.Restructuring

open CLRS.RedBlack

def nodeWeight : Color → Color → Color → ℕ
  | .red, _, _ => 0
  | .black, .black, .black => 1
  | .black, .red, .red => 2
  | .black, _, _ => 0

def potential : Tree α → ℕ
  | .empty => 0
  | .node c l _ r => nodeWeight c (color l) (color r) + potential l + potential r

theorem nodeWeight_le (c l r : Color) : nodeWeight c l r ≤ 2 := by
  cases c <;> cases l <;> cases r <;> decide

/-- The zipper begins at the immediate parent of the edited region. -/
inductive Context (α : Type*) where
  | root
  | left (c : Color) (x : α) (r : Tree α) (outer : Context α)
  | right (c : Color) (l : Tree α) (x : α) (outer : Context α)

def Context.fill : Context α → Tree α → Tree α
  | .root, t => t
  | .left c x r outer, t => outer.fill (.node c t x r)
  | .right c l x outer, t => outer.fill (.node c l x t)

/-- A replacement under an unaffected parent weight leaves all external
potential unchanged. -/
theorem fill_same_color (z : Context α) (t u : Tree α) (h : color t = color u) :
    potential (z.fill u) + potential t = potential (z.fill t) + potential u := by
  induction z generalizing t u with
  | root => simp [Context.fill, Nat.add_comm]
  | left c x r outer ih =>
    have e := ih (.node c t x r) (.node c u x r) rfl
    simp only [Context.fill, potential] at *
    rw [h] at e
    omega
  | right c l x outer ih =>
    have e := ih (.node c l x t) (.node c l x u) rfl
    simp only [Context.fill, potential] at *
    rw [h] at e
    omega

def Context.redParent : Context α → Prop
  | .root => True
  | .left c _ _ _ | .right c _ _ _ => c = .red

theorem fill_red_parent (z : Context α) (t u : Tree α) (h : z.redParent) :
    potential (z.fill u) + potential t = potential (z.fill t) + potential u := by
  cases z with
  | root => simp [Context.fill, Nat.add_comm]
  | left c x r outer =>
    have hc : c = .red := h
    subst c
    have e := fill_same_color outer (.node .red t x r) (.node .red u x r) rfl
    simp only [Context.fill, potential, nodeWeight] at e ⊢
    omega
  | right c l x outer =>
    have hc : c = .red := h
    subst c
    have e := fill_same_color outer (.node .red l x t) (.node .red l x u) rfl
    simp only [Context.fill, potential, nodeWeight] at e ⊢
    omega

theorem fill_bound (z : Context α) (t u : Tree α) :
    potential (z.fill u) + potential t ≤ potential (z.fill t) + potential u + 2 := by
  cases z with
  | root => simp [Context.fill]; omega
  | left c x r outer =>
    have e := fill_same_color outer (.node c t x r) (.node c u x r) rfl
    have b := nodeWeight_le c (color u) (color r)
    simp only [Context.fill, potential] at e ⊢
    omega
  | right c l x outer =>
    have e := fill_same_color outer (.node c l x t) (.node c l x u) rfl
    have b := nodeWeight_le c (color l) (color u)
    simp only [Context.fill, potential] at e ⊢
    omega

/-- Case 1 recolors the black grandparent red and the two red children black. -/
def recolorIns : Tree α → Tree α
  | .node .black (.node .red a x b) y (.node .red c z d) =>
    .node .red (.node .black a x b) y (.node .black c z d)
  | t => t

inductive InsertCaseOne : Tree α → Prop where
  | left (a b c d : Tree α) (x y z : α)
      (one : color a ≠ color b) (hc : color c = .black) (hd : color d = .black) :
      InsertCaseOne (.node .black (.node .red a x b) y (.node .red c z d))
  | right (a b c d : Tree α) (x y z : α)
      (ha : color a = .black) (hb : color b = .black) (one : color c ≠ color d) :
      InsertCaseOne (.node .black (.node .red a x b) y (.node .red c z d))

def redNodes : Tree α → ℕ
  | .empty => 0
  | .node c l _ r => (if c = .red then 1 else 0) + redNodes l + redNodes r

theorem red_ins_case_one {t : Tree α} (h : InsertCaseOne t) :
    redNodes (recolorIns t) + 1 = redNodes t := by
  cases h <;> simp [recolorIns, redNodes] <;> omega

theorem pot_ins_case_one {t : Tree α} (h : InsertCaseOne t) :
    potential (recolorIns t) + 1 = potential t := by
  cases h with
  | left a b c d x y z one hc hd =>
    cases ha : color a <;> cases hb : color b <;>
      simp [recolorIns, potential, color.eq_2, nodeWeight, ha, hb, hc, hd] at one ⊢ <;> omega
  | right a b c d x y z ha hb one =>
    cases hc : color c <;> cases hd : color d <;>
      simp [recolorIns, potential, color.eq_2, nodeWeight, ha, hb, hc, hd] at one ⊢ <;> omega

theorem red_context (z : Context α) (t u : Tree α) :
    redNodes (z.fill u) + redNodes t = redNodes (z.fill t) + redNodes u := by
  induction z generalizing t u with
  | root => simp [Context.fill, Nat.add_comm]
  | left c x r outer ih =>
    have e := ih (.node c t x r) (.node c u x r)
    simp only [Context.fill, redNodes] at *
    omega
  | right c l x outer ih =>
    have e := ih (.node c l x t) (.node c l x u)
    simp only [Context.fill, redNodes] at *
    omega

theorem ins_case_one_actual_left (a b c d e : Tree α) (u v w z : α) :
    (Insertion.repairLeft (.node .red (.node .red a u b) v c) w (.node .red d z e)).1 =
      recolorIns (.node .black (.node .red (.node .red a u b) v c) w (.node .red d z e)) := by simp [Insertion.repairLeft, Insertion.leftOuter, Insertion.repairRight, Insertion.rightOuter, recolorIns]

theorem ins_case_one_actual_right (a b c d e : Tree α) (u v w z : α) :
    (Insertion.repairRight (.node .red e z d) w (.node .red c v (.node .red b u a))).1 =
      recolorIns (.node .black (.node .red e z d) w (.node .red c v (.node .red b u a))) := by simp [Insertion.repairLeft, Insertion.leftOuter, Insertion.repairRight, Insertion.rightOuter, recolorIns]

theorem final_root_recolor (t : Tree α) :
    redNodes (Insertion.setBlack t) + (if color t = .red then 1 else 0) = redNodes t := by
  cases t with
  | empty => rfl
  | node c l x r => cases c <;> simp [Insertion.setBlack, color, redNodes]; omega

/-- Cases 2 and 3 with a black uncle restore a black local root without
increasing the global red-node count. -/
theorem insertion_terminal_left (a b c r : Tree α) (u v w : α) (hr : color r = .black) :
    let t := .node .black (.node .red (.node .red a u b) v c) w r
    let out := Insertion.leftOuter a u b v c w r
    color out.1 = .black ∧ out.2 = 1 ∧ redNodes out.1 = redNodes t := by
  cases r with
  | empty => simp [Insertion.leftOuter, color, redNodes]; omega
  | node d l x r =>
    cases d with
    | red => simp [color] at hr
    | black => simp [Insertion.leftOuter, color, redNodes]; omega

theorem insertion_terminal_left_inner (a b c r : Tree α) (u v w : α) (hr : color r = .black) :
    let t := .node .black (.node .red a u (.node .red b v c)) w r
    let out := Insertion.leftInner a u b v c w r
    color out.1 = .black ∧ out.2 = 2 ∧ redNodes out.1 = redNodes t := by
  cases r with
  | empty => simp [Insertion.leftInner, color, redNodes]; omega
  | node d l x r =>
    cases d with
    | red => simp [color] at hr
    | black => simp [Insertion.leftInner, color, redNodes]; omega

theorem insertion_terminal_right (l c b a : Tree α) (w v u : α) (hl : color l = .black) :
    let t := .node .black l w (.node .red c v (.node .red b u a))
    let out := Insertion.rightOuter w c v b u a l
    color out.1 = .black ∧ out.2 = 1 ∧ redNodes out.1 = redNodes t := by
  cases l with
  | empty => simp [Insertion.rightOuter, color, redNodes]
  | node d l x r =>
    cases d with
    | red => simp [color] at hl
    | black => simp [Insertion.rightOuter, color, redNodes]; omega

theorem insertion_terminal_right_inner (l c b a : Tree α) (w v u : α) (hl : color l = .black) :
    let t := .node .black l w (.node .red (.node .red c v b) u a)
    let out := Insertion.rightInner w c v b u a l
    color out.1 = .black ∧ out.2 = 2 ∧ redNodes out.1 = redNodes t := by
  cases l with
  | empty => simp [Insertion.rightInner, color, redNodes]; omega
  | node d l x r =>
    cases d with
    | red => simp [color] at hl
    | black => simp [Insertion.rightInner, color, redNodes]; omega

/-- The extra black remains only when both the parent and sibling's children
are black. The two orientations below are the Chapter 13 repair calls. -/
inductive DeletePropagation : Tree α → Tree α → Prop where
  | left (l a b : Tree α) (x y : α) (hl : color l = .black)
      (ha : color a = .black) (hb : color b = .black) :
      DeletePropagation (.node .black l x (.node .black a y b))
        (Delete.fixL .black l x (.node .black a y b)).tree
  | right (r a b : Tree α) (x y : α) (hr : color r = .black)
      (ha : color a = .black) (hb : color b = .black) :
      DeletePropagation (.node .black (.node .black a y b) x r)
        (Delete.fixR .black (.node .black a y b) x r).tree

theorem del_case_two_actual_left (l a b : Tree α) (x y : α) (ha : color a = .black) (hb : color b = .black) :
    Delete.fixL .black l x (.node .black a y b) =
      ⟨.node .black l x (.node .red a y b),true,0⟩ := by
  simp [Delete.fixL, Delete.fixBlackL, (Delete.redView_none _).mpr ha, (Delete.redView_none _).mpr hb]

theorem del_case_two_actual_right (r a b : Tree α) (x y : α) (ha : color a = .black) (hb : color b = .black) :
    Delete.fixR .black (.node .black a y b) x r =
      ⟨.node .black (.node .red a y b) x r,true,0⟩ := by
  simp [Delete.fixR, Delete.fixBlackR, (Delete.redView_none _).mpr ha, (Delete.redView_none _).mpr hb]

theorem pot_del_case_two {t u : Tree α} (h : DeletePropagation t u) :
    potential u + 2 = potential t ∧ color t = color u := by
  cases h with
  | left l a b x y hl ha hb =>
    rw [del_case_two_actual_left l a b x y ha hb]
    simp [potential,color.eq_2,nodeWeight,hl,ha,hb]
    omega
  | right r a b x y hr ha hb =>
    rw [del_case_two_actual_right r a b x y ha hb]
    simp [potential,color.eq_2,nodeWeight,hr,ha,hb]
    omega

/-- A black sibling propagates the deficit precisely in Case 2 with
a black parent. A red sibling always terminates after its inner repair. -/
theorem deletion_continues_left (c : Color) (l a b : Tree α) (x y : α) (sibling : Color) :
    (Delete.fixL c l x (.node sibling a y b)).deficit = true ↔
      sibling = .black ∧ c = .black ∧ color a = .black ∧ color b = .black := by
  cases sibling with
  | red => simp [Delete.fixL]
  | black =>
    have ha := Delete.redView_none a
    have hb := Delete.redView_none b
    cases ea : Delete.redView a <;> cases eb : Delete.redView b <;>
      simp only [ea, eb, Option.some_ne_none, false_iff, true_iff] at ha hb <;>
      cases c <;> simp [Delete.fixL, Delete.fixBlackL, ea, eb, ha, hb]

theorem deletion_continues_right (c : Color) (r a b : Tree α) (x y : α) (sibling : Color) :
    (Delete.fixR c (.node sibling a y b) x r).deficit = true ↔
      sibling = .black ∧ c = .black ∧ color a = .black ∧ color b = .black := by
  cases sibling with
  | red => simp [Delete.fixR]
  | black =>
    have ha := Delete.redView_none a
    have hb := Delete.redView_none b
    cases ea : Delete.redView a <;> cases eb : Delete.redView b <;>
      simp only [ea, eb, Option.some_ne_none, false_iff, true_iff] at ha hb <;>
      cases c <;> simp [Delete.fixR, Delete.fixBlackR, ea, eb, ha, hb]

/-- A local patch distinguishes reused subtrees from explicitly modified
nodes. Potential of the reused pieces cancels under permutation. -/
inductive Patch (α : Type*) where
  | hole (t : Tree α)
  | node (c : Color) (l : Patch α) (x : α) (r : Patch α)

def Patch.tree : Patch α → Tree α
  | .hole t => t
  | .node c l x r => .node c l.tree x r.tree

def Patch.holes : Patch α → List (Tree α)
  | .hole t => [t]
  | .node _ l _ r => l.holes ++ r.holes

def Patch.nodes : Patch α → ℕ
  | .hole _ => 0
  | .node _ l _ r => l.nodes + r.nodes + 1

theorem Patch.bounds (p : Patch α) :
    (p.holes.map potential).sum ≤ potential p.tree ∧
    potential p.tree ≤ (p.holes.map potential).sum + 2 * p.nodes := by
  induction p with
  | hole t => simp [Patch.holes, Patch.tree, Patch.nodes]
  | node c l x r hl hr =>
    have e := nodeWeight_le c (color l.tree) (color r.tree)
    simp only [Patch.holes, List.map_append, List.sum_append, Patch.tree, potential, Patch.nodes]
    omega

theorem patch_bound (z : Context α) (p q : Patch α) (h : p.holes.Perm q.holes) :
    potential (z.fill q.tree) ≤ potential (z.fill p.tree) + 2 * q.nodes + 2 := by
  have e := (h.map potential).sum_eq
  have hp := p.bounds
  have hq := q.bounds
  have hz := fill_bound z p.tree q.tree
  omega

/-- Each propagating fixup step pays for its own recolorings from
three units of credit per unit of potential drop. -/
inductive Continue : Tree α → Tree α → ℕ → Prop where
  | insert (z : Context α) (t : Tree α) :
      z.redParent → InsertCaseOne t → Continue (z.fill t) (z.fill (recolorIns t)) 3
  | erase (z : Context α) {t u : Tree α} :
      DeletePropagation t u → Continue (z.fill t) (z.fill u) 1

theorem continue_charge {s t : Tree α} {w : ℕ} (h : Continue s t w) :
    w + 3 * potential t ≤ 3 * potential s := by
  cases h with
  | insert z t hz ht =>
    have a := pot_ins_case_one ht
    have b := fill_red_parent z t (recolorIns t) hz
    omega
  | erase z ht =>
    have h := pot_del_case_two ht
    have e := fill_same_color z _ _ h.2
    omega

inductive Cascade : Tree α → Tree α → ℕ → Prop where
  | nil (s) : Cascade s s 0
  | step {s t u : Tree α} {c d : ℕ} :
      Continue s t c → Cascade t u d → Cascade s u (c+d)

theorem cascade_charge {s t : Tree α} {w : ℕ} (h : Cascade s t w) :
    w + 3 * potential t ≤ 3 * potential s := by
  induction h with
  | nil => simp
  | step h _ ih => have e := continue_charge h; omega

/-- Initial or terminating local rewrites change at most a constant-size
patch and charge at most sixteen structural modifications. Quantifying
over the patch permits node creation/removal and allows unchanged subtree
records to be shared rather than traversed. -/
inductive BoundedPatch : Tree α → Tree α → ℕ → Prop where
  | bounded (z : Context α) (p q : Patch α) {w : ℕ} :
      p.holes.Perm q.holes → p.nodes ≤ 6 → q.nodes ≤ 6 → w ≤ 16 →
      BoundedPatch (z.fill p.tree) (z.fill q.tree) w

theorem bounded_charge {s t : Tree α} {w : ℕ} (h : BoundedPatch s t w) :
    w + 3 * potential t ≤ 58 + 3 * potential s := by
  cases h with
  | bounded z p q h _ qn hw =>
    have b := patch_bound z p q h
    omega

/-- A logical update consists of a local splice, a propagation chain, a
bounded terminating repair and final root recoloring. -/
inductive Update : Tree α → Tree α → ℕ → Prop where
  | rebuild {s a b c t : Tree α} {w x y z : ℕ} :
      BoundedPatch s a w → Cascade a b x → BoundedPatch b c y → BoundedPatch c t z →
      Update s t (w+x+y+z)

theorem update_charge {s t : Tree α} {w : ℕ} (h : Update s t w) :
    w + 3 * potential t ≤ 174 + 3 * potential s := by
  cases h with
  | rebuild ha hb hc hd =>
    have a := bounded_charge ha
    have b := cascade_charge hb
    have c := bounded_charge hc
    have d := bounded_charge hd
    omega

inductive Run : Tree α → Tree α → ℕ → ℕ → Prop where
  | nil (s) : Run s s 0 0
  | step {s t u : Tree α} {m c w : ℕ} :
      Update s t c → Run t u m w → Run s u (m+1) (c+w)

theorem run_charge {s t : Tree α} {m w : ℕ} (h : Run s t m w) :
    w + 3 * potential t ≤ 174*m + 3 * potential s := by
  induction h with
  | nil => simp
  | step h _ ih => have e := update_charge h; omega

theorem linear_restructuring {t : Tree α} {m w : ℕ} (h : Run .empty t m w) : w ≤ 174*m := by
  have e := run_charge h
  simp only [potential, Nat.mul_zero, Nat.add_zero] at e
  omega

theorem Patch.redBounds (p : Patch α) :
    (p.holes.map redNodes).sum ≤ redNodes p.tree ∧
    redNodes p.tree ≤ (p.holes.map redNodes).sum + p.nodes := by
  induction p with
  | hole t => simp [Patch.holes, Patch.tree, Patch.nodes]
  | node c l x r hl hr =>
    have e : (if c = .red then 1 else 0 : ℕ) ≤ 1 := by split <;> omega
    simp only [Patch.holes, List.map_append, List.sum_append, Patch.tree, redNodes, Patch.nodes]
    omega

theorem bounded_red_charge {s t : Tree α} {w : ℕ} (h : BoundedPatch s t w) :
    w + 3 * redNodes t ≤ 34 + 3 * redNodes s := by
  cases h with
  | bounded z p q h _ qn hw =>
    have e := (h.map redNodes).sum_eq
    have hp := p.redBounds
    have hq := q.redBounds
    have hz := red_context z p.tree q.tree
    omega

/-- Insertion alone allows every case-1 recoloring to pay for itself,
even when the recolored grandparent has no red parent. -/
inductive InsertCascade : Tree α → Tree α → ℕ → Prop where
  | nil (s) : InsertCascade s s 0
  | step (z : Context α) (t : Tree α) {u : Tree α} {w : ℕ} :
      InsertCaseOne t → InsertCascade (z.fill (recolorIns t)) u w →
      InsertCascade (z.fill t) u (3+w)

theorem insert_cascade_charge {s t : Tree α} {w : ℕ} (h : InsertCascade s t w) :
    w + 3 * redNodes t ≤ 3 * redNodes s := by
  induction h with
  | nil => simp
  | step z t ht _ ih =>
    have e := red_ins_case_one ht
    have ez := red_context z t (recolorIns t)
    omega

inductive InsertUpdate : Tree α → Tree α → ℕ → Prop where
  | rebuild {s a b c t : Tree α} {w x y z : ℕ} :
      BoundedPatch s a w → InsertCascade a b x → BoundedPatch b c y → BoundedPatch c t z →
      InsertUpdate s t (w+x+y+z)

theorem insert_update_charge {s t : Tree α} {w : ℕ} (h : InsertUpdate s t w) :
    w + 3 * redNodes t ≤ 102 + 3 * redNodes s := by
  cases h with
  | rebuild ha hb hc hd =>
    have a := bounded_red_charge ha
    have b := insert_cascade_charge hb
    have c := bounded_red_charge hc
    have d := bounded_red_charge hd
    omega

inductive InsertRun : Tree α → Tree α → ℕ → ℕ → Prop where
  | nil (s) : InsertRun s s 0 0
  | step {s t u : Tree α} {m c w : ℕ} :
      InsertUpdate s t c → InsertRun t u m w → InsertRun s u (m+1) (c+w)

theorem insert_run_charge {s t : Tree α} {m w : ℕ} (h : InsertRun s t m w) :
    w + 3 * redNodes t ≤ 102*m + 3 * redNodes s := by
  induction h with
  | nil => simp
  | step h _ ih => have e := insert_update_charge h; omega

theorem linear_insert_restructuring {t : Tree α} {m w : ℕ}
    (h : InsertRun .empty t m w) : w ≤ 102*m := by
  have e := insert_run_charge h
  simp only [redNodes, Nat.mul_zero, Nat.add_zero] at e
  omega

/-- The deletion witness has a black node at every non-sentinel position
and keys increasing in inorder. -/
def deletionWitness (s k : ℕ) : Tree ℕ := label s (allBlack () k)

theorem deletion_witness_valid (s k : ℕ) :
    Valid (deletionWitness s k) ∧ size (deletionWitness s k) + 1 = 2^k :=
  ⟨label_valid (allBlack_balanced () k) (allBlack_color () k) s,
    by simpa [deletionWitness] using allBlack_size () k⟩

@[simp] theorem deletion_witness_color (s k : ℕ) :
    color (deletionWitness s k) = .black := by simp [deletionWitness]

theorem deletion_witness_succ (s k : ℕ) :
    deletionWitness s (k+1) =
      .node .black (deletionWitness s k) (s + size (allBlack () k))
        (deletionWitness (s + size (allBlack () k) + 1) k) := rfl

/-- Deleting the minimum yields a deficit at every ancestor on the search
path. The counted red nodes are exactly the sibling roots turned red by
that many one-recolor, zero-rotation calls to deletion Case 2. -/
theorem deletion_witness_run (s k : ℕ) :
    let u := Delete.run s (deletionWitness s (k+1))
    u.residual.deficit = true ∧ color u.residual.tree = .black ∧
      u.residual.rotations = 0 ∧ redNodes u.residual.tree = k ∧ u.visits = k+1 := by
  have noRed (a j : ℕ) : redNodes (deletionWitness a j) = 0 := by
    induction j generalizing a with
    | zero => rfl
    | succ j ih => rw [deletion_witness_succ]; simp [redNodes, ih]
  induction k with
  | zero => simp [deletionWitness, allBlack, label, size, Delete.run, Delete.cut, color, redNodes]
  | succ k ih =>
    dsimp only at ih ⊢
    rw [deletion_witness_succ, Delete.run.eq_def]
    have hn : 0 < size (allBlack () (k+1)) := by
      change 0 < size (.node .black (allBlack () k) () (allBlack () k))
      simp [size]
    have hl : s < s + size (allBlack () (k+1)) := by omega
    simp only [if_pos hl, Delete.liftL, ih.1, Bool.true_eq]
    rw [deletion_witness_succ (s + size (allBlack () (k+1)) + 1) k]
    rw [del_case_two_actual_left _ _ _ _ _ (deletion_witness_color _ _) (deletion_witness_color _ _)]
    simp [color, redNodes, noRed, ih.2.2.2.1, ih.2.2.2.2, Nat.add_comm]

/-- Alternating levels realize repeated red-uncle repairs when a new
largest key is inserted. -/
def insertionWitness (s k : ℕ) : Tree ℕ := label s (alternating () k)

theorem insertion_witness_valid (s k : ℕ) :
    Valid (insertionWitness s k) ∧ size (insertionWitness s k) + 1 = 4^k :=
  ⟨label_valid (alternating_balanced () k) (alternating_color () k) s,
    by simpa [insertionWitness] using alternating_size () k⟩

set_option maxHeartbeats 600000 in
/-- Each of the k black ancestors performs one red-uncle repair. Before
blackening the root, insertion has created one red node and those k
repairs have each removed one net red node. -/
theorem insertion_witness_run (s k v : ℕ) (hv : s + size (alternating () k) ≤ v) :
    let t := insertionWitness s k
    let u := Insertion.raw v t
    color u.tree = .red ∧ u.rotations = 0 ∧ u.visits = 2*k ∧
      redNodes u.tree + k = redNodes t + 1 := by
  induction k generalizing s with
  | zero => simp [insertionWitness, alternating, label, Insertion.raw, color, redNodes]
  | succ k ih =>
    let j := size (alternating () k)
    let offset := s + (j+j+1) + 1
    let z := Insertion.raw v (insertionWitness (offset+j+1) k)
    have hsize : size (alternating () (k+1)) = (j+j+1)+(j+j+1)+1 := rfl
    rw [hsize] at hv
    have h1 : ¬v < s + (j+j+1) := by omega
    have h2 : ¬v < offset + j := by dsimp [offset]; omega
    have h3 : offset+j+1 + size (alternating () k) ≤ v := by
      change offset+j+1+j ≤ v
      dsimp [offset]; omega
    have hz : color z.tree = .red ∧ z.rotations = 0 ∧ z.visits = 2*k ∧
      redNodes z.tree + k = redNodes (insertionWitness (offset+j+1) k) + 1 := ih _ h3
    obtain ⟨a,key,b,ea⟩ : ∃ a key b, z.tree = .node .red a key b := by
      have hh := hz.1
      cases ht : z.tree with
      | empty => simp [ht, color] at hh
      | node c a key b =>
        have hc : c = .red := by simpa [ht, color] using hh
        exact ⟨a,key,b,by simp [hc]⟩
    change color (Insertion.raw v (insertionWitness s (k+1))).tree = .red ∧
      (Insertion.raw v (insertionWitness s (k+1))).rotations = 0 ∧
      (Insertion.raw v (insertionWitness s (k+1))).visits = 2*(k+1) ∧
      redNodes (Insertion.raw v (insertionWitness s (k+1))).tree + (k+1) =
        redNodes (insertionWitness s (k+1)) + 1
    simp only [offset, j] at h1 h2
    simp only [z, offset, j, insertionWitness] at ea hz
    simp only [insertionWitness, alternating, label, size]
    rw [Insertion.raw.eq_def]
    simp only [h1, if_false, if_true]
    rw [Insertion.raw.eq_def]
    simp only [h2, reduceCtorEq, if_false, if_true,
      Insertion.Result.tree, Insertion.Result.rotations, Insertion.Result.visits]
    rw [ea]
    simp only [Insertion.repairRight, Insertion.rightOuter, color.eq_2, redNodes,
      reduceCtorEq, if_false, if_true, hz.2.1, hz.2.2.1]
    simp only [ea, redNodes, if_true] at hz
    have er := hz.2.2.2
    refine ⟨trivial,trivial, by omega, ?_⟩
    omega

end CLRS.Amortized.Restructuring
