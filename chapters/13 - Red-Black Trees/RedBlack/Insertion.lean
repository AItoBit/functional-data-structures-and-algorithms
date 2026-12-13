import RedBlack.Core

namespace CLRS.RedBlack.Insertion

variable {α : Type*}

def setBlack : Tree α → Tree α
  | .empty => .empty
  | .node _ l x r => .node .black l x r

/-- Cases 1 and 3 when the insertion is to the left of the parent. -/
def leftOuter (a : Tree α) (u : α) (b : Tree α) (v : α) (c : Tree α)
    (w : α) : Tree α → Tree α × ℕ
  | .node .red d z e =>
    (.node .red (.node .black (.node .red a u b) v c) w (.node .black d z e), 0)
  | r => (.node .black (.node .red a u b) v (.node .red c w r), 1)

/-- Case 1 or the two successive rotations of cases 2 and 3. -/
def leftInner (a : Tree α) (u : α) (b : Tree α) (v : α) (c : Tree α)
    (w : α) : Tree α → Tree α × ℕ
  | .node .red d z e =>
    (.node .red (.node .black a u (.node .red b v c)) w (.node .black d z e), 0)
  | r => (.node .black (.node .red a u b) v (.node .red c w r), 2)

def rightOuter (w : α) (c : Tree α) (v : α) (b : Tree α) (u : α)
    (a : Tree α) : Tree α → Tree α × ℕ
  | .node .red e z d =>
    (.node .red (.node .black e z d) w (.node .black c v (.node .red b u a)), 0)
  | l => (.node .black (.node .red l w c) v (.node .red b u a), 1)

def rightInner (w : α) (c : Tree α) (v : α) (b : Tree α) (u : α)
    (a : Tree α) : Tree α → Tree α × ℕ
  | .node .red e z d =>
    (.node .red (.node .black e z d) w (.node .black (.node .red c v b) u a), 0)
  | l => (.node .black (.node .red l w c) v (.node .red b u a), 2)

def repairLeft : Tree α → α → Tree α → Tree α × ℕ
  | .node .red (.node .red a u b) v c, w, r => leftOuter a u b v c w r
  | .node .red a u (.node .red b v c), w, r => leftInner a u b v c w r
  | l, w, r => (.node .black l w r, 0)

def repairRight : Tree α → α → Tree α → Tree α × ℕ
  | l, w, .node .red c v (.node .red b u a) => rightOuter w c v b u a l
  | l, w, .node .red (.node .red c v b) u a => rightInner w c v b u a l
  | l, w, r => (.node .black l w r, 0)

structure Result (α : Type*) where
  tree : Tree α
  rotations : ℕ
  visits : ℕ

/-- Execute ordinary search-tree descent, then repair on the way back up.
The recursive context carries the ancestors, so stored parent pointers are
unnecessary. The recorded visits count the non-sentinel nodes descended into. -/
def raw [LT α] [DecidableLT α] (k : α) : Tree α → Result α
  | .empty => ⟨.node .red .empty k .empty, 0, 0⟩
  | .node c l x r =>
    if k < x then
      let z := raw k l
      let (t,d) := if c = .black then repairLeft z.tree x r else (.node c z.tree x r, 0)
      ⟨t, z.rotations+d, z.visits+1⟩
    else
      let z := raw k r
      let (t,d) := if c = .black then repairRight l x z.tree else (.node c l x z.tree, 0)
      ⟨t, z.rotations+d, z.visits+1⟩

def insert [LT α] [DecidableLT α] (k : α) (t : Tree α) : Tree α :=
  setBlack (raw k t).tree

/-- Black heights and all red rules hold, except possibly for exactly one
red child of a red root. Every subtree below that red root is balanced. -/
inductive Almost : Tree α → ℕ → Prop where
  | normal : Balanced t n → Almost t n
  | left : Balanced (.node .red a x b) n → Balanced c n → color c = .black →
      Almost (.node .red (.node .red a x b) y c) n
  | right : Balanced a n → color a = .black → Balanced (.node .red b y c) n →
      Almost (.node .red a x (.node .red b y c)) n

theorem red_iff_node {t : Tree α} : color t = .red ↔ ∃ l x r, t = .node .red l x r := by
  cases t with
  | empty => simp [color]
  | node c l x r => cases c <;> simp [color]

theorem paint (t : Tree α) : color (setBlack t) = .black := by cases t <;> rfl

theorem finish {t : Tree α} {n : ℕ} (h : Almost t n) : ∃ m, Balanced (setBlack t) m := by
  cases h with
  | normal h =>
    cases h with
    | empty => exact ⟨0, Balanced.empty⟩
    | red hl hr _ _ => exact ⟨_, Balanced.black hl hr⟩
    | black hl hr => exact ⟨_, Balanced.black hl hr⟩
  | left hl hr _ => exact ⟨_, Balanced.black hl hr⟩
  | right hl _ hr => exact ⟨_, Balanced.black hl hr⟩

theorem red_parent_left {l r : Tree α} {x : α} {n : ℕ}
    (hl : Balanced l n) (hr : Balanced r n) (cr : color r = .black) :
    Almost (.node .red l x r) n := by
  by_cases cl : color l = .black
  · exact .normal (.red hl hr cl cr)
  · have eq : color l = .red := by cases e : color l <;> simp_all
    obtain ⟨a,y,b,rfl⟩ := red_iff_node.mp eq
    exact .left hl hr cr

theorem red_parent_right {l r : Tree α} {x : α} {n : ℕ}
    (hl : Balanced l n) (hr : Balanced r n) (cl : color l = .black) :
    Almost (.node .red l x r) n := by
  by_cases cr : color r = .black
  · exact .normal (.red hl hr cl cr)
  · have eq : color r = .red := by cases e : color r <;> simp_all
    obtain ⟨a,y,b,rfl⟩ := red_iff_node.mp eq
    exact .right hl cl hr



theorem repairLeft_normal {l r : Tree α} {x : α} {n : ℕ} (h : Balanced l n) :
    repairLeft l x r = (.node .black l x r, 0) := by
  cases h with
  | empty => rfl
  | black _ _ => rfl
  | @red a _ b _ _ _ ca cb =>
    cases a with
    | empty =>
      cases b with
      | empty => rfl
      | node c l y r => cases c <;> first | rfl | simp [color] at cb
    | node c l y r =>
      have hc : c = .black := ca
      subst c
      cases b with
      | empty => rfl
      | node c l y r => cases c <;> first | rfl | simp [color] at cb

theorem repairRight_normal {l r : Tree α} {x : α} {n : ℕ} (h : Balanced r n) :
    repairRight l x r = (.node .black l x r, 0) := by
  cases h with
  | empty => rfl
  | black _ _ => rfl
  | @red a _ b _ _ _ ca cb =>
    cases a with
    | empty =>
      cases b with
      | empty => rfl
      | node c l y r => cases c <;> first | rfl | simp [color] at cb
    | node c l y r =>
      have hc : c = .black := ca
      subst c
      cases b with
      | empty => rfl
      | node c l y r => cases c <;> first | rfl | simp [color] at cb

private theorem leftOuter_spec {a b c r : Tree α} {u v w : α} {n : ℕ}
    (hu : Balanced (.node .red a u b) n) (hc : Balanced c n) (cc : color c = .black)
    (hr : Balanced r n) :
    let z := leftOuter a u b v c w r
    Balanced z.1 (n+1) ∧ z.2 ≤ 2 ∧ (0 < z.2 → color z.1 = .black) := by
  cases hr with
  | empty => exact ⟨.black hu (.red hc .empty cc rfl), by simp [leftOuter], fun _ => rfl⟩
  | red hd he _ _ => exact ⟨.red (.black hu hc) (.black hd he) rfl rfl, by simp [leftOuter], by simp [leftOuter]⟩
  | black hd he => exact ⟨.black hu (.red hc (.black hd he) cc rfl), by simp [leftOuter], fun _ => rfl⟩

private theorem leftInner_spec {a b c r : Tree α} {u v w : α} {n : ℕ}
    (ha : Balanced a n) (ca : color a = .black) (hv : Balanced (.node .red b v c) n)
    (hr : Balanced r n) :
    let z := leftInner a u b v c w r
    Balanced z.1 (n+1) ∧ z.2 ≤ 2 ∧ (0 < z.2 → color z.1 = .black) := by
  cases hv with
  | red hb hc cb cc =>
    cases hr with
    | empty => exact ⟨.black (.red ha hb ca cb) (.red hc .empty cc rfl), by simp [leftInner], fun _ => rfl⟩
    | red hd he _ _ => exact ⟨.red (.black ha (.red hb hc cb cc)) (.black hd he) rfl rfl, by simp [leftInner], by simp [leftInner]⟩
    | black hd he => exact ⟨.black (.red ha hb ca cb) (.red hc (.black hd he) cc rfl), by simp [leftInner], fun _ => rfl⟩

private theorem rightOuter_spec {a b c l : Tree α} {u v w : α} {n : ℕ}
    (hl : Balanced l n) (hc : Balanced c n) (cc : color c = .black)
    (hu : Balanced (.node .red b u a) n) :
    let z := rightOuter w c v b u a l
    Balanced z.1 (n+1) ∧ z.2 ≤ 2 ∧ (0 < z.2 → color z.1 = .black) := by
  cases hl with
  | empty => exact ⟨.black (.red .empty hc rfl cc) hu, by simp [rightOuter], fun _ => rfl⟩
  | red hd he _ _ => exact ⟨.red (.black hd he) (.black hc hu) rfl rfl, by simp [rightOuter], by simp [rightOuter]⟩
  | black hd he => exact ⟨.black (.red (.black hd he) hc rfl cc) hu, by simp [rightOuter], fun _ => rfl⟩

private theorem rightInner_spec {a b c l : Tree α} {u v w : α} {n : ℕ}
    (hl : Balanced l n) (hv : Balanced (.node .red c v b) n)
    (ha : Balanced a n) (ca : color a = .black) :
    let z := rightInner w c v b u a l
    Balanced z.1 (n+1) ∧ z.2 ≤ 2 ∧ (0 < z.2 → color z.1 = .black) := by
  cases hv with
  | red hc hb cc cb =>
    cases hl with
    | empty => exact ⟨.black (.red .empty hc rfl cc) (.red hb ha cb ca), by simp [rightInner], fun _ => rfl⟩
    | red hd he _ _ => exact ⟨.red (.black hd he) (.black (.red hc hb cc cb) ha) rfl rfl, by simp [rightInner], by simp [rightInner]⟩
    | black hd he => exact ⟨.black (.red (.black hd he) hc rfl cc) (.red hb ha cb ca), by simp [rightInner], fun _ => rfl⟩

theorem repairLeft_spec {l r : Tree α} {x : α} {n : ℕ} (hl : Almost l n) (hr : Balanced r n) :
    let p := repairLeft l x r
    Balanced p.1 (n+1) ∧ p.2 ≤ 2 ∧ (0 < p.2 → color p.1 = .black) := by
  cases hl with
  | normal hl => rw [repairLeft_normal hl]; exact ⟨.black hl hr, by simp, fun _ => rfl⟩
  | @left a u b _ c v hu hc cc => simpa only [repairLeft] using (leftOuter_spec (v:=v) (w:=x) hu hc cc hr)
  | @right a _ b v c u ha ca hv =>
    cases a with
    | empty => exact leftInner_spec ha ca hv hr
    | node e l y r' =>
      have he : e = .black := ca
      subst e
      exact leftInner_spec ha ca hv hr

theorem repairRight_spec {l r : Tree α} {x : α} {n : ℕ} (hl : Balanced l n) (hr : Almost r n) :
    let p := repairRight l x r
    Balanced p.1 (n+1) ∧ p.2 ≤ 2 ∧ (0 < p.2 → color p.1 = .black) := by
  cases hr with
  | normal hr => rw [repairRight_normal hr]; exact ⟨.black hl hr, by simp, fun _ => rfl⟩
  | @right c _ b u a v hc cc hu => simpa only [repairRight] using (rightOuter_spec (w:=x) (v:=v) hl hc cc hu)
  | @left c v b _ a u hv ha ca =>
    cases a with
    | empty => exact rightInner_spec hl hv ha ca
    | node e l' y r =>
      have he : e = .black := ca
      subst e
      exact rightInner_spec hl hv ha ca



structure Invariant (t : Tree α) (n : ℕ) (z : Result α) : Prop where
  almost : Almost z.tree n
  black_in : color t = .black → Balanced z.tree n
  at_most_two : z.rotations ≤ 2
  rotated : 0 < z.rotations → Balanced z.tree n
  black_rotated : color t = .black → 0 < z.rotations → color z.tree = .black

theorem red_left {l r : Tree α} {x : α} {n : ℕ} {z : Result α}
    (hr : Balanced r n) (cl : color l = .black) (cr : color r = .black)
    (ih : Invariant l n z) :
    Invariant (.node .red l x r) n ⟨.node .red z.tree x r, z.rotations + 0, z.visits+1⟩ := by
  refine ⟨red_parent_left (ih.black_in cl) hr cr, ?_, ih.at_most_two, ?_, ?_⟩
  · intro hn; cases hn
  · intro pos; exact .red (ih.black_in cl) hr (ih.black_rotated cl pos) cr
  · intro hn; cases hn

theorem red_right {l r : Tree α} {x : α} {n : ℕ} {z : Result α}
    (hl : Balanced l n) (cl : color l = .black) (cr : color r = .black)
    (ih : Invariant r n z) :
    Invariant (.node .red l x r) n ⟨.node .red l x z.tree, z.rotations + 0, z.visits+1⟩ := by
  refine ⟨red_parent_right hl (ih.black_in cr) cl, ?_, ih.at_most_two, ?_, ?_⟩
  · intro hn; cases hn
  · intro pos; exact .red hl (ih.black_in cr) cl (ih.black_rotated cr pos)
  · intro hn; cases hn

theorem black_left {l r : Tree α} {x : α} {n : ℕ} {z : Result α}
    (hr : Balanced r n) (ih : Invariant l n z) :
    let p := repairLeft z.tree x r
    Invariant (.node .black l x r) (n+1) ⟨p.1, z.rotations+p.2, z.visits+1⟩ := by
  by_cases zero : z.rotations = 0
  · obtain ⟨bal, bound, settled⟩ := repairLeft_spec ih.almost hr
    exact ⟨.normal bal, fun _ => bal, by simpa [zero] using bound, fun _ => bal,
      fun _ pos => settled (by simpa [zero] using pos)⟩
  · have done := ih.rotated (Nat.pos_of_ne_zero zero)
    rw [repairLeft_normal done]
    exact ⟨.normal (.black done hr), fun _ => .black done hr, ih.at_most_two,
      fun _ => .black done hr, fun _ _ => rfl⟩

theorem black_right {l r : Tree α} {x : α} {n : ℕ} {z : Result α}
    (hl : Balanced l n) (ih : Invariant r n z) :
    let p := repairRight l x z.tree
    Invariant (.node .black l x r) (n+1) ⟨p.1, z.rotations+p.2, z.visits+1⟩ := by
  by_cases zero : z.rotations = 0
  · obtain ⟨bal, bound, settled⟩ := repairRight_spec hl ih.almost
    exact ⟨.normal bal, fun _ => bal, by simpa [zero] using bound, fun _ => bal,
      fun _ pos => settled (by simpa [zero] using pos)⟩
  · have done := ih.rotated (Nat.pos_of_ne_zero zero)
    rw [repairRight_normal done]
    exact ⟨.normal (.black hl done), fun _ => .black hl done, ih.at_most_two,
      fun _ => .black hl done, fun _ _ => rfl⟩

private theorem raw_inv [LT α] [DecidableLT α] (k : α) {t : Tree α} {n : ℕ}
    (h : Balanced t n) : Invariant t n (raw k t) := by
  induction h with
  | empty =>
    have h : Balanced (.node .red .empty k .empty) 0 :=
      .red .empty .empty rfl rfl
    exact ⟨.normal h, fun _ => h, by simp [raw], fun _ => h, by simp [raw]⟩
  | @red l n r x bl br cl cr ihl ihr =>
    by_cases q : k < x
    · simpa only [raw, if_pos q, Color.noConfusion, if_false] using red_left br cl cr ihl
    · simpa only [raw, if_neg q, Color.noConfusion, if_false] using red_right bl cl cr ihr
  | @black l n r x bl br ihl ihr =>
    by_cases q : k < x
    · simpa only [raw, if_pos q, if_true] using black_left (x:=x) br ihl
    · simpa only [raw, if_neg q, if_true] using black_right (x:=x) bl ihr

theorem raw_almost [LT α] [DecidableLT α] (k : α) {t : Tree α} {n : ℕ}
    (h : Balanced t n) : Almost (raw k t).tree n := (raw_inv k h).almost

theorem at_most_two_rotations [LT α] [DecidableLT α] (k : α) {t : Tree α} {n : ℕ}
    (h : Balanced t n) : (raw k t).rotations ≤ 2 := (raw_inv k h).at_most_two

theorem insert_balanced [LT α] [DecidableLT α] (k : α) {t : Tree α} {n : ℕ}
    (h : Balanced t n) : ∃ m, Balanced (insert k t) m := finish (raw_almost k h)

theorem visit_bound [LT α] [DecidableLT α] (k : α) (t : Tree α) :
    (raw k t).visits ≤ height t := by
  induction t with
  | empty => simp [raw, height]
  | node c l x r ihl ihr =>
    have hl := le_max_left (height l) (height r)
    have hr := le_max_right (height l) (height r)
    by_cases q : k < x <;> simp only [raw, height, q, if_true, if_false] <;> omega

theorem inorder_repairLeft (l : Tree α) (x : α) (r : Tree α) :
    inorder (repairLeft l x r).1 = inorder l ++ x :: inorder r := by
  unfold repairLeft
  split
  · cases r with
    | empty => simp [leftOuter, inorder, List.append_assoc]
    | node c l x r => cases c <;> simp [leftOuter, inorder, List.append_assoc]
  · cases r with
    | empty => simp [leftInner, inorder, List.append_assoc]
    | node c l x r => cases c <;> simp [leftInner, inorder, List.append_assoc]
  · rfl

theorem inorder_repairRight (l : Tree α) (x : α) (r : Tree α) :
    inorder (repairRight l x r).1 = inorder l ++ x :: inorder r := by
  unfold repairRight
  split
  · cases l with
    | empty => simp [rightOuter, inorder, List.append_assoc]
    | node c l x r => cases c <;> simp [rightOuter, inorder, List.append_assoc]
  · cases l with
    | empty => simp [rightInner, inorder, List.append_assoc]
    | node c l x r => cases c <;> simp [rightInner, inorder, List.append_assoc]
  · rfl

theorem inorder_setBlack (t : Tree α) : inorder (setBlack t) = inorder t := by cases t <;> rfl

theorem raw_perm [LT α] [DecidableLT α] (k : α) (t : Tree α) :
    (inorder (raw k t).tree).Perm (k :: inorder t) := by
  induction t with
  | empty => rfl
  | node c l x r ihl ihr =>
    cases c <;> by_cases q : k < x
    · simpa [raw, q, color, inorder] using ihl.append_right (x :: inorder r)
    · simp [raw, q, inorder]
      apply ((ihr.cons x).append_left (inorder l)).trans
      simpa only [List.append_assoc, List.singleton_append] using
        (List.perm_middle (a:=k) (l₁:=inorder l ++ [x]) (l₂:=inorder r))
    · simpa [raw, q, inorder, inorder_repairLeft] using ihl.append_right (x :: inorder r)
    · simp [raw, q, inorder, inorder_repairRight]
      apply ((ihr.cons x).append_left (inorder l)).trans
      simpa only [List.append_assoc, List.singleton_append] using
        (List.perm_middle (a:=k) (l₁:=inorder l ++ [x]) (l₂:=inorder r))



private theorem split_order [LinearOrder α] {l r : List α} {x : α}
    (h : (l ++ x :: r).Pairwise (· < ·)) :
    l.Pairwise (· < ·) ∧ r.Pairwise (· < ·) ∧ (∀ y ∈ l, y < x) ∧ (∀ y ∈ r, x < y) := by
  obtain ⟨hl, hr, cross⟩ := List.pairwise_append.mp h
  obtain ⟨hxr, hr⟩ := List.pairwise_cons.mp hr
  exact ⟨hl, hr, fun y hy => cross y hy x (by simp), hxr⟩

private theorem join_order [LinearOrder α] {l r : List α} {x : α}
    (hl : l.Pairwise (· < ·)) (hr : r.Pairwise (· < ·))
    (hxl : ∀ y ∈ l, y < x) (hxr : ∀ y ∈ r, x < y) :
    (l ++ x :: r).Pairwise (· < ·) := by
  refine List.pairwise_append.mpr ⟨hl, List.pairwise_cons.mpr ⟨hxr,hr⟩, ?_⟩
  intro y hy z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact hxl y hy
  · exact (hxl y hy).trans (hxr z hz)

theorem raw_ordered [LinearOrder α] (k : α) (t : Tree α)
    (ht : (inorder t).Pairwise (· < ·)) (fresh : k ∉ inorder t) :
    (inorder (raw k t).tree).Pairwise (· < ·) := by
  induction t with
  | empty => simp [raw, inorder]
  | node c l x r ihl ihr =>
    simp only [inorder, List.mem_append, List.mem_cons, not_or] at fresh
    obtain ⟨fl, fk, fr⟩ := fresh
    obtain ⟨pl, pr, hl, hr⟩ := split_order ht
    by_cases q : k < x
    · have hnew : ∀ y ∈ inorder (raw k l).tree, y < x := by
        intro y hy
        rcases List.mem_cons.mp ((raw_perm k l).mem_iff.mp hy) with rfl | old
        · exact q
        · exact hl y old
      have h := join_order (ihl pl fl) pr hnew hr
      cases c <;> simpa [raw, q, inorder, inorder_repairLeft] using h
    · have hnew : ∀ y ∈ inorder (raw k r).tree, x < y := by
        intro y hy
        rcases List.mem_cons.mp ((raw_perm k r).mem_iff.mp hy) with rfl | old
        · exact lt_of_le_of_ne (le_of_not_gt q) (Ne.symm fk)
        · exact hr y old
      have h := join_order pl (ihr pr fr) hl hnew
      cases c <;> simpa [raw, q, inorder, inorder_repairRight] using h

theorem insert_perm [LT α] [DecidableLT α] (k : α) (t : Tree α) :
    (inorder (insert k t)).Perm (k :: inorder t) := by
  simpa only [insert, inorder_setBlack] using raw_perm k t

theorem insert_valid [LinearOrder α] (k : α) (t : Tree α)
    (h : Valid t) (fresh : k ∉ inorder t) :
    Valid (insert k t) := by
  obtain ⟨ht, _, n, hb⟩ := h
  exact ⟨by simpa only [insert, inorder_setBlack] using raw_ordered k t ht fresh,
    paint _, insert_balanced k hb⟩

theorem visits_logarithmic [LinearOrder α] (k : α) (t : Tree α) (h : Valid t) :
    (raw k t).visits ≤ 2 * Nat.log 2 (size t + 1) :=
  (visit_bound k t).trans (height_bound h)

end CLRS.RedBlack.Insertion
