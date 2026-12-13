import RedBlack.Properties

namespace CLRS.RedBlack

def label (start : ℕ) : Tree α → Tree ℕ
  | .empty => .empty
  | .node c l _ r => .node c (label start l) (start + size l) (label (start + size l + 1) r)

@[simp] theorem label_color (s : ℕ) (t : Tree α) : color (label s t) = color t := by
  cases t <;> rfl

@[simp] theorem label_size (s : ℕ) (t : Tree α) : size (label s t) = size t := by
  induction t generalizing s with
  | empty => rfl
  | node c l x r il ir => simp [label, size, il, ir]

@[simp] theorem label_red (s : ℕ) (t : Tree α) : redCount (label s t) = redCount t := by
  induction t generalizing s with
  | empty => rfl
  | node c l x r il ir => simp [label, redCount, il, ir]

@[simp] theorem label_black (s : ℕ) (t : Tree α) : blackCount (label s t) = blackCount t := by
  induction t generalizing s with
  | empty => rfl
  | node c l x r il ir => simp [label, blackCount, il, ir]

theorem label_balanced {t : Tree α} {k : ℕ} (h : Balanced t k) (s : ℕ) :
    Balanced (label s t) k := by
  induction h generalizing s with
  | empty => exact .empty
  | red hl hr lc rc il ir => exact .red (il _) (ir _) (by simpa using lc) (by simpa using rc)
  | black hl hr il ir => exact .black (il _) (ir _)

theorem label_inorder (s : ℕ) (t : Tree α) : inorder (label s t) = List.range' s (size t) := by
  induction t generalizing s with
  | empty => rfl
  | node c l x r il ir =>
    simp only [inorder, label, size, il, ir]
    rw [show size l + size r + 1 = size l + (size r + 1) by omega]
    change List.range' s (size l) ++ List.range' (s + size l) (size r + 1) = _
    exact List.range'_append_1

theorem label_valid {t : Tree α} {k : ℕ} (h : Balanced t k) (hb : color t = .black) (s : ℕ) :
    Valid (label s t) :=
  ⟨by rw [label_inorder]; exact List.pairwise_lt_range', by simpa using hb,
    k, label_balanced h s⟩

theorem extremes (k : ℕ) :
    ∃ a b : Tree ℕ, Valid a ∧ Valid b ∧ Balanced a k ∧ Balanced b k ∧
      size a + 1 = 2^k ∧ size b + 1 = 4^k ∧ redCount a = 0 ∧ redCount b = 2 * blackCount b := by
  let a := allBlack () k
  let b := alternating () k
  refine ⟨label 1 a, label 1 b, label_valid (allBlack_balanced () k) (allBlack_color () k) 1,
    label_valid (alternating_balanced () k) (alternating_color () k) 1,
    label_balanced (allBlack_balanced () k) 1, label_balanced (alternating_balanced () k) 1, ?_⟩
  simp [a, b, allBlack_size, alternating_size, allBlack_red, alternating_red]

def levels : List Color → Tree Unit
  | [] => .empty
  | c :: cs => .node c (levels cs) () (levels cs)

def example2 := label 1 (levels [.black,.red,.black,.red])
def example3 := label 1 (levels [.black,.black,.black,.red])
def example4 := label 1 (levels [.black,.black,.black,.black])

theorem example_levels :
    Balanced example2 2 ∧ Balanced example3 3 ∧ Balanced example4 4 := by
  refine ⟨label_balanced ?_ 1, label_balanced ?_ 1, label_balanced ?_ 1⟩ <;>
    repeat first | apply Balanced.black | apply Balanced.red | apply Balanced.empty | rfl

theorem example_keys :
    inorder example2 = List.range' 1 15 ∧ inorder example3 = List.range' 1 15 ∧
    inorder example4 = List.range' 1 15 := by decide

private def B (l : Tree ℕ) (x : ℕ) (r : Tree ℕ) := Tree.node .black l x r
private def R (l : Tree ℕ) (x : ℕ) (r : Tree ℕ) := Tree.node .red l x r

def figureLeft : Tree ℕ :=
  R (B (R (B (R .empty 3 .empty) 7 .empty) 10 (B .empty 12 .empty)) 14
      (B (R .empty 15 .empty) 16 .empty)) 17
    (B (B .empty 19 (R .empty 20 .empty)) 21 (B .empty 23 .empty))

def figure (new : Tree ℕ := .empty) : Tree ℕ :=
  B figureLeft 26 (B (R (B .empty 28 .empty) 30
    (B (R .empty 35 new) 38 (R .empty 39 .empty))) 41 (B .empty 47 .empty))

theorem figure_balanced : Balanced (figure .empty) 3 := by
  unfold figure figureLeft B R
  repeat first | apply Balanced.black | apply Balanced.red | apply Balanced.empty | rfl

theorem figure_order : (inorder (figure .empty)).Pairwise (· < ·) := by decide

theorem figure_insert_raw_invalid (c : Color) (n : ℕ) :
    ¬ Balanced (figure (.node c .empty 36 .empty)) n := by
  intro h
  unfold figure B R at h
  cases h with | black _ h =>
    cases h with | black h _ =>
      cases h with | red _ h _ _ =>
        cases h with | black h _ =>
          cases h with | red hl hr _ hc =>
            cases c with
            | red => contradiction
            | black =>
              cases hl
              cases hr

/-- Absorption erases red nodes as vertices. A black vertex keeps two, three,
or four children and all leaves are on the same resulting level. -/
inductive Multi where
  | leaf
  | two (a b : Multi)
  | three (a b c : Multi)
  | four (a b c d : Multi)

inductive Level : Multi → ℕ → Prop where
  | leaf : Level .leaf 0
  | two : Level a k → Level b k → Level (.two a b) (k+1)
  | three : Level a k → Level b k → Level c k → Level (.three a b c) (k+1)
  | four : Level a k → Level b k → Level c k → Level d k → Level (.four a b c d) (k+1)

inductive Absorbed : Tree α → List Multi → Prop where
  | empty : Absorbed .empty [.leaf]
  | red : Absorbed l [a] → Absorbed r [b] → Absorbed (.node .red l x r) [a,b]
  | two : Absorbed l [a] → Absorbed r [b] → Absorbed (.node .black l x r) [.two a b]
  | threeL : Absorbed l [a,b] → Absorbed r [c] → Absorbed (.node .black l x r) [.three a b c]
  | threeR : Absorbed l [a] → Absorbed r [b,c] → Absorbed (.node .black l x r) [.three a b c]
  | four : Absorbed l [a,b] → Absorbed r [c,d] → Absorbed (.node .black l x r) [.four a b c d]

def Shape (t : Tree α) (k : ℕ) : Prop :=
  if color t = .black then ∃ a, Absorbed t [a] ∧ Level a k
  else ∃ a b, Absorbed t [a,b] ∧ Level a k ∧ Level b k

theorem absorption {t : Tree α} {k : ℕ} (h : Balanced t k) : Shape t k := by
  induction h with
  | empty => exact ⟨_, .empty, .leaf⟩
  | red _ _ lc rc il ir =>
    simp only [Shape, lc, rc, if_true] at il ir
    obtain ⟨a, ha, la⟩ := il
    obtain ⟨b, hb, lb⟩ := ir
    exact ⟨a, b, .red ha hb, la, lb⟩
  | black _ _ il ir =>
    simp only [Shape] at *
    split at il <;> split at ir
    · obtain ⟨a, ha, la⟩ := il; obtain ⟨b, hb, lb⟩ := ir
      exact ⟨_, .two ha hb, .two la lb⟩
    · obtain ⟨a, ha, la⟩ := il; obtain ⟨b, c, hb, lb, lc⟩ := ir
      exact ⟨_, .threeR ha hb, .three la lb lc⟩
    · obtain ⟨a, b, ha, la, lb⟩ := il; obtain ⟨c, hc, lc⟩ := ir
      exact ⟨_, .threeL ha hc, .three la lb lc⟩
    · obtain ⟨a, b, ha, la, lb⟩ := il; obtain ⟨c, d, hc, lc, ld⟩ := ir
      exact ⟨_, .four ha hc, .four la lb lc ld⟩

end CLRS.RedBlack
