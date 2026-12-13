import RedBlack.Insertion
import Mathlib.Data.List.Induction

namespace CLRS.RedBlack.Insertion

variable {α : Type*}

theorem fresh_red_leaf (x : α) : Balanced (.node .red .empty x .empty) 0 :=
  .red .empty .empty rfl rfl

theorem black_leaf_changes_height {s : Tree α} (old : Balanced s 0) (c : Color) (x y : α) :
    ¬ ∃ n, Balanced (.node c (.node .black .empty x .empty) y s) n := by
  rintro ⟨_, h⟩
  have hh : ∃ n, Balanced (.node .black .empty x .empty) n ∧ Balanced s n := by
    cases h with
    | red l r _ _ => exact ⟨_, l, r⟩
    | black l r => exact ⟨_, l, r⟩
  obtain ⟨n, xblack, other⟩ := hh
  have eq := balanced_unique xblack (.black .empty .empty)
  have := balanced_unique other old
  omega

def build [LT α] [DecidableLT α] (keys : List α) : Tree α :=
  keys.foldl (fun t k => insert k t) .empty

private def B (l : Tree Nat) (k : Nat) (r : Tree Nat) : Tree Nat := .node .black l k r
private def R (l : Tree Nat) (k : Nat) (r : Tree Nat) : Tree Nat := .node .red l k r

theorem exercise_trace :
    [build [41], build [41,38], build [41,38,31], build [41,38,31,12],
      build [41,38,31,12,19], build [41,38,31,12,19,8]] =
    [B .empty 41 .empty,
     B (R .empty 38 .empty) 41 .empty,
     B (R .empty 31 .empty) 38 (R .empty 41 .empty),
     B (B (R .empty 12 .empty) 31 .empty) 38 (B .empty 41 .empty),
     B (B (R .empty 12 .empty) 19 (R .empty 31 .empty)) 38 (B .empty 41 .empty),
     B (R (B (R .empty 8 .empty) 12 .empty) 19 (B .empty 31 .empty)) 38 (B .empty 41 .empty)] := rfl

/-- Ignoring red adjacency, this index certifies equal black counts on all
root-to-sentinel paths. It counts black internal nodes including the root. -/
inductive UniformBlack : Tree α → ℕ → Prop where
  | empty : UniformBlack .empty 0
  | red : UniformBlack l n → UniformBlack r n → UniformBlack (.node .red l x r) n
  | black : UniformBlack l n → UniformBlack r n → UniformBlack (.node .black l x r) (n+1)

theorem balanced_uniform {t : Tree α} {n : ℕ} (h : Balanced t n) : UniformBlack t n := by
  induction h with
  | empty => exact .empty
  | red _ _ _ _ l r => exact .red l r
  | black _ _ l r => exact .black l r

theorem almost_uniform {t : Tree α} {n : ℕ} (h : Almost t n) : UniformBlack t n := by
  cases h with
  | normal h => exact balanced_uniform h
  | left l r _ => exact .red (balanced_uniform l) (balanced_uniform r)
  | right l _ r => exact .red (balanced_uniform l) (balanced_uniform r)

theorem right_cases_preserve_black_height {l r : Tree α} {x : α} {n : ℕ}
    (lbal : Balanced l n) (rNear : Almost r n) :
    UniformBlack (.node .black l x r) (n+1) ∧
    UniformBlack (repairRight l x r).1 (n+1) :=
  ⟨.black (balanced_uniform lbal) (almost_uniform rNear),
    balanced_uniform (repairRight_spec lbal rNear).1⟩

theorem left_cases_preserve_black_height {l r : Tree α} {x : α} {n : ℕ}
    (lNear : Almost l n) (rbal : Balanced r n) :
    UniformBlack (.node .black l x r) (n+1) ∧
    UniformBlack (repairLeft l x r).1 (n+1) :=
  ⟨.black (almost_uniform lNear) (balanced_uniform rbal),
    balanced_uniform (repairLeft_spec lNear rbal).1⟩

theorem sentinel_is_black : color (Tree.empty : Tree α) = .black := rfl

theorem setBlack_sentinel : setBlack (Tree.empty : Tree α) = .empty := rfl

def HasRed : Tree α → Prop
  | .empty => False
  | .node c l _ r => c = .red ∨ HasRed l ∨ HasRed r

def RedBelow : Tree α → Prop
  | .empty => False
  | .node _ l _ r => HasRed l ∨ HasRed r

theorem red_below_has_red {t : Tree α} (h : RedBelow t) : HasRed t := by
  cases t with
  | empty => exact h
  | node c l x r => exact Or.inr h

theorem red_below_paint (t : Tree α) : RedBelow (setBlack t) ↔ RedBelow t := by
  cases t <;> rfl

theorem repairLeft_red_below {l r : Tree α} (k : α) (h : HasRed l) :
    RedBelow (repairLeft l k r).1 := by
  unfold repairLeft
  split
  · cases r with
    | empty => simp [leftOuter, RedBelow, HasRed]
    | node c l x r => cases c <;> simp [leftOuter, RedBelow, HasRed]
  · cases r with
    | empty => simp [leftInner, RedBelow, HasRed]
    | node c l x r => cases c <;> simp [leftInner, RedBelow, HasRed]
  · exact Or.inl h

theorem repairRight_red_below {l r : Tree α} (k : α) (h : HasRed r) :
    RedBelow (repairRight l k r).1 := by
  unfold repairRight
  split
  · cases l with
    | empty => simp [rightOuter, RedBelow, HasRed]
    | node c l x r => cases c <;> simp [rightOuter, RedBelow, HasRed]
  · cases l with
    | empty => simp [rightInner, RedBelow, HasRed]
    | node c l x r => cases c <;> simp [rightInner, RedBelow, HasRed]
  · exact Or.inr h

theorem nonempty_raw_has_red [LT α] [DecidableLT α] (k : α) (t : Tree α) :
    HasRed (raw k t).tree ∧ (t ≠ .empty → RedBelow (raw k t).tree) := by
  induction t with
  | empty => simp [raw, HasRed, RedBelow]
  | node c l x r ihl ihr =>
    have below : RedBelow (raw k (.node c l x r)).tree := by
      cases c <;> by_cases q : k < x
      · simpa [raw, q, RedBelow] using (Or.inl ihl.1 : HasRed (raw k l).tree ∨ HasRed r)
      · simpa [raw, q, RedBelow] using (Or.inr ihr.1 : HasRed l ∨ HasRed (raw k r).tree)
      · simpa [raw, q] using repairLeft_red_below (r:=r) x ihl.1
      · simpa [raw, q] using repairRight_red_below (l:=l) x ihr.1
    exact ⟨red_below_has_red below, fun _ => below⟩

theorem insertion_leaves_red_below [LT α] [DecidableLT α] (k : α) {t : Tree α}
    (nonempty : t ≠ .empty) : RedBelow (insert k t) :=
  (red_below_paint _).2 ((nonempty_raw_has_red k t).2 nonempty)

theorem build_size [LT α] [DecidableLT α] (keys : List α) : size (build keys) = keys.length := by
  have step (xs : List α) (t : Tree α) :
      size (xs.foldl (fun t k => insert k t) t) = xs.length + size t := by
    induction xs generalizing t with
    | nil => simp
    | cons k ks ih =>
      have h := (insert_perm k t).length_eq
      simp only [size_inorder, List.length_cons] at h
      rw [List.foldl_cons, ih, h, List.length_cons]
      omega
  simpa [build, size] using step keys (.empty : Tree α)

theorem built_tree_has_red [LT α] [DecidableLT α] (keys : List α) (h : 1 < keys.length) :
    RedBelow (build keys) := by
  induction keys using List.reverseRecOn with
  | nil => simp at h
  | append_singleton before k =>
    have nz : build before ≠ .empty := by
      intro he
      have count := build_size before
      rw [he] at count
      simp [size, count.symm] at h
    simpa [build, List.foldl_append] using insertion_leaves_red_below k nz

end CLRS.RedBlack.Insertion
