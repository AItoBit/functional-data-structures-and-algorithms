import Augment.OrderStatistics

namespace CLRS.Augment.OrderStatistics

open CLRS.RedBlack (Color)
variable {α : Type*}

/-- Immutable parent links are represented by a nearest-ancestor-first list.
Each frame records the parent, the direction out of it and its other child. -/
inductive Parent (α : Type*) where
  | left (c : Color) (key : α) (right : OTree α) (cached : ℕ)
  | right (c : Color) (left : OTree α) (key : α) (cached : ℕ)

def attach : Parent α → OTree α → OTree α
  | .left c x r n, t => .node c t x r n
  | .right c l x n, t => .node c l x t n

def plug : List (Parent α) → OTree α → OTree α
  | [], t => t
  | p :: ps, t => plug ps (attach p t)

def skipped : Parent α → ℕ
  | .left .. => 0
  | .right _ l _ _ => cachedSize l + 1

def relevantSound : Parent α → Prop
  | .left .. => True
  | .right _ l _ _ => Sound l

def parentKey : Parent α → α
  | .left _ x _ _ => x
  | .right _ _ x _ => x

def parentsSound (ps : List (Parent α)) : Prop := ∀ p ∈ ps, relevantSound p

def ascend : List (Parent α) → ℕ → ℕ
  | [], i => i
  | p :: ps, i => ascend ps (skipped p + i)

theorem ascend_add (ps : List (Parent α)) (i j : ℕ) :
    ascend ps (i+j) = ascend ps i + j := by
  induction ps generalizing i with
  | nil => rfl
  | cons p ps ih => simpa [ascend, Nat.add_assoc] using ih (skipped p+i)

theorem ascend_offset (ps : List (Parent α)) (i : ℕ) :
    ascend ps i = ascend ps 0 + i := by
  simpa using ascend_add ps 0 i

theorem attach_get (p : Parent α) (t : OTree α) (hp : relevantSound p)
    {i : ℕ} {a : α} (e : (contents t)[i]? = some a) :
    (contents (attach p t))[skipped p + i]? = some a := by
  cases p with
  | left c x r n =>
    simpa [attach, skipped, List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1] using e
  | right c l x n =>
    simp only [attach, skipped, contents_node, size_length l hp]
    rw [List.getElem?_append_right (by omega)]
    rw [show (contents l).length + 1 + i - (contents l).length = i+1 by omega]
    exact e

theorem ascend_correct (ps : List (Parent α)) (t : OTree α) (hp : parentsSound ps)
    {i : ℕ} {a : α} (e : (contents t)[i]? = some a) :
    (contents (plug ps t))[ascend ps i]? = some a := by
  induction ps generalizing t i with
  | nil => exact e
  | cons p ps ih =>
    exact ih (attach p t) (fun f hf => hp f (List.mem_cons_of_mem _ hf))
      (attach_get p t (hp p List.mem_cons_self) e)

theorem attach_depth (p : Parent α) (t : OTree α) :
    depth t + 1 ≤ depth (attach p t) := by
  cases p with
  | left c x r n => exact Nat.succ_le_succ (le_max_left ..)
  | right c l x n => exact Nat.succ_le_succ (le_max_right ..)

theorem parentDepth (ps : List (Parent α)) (t : OTree α) :
    ps.length + depth t ≤ depth (plug ps t) := by
  induction ps generalizing t with
  | nil => simp [plug]
  | cons p ps ih =>
    have a := attach_depth p t
    have b := ih (attach p t)
    simp only [List.length_cons, plug]
    omega

structure Cursor (α : Type*) where
  focus : OTree α
  ancestors : List (Parent α)

def Cursor.root (c : Cursor α) : OTree α := plug c.ancestors c.focus

def Cursor.rank0 (c : Cursor α) : ℕ :=
  match c.focus with
  | .empty => 0
  | .node _ l _ _ _ => ascend c.ancestors (cachedSize l)

/-- Rank uses one-based indexing, and visits the focus and its ancestors. -/
def Cursor.osRank (c : Cursor α) : ℕ × ℕ := (c.rank0+1, c.ancestors.length+1)

theorem cursor_rank (ps : List (Parent α)) (c : Color) (l : OTree α) (x : α)
    (r : OTree α) (n : ℕ) (hl : Sound l) (hp : parentsSound ps) :
    (contents (Cursor.root ⟨.node c l x r n, ps⟩))[
      (Cursor.osRank ⟨.node c l x r n, ps⟩).1 - 1]? = some x := by
  simp only [Cursor.root, Cursor.osRank, Cursor.rank0, Nat.add_sub_cancel]
  apply ascend_correct ps _ hp
  rw [contents_node, size_length l hl, List.getElem?_append_right (le_refl _), Nat.sub_self]
  rfl

theorem cursor_rank_cost (ps : List (Parent α)) (c : Color) (l : OTree α) (x : α)
    (r : OTree α) (n : ℕ) :
    (Cursor.osRank ⟨.node c l x r n, ps⟩).2 ≤ depth (Cursor.root ⟨.node c l x r n, ps⟩) := by
  have b := parentDepth ps (.node c l x r n)
  simp only [depth_node] at b
  simp only [Cursor.osRank, Cursor.root]
  omega

/-- Selection retains the path so the chosen node can be used as a handle,
even when some of the stored keys coincide. -/
def focusAt : OTree α → ℕ → List (Parent α) → Option (Cursor α)
  | .empty, _, _ => none
  | .node c l x r n, i, ps =>
    if i = cachedSize l then some ⟨.node c l x r n, ps⟩
    else if i < cachedSize l then focusAt l i (.left c x r n :: ps)
    else focusAt r (i - (cachedSize l+1)) (.right c l x n :: ps)

theorem focusAt_spec (t : OTree α) (h : Sound t) (i : ℕ) (ps : List (Parent α))
    (inside : i < cachedSize t) :
    ∃ c, focusAt t i ps = some c ∧ c.root = plug ps t ∧ c.rank0 = ascend ps i := by
  induction t generalizing i ps with
  | empty => exact (Nat.not_lt_zero _ inside).elim
  | node c l x r n il ir =>
    obtain ⟨hl, hr, hn⟩ := h
    by_cases same : i = cachedSize l
    · exact ⟨⟨.node c l x r n, ps⟩, by simp [focusAt,same], rfl, by simp [Cursor.rank0,same]⟩
    · by_cases less : i < cachedSize l
      · obtain ⟨v, e, root, rank⟩ := il hl i (.left c x r n :: ps) less
        exact ⟨v, by simp [focusAt,same,less,e], root, by simpa [ascend, skipped] using rank⟩
      · have ge : cachedSize l + 1 ≤ i := by omega
        change i < n at inside
        rw [hn] at inside
        change i < cachedSize l + cachedSize r + 1 at inside
        have irank : i - (cachedSize l+1) < cachedSize r := by omega
        obtain ⟨v, e, root, rank⟩ := ir hr _ (.right c l x n :: ps) irank
        refine ⟨v, by simp [focusAt,same,less,e], root, ?_⟩
        simpa [ascend, skipped, Nat.add_sub_of_le ge] using rank

theorem focusAt_rank (t : OTree α) (h : Sound t) (i : ℕ) (hi : i < cachedSize t) :
    ∃ c, focusAt t i [] = some c ∧ c.root = t ∧ c.osRank.1 = i + 1 := by
  obtain ⟨c, e, r, a⟩ := focusAt_spec t h i [] hi
  exact ⟨c, e, r, by simp [Cursor.osRank, a, ascend]⟩

end CLRS.Augment.OrderStatistics
