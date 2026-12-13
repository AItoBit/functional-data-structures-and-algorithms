import Augment.Cache
import Mathlib.Data.List.Sort

namespace CLRS.Augment.OrderStatistics

open CLRS.RedBlack (Color)

variable {α : Type*}

def sizeSpec : Spec α ℕ where
  nil := 0
  combine a _ b := a + b + 1

abbrev OTree (α : Type*) := Tree α ℕ

abbrev cachedSize (t : OTree α) := summary sizeSpec t

abbrev contents (t : OTree α) := CLRS.RedBlack.inorder (forget t)

abbrev depth (t : OTree α) := CLRS.RedBlack.height (forget t)

abbrev Sound (t : OTree α) := Consistent sizeSpec t

@[simp] theorem contents_node (c : Color) (l : OTree α) (x : α) (r : OTree α) (n : ℕ) :
    contents (.node c l x r n) = contents l ++ x :: contents r := rfl

@[simp] theorem depth_node (c : Color) (l : OTree α) (x : α) (r : OTree α) (n : ℕ) :
    depth (.node c l x r n) = max (depth l) (depth r) + 1 := rfl

theorem size_length (t : OTree α) (h : Sound t) :
    cachedSize t = (contents t).length := by
  induction t with
  | empty => rfl
  | node c l x r n il ir =>
    obtain ⟨hl, hr, hn⟩ := h
    change n = (CLRS.RedBlack.inorder (forget l) ++ x :: CLRS.RedBlack.inorder (forget r)).length
    rw [hn]
    change cachedSize l + cachedSize r + 1 = _
    rw [il hl, ir hr, List.length_append, List.length_cons]
    change (contents l).length + (contents r).length + 1 = (contents l).length + ((contents r).length + 1)
    omega

def select : OTree α → ℕ → Option α × ℕ
  | .empty, _ => (none, 0)
  | .node _ l x r _, i =>
    if i = cachedSize l then (some x, 1)
    else
      let out := if i < cachedSize l then select l i
                 else select r (i - (cachedSize l + 1))
      (out.1, out.2 + 1)

theorem select_correct (t : OTree α) (h : Sound t) (i : ℕ) :
    (select t i).1 = (contents t)[i]? := by
  induction t generalizing i with
  | empty => simp [select, contents, forget, CLRS.RedBlack.inorder]
  | node c l x r n il ir =>
    obtain ⟨hl, hr, hn⟩ := h
    have eq := size_length l hl
    simp only [select, contents_node, eq]
    by_cases same : i = (contents l).length
    · rw [if_pos same, List.getElem?_append_right (le_of_eq same.symm)]
      simp [same]
    · rw [if_neg same]
      by_cases less : i < (contents l).length
      · rw [if_pos less, List.getElem?_append_left less]
        exact il hl i
      · rw [if_neg less, List.getElem?_append_right (Nat.le_of_not_gt less)]
        rw [show i - (contents l).length = i - ((contents l).length + 1) + 1 by omega]
        exact ir hr _

theorem select_cost (t : OTree α) (i : ℕ) : (select t i).2 ≤ depth t := by
  induction t generalizing i with
  | empty => rfl
  | node c l x r n il ir =>
    simp only [select, forget, CLRS.RedBlack.height]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · split
      · exact Nat.succ_le_succ ((il _).trans (le_max_left ..))
      · exact Nat.succ_le_succ ((ir _).trans (le_max_right ..))

/-- Execute one order-statistic comparison. A pending result carries a new
subtree and residual rank, neither of which needs a stack for the current walk. -/
def selectLoop : ℕ → OTree α → ℕ → ℕ → Option α × ℕ
  | 0, _, _, work => (none, work)
  | _+1, .empty, _, work => (none, work)
  | fuel+1, .node _ l x r _, i, work =>
    if i = cachedSize l then (some x, work+1)
    else if i < cachedSize l then selectLoop fuel l i (work+1)
    else selectLoop fuel r (i - (cachedSize l+1)) (work+1)

theorem selectLoop_spec (fuel : ℕ) (t : OTree α) (i work : ℕ) (enough : depth t ≤ fuel) :
    selectLoop fuel t i work = ((select t i).1, work + (select t i).2) := by
  induction fuel generalizing t i work with
  | zero =>
    cases t with
    | empty => simp [selectLoop, select]
    | node c l x r n => simp at enough
  | succ fuel ih =>
    cases t with
    | empty => simp [selectLoop, select]
    | node c l x r n =>
      have el : depth l ≤ fuel :=
        (le_max_left (depth l) (depth r)).trans (Nat.le_of_succ_le_succ enough)
      have er : depth r ≤ fuel :=
        (le_max_right (depth l) (depth r)).trans (Nat.le_of_succ_le_succ enough)
      by_cases same : i = cachedSize l
      · simp [selectLoop, select, same]
      · by_cases less : i < cachedSize l
        · simp [selectLoop, select, same, less, ih l _ _ el, Nat.add_right_comm, Nat.add_assoc, Nat.add_comm]
        · simp [selectLoop, select, same, less, ih r _ _ er, Nat.add_right_comm, Nat.add_assoc, Nat.add_comm]

/-- Number of keys strictly smaller than the query, even when the query is
absent. The nondecreasing invariant permits duplicate keys. -/
def lowerRank [LinearOrder α] (k : α) : OTree α → ℕ × ℕ
  | .empty => (0,0)
  | .node _ l x r _ =>
    if x < k then
      let out := lowerRank k r
      (cachedSize l + 1 + out.1, out.2+1)
    else
      let out := lowerRank k l
      (out.1, out.2+1)

private theorem filter_all_len {p : α → Bool} (xs : List α)
    (h : ∀ a ∈ xs, p a = true) : (xs.filter p).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := h a (by simp)
    simp [ha, ih (fun a ha => h a (by simp [ha]))]

private theorem filter_none_len {p : α → Bool} (xs : List α)
    (h : ∀ a ∈ xs, p a = false) : (xs.filter p).length = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := h a (by simp)
    simp [ha, ih (fun a ha => h a (by simp [ha]))]

theorem lowerRank_count [LinearOrder α] (k : α) (t : OTree α)
    (h : Sound t) (ordered : (contents t).Pairwise (· ≤ ·)) :
    (lowerRank k t).1 = ((contents t).filter fun x => decide (x < k)).length := by
  induction t with
  | empty => rfl
  | node c l x r n il ir =>
    obtain ⟨hl, hr, _⟩ := h
    change (contents l ++ x :: contents r).Pairwise (· ≤ ·) at ordered
    obtain ⟨sl, sr, cross⟩ := List.pairwise_append.mp ordered
    obtain ⟨xr, sr⟩ := List.pairwise_cons.mp sr
    have lx : ∀ a ∈ contents l, a ≤ x := fun a ha => cross a ha x (by simp)
    simp only [lowerRank, contents_node, List.filter_append, List.length_append, List.filter_cons]
    by_cases e : x < k
    · have hleft := filter_all_len (p := fun y => decide (y < k)) (contents l)
          (fun y hy => decide_eq_true (lt_of_le_of_lt (lx y hy) e))
      simp [e, hleft, size_length l hl, ir hr sr, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    · have hright := filter_none_len (p := fun y => decide (y < k)) (contents r)
          (fun y hy => decide_eq_false (not_lt_of_ge ((le_of_not_gt e).trans (xr y hy))))
      simp [e, hright, il hl sl]

theorem lowerRank_cost [LinearOrder α] (k : α) (t : OTree α) :
    (lowerRank k t).2 ≤ depth t := by
  induction t with
  | empty => rfl
  | node c l x r n il ir =>
    simp only [lowerRank, forget, CLRS.RedBlack.height]
    split
    · exact Nat.succ_le_succ (ir.trans (le_max_right ..))
    · exact Nat.succ_le_succ (il.trans (le_max_left ..))

/-- The recursive key query uses strict ordering, so equality locates
one unambiguous node. Subtree size caches skip all strictly smaller keys. -/
def keyRank [LinearOrder α] (k : α) : OTree α → Option ℕ × ℕ
  | .empty => (none, 0)
  | .node _ l x r _ =>
    if k < x then
      let out := keyRank k l
      (out.1, out.2 + 1)
    else if x < k then
      let out := keyRank k r
      (out.1.map (cachedSize l + 1 + ·), out.2 + 1)
    else (some (cachedSize l), 1)

theorem keyRank_select [LinearOrder α] (k : α) (t : OTree α)
    (h : Sound t) (ord : (contents t).Pairwise (· < ·)) (i : ℕ) :
    (keyRank k t).1 = some i ↔ (contents t)[i]? = some k := by
  induction t generalizing i with
  | empty => simp [keyRank, contents, forget, CLRS.RedBlack.inorder]
  | node c l x r n il ir =>
    obtain ⟨hl, hr, _⟩ := h
    rw [contents_node] at ord ⊢
    obtain ⟨sl, sr, cross⟩ := List.pairwise_append.mp ord
    obtain ⟨xr, sr⟩ := List.pairwise_cons.mp sr
    have lx : ∀ a ∈ contents l, a < x := fun a ha => cross a ha x (by simp)
    rw [keyRank]
    by_cases small : k < x
    · simp only [if_pos small]
      rw [il hl sl, List.getElem?_append]
      by_cases inside : i < (contents l).length
      · simp [inside]
      · simp only [if_neg inside]
        constructor
        · intro hit
          have lt := (List.getElem?_eq_some_iff.mp hit).1
          omega
        · intro hit
          rcases List.mem_cons.mp (List.mem_of_getElem? hit) with e | e
          · exact (lt_irrefl _ (e ▸ small)).elim
          · exact (lt_asymm small (xr k e)).elim
    · simp only [if_neg small]
      by_cases large : x < k
      · simp only [if_pos large, Option.map_eq_some_iff, size_length l hl]
        constructor
        · rintro ⟨j, hit, rfl⟩
          rw [List.getElem?_append_right (by omega)]
          rw [show (contents l).length + 1 + j - (contents l).length = j + 1 by omega]
          exact (ir hr sr j).mp hit
        · intro hit
          have ge : (contents l).length ≤ i := by
            by_contra! e
            rw [List.getElem?_append_left e] at hit
            exact lt_asymm large (lx k (List.mem_of_getElem? hit))
          rw [List.getElem?_append_right ge, List.getElem?_cons] at hit
          by_cases eq : i = (contents l).length
          · simp [eq, ne_of_lt large] at hit
          · have nz : i - (contents l).length ≠ 0 := by omega
            rw [if_neg nz] at hit
            exact ⟨i - (contents l).length - 1, (ir hr sr _).mpr hit, by omega⟩
      · simp only [if_neg large, Option.some.injEq, size_length l hl]
        have e : k = x := le_antisymm (le_of_not_gt large) (le_of_not_gt small)
        subst k
        constructor
        · rintro rfl
          rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
          rfl
        · intro hit
          apply (le_antisymm ?_ ?_)
          · by_contra! lt
            rw [List.getElem?_append_left lt] at hit
            exact lt_irrefl x (lx x (List.mem_of_getElem? hit))
          · by_contra! lt
            rw [List.getElem?_append_right (Nat.le_of_lt lt), List.getElem?_cons,
              if_neg (by omega)] at hit
            exact lt_irrefl x (xr x (List.mem_of_getElem? hit))

theorem keyRank_cost [LinearOrder α] (k : α) (t : OTree α) :
    (keyRank k t).2 ≤ depth t := by
  induction t with
  | empty => rfl
  | node c l x r n il ir =>
    simp only [keyRank, depth_node]
    split
    · exact Nat.succ_le_succ (il.trans (le_max_left ..))
    · split
      · exact Nat.succ_le_succ (ir.trans (le_max_right ..))
      · exact Nat.succ_le_succ (Nat.zero_le _)

/-- Rank followed by selection of the requested offset in the same tree. -/
def successorAt [LinearOrder α] (k : α) (offset : ℕ) (t : OTree α) : Option α × ℕ :=
  let q := keyRank k t
  match q.1 with
  | none => (none, q.2)
  | some i =>
    let out := select t (i + offset)
    (out.1, q.2 + out.2)

theorem successorAt_correct [LinearOrder α] (k : α) (offset : ℕ) (t : OTree α)
    (h : Sound t) (ord : (contents t).Pairwise (· < ·)) {i : ℕ}
    (hi : (contents t)[i]? = some k) :
    (successorAt k offset t).1 = (contents t)[i + offset]? := by
  simp [successorAt, (keyRank_select k t h ord i).mpr hi, select_correct t h]

theorem successorAt_cost [LinearOrder α] (k : α) (offset : ℕ) (t : OTree α) :
    (successorAt k offset t).2 ≤ 2 * depth t := by
  have bound := keyRank_cost k t
  cases e : (keyRank k t).1 with
  | none => simpa [successorAt, e] using bound.trans (by omega : depth t ≤ 2 * depth t)
  | some i =>
    have more := select_cost t (i + offset)
    simpa [successorAt, e] using (show (keyRank k t).2 + (select t (i + offset)).2 ≤ 2 * depth t by omega)

theorem depth_logarithmic [LT α] (t : OTree α) (hc : Sound t)
    (hv : CLRS.RedBlack.Valid (forget t)) :
    depth t ≤ 2 * Nat.log 2 (cachedSize t + 1) := by
  rw [size_length t hc, CLRS.RedBlack.size_inorder]
  exact CLRS.RedBlack.height_bound hv

/-- Textbook one-based indexing. Index zero is rejected. -/
def osSelect (t : OTree α) (i : ℕ) : Option α × ℕ :=
  if i = 0 then (none, 0) else select t (i-1)

theorem osSelect_correct (t : OTree α) (h : Sound t) (i : ℕ) :
    (osSelect t (i+1)).1 = (contents t)[i]? := by
  simp [osSelect, select_correct t h]

theorem osSelect_cost (t : OTree α) (i : ℕ) :
    (osSelect t i).2 ≤ depth t := by
  by_cases z : i = 0
  · simp [osSelect,z]
  · simpa [osSelect,z] using select_cost t (i-1)

end CLRS.Augment.OrderStatistics
