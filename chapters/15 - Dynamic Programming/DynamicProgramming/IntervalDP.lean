import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log

namespace CLRS.DynamicProgramming.IntervalDP

/-- A split records the length of the left child. A leaf denotes one input item. -/
inductive Plan where
  | leaf
  | split (leftWidth : ℕ) (left right : Plan)
  deriving DecidableEq, Repr, Inhabited

def Shape : Plan → ℕ → Prop
  | .leaf, w => w = 1
  | .split k l r, w => 0 < k ∧ k < w ∧ Shape l k ∧ Shape r (w-k)

/-- Cost of combining [i,i+k) with [i+k,i+w). -/
abbrev Penalty := ℕ → ℕ → ℕ → ℕ

def cost (p : Penalty) (i w : ℕ) : Plan → ℕ
  | .leaf => 0
  | .split k l r => cost p i k l + cost p (i+k) (w-k) r + p i k w

def pairs : Plan → ℕ
  | .leaf => 0
  | .split _ l r => pairs l + pairs r + 1

theorem positive (t : Plan) (n : ℕ) (h : Shape t n) : 0 < n := by
  cases t <;> simp only [Shape] at h <;> omega

theorem pairs_exact (t : Plan) (n : ℕ) (h : Shape t n) : pairs t + 1 = n := by
  induction t generalizing n with
  | leaf => exact h.symm
  | split k l r il ir =>
    obtain ⟨hk, hw, hl, hr⟩ := h
    have := il k hl
    have := ir (n-k) hr
    simp only [pairs]
    omega

structure Cell where
  value : ℕ
  plan : Plan
  deriving Inhabited, Repr

def base : Cell := ⟨0,.leaf⟩

def Direction (large : Bool) (a b : ℕ) : Prop := if large then b ≤ a else a ≤ b

instance (large : Bool) (a b : ℕ) : Decidable (Direction large a b) := by
  unfold Direction
  infer_instance

theorem direction_trans (large : Bool) {a b c : ℕ}
    (h : Direction large a b) (g : Direction large b c) : Direction large a c := by
  cases large <;> simp only [Direction, Bool.false_eq_true, if_false, if_true] at * <;> omega

theorem direction_refl (large : Bool) (a : ℕ) : Direction large a a := by
  simp [Direction]

theorem direction_flip (large : Bool) {a b : ℕ} (h : ¬ Direction large a b) :
    Direction large b a := by
  cases large <;> simp only [Direction, Bool.false_eq_true, if_false, if_true] at * <;> omega

theorem direction_combine (large : Bool) {a b x y : ℕ} (z : ℕ)
    (h : Direction large a x) (g : Direction large b y) :
    Direction large (a+b+z) (x+y+z) := by
  cases large <;> simp only [Direction, Bool.false_eq_true, if_false, if_true] at * <;> omega

def better (large : Bool) (a b : Cell) : Cell :=
  if Direction large a.value b.value then a else b

def best (large : Bool) : List Cell → Option Cell
  | [] => none
  | x :: xs => some ((best large xs).elim x (better large x))

theorem best_some (large : Bool) (xs : List Cell) (h : xs ≠ []) :
    ∃ c, best large xs = some c := by
  cases xs with
  | nil => contradiction
  | cons x xs => exact ⟨_,rfl⟩

theorem best_spec (large : Bool) (xs : List Cell) (c : Cell) (h : best large xs = some c) :
    c ∈ xs ∧ ∀ x ∈ xs, Direction large c.value x.value := by
  induction xs generalizing c with
  | nil => cases h
  | cons a xs ih =>
    cases e : best large xs with
    | none =>
      have he : xs = [] := by cases xs <;> simp [best] at e ⊢
      subst xs
      cases h
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
      exact ⟨rfl,direction_refl ..⟩
    | some b =>
      have hb := ih b e
      simp [best,e,better] at h
      split at h
      · rename_i hab
        subst c
        refine ⟨by simp, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact direction_refl ..
        · exact direction_trans large hab (hb.2 x hx)
      · rename_i hab
        subst c
        refine ⟨List.mem_cons_of_mem _ hb.1, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact direction_flip large hab
        · exact hb.2 x hx

abbrev Table := Array (Array Cell)

def read (T : Table) (i w : ℕ) : Cell :=
  ((T[w]?).bind fun row => row[i]?).getD base

def candidate (p : Penalty) (T : Table) (i w k : ℕ) : Cell :=
  let l := read T i k
  let r := read T (i+k) (w-k)
  ⟨l.value + r.value + p i k w, .split k l.plan r.plan⟩

def cell (large : Bool) (p : Penalty) (T : Table) (i w : ℕ) : Cell :=
  (best large ((List.range (w-1)).map fun j => candidate p T i w (j+1))).getD base

def row (large : Bool) (p : Penalty) (n : ℕ) (T : Table) (w : ℕ) : Array Cell :=
  Array.ofFn (fun i : Fin (n+1-w) => cell large p T i w)

def table (large : Bool) (p : Penalty) (n : ℕ) : ℕ → Table
  | 0 => #[#[]]
  | w+1 =>
    let T := table large p n w
    T.push (row large p n T (w+1))

theorem table_size (large : Bool) (p : Penalty) (n w : ℕ) :
    (table large p n w).size = w+1 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [table,ih]

theorem read_push_before (T : Table) (r : Array Cell) (i w : ℕ) (h : w < T.size) :
    read (T.push r) i w = read T i w := by unfold read; simp only [Array.getElem?_push, if_neg (Nat.ne_of_lt h)]

theorem read_push_row (large : Bool) (p : Penalty) (n : ℕ) (T : Table) (i w : ℕ)
    (hi : i+w ≤ n) (hw : T.size = w) :
    read (T.push (row large p n T w)) i w = cell large p T i w := by
  have b : i < n+1-w := by omega
  unfold read
  have hb : (T.push (row large p n T w))[w]? = some (row large p n T w) := by
    rw [← hw]
    simp
  rw [hb]
  simp [row, Array.getElem?_ofFn, b]

def Optimal (large : Bool) (p : Penalty) (i w : ℕ) (c : Cell) :=
  Shape c.plan w ∧ c.value = cost p i w c.plan ∧
    ∀ q, Shape q w → Direction large c.value (cost p i w q)

theorem candidate_sound (large : Bool) (p : Penalty) (T : Table) (i w k : ℕ)
    (hk : 0 < k) (hle : k < w)
    (hl : Optimal large p i k (read T i k)) (hr : Optimal large p (i+k) (w-k) (read T (i+k) (w-k))) :
    Shape (candidate p T i w k).plan w ∧ (candidate p T i w k).value = cost p i w (candidate p T i w k).plan :=
  ⟨⟨hk,hle,hl.1,hr.1⟩, by simp only [candidate,cost,hl.2.1,hr.2.1]⟩

theorem cell_optimal (large : Bool) (p : Penalty) (T : Table) (i w : ℕ)
    (hw : 0 < w)
    (children : ∀ k, 0 < k → k < w →
        Optimal large p i k (read T i k) ∧ Optimal large p (i+k) (w-k) (read T (i+k) (w-k))) :
    Optimal large p i w (cell large p T i w) := by
  by_cases e : w = 1
  · subst w
    change Optimal large p i 1 base
    refine ⟨rfl,rfl,?_⟩
    intro q hq
    cases q with
    | leaf => exact direction_refl ..
    | split k l r => simp only [Shape] at hq; omega
  · let cs := (List.range (w-1)).map (fun j => candidate p T i w (j+1))
    have mem (k : ℕ) (hk : 0 < k) (hl : k < w) : candidate p T i w k ∈ cs := by
      exact List.mem_map.mpr ⟨k-1, List.mem_range.mpr (by omega), by congr 1; omega⟩
    obtain ⟨c,hc⟩ := best_some large cs (fun z => by
      have m := mem 1 (by decide) (by omega)
      simp [z] at m)
    have opt := best_spec large cs c hc
    obtain ⟨j,hj,hc'⟩ := List.mem_map.mp opt.1
    have jlt := List.mem_range.mp hj
    have hjp : j+1 < w := by omega
    have ⟨l,r⟩ := children (j+1) (by omega) hjp
    have sc := candidate_sound large p T i w (j+1) (by omega) hjp l r
    rw [hc'] at sc
    unfold cell
    change Optimal large p i w ((best large cs).getD base)
    rw [hc]
    refine ⟨sc.1,sc.2,?_⟩
    intro q hq
    cases q with
    | leaf => exact (e hq).elim
    | split k l r =>
      obtain ⟨hk,hb,hl,hr⟩ := hq
      obtain ⟨le,re⟩ := children k hk hb
      exact direction_trans large (opt.2 _ (mem k hk hb))
        (direction_combine large (p i k w) (le.2.2 _ hl) (re.2.2 _ hr))

theorem table_optimal (large : Bool) (p : Penalty) (n d w i : ℕ)
    (hw : 0 < w) (hwd : w ≤ d) (hi : i+w ≤ n) :
    Optimal large p i w (read (table large p n d) i w) := by
  induction d generalizing i w with
  | zero => omega
  | succ d ih =>
    by_cases e : w = d+1
    · subst w
      rw [table, read_push_row large p n _ i (d+1) hi (table_size large p n d)]
      apply cell_optimal large p _ _ _ (by omega)
      intro k hk hlt
      exact ⟨ih k i hk (by omega) (by omega),
        ih (d+1-k) (i+k) (by omega) (by omega) (by omega)⟩
    · rw [table, read_push_before _ _ _ _ (by rw [table_size]; omega)]
      exact ih w i hw (by omega) hi

def solve (large : Bool) (p : Penalty) (n : ℕ) : Cell :=
  read (table large p n n) 0 n

theorem solve_optimal (large : Bool) (p : Penalty) (n : ℕ) (h : 0 < n) :
    Optimal large p 0 n (solve large p n) :=
  table_optimal large p n n n 0 h le_rfl (by simp)

end CLRS.DynamicProgramming.IntervalDP
