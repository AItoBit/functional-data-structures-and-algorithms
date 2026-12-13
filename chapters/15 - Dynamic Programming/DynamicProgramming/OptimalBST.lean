import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

namespace CLRS.DynamicProgramming.OptimalBST

/-- Shapes contain one dummy leaf in every empty interval. Inorder labeling
recovers the unique actual key and dummy index at each position. -/
inductive Shape where
  | leaf
  | node (left right : Shape)
  deriving Repr, DecidableEq

def size : Shape → ℕ
  | .leaf => 0
  | .node a b => size a + size b + 1

def rootOffset : Shape → ℕ
  | .leaf => 0
  | .node a _ => size a

/-- The subproblem (i,n) has n keys, from i to i+n−1, and n+1 dummy keys. -/
def weight (p q : ℕ → ℚ) (i : ℕ) : ℕ → ℚ
  | 0 => q i
  | n+1 => weight p q i n + p (i+n) + q (i+n+1)

def cost (p q : ℕ → ℚ) (i : ℕ) : Shape → ℚ
  | .leaf => q i
  | .node a b => cost p q i a + cost p q (i + size a + 1) b + weight p q i (size (.node a b))

structure Cell where
  tree : Shape
  score : ℚ
  mass : ℚ
  split : ℕ
  deriving Repr, DecidableEq

def emptyCell (q : ℕ → ℚ) (i : ℕ) : Cell := ⟨.leaf,q i,q i,0⟩

def Optimal (p q : ℕ → ℚ) (i n : ℕ) (u : Cell) :=
  size u.tree = n ∧ u.score = cost p q i u.tree ∧ u.mass = weight p q i n ∧
  u.split = rootOffset u.tree ∧ ∀ t, size t = n → u.score ≤ cost p q i t

theorem empty_spec (p q : ℕ → ℚ) (i : ℕ) : Optimal p q i 0 (emptyCell q i) := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro t h
  cases t with
  | leaf => exact le_rfl
  | node a b => simp [size] at h

abbrev Table := Array (Array Cell)

def get (a : Table) (i n : ℕ) : Cell := ((a[n]?.getD #[])[i]?).getD (emptyCell (fun _ => 0) 0)

def candidate (a : Table) (i n : ℕ) (w : ℚ) (k : ℕ) : Cell :=
  let l := get a i k
  let r := get a (i+k+1) (n-k)
  ⟨.node l.tree r.tree, l.score+r.score+w, w, k⟩

/-- Use the leftmost root among equal-cost candidates. -/
def Prefers (a b : Cell) : Prop :=
  a.score ≤ b.score ∧ (a.score = b.score → a.split ≤ b.split)

instance (a b : Cell) : Decidable (Prefers a b) := inferInstanceAs (Decidable (_ ∧ _))

theorem prefers_refl (a : Cell) : Prefers a a := ⟨le_rfl, fun _ => le_rfl⟩

theorem prefers_trans {a b c : Cell} (h : Prefers a b) (g : Prefers b c) : Prefers a c := by
  refine ⟨h.1.trans g.1, ?_⟩
  intro e
  have ab := le_antisymm h.1 (g.1.trans e.ge)
  have bc := le_antisymm g.1 (e.ge.trans h.1)
  exact (h.2 ab).trans (g.2 bc)

theorem prefers_total (a b : Cell) : Prefers a b ∨ Prefers b a := by
  rcases lt_trichotomy a.score b.score with h | h | h
  · exact Or.inl ⟨h.le, fun e => (h.ne e).elim⟩
  · exact (le_total a.split b.split).imp (fun s => ⟨h.le,fun _ => s⟩) (fun s => ⟨h.ge,fun _ => s⟩)
  · exact Or.inr ⟨h.le, fun e => (h.ne e).elim⟩

def pick (a b : Cell) : Cell := if Prefers a b then a else b

def best (a : Cell) (xs : List Cell) : Cell := xs.foldl pick a

theorem pick_left (a b : Cell) : Prefers (pick a b) a := by
  unfold pick
  split
  · exact prefers_refl _
  · exact (prefers_total a b).resolve_left ‹_›

theorem pick_right (a b : Cell) : Prefers (pick a b) b := by
  unfold pick
  split
  · assumption
  · exact prefers_refl _

theorem best_first (a : Cell) (xs : List Cell) : Prefers (best a xs) a := by
  induction xs generalizing a with
  | nil => exact prefers_refl _
  | cons b bs ih =>
    change Prefers (best (pick a b) bs) a
    exact prefers_trans (ih _) (pick_left ..)

theorem best_prefers (a : Cell) (xs : List Cell) (r : Cell) (h : r ∈ a :: xs) :
    Prefers (best a xs) r := by
  induction xs generalizing a with
  | nil => simpa [best, List.mem_singleton.mp h] using prefers_refl r
  | cons b bs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact best_first _ _
    · rcases List.mem_cons.mp h with rfl | h
      · change Prefers (best (pick a r) bs) r
        exact prefers_trans (best_first ..) (pick_right ..)
      · exact ih _ (List.mem_cons_of_mem _ h)

theorem best_all (a : Cell) (xs : List Cell) (r : Cell) (h : r ∈ a :: xs) :
    (best a xs).score ≤ r.score := (best_prefers a xs r h).1

theorem best_mem (a : Cell) (xs : List Cell) : best a xs ∈ a :: xs := by
  induction xs generalizing a with
  | nil => simp [best]
  | cons b bs ih =>
    change best (pick a b) bs ∈ a :: b :: bs
    rcases List.mem_cons.mp (ih (pick a b)) with eq | hm
    · rw [eq]
      unfold pick
      split <;> simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)

def newWeight (p q : ℕ → ℚ) (i n : ℕ) (a : Table) :=
  (get a i n).mass + p (i+n) + q (i+n+1)

def choose (p q : ℕ → ℚ) (i n : ℕ) (a : Table) : Cell :=
  let w := newWeight p q i n a
  best (candidate a i n w n) ((List.range n).map (candidate a i n w))

theorem choose_spec (p q : ℕ → ℚ) (N i n : ℕ) (a : Table) (fit : i+n+1 ≤ N)
    (ih : ∀ j k, k ≤ n → j+k ≤ N → Optimal p q j k (get a j k)) :
    Optimal p q i (n+1) (choose p q i n a) := by
  let w := newWeight p q i n a
  have hw : w = weight p q i (n+1) := by
    change (get a i n).mass + _ + _ = _
    rw [(ih i n le_rfl (by omega)).2.2.1, weight]
  have info (k : ℕ) (hk : k ≤ n) :
      size (candidate a i n w k).tree = n+1 ∧
      (candidate a i n w k).score = cost p q i (candidate a i n w k).tree ∧
      (candidate a i n w k).mass = weight p q i (n+1) ∧
      (candidate a i n w k).split = rootOffset (candidate a i n w k).tree := by
    obtain ⟨sl,el,_,_,_⟩ := ih i k hk (by omega)
    obtain ⟨sr,er,_,_,_⟩ := ih (i+k+1) (n-k) (by omega) (by omega)
    have z : k + (n-k) + 1 = n+1 := by omega
    simp [candidate, size, rootOffset, cost, hw, sl, sr, el, er, z]
  have hm := best_mem (candidate a i n w n) ((List.range n).map (candidate a i n w))
  have win : ∃ k ≤ n, choose p q i n a = candidate a i n w k := by
    rcases List.mem_cons.mp hm with e | e
    · exact ⟨n,le_rfl,e⟩
    · obtain ⟨k,hk,e⟩ := List.mem_map.mp e
      exact ⟨k,(List.mem_range.mp hk).le,e.symm⟩
  obtain ⟨k,hk,eq⟩ := win
  obtain ⟨sz,score,mass,split⟩ := info k hk
  refine ⟨eq ▸ sz, eq ▸ score, eq ▸ mass, eq ▸ split, ?_⟩
  intro t ht
  cases t with
  | leaf => simp [size] at ht
  | node l r =>
    let j := size l
    change j + size r + 1 = n+1 at ht
    have hj : j ≤ n := by omega
    have eqR : n-j = size r := by omega
    have lopt := (ih i j hj (by omega)).2.2.2.2 l rfl
    have ropt := (ih (i+j+1) (n-j) (by omega) (by omega)).2.2.2.2 r eqR.symm
    have mem : candidate a i n w j ∈ candidate a i n w n ::
        (List.range n).map (candidate a i n w) := by
      by_cases e : j=n
      · simp [e]
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩)
    calc
      (choose p q i n a).score ≤ (candidate a i n w j).score := best_all _ _ _ mem
      _ ≤ cost p q i (.node l r) := by
        simpa [candidate, cost, hw, size, ← ht, j] using add_le_add_right (add_le_add lopt ropt) w

/-- Store interval rows in increasing length, from the dummy-only row.
A row contains only in-bounds start positions. -/
def table (p q : ℕ → ℚ) (N : ℕ) : ℕ → Table
  | 0 => #[Array.ofFn (fun i : Fin (N+1) => emptyCell q i)]
  | n+1 =>
      let a := table p q N n
      a.push (Array.ofFn (fun i : Fin (N-n) => choose p q i n a))

theorem table_size (p q : ℕ → ℚ) (N n : ℕ) : (table p q N n).size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table,ih]

theorem table_spec (p q : ℕ → ℚ) (N n i k : ℕ) (h : k ≤ n) (fit : i+k ≤ N) :
    Optimal p q i k (get (table p q N n) i k) := by
  induction n generalizing i k with
  | zero =>
    have e : k=0 := by omega
    subst k
    have fi : i < N+1 := by omega
    simpa [table, get, fi] using empty_spec p q i
  | succ n ih =>
    by_cases hn : k ≤ n
    · have hlt : k < (table p q N n).size := by rw [table_size]; omega
      simpa [table, get, Array.getElem?_push, hlt, Nat.ne_of_lt hlt] using ih i k hn fit
    · have e : k = n+1 := by omega
      subst k
      have fi : i < N-n := by omega
      change Optimal p q i (n+1) (get ((table p q N n).push (Array.ofFn (fun j : Fin (N-n) =>
        choose p q j n (table p q N n)))) i (n+1))
      simp only [get, Array.getElem?_push, table_size, if_pos rfl, Option.getD_some]
      simpa [fi] using choose_spec p q N i n (table p q N n) fit ih

def solve (p q : ℕ → ℚ) (n : ℕ) : Cell := get (table p q n n) 0 n

theorem solve_spec (p q : ℕ → ℚ) (n : ℕ) : Optimal p q 0 n (solve p q n) :=
  table_spec p q n n 0 n le_rfl (by simp)

end CLRS.DynamicProgramming.OptimalBST
