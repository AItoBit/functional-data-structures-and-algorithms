import DynamicProgramming.KnuthBST
import Mathlib.Tactic.Ring

namespace CLRS.DynamicProgramming.OptimalBST

theorem weight_split (p q : ℕ → ℚ) (i k m : ℕ) :
    weight p q i (k+m+1) = weight p q i k + p (i+k) + weight p q (i+k+1) m := by
  induction m with
  | zero => simp [weight]
  | succ m ih =>
    rw [show k+(m+1)+1=(k+m+1)+1 by omega, weight, ih, weight]
    rw [show i+(k+m+1)=i+k+1+m by omega]
    ring

/-- Conventional depth-weighted expected search cost, counting the final
successful key or unsuccessful dummy access. -/
def depthCost (p q : ℕ → ℚ) (i d : ℕ) : Shape → ℚ
  | .leaf => (d+1 : ℚ) * q i
  | .node l r => (d+1 : ℚ) * p (i+size l) +
    depthCost p q i (d+1) l + depthCost p q (i+size l+1) (d+1) r

theorem cost_depth_shift (p q : ℕ → ℚ) (t : Shape) (i d : ℕ) :
    depthCost p q i d t = cost p q i t + (d : ℚ)*weight p q i (size t) := by
  induction t generalizing i d with
  | leaf => simp [depthCost,cost,size,weight]; ring
  | node l r il ir =>
    simp only [depthCost, cost, size, il, ir, weight_split, Nat.cast_add, Nat.cast_one]
    ring

theorem cost_depth (p q : ℕ → ℚ) (t : Shape) (i : ℕ) :
    cost p q i t = depthCost p q i 0 t := by simp [cost_depth_shift]

inductive Labeled where
  | dummy (index : ℕ)
  | key (index : ℕ) (left right : Labeled)
  deriving Repr, DecidableEq

def label (i : ℕ) : Shape → Labeled
  | .leaf => .dummy i
  | .node l r => .key (i+size l+1) (label i l) (label (i+size l+1) r)

/-- Reconstruct solely from the stored split fields. The fuel bounds the
depth and may be the total number of keys. -/
def reconstruct (roots : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → Labeled
  | 0, i, _ | _, i, 0 => .dummy i
  | fuel+1, i, n+1 =>
      let k := roots i (n+1)
      .key (i+k+1) (reconstruct roots fuel i k) (reconstruct roots fuel (i+k+1) (n-k))

theorem get_prefix (p q : ℕ → ℚ) (N i k d : ℕ) (h : k ≤ d) :
    get (table p q N d) i k = get (table p q N k) i k := by
  induction d with
  | zero => cases (show k=0 by omega); rfl
  | succ d ih =>
    by_cases h' : k ≤ d
    · have hlt : k < (table p q N d).size := by rw [table_size]; omega
      simpa [table, get, Array.getElem?_push, hlt, Nat.ne_of_lt hlt] using ih h'
    · cases (show k=d+1 by omega); rfl

theorem reconstruct_correct (p q : ℕ → ℚ) (N d fuel i n : ℕ)
    (hn : n ≤ d) (hf : n ≤ fuel) (fit : i+n ≤ N) :
    reconstruct (fun i n => (get (table p q N d) i n).split) fuel i n =
      label i (get (table p q N d) i n).tree := by
  induction fuel generalizing i n with
  | zero =>
    have e : n=0 := by omega
    subst n
    have sizeZero := (table_spec p q N d i 0 hn fit).1
    cases t : (get (table p q N d) i 0).tree with
    | leaf => rfl
    | node a b => simp [t,size] at sizeZero
  | succ fuel ih =>
    cases n with
    | zero =>
      have sizeZero := (table_spec p q N d i 0 hn fit).1
      cases t : (get (table p q N d) i 0).tree with
      | leaf => rfl
      | node a b => simp [t,size] at sizeZero
    | succ n =>
      let A := table p q N d
      let k := (get A i (n+1)).split
      have main : get A i (n+1) = choose p q i n (table p q N n) :=
        (get_prefix p q N i (n+1) d hn).trans (get_next p q N i n fit)
      have bound : k ≤ n := by
        change (get A i (n+1)).split ≤ n
        rw [main]
        exact (choose_hit p q i n (table p q N n)).1
      have leftRead : get (table p q N n) i k = get A i k :=
        (get_prefix p q N i k n bound).trans
          (get_prefix p q N i k d (by omega)).symm
      have rightRead : get (table p q N n) (i+k+1) (n-k) = get A (i+k+1) (n-k) :=
        (get_prefix p q N _ _ n (by omega)).trans
          (get_prefix p q N _ _ d (by omega)).symm
      have leftSize := (table_spec p q N d i k (by omega) (by omega)).1
      have root : (get A i (n+1)).tree = .node (get A i k).tree (get A (i+k+1) (n-k)).tree := by
        have eq := congrArg Cell.tree (choose_hit p q i n (table p q N n)).2
        rw [main, eq]
        unfold candidate
        have ek : (choose p q i n (table p q N n)).split = k := by
          change _ = (get A i (n+1)).split
          rw [main]
        simp only [ek,leftRead,rightRead]
      change (Labeled.key (i+k+1)
        (reconstruct (fun j m => (get A j m).split) fuel i k)
        (reconstruct (fun j m => (get A j m).split) fuel (i+k+1) (n-k))) = _
      rw [ih i k (by omega) (by omega) (by omega),
        ih (i+k+1) (n-k) (by omega) (by omega) (by omega), root, label, leftSize]

def scaled (xs : List ℕ) (i : ℕ) : ℚ := xs[i]?.getD 0

def figureP := scaled [15,10,5,10,20]
def figureQ := scaled [5,10,5,5,5,10]

theorem figure_reconstruction :
    reconstruct (fun i n => (get (table figureP figureQ 5 5) i n).split) 5 0 5 =
    (.key 2 (.key 1 (.dummy 0) (.dummy 1))
      (.key 5 (.key 4 (.key 3 (.dummy 2) (.dummy 3)) (.dummy 4)) (.dummy 5))) ∧
    (solve figureP figureQ 5).score = 275 := by decide +kernel

def exerciseP := scaled [4,6,8,2,10,12,14]
def exerciseQ := scaled [6,6,6,6,5,5,5,5]

theorem exercise_seven :
    (solve exerciseP exerciseQ 7).score = 312 ∧
    label 0 (solve exerciseP exerciseQ 7).tree =
      .key 5
        (.key 2 (.key 1 (.dummy 0) (.dummy 1))
          (.key 3 (.dummy 2) (.key 4 (.dummy 3) (.dummy 4))))
        (.key 7 (.key 6 (.dummy 5) (.dummy 6)) (.dummy 7)) := by decide +kernel

end CLRS.DynamicProgramming.OptimalBST
