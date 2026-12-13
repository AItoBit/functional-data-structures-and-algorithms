import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! CLRS 19-2. Ordered binomial trees. -/
namespace CLRS.FibHeap.Binomial

inductive Tree (α : Type) where
  | node (key : α) (children : List (Tree α))
  deriving Inhabited

def Tree.key : Tree α → α | .node k _ => k
def Tree.children : Tree α → List (Tree α) | .node _ ts => ts
def Tree.degree (t : Tree α) := t.children.length

def keys : Tree α → List α
  | .node k ts => k :: gather ts
where
  gather : List (Tree α) → List α
    | [] => []
    | t :: ts => keys t ++ gather ts

theorem gather_eq (ts : List (Tree α)) : keys.gather ts = (ts.map keys).flatten := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [keys.gather, ih]

def linkLeft : Tree α → Tree α → Tree α
  | .node a as, t => .node a (t :: as)

def link [LinearOrder α] (a b : Tree α) :=
  if a.key ≤ b.key then linkLeft a b else linkLeft b a

inductive Rank : ℕ → Tree α → Prop where
  | singleton (x) : Rank 0 (.node x [])
  | fork : Rank k a → Rank k b → Rank (k+1) (linkLeft a b)

theorem rank_degree {k : ℕ} {t : Tree α} (h : Rank k t) : t.degree = k := by
  induction h with
  | singleton => rfl
  | @fork k a b _ _ ih _ =>
    cases a
    simp [Tree.degree, Tree.children, linkLeft] at *
    omega

theorem keys_linkLeft (a b : Tree α) : (keys (linkLeft a b)).Perm (keys a ++ keys b) := by
  cases a with
  | node k ts =>
    change (k :: (keys b ++ keys.gather ts)).Perm (k :: (keys.gather ts ++ keys b))
    exact List.Perm.cons _ List.perm_append_comm

theorem keys_link [LinearOrder α] (a b : Tree α) : (keys (link a b)).Perm (keys a ++ keys b) := by
  unfold link
  split
  · exact keys_linkLeft a b
  · exact (keys_linkLeft b a).trans List.perm_append_comm

theorem rank_link [LinearOrder α] {k : ℕ} {a b : Tree α} (ha : Rank k a) (hb : Rank k b) :
    Rank (k+1) (link a b) := by
  unfold link
  split
  · exact .fork ha hb
  · exact .fork hb ha

theorem rank_size {k : ℕ} {t : Tree α} (h : Rank k t) : (keys t).length = 2^k := by
  induction h with
  | singleton => rfl
  | fork _ _ ih₁ ih₂ =>
    rw [(keys_linkLeft _ _).length_eq, List.length_append, ih₁, ih₂, pow_succ]
    omega

def height : Tree α → ℕ
  | .node _ ts => maxHeight ts
where
  maxHeight : List (Tree α) → ℕ
    | [] => 0
    | t :: ts => max (height t+1) (maxHeight ts)

theorem rank_height {k : ℕ} {t : Tree α} (h : Rank k t) : height t = k := by
  induction h with
  | singleton => rfl
  | @fork k a b _ _ ih₁ ih₂ =>
    cases a with
    | node x ts =>
      change height.maxHeight ts = k at ih₁
      change max (height b+1) (height.maxHeight ts) = k+1
      rw [ih₁, ih₂]
      omega

def depthCount : ℕ → Tree α → ℕ
  | 0, _ => 1
  | n+1, .node _ ts => countChildren n ts
where
  countChildren (n : ℕ) : List (Tree α) → ℕ
    | [] => 0
    | t :: ts => depthCount n t + countChildren n ts

theorem rank_depth {k : ℕ} {t : Tree α} (h : Rank k t) (i : ℕ) :
    depthCount i t = k.choose i := by
  induction h generalizing i with
  | singleton x => cases i <;> simp [depthCount, depthCount.countChildren]
  | @fork k a b _ _ ih₁ ih₂ =>
    cases i with
    | zero => simp [depthCount]
    | succ i =>
      cases a with
      | node x ts =>
        change depthCount i b + depthCount (i+1) (.node x ts) = (k+1).choose (i+1)
        rw [ih₂, ih₁, Nat.choose_succ_succ]

theorem rank_children {k : ℕ} {t : Tree α} (h : Rank k t) :
    t.children.map Tree.degree = (List.range k).reverse ∧
      ∀ c ∈ t.children, Rank c.degree c := by
  induction h with
  | singleton => simp [Tree.children]
  | @fork k a b ha hb ih₁ _ =>
    have eq : (linkLeft a b).children = b :: a.children := by cases a; rfl
    rw [eq]
    constructor
    · simp [ih₁.1, rank_degree hb, List.range_succ, List.reverse_append]
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · rwa [rank_degree hb]
      · exact ih₁.2 c hc

theorem child_degree_lt {k : ℕ} {t c : Tree α} (h : Rank k t) (hc : c ∈ t.children) :
    c.degree < k := by
  have hm := List.mem_map_of_mem (f:=Tree.degree) hc
  rwa [(rank_children h).1, List.mem_reverse, List.mem_range] at hm

inductive ProperDesc (t : Tree α) : Tree α → Prop
  | child : c ∈ t.children → ProperDesc t c
  | trans : ProperDesc t c → z ∈ c.children → ProperDesc t z

theorem desc_degree_lt {k : ℕ} {t c : Tree α} (h : Rank k t) (hc : ProperDesc t c) :
    c.degree < k ∧ Rank c.degree c := by
  induction hc with
  | child hm => exact ⟨child_degree_lt h hm, (rank_children h).2 _ hm⟩
  | trans _ hm ih =>
    exact ⟨(child_degree_lt ih.2 hm).trans ih.1, (rank_children ih.2).2 _ hm⟩

/-- A forest with multiple trees of the same rank still has a logarithmic
maximum degree. This bound is useful prior to consolidating a Fibonacci heap. -/
theorem degree_bound {ts : List (Tree α)} {t : Tree α} (hm : t ∈ ts) (h : Rank k t) :
    k ≤ Nat.log 2 ((ts.map keys).flatten.length) := by
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  rw [← rank_size h]
  apply List.Sublist.length_le
  exact List.sublist_flatten_of_mem (List.mem_map_of_mem (f:=keys) hm)

end CLRS.FibHeap.Binomial
