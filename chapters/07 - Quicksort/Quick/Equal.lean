import Mathlib.Data.List.Sort
import Mathlib.Data.List.Perm.Basic

/-! # Three-way quicksort -/
namespace CLRS.Quick.Equal
variable {α : Type*} [LinearOrder α]

structure Blocks (α : Type*) where
  low : List α
  same : List α
  high : List α
  deriving Repr

def Blocks.join (b : Blocks α) := b.low ++ b.same ++ b.high

/-- Each iteration puts the next key in exactly one of three blocks. -/
def split (x : α) : List α → Blocks α
  | [] => ⟨[],[],[]⟩
  | a::xs =>
    let b := split x xs
    if a < x then ⟨a::b.low,b.same,b.high⟩
    else if x < a then ⟨b.low,b.same,a::b.high⟩
    else ⟨b.low,a::b.same,b.high⟩

theorem split_spec (x : α) (xs : List α) :
    let b := split x xs
    b.join.Perm xs ∧ (∀ a ∈ b.low, a < x) ∧ (∀ a ∈ b.same, a = x) ∧
      (∀ a ∈ b.high, x < a) := by
  induction xs with
  | nil => simp [split,Blocks.join]
  | cons a xs ih =>
    obtain ⟨hp,hl,he,hh⟩ := ih
    rw [split]
    split
    · rename_i h
      exact ⟨hp.cons a,by simpa [h] using hl,he,hh⟩
    · rename_i h
      split
      · rename_i h'
        refine ⟨?_,hl,he,by simpa [h'] using hh⟩
        exact (List.perm_middle).trans (hp.cons a)
      · rename_i h'
        have e : a = x := le_antisymm (le_of_not_gt h') (le_of_not_gt h)
        refine ⟨?_,hl,by simpa [e] using he,hh⟩
        rw [Blocks.join,List.append_assoc]
        exact List.perm_middle.trans (by simpa [Blocks.join,List.append_assoc] using hp.cons a)

def partition (x : α) (xs : List α) : Blocks α :=
  let b := split x xs
  ⟨b.low,x::b.same,b.high⟩

theorem partition_spec (x : α) (xs : List α) :
    let b := partition x xs
    b.join.Perm (x::xs) ∧ (∀ a ∈ b.low, a < x) ∧ (∀ a ∈ b.same, a = x) ∧
      (∀ a ∈ b.high, x < a) ∧ b.same ≠ [] := by
  obtain ⟨hp,hl,he,hh⟩ := split_spec x xs
  refine ⟨?_,hl,?_,hh,by simp [partition]⟩
  · simp only [partition,Blocks.join,List.append_assoc]
    exact List.perm_middle.trans (by simpa [Blocks.join,List.append_assoc] using hp.cons x)
  · simpa [partition] using he

theorem sizes (x : α) (xs : List α) :
    (partition x xs).low.length ≤ xs.length ∧ (partition x xs).high.length ≤ xs.length := by
  have h := (split_spec x xs).1.length_eq
  simp only [Blocks.join,List.length_append] at h
  exact ⟨by simpa only [partition] using (show (split x xs).low.length ≤ xs.length by omega),
    by simpa only [partition] using (show (split x xs).high.length ≤ xs.length by omega)⟩

/-- The selected occurrence is moved to the first position. Its index is
reduced modulo the nonempty list length, so every legal tape works. -/
def choose (x : α) (xs : List α) (r : ℕ) : α × List α :=
  let a := x::xs
  let i := r % a.length
  (a[i]?.getD x, a.eraseIdx i)

omit [LinearOrder α] in
theorem choose_perm (x : α) (xs : List α) (r : ℕ) :
    ((choose x xs r).1 :: (choose x xs r).2).Perm (x::xs) := by
  unfold choose
  let a := x::xs
  let i := r % a.length
  have hi : i < a.length := Nat.mod_lt _ (by simp [a])
  change (a[i]?.getD x :: a.eraseIdx i).Perm a
  rw [List.getElem?_eq_getElem hi]
  change (a[i] :: a.eraseIdx i).Perm a
  exact List.getElem_cons_eraseIdx_perm hi

omit [LinearOrder α] in
theorem choose_length (x : α) (xs : List α) (r : ℕ) :
    (choose x xs r).2.length = xs.length := by
  have h := (choose_perm x xs r).length_eq
  simp only [List.length_cons] at h
  omega

/-- An independent tape is represented by a choice function indexed by the
binary recursion path. The path is encoded by children 2j and 2j+1. -/
def quick (tape : ℕ → ℕ) (j : ℕ) : (xs : List α) → List α
  | [] => []
  | x::xs =>
    let c := choose x xs (tape j)
    let b := partition c.1 c.2
    quick tape (2*j) b.low ++ b.same ++ quick tape (2*j+1) b.high
termination_by xs => xs.length
decreasing_by
  all_goals
    have := (sizes c.1 c.2).1
    have := (sizes c.1 c.2).2
    dsimp only [c] at *
    simp only [choose_length] at *
    simp only [List.length_cons]
    omega

theorem quick_spec (tape : ℕ → ℕ) (j : ℕ) (xs : List α) :
    (quick tape j xs).Perm xs ∧ (quick tape j xs).Pairwise (· ≤ ·) := by
  cases xs with
  | nil => simp [quick]
  | cons x xs =>
    rw [quick]
    let c := choose x xs (tape j)
    let b := partition c.1 c.2
    let l := quick tape (2*j) b.low
    let h := quick tape (2*j+1) b.high
    change (l ++ b.same ++ h).Perm (x::xs) ∧ (l ++ b.same ++ h).Pairwise (· ≤ ·)
    obtain ⟨hl,sl⟩ := quick_spec tape (2*j) b.low
    obtain ⟨hh,sh⟩ := quick_spec tape (2*j+1) b.high
    obtain ⟨hp,lo,eq,hi,_⟩ := partition_spec c.1 c.2
    refine ⟨((hl.append_right b.same).append hh).trans (hp.trans (choose_perm x xs (tape j))),?_⟩
    rw [List.pairwise_append]
    refine ⟨?_,sh,?_⟩
    · rw [List.pairwise_append]
      refine ⟨sl, ?_, ?_⟩
      · apply List.pairwise_of_forall_mem_list
        intro a ha z hz
        exact (eq a ha).trans (eq z hz).symm |>.le
      · intro a ha z hz
        rw [eq z hz]
        exact (lo a (hl.mem_iff.mp ha)).le
    · intro a ha z hz
      have ez := hi z (hh.mem_iff.mp hz)
      rcases List.mem_append.mp ha with ha|ha
      · exact (lo a (hl.mem_iff.mp ha)).le.trans ez.le
      · rw [eq a ha]
        exact ez.le
termination_by xs.length
decreasing_by
  all_goals
    have := (sizes c.1 c.2).1
    have := (sizes c.1 c.2).2
    dsimp only [c] at *
    simp only [choose_length] at *
    simp only [List.length_cons]
    omega

/-- Count one classification per nonpivot key. At most two comparisons
are needed for one classification. -/
def splitCost : List α → ℕ
  | [] => 0
  | _::xs => splitCost xs + 1

omit [LinearOrder α] in
@[simp] theorem splitCost_eq (xs : List α) : splitCost xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [splitCost,ih]

/-- Every random choice has the same two-way split on a constant-key
array. Each nontrivial call processes n-1 comparisons and a subproblem
of length n-1. -/
def twoWayEqual : ℕ → ℕ
  | 0 => 0
  | n+1 => n + twoWayEqual n

theorem twoWayEqual_exact (n : ℕ) :
    2 * twoWayEqual n = n * (n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [twoWayEqual, Nat.mul_add,ih,Nat.add_sub_cancel]
    cases n with
    | zero => rfl
    | succ k =>
      rw [Nat.add_sub_cancel]; simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
      omega

/-- If all keys equal the pivot, both strict subproblems are empty. -/
theorem equal_partition (x : α) (xs : List α) (h : ∀ a ∈ xs, a = x) :
    partition x xs = ⟨[],x::xs,[]⟩ := by
  have e : split x xs = ⟨[],xs,[]⟩ := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have ea := h a (by simp)
      subst a
      simp [split,ih (fun a ha => h a (by simp [ha]))]
  simp [partition,e]


/-- Start at path code one to give each recursion node a distinct code. -/
def randomized (tape : ℕ → ℕ) (xs : List α) := quick tape 1 xs

theorem randomized_spec (tape : ℕ → ℕ) (xs : List α) :
    (randomized tape xs).Perm xs ∧ (randomized tape xs).Pairwise (· ≤ ·) :=
  quick_spec tape 1 xs

def randomPartition (x : α) (xs : List α) (i : Fin ((x::xs).length)) : Blocks α :=
  let c := choose x xs i
  partition c.1 c.2

theorem partition_indices (x : α) (xs : List α) (p : ℕ) :
    let b := partition x xs
    let q := p + b.low.length
    let t := q + b.same.length - 1
    let r := p + xs.length
    p ≤ q ∧ q ≤ t ∧ t ≤ r := by
  obtain ⟨hp,_,_,_,hn⟩ := partition_spec x xs
  have n := hp.length_eq
  simp only [Blocks.join,List.length_append,List.length_cons] at n
  have h := List.length_pos_iff.mpr hn
  dsimp only
  omega

end CLRS.Quick.Equal
