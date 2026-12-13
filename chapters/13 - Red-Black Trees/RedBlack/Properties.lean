import RedBlack.Core

namespace CLRS.RedBlack

def blacken : Tree α → Tree α
  | .empty => .empty
  | .node _ l x r => .node .black l x r

@[simp] theorem blacken_color (t : Tree α) : color (blacken t) = .black := by
  cases t <;> rfl

@[simp] theorem blacken_inorder (t : Tree α) : inorder (blacken t) = inorder t := by
  cases t <;> rfl

theorem blacken_balanced {t : Tree α} {n : ℕ} (h : Balanced t n) :
    Balanced (blacken t) (n + if color t = .red then 1 else 0) := by
  cases h with
  | empty => exact .empty
  | red a b _ _ => exact .black a b
  | black a b => exact .black a b

theorem relaxed_blacken [LT α] {t : Tree α} {n : ℕ} (h : Balanced t n)
    (ord : (inorder t).Pairwise (· < ·)) : Valid (blacken t) :=
  ⟨by simpa using ord, blacken_color _, _, blacken_balanced h⟩

def leafDepths : Tree α → List ℕ
  | .empty => [0]
  | .node _ l _ r => (leafDepths l ++ leafDepths r).map (· + 1)

theorem depth_bounds {t : Tree α} {n : ℕ} (h : Balanced t n) :
    ∀ d ∈ leafDepths t, n + (if color t = .red then 1 else 0) ≤ d ∧ d ≤ height t := by
  induction h with
  | empty => simp [leafDepths, color, height]
  | red hl hr lc rc il ir =>
    intro d hd
    simp only [leafDepths, List.mem_map, List.mem_append] at hd
    obtain ⟨e, he, rfl⟩ := hd
    simp only [color, if_true, height]
    rcases he with he | he
    · have h := il e he
      simp only [lc, reduceCtorEq, if_false, Nat.add_zero] at h
      exact ⟨by omega, Nat.succ_le_succ (h.2.trans (le_max_left ..))⟩
    · have h := ir e he
      simp only [rc, reduceCtorEq, if_false, Nat.add_zero] at h
      exact ⟨by omega, Nat.succ_le_succ (h.2.trans (le_max_right ..))⟩
  | black hl hr il ir =>
    intro d hd
    simp only [leafDepths, List.mem_map, List.mem_append] at hd
    obtain ⟨e, he, rfl⟩ := hd
    simp only [color, reduceCtorEq, if_false, Nat.add_zero, height]
    rcases he with he | he
    · have h := il e he
      exact ⟨by omega, Nat.succ_le_succ (h.2.trans (le_max_left ..))⟩
    · have h := ir e he
      exact ⟨by omega, Nat.succ_le_succ (h.2.trans (le_max_right ..))⟩

theorem any_path_within_twice {t : Tree α} {n : ℕ} (h : Balanced t n)
    {d e : ℕ} (hd : d ∈ leafDepths t) (he : e ∈ leafDepths t) : d ≤ 2 * e := by
  have a := (depth_bounds h d hd).2
  have b := (depth_bounds h e he).1
  have c := height_black_bound h
  omega

theorem size_height_bound (t : Tree α) : size t + 1 ≤ 2 ^ height t := by
  induction t with
  | empty => simp [size, height]
  | node c l x r il ir =>
    have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left (height l) (height r))
    have hr := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right (height l) (height r))
    simp only [height, size, pow_succ]
    omega

theorem max_size {t : Tree α} {k : ℕ} (h : Balanced t k) (black : color t = .black) :
    size t + 1 ≤ 4 ^ k := by
  have h' := height_black_bound h
  simp [black] at h'
  have h'' := (size_height_bound t).trans (Nat.pow_le_pow_right (by decide : 0 < 2) h')
  simpa [pow_mul] using h''

def allBlack (x : α) : ℕ → Tree α
  | 0 => .empty
  | k+1 => .node .black (allBlack x k) x (allBlack x k)

def alternating (x : α) : ℕ → Tree α
  | 0 => .empty
  | k+1 =>
    let t := alternating x k
    let r := Tree.node .red t x t
    .node .black r x r

@[simp] theorem allBlack_color (x : α) (k : ℕ) : color (allBlack x k) = .black := by
  cases k <;> rfl

@[simp] theorem alternating_color (x : α) (k : ℕ) : color (alternating x k) = .black := by
  cases k <;> rfl

theorem allBlack_balanced (x : α) (k : ℕ) : Balanced (allBlack x k) k := by
  induction k with
  | zero => exact .empty
  | succ k ih => exact .black ih ih

theorem alternating_balanced (x : α) (k : ℕ) : Balanced (alternating x k) k := by
  induction k with
  | zero => exact .empty
  | succ k ih =>
    have h := Balanced.red (x:=x) ih ih (alternating_color x k) (alternating_color x k)
    exact .black h h

theorem allBlack_size (x : α) (k : ℕ) : size (allBlack x k) + 1 = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [allBlack, size, pow_succ]; omega

theorem alternating_size (x : α) (k : ℕ) : size (alternating x k) + 1 = 4^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [alternating, size, pow_succ]; omega

def redCount : Tree α → ℕ
  | .empty => 0
  | .node c l _ r => redCount l + redCount r + if c = .red then 1 else 0

def blackCount : Tree α → ℕ
  | .empty => 0
  | .node c l _ r => blackCount l + blackCount r + if c = .black then 1 else 0

theorem red_count_bound {t : Tree α} {k : ℕ} (h : Balanced t k) :
    redCount t ≤ 2 * blackCount t + (if color t = .red then 1 else 0) := by
  induction h with
  | empty => simp [redCount, blackCount, color]
  | red _ _ lc rc il ir =>
    simp [lc] at il
    simp [rc] at ir
    simp only [redCount, blackCount, color, reduceCtorEq, if_true, if_false]
    omega
  | black _ _ il ir =>
    simp only [redCount, blackCount, color, reduceCtorEq, if_true, if_false]
    split at il <;> split at ir <;> omega

theorem allBlack_red (x : α) (k : ℕ) : redCount (allBlack x k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [allBlack, redCount, ih]

theorem alternating_red (x : α) (k : ℕ) :
    redCount (alternating x k) = 2 * blackCount (alternating x k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [alternating, redCount, blackCount]; omega

end CLRS.RedBlack
