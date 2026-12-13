import SearchTrees.Update
import Mathlib.Algebra.BigOperators.Intervals

namespace CLRS.SearchTrees.TreeSort

open Update

variable {α : Type*} [LinearOrder α]

def build : List α → Tree α → Tree α
  | [], t => t
  | x :: xs, t => build xs (insert x t)

def buildCost : List α → Tree α → ℕ
  | [], _ => 0
  | x :: xs, t => insertCost x t + buildCost xs (insert x t)

def sort (xs : List α) : List α := inorder (build xs .empty)

def comparisons (xs : List α) : ℕ := buildCost xs .empty

theorem build_size (xs : List α) (t : Tree α) : size (build xs t) = size t + xs.length := by
  induction xs generalizing t with
  | nil => simp [build]
  | cons x xs ih => simp [build, ih, size_insert, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

theorem build_perm (xs : List α) (t : Tree α) :
    (inorder (build xs t)).Perm (xs ++ inorder t) := by
  induction xs generalizing t with
  | nil => simp [build]
  | cons x xs ih =>
    refine (ih (insert x t)).trans ?_
    have h : (xs ++ x :: inorder t).Perm (x :: (xs ++ inorder t)) := List.perm_middle
    exact ((insert_perm x t).append_left xs).trans h

theorem build_valid (xs : List α) (t : Tree α) (ht : Valid t)
    (distinct : (xs ++ inorder t).Nodup) : Valid (build xs t) := by
  induction xs generalizing t with
  | nil => exact ht
  | cons x xs ih =>
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or] at distinct
    refine ih (insert x t) (insert_valid _ _ ht distinct.1.2) ?_
    have swap : (xs ++ x :: inorder t).Perm (x :: (xs ++ inorder t)) := List.perm_middle
    exact (((insert_perm x t).append_left xs).trans swap).nodup_iff.mpr
      (List.nodup_cons.mpr ⟨by simpa only [List.mem_append, not_or] using distinct.1, distinct.2⟩)

theorem sort_correct (xs : List α) (hx : xs.Nodup) :
    (sort xs).Perm xs ∧ (sort xs).Pairwise (· < ·) := by
  refine ⟨?_, ?_⟩
  · simpa [sort, inorder] using build_perm xs (.empty : Tree α)
  · exact build_valid _ _ (by simp [Valid,inorder]) (by simpa [inorder] using hx)

theorem build_append (xs ys : List α) (t : Tree α) :
    build (xs ++ ys) t = build ys (build xs t) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => exact ih (insert x t)

theorem build_left (xs : List α) (l : Tree α) (x : α) (r : Tree α)
    (h : ∀ a ∈ xs, a < x) :
    build xs (.node l x r) = .node (build xs l) x r := by
  induction xs generalizing l with
  | nil => rfl
  | cons a xs ih =>
    simp only [build, Update.insert, if_pos (h a (by simp))]
    exact ih _ (fun b hb => h b (by simp [hb]))

theorem build_right (xs : List α) (l : Tree α) (x : α) (r : Tree α)
    (h : ∀ a ∈ xs, x < a) :
    build xs (.node l x r) = .node l x (build xs r) := by
  induction xs generalizing r with
  | nil => rfl
  | cons a xs ih =>
    simp only [build, Update.insert, if_neg (not_lt_of_gt (h a (by simp)))]
    exact ih _ (fun b hb => h b (by simp [hb]))

def preKeys : Tree α → List α
  | .empty => []
  | .node l x r => x :: preKeys l ++ preKeys r

omit [LinearOrder α] in
@[simp] theorem prefix_length (t : Tree α) : (preKeys t).length = size t := by
  induction t with
  | empty => rfl
  | node l x r il ir => simp [preKeys, size, il, ir, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem prefix_mem (t : Tree α) (x : α) : x ∈ preKeys t ↔ x ∈ inorder t := by
  induction t with
  | empty => rfl
  | node l y r il ir =>
      simp only [preKeys, inorder, List.mem_cons, List.mem_append, il, ir]
      tauto

theorem build_prefix (t : Tree α) (h : Valid t) : build (preKeys t) .empty = t := by
  induction t with
  | empty => rfl
  | node l x r il ir =>
    obtain ⟨hl, hr, lo, hi⟩ := (valid_node l x r).mp h
    change build (preKeys l ++ preKeys r) (.node .empty x .empty) = _
    rw [build_append, build_left _ _ _ _ (fun a ha => lo a ((prefix_mem _ _).mp ha)), il hl,
      build_right _ _ _ _ (fun a ha => hi a ((prefix_mem _ _).mp ha)), ir hr]

def pathLength : Tree α → ℕ
  | .empty => 0
  | .node l _ r => pathLength l + pathLength r + size l + size r

theorem path_insert (x : α) (t : Tree α) :
    pathLength (insert x t) = pathLength t + insertCost x t := by
  induction t with
  | empty => rfl
  | node l y r il ir =>
    by_cases h : x < y <;> simp [Update.insert, h, pathLength, insertCost, il, ir, size_insert] <;> omega

theorem path_build (xs : List α) (t : Tree α) :
    pathLength (build xs t) = pathLength t + buildCost xs t := by
  induction xs generalizing t with
  | nil => simp [build, buildCost]
  | cons x xs ih => simp [build, buildCost, ih, path_insert, Nat.add_assoc]

theorem comparisons_path (xs : List α) : comparisons xs = pathLength (build xs .empty) := by
  simp [comparisons, path_build, pathLength]

theorem comparisons_prefix (t : Tree α) (h : Valid t) :
    comparisons (preKeys t) = pathLength t := by
  rw [comparisons_path, build_prefix t h]

omit [LinearOrder α] in
theorem height_le_size (t : Tree α) : height t ≤ size t := by
  induction t with
  | empty => rfl
  | node l x r il ir => simp [height, size]; omega

omit [LinearOrder α] in
theorem path_upper (t : Tree α) : pathLength t ≤ size t * height t := by
  induction t with
  | empty => rfl
  | node l x r il ir =>
    have h := le_max_left (height l) (height r)
    have h' := le_max_right (height l) (height r)
    have b := il.trans (Nat.mul_le_mul_left (size l) h)
    have b' := ir.trans (Nat.mul_le_mul_left (size r) h')
    simp only [pathLength, size, height, Nat.mul_succ, Nat.add_mul, Nat.one_mul]
    omega

omit [LinearOrder α] in
theorem path_quadratic (t : Tree α) :
    2 * pathLength t ≤ size t * (size t - 1) := by
  suffices h : 2 * pathLength t + size t ≤ size t * size t by
    cases hsize : size t with
    | zero => simp [hsize] at h ⊢; exact h
    | succ n =>
      rw [hsize] at h
      rw [Nat.succ_sub_one]
      rw [Nat.mul_succ] at h
      omega
  induction t with
  | empty => rfl
  | node l x r il ir =>
    simp only [pathLength, size]
    nlinarith

theorem comparisons_upper (xs : List α) :
    2 * comparisons xs ≤ xs.length * (xs.length-1) := by
  rw [comparisons_path]
  simpa [build_size,size] using path_quadratic (build xs .empty)

def shallow : Tree α → ℕ → ℕ
  | _, 0 => 0
  | .empty, _+1 => 0
  | .node l _ r, k+1 => shallow l k + shallow r k + 1

omit [LinearOrder α] in
theorem shallow_bound (t : Tree α) (k : ℕ) : shallow t k + 1 ≤ 2^k := by
  induction t generalizing k with
  | empty => cases k <;> simp [shallow, Nat.one_le_pow]
  | node l x r il ir =>
    cases k with
    | zero => simp [shallow]
    | succ k =>
      have a := il k
      have b := ir k
      rw [shallow, pow_succ]
      omega

omit [LinearOrder α] in
theorem depth_lower (t : Tree α) (k : ℕ) :
    k * size t ≤ pathLength t + k * shallow t k := by
  induction t generalizing k with
  | empty => simp [size, pathLength]
  | node l x r il ir =>
    cases k with
    | zero => simp
    | succ k =>
      have a := il k
      have b := ir k
      have sa : k * shallow l k ≤ (k+1) * shallow l k :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      have sb : k * shallow r k ≤ (k+1) * shallow r k :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      simp only [size, pathLength, shallow, Nat.mul_add, Nat.one_mul]
      rw [Nat.succ_mul, Nat.succ_mul]
      omega

/-- At most 2^k−1 nodes have depth smaller than k. Building the
tree must pay at least k visits for every remaining node. -/
theorem comparisons_lower (xs : List α) (k : ℕ) :
    k * (xs.length - (2^k - 1)) ≤ comparisons xs := by
  let t := build xs (.empty : Tree α)
  have size' : size t = xs.length := by simp [t,build_size,size]
  have low := depth_lower t k
  rw [size'] at low
  have cap := shallow_bound t k
  have comp : comparisons xs = pathLength t := comparisons_path xs
  rw [comp]
  by_cases hn : 2^k-1 ≤ xs.length
  · have q : k * shallow t k ≤ k * (2^k-1) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_sub_left_distrib]
    omega
  · simp [Nat.sub_eq_zero_of_le (by omega : xs.length ≤ 2^k-1)]

theorem search_after_build (x : α) (xs : List α) (t : Tree α) (h : Valid t)
    (hx : x ∈ inorder t) (nd : (xs ++ inorder t).Nodup) :
    searchNodes x (build xs t) = searchNodes x t := by
  induction xs generalizing t with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or] at nd
    have nd' : (ys ++ inorder (insert y t)).Nodup := by
      have e : (ys ++ y :: inorder t).Perm (y :: (ys ++ inorder t)) := List.perm_middle
      exact (((insert_perm y t).append_left ys).trans e).nodup_iff.mpr
        (List.nodup_cons.mpr ⟨by simpa only [List.mem_append, not_or] using nd.1, nd.2⟩)
    rw [build, ih _ (insert_valid _ _ h nd.1.2) ((mem_insert y x t).mpr (Or.inr hx)) nd']
    exact search_stable _ _ _ hx h

theorem search_insertion_history (x : α) (xs : List α) (t : Tree α) (h : Valid t)
    (fresh : x ∉ inorder t) (nd : (xs ++ inorder (insert x t)).Nodup) :
    searchNodes x (build (x :: xs) t) = insertCost x t + 1 := by
  rw [build, search_after_build _ _ _ (insert_valid _ _ h fresh)
    ((mem_insert x x t).mpr (Or.inl rfl)) nd, search_at_insertion _ _ fresh]

def balanced : ℕ → ℕ → ℕ → Tree ℕ
  | 0, _, _ => .empty
  | _+1, _, 0 => .empty
  | d+1, a, n+1 =>
      .node (balanced d a ((n+1)/2)) (a+(n+1)/2)
        (balanced d (a+(n+1)/2+1) (n-(n+1)/2))

theorem balanced_spec (d a n : ℕ) (fits : n+1 ≤ 2^d) :
    size (balanced d a n) = n ∧ height (balanced d a n) ≤ d ∧ Valid (balanced d a n) ∧
      ∀ x ∈ inorder (balanced d a n), a ≤ x ∧ x < a+n := by
  induction d generalizing a n with
  | zero =>
    have : n = 0 := by simp at fits; omega
    subst n
    simp [balanced, size, height, Valid, inorder]
  | succ d ih =>
    cases n with
    | zero => simp [balanced, size, height, Valid, inorder]
    | succ n =>
      let k := (n+1)/2
      have hkn : k ≤ n := by dsimp [k]; omega
      rw [pow_succ] at fits
      have lk : k + 1 ≤ 2^d := by dsimp [k]; omega
      have rk : n-k+1 ≤ 2^d := by dsimp [k]; omega
      obtain ⟨sl, hl, vl, pl⟩ := ih a k lk
      obtain ⟨sr, hr, vr, pr⟩ := ih (a+k+1) (n-k) rk
      change size (.node (balanced d a k) (a+k) (balanced d (a+k+1) (n-k))) = n+1 ∧ _
      rw [size, sl, sr]
      refine ⟨by omega, ?_, ?_, ?_⟩
      · change max (height (balanced d a k)) (height (balanced d (a+k+1) (n-k))) + 1 ≤ d+1
        omega
      · apply (valid_node _ _ _).mpr
        exact ⟨vl, vr, fun x hx => (pl x hx).2, fun x hx => by have := (pr x hx).1; omega⟩
      · intro x hx
        change x ∈ inorder (balanced d a k) ++ (a+k) :: inorder (balanced d (a+k+1) (n-k)) at hx
        simp only [List.mem_append, List.mem_cons] at hx
        rcases hx with hx | rfl | hx
        · have := pl x hx; omega
        · omega
        · have := pr x hx; omega

theorem balanced_input (d n : ℕ) (fits : n+1 ≤ 2^d) :
    ∃ xs : List ℕ, xs.length = n ∧ xs.Nodup ∧ comparisons xs ≤ n*d := by
  let t := balanced d 0 n
  obtain ⟨sz, ht, val, _⟩ := balanced_spec d 0 n fits
  have tnd : (inorder t).Nodup := val.imp (fun h => h.ne)
  have built := build_perm (preKeys t) (.empty : Tree ℕ)
  rw [build_prefix t val] at built
  have nd : (preKeys t).Nodup := by
    simpa [inorder] using built.nodup_iff.mp tnd
  refine ⟨preKeys t, by simpa using sz, nd, ?_⟩
  rw [comparisons_prefix t val]
  exact (path_upper t).trans (by rw [sz]; exact Nat.mul_le_mul_left _ ht)

def chain_left (a : ℕ) : ℕ → Tree ℕ
  | 0 => .empty
  | n+1 => .node (chain_left a n) (a+n) .empty

theorem chain_left_spec (a n : ℕ) :
    size (chain_left a n) = n ∧
    2 * pathLength (chain_left a n) + n = n*n ∧ Valid (chain_left a n) ∧
    ∀ x ∈ inorder (chain_left a n), x < a+n := by
  induction n with
  | zero => simp [chain_left, size, pathLength, Valid, inorder]
  | succ n ih =>
    obtain ⟨hsize, hp, hv, bound⟩ := ih
    refine ⟨by simp [chain_left, size, hsize], ?_, ?_, ?_⟩
    · simp [chain_left, pathLength, size, hsize]
      nlinarith
    · exact (valid_node _ _ _).mpr ⟨hv, by simp [Valid,inorder], bound,
        by simp [inorder]⟩
    · intro x hx
      simp only [chain_left, inorder, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | rfl
      · have := bound x hx; omega
      · omega

theorem worst_case_input (n : ℕ) :
    ∃ xs : List ℕ, xs.length = n ∧ xs.Nodup ∧ 2 * comparisons xs = n * (n-1) := by
  let t := chain_left 0 n
  obtain ⟨sz, hp, val, bound⟩ := chain_left_spec 0 n
  have built := build_perm (preKeys t) (.empty : Tree ℕ)
  rw [build_prefix t val] at built
  have nd : (preKeys t).Nodup := by
    simpa [inorder] using built.nodup_iff.mp (val.imp (fun h => h.ne))
  refine ⟨preKeys t, by simpa using sz, nd, ?_⟩
  rw [comparisons_prefix t val]
  change 2 * pathLength t + n = n*n at hp
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.succ_sub_one, Nat.mul_succ] at *
    omega

/-- Worst input gives a chain, while median-first input satisfies the
logarithmic bound below. Every input pays at least the displayed depth cost. -/
theorem logarithmic_lower (xs : List α) :
    Nat.log 2 (xs.length / 2) * (xs.length / 2) ≤ comparisons xs := by
  by_cases hn : xs.length / 2 = 0
  · simp [hn]
  · have hb := Nat.pow_log_le_self 2 hn
    exact (Nat.mul_le_mul_left _ (by omega : xs.length / 2 ≤
      xs.length - (2 ^ Nat.log 2 (xs.length/2) - 1))).trans (comparisons_lower xs _)

theorem logarithmic_input (n : ℕ) :
    ∃ xs : List ℕ, xs.length = n ∧ xs.Nodup ∧ comparisons xs ≤ n * Nat.clog 2 (n+1) :=
  balanced_input _ _ (Nat.le_pow_clog (by decide) _)

end CLRS.SearchTrees.TreeSort
