import OrderStats.DetGroup

/-! # Rank and strict partitions -/
namespace CLRS.OrderStats.Det

variable {α : Type*} [LinearOrder α]

def countLT (x : α) (xs : List α) := xs.countP (fun y => decide (y < x))
def countLE (x : α) (xs : List α) := xs.countP (fun y => decide (y ≤ x))
def IsRank (xs : List α) (i : ℕ) (x : α) : Prop := countLT x xs ≤ i ∧ i < countLE x xs

def low (x : α) (xs : List α) := xs.filter (fun y => decide (y < x))
def high (x : α) (xs : List α) := xs.filter (fun y => decide (x < y))

theorem countLT_eq (x : α) (xs : List α) : countLT x xs = (low x xs).length := by
  rw [countLT,low,List.countP_eq_length_filter]

theorem split_length (x : α) (xs : List α) : countLE x xs + (high x xs).length = xs.length := by
  induction xs with
  | nil => simp [countLE,high]
  | cons y ys ih =>
    by_cases h : y ≤ x
    · simp [countLE,high,h, not_lt.mpr h,List.countP_cons] at *
      omega
    · simp [countLE,high,h,lt_of_not_ge h,List.countP_cons] at *
      omega

omit [LinearOrder α] in
theorem filter_shrinks {p : α → Bool} {x : α} {xs : List α}
    (h : x ∈ xs) (hp : p x = false) : (xs.filter p).length < xs.length := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with e|e
    · subst y
      simp [hp]
      have := List.length_filter_le p ys
      omega
    · have h := ih e
      cases z : p y <;> simp only [List.filter_cons,z,if_false,if_true,Bool.false_eq_true,List.length_cons] <;> omega

theorem low_shrinks {x : α} {xs : List α} (h : x ∈ xs) :
    (low x xs).length < xs.length := filter_shrinks h (by simp)

theorem high_shrinks {x : α} {xs : List α} (h : x ∈ xs) :
    (high x xs).length < xs.length := filter_shrinks h (by simp)

omit [LinearOrder α] in
theorem count_mono {p q : α → Bool} (xs : List α) (h : ∀ a, p a = true → q a = true) :
    xs.countP p ≤ xs.countP q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases e : p x
    · simp [e]; omega
    · simp [e,h x e,ih]

omit [LinearOrder α] in
theorem count_eq_le {p q : α → Bool} (xs : List α) (h : ∀ a ∈ xs, p a = q a) :
    xs.countP p = xs.countP q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons, h x (by simp), ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

theorem rank_mem {xs : List α} {i : ℕ} {x : α} (h : IsRank xs i x) : x ∈ xs := by
  by_contra e
  have E : countLT x xs = countLE x xs := by
    apply count_eq_le
    intro a ha
    simp only [decide_eq_decide]
    exact ⟨le_of_lt,fun h => lt_of_le_of_ne h (fun he => e (he ▸ ha))⟩
  have := h.1
  have := h.2
  omega

theorem low_rank {xs : List α} {p x : α} {i : ℕ}
    (h : IsRank (low p xs) i x) : IsRank xs i x := by
  have hx : x < p := of_decide_eq_true (List.mem_filter.mp (rank_mem h)).2
  have eq (z : α → Bool) (bound : ∀ t, z t = true → t ≤ x) :
      (low p xs).countP z = xs.countP z := by
    rw [low,List.countP_filter]
    apply count_eq_le
    intro a _
    cases H : z a
    · simp [H]
    · simp [H,(bound a H).trans_lt hx]
  unfold IsRank countLT countLE at *
  rwa [eq _ (fun t H => (show t < x from of_decide_eq_true H).le),
    eq _ (fun _ H => of_decide_eq_true H)] at h

theorem high_rank {xs : List α} {p x : α} {i : ℕ}
    (h : countLE p xs ≤ i) (hx : IsRank (high p xs) (i-countLE p xs) x) :
    IsRank xs i x := by
  have hp : p < x := of_decide_eq_true (List.mem_filter.mp (rank_mem hx)).2
  have eq (z : α → Bool) (bound : ∀ t, t ≤ p → z t = true) :
      xs.countP z = countLE p xs + (high p xs).countP z := by
    clear h hx hp
    induction xs with
    | nil => simp [countLE,high]
    | cons a xs ih =>
      by_cases E : a ≤ p
      · simp [countLE,high,E,not_lt.mpr E,List.countP_cons,bound a E] at *
        omega
      · simp [countLE,high,E,lt_of_not_ge E,List.countP_cons] at *
        omega
  obtain ⟨hl,hu⟩ := hx
  unfold countLT at hl
  change i-countLE p xs < (high p xs).countP (fun y => decide (y ≤ x)) at hu
  change xs.countP (fun y => decide (y < x)) ≤ i ∧ i < xs.countP (fun y => decide (y ≤ x))
  rw [eq _ (fun a ha => decide_eq_true (ha.trans_lt hp)),
    eq _ (fun a ha => decide_eq_true (ha.trans hp.le))]
  exact ⟨by omega, by omega⟩

theorem rank_perm {xs ys : List α} {x : α} {i : ℕ} (p : xs.Perm ys) :
    IsRank xs i x ↔ IsRank ys i x := by
  unfold IsRank countLT countLE
  rw [p.countP_eq _,p.countP_eq _]

omit [LinearOrder α] in
theorem count_prefix {xs : List α} {i : ℕ} (hi : i < xs.length) (p : α → Bool)
    (h : ∀ j (hj : j < xs.length), j ≤ i → p xs[j] = true) :
    i+1 ≤ xs.countP p := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have H := h 0 (by simp) (Nat.zero_le _)
    change p x = true at H
    cases i with
    | zero => simp [List.countP_cons,H]
    | succ i =>
      have q := ih (i:=i) (by simpa using hi)
        (fun j hj hji => h (j+1) (by simpa using hj) (by omega))
      simp only [List.countP_cons,H,if_true]
      omega

omit [LinearOrder α] in
theorem count_suffix {xs : List α} {i : ℕ} (hi : i < xs.length) (p : α → Bool)
    (h : ∀ j (hj : j < xs.length), i ≤ j → p xs[j] = false) :
    xs.countP p ≤ i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      have H := h 0 (by simp) le_rfl
      change p x = false at H
      simp only [List.countP_cons,H,if_false,Bool.false_eq_true,Nat.zero_add]
      by_cases q : xs.length = 0
      · simp [List.length_eq_zero_iff.mp q]
      · exact ih (i:=0) (by omega) (fun j hj _ => h (j+1) (by simpa using hj) (by omega))
    | succ i =>
      have q := ih (i:=i) (by simpa using hi)
        (fun j hj hij => h (j+1) (by simpa using hj) (by omega))
      simp only [List.countP_cons]
      split <;> omega

theorem sorted_rank {xs : List α} {i : ℕ} (h : xs.Pairwise (· ≤ ·))
    (hi : i < xs.length) : IsRank xs i xs[i] := by
  have h := List.pairwise_iff_getElem.mp h
  constructor
  · apply count_suffix hi
    intro j hj hij
    apply decide_eq_false
    exact not_lt_of_ge (by
      rcases hij.eq_or_lt with e|e
      · subst j; exact le_rfl
      · exact h i j hi hj e)
  · exact count_prefix hi _ (fun j hj hj' => decide_eq_true (by
      rcases hj'.eq_or_lt with e|e
      · subst j; exact le_rfl
      · exact h j i hj hi e))

theorem sorted_get_rank (xs : List α) {i : ℕ} {x : α}
    (h : (xs.insertionSort (· ≤ ·))[i]? = some x) : IsRank xs i x := by
  have p := List.perm_insertionSort (· ≤ ·) xs
  apply (rank_perm p).mp
  have E := List.getElem?_eq_some_iff.mp h
  obtain ⟨hi,e⟩ := E
  rw [← e]
  exact sorted_rank (List.sorted_insertionSort _ _) hi

end CLRS.OrderStats.Det
