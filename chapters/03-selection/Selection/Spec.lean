import Sorting.Insertion

/-! Selection by rank and the three-way partition recurrence. -/

namespace FunctionalDataStructures.Selection

variable {α : Type*} [LinearOrder α]

/-- A canonical sorted representative of the input list. -/
def sortValues (xs : List α) : List α :=
  xs.mergeSort fun x y => decide (x ≤ y)

theorem sortValues_perm (xs : List α) : (sortValues xs).Perm xs :=
  List.mergeSort_perm xs _

theorem sortValues_sorted (xs : List α) : (sortValues xs).Pairwise (· ≤ ·) := by
  simpa only [decide_eq_true_eq] using
    (List.sorted_mergeSort (le := fun (x y : α) => decide (x ≤ y))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total) xs)

@[simp] theorem sortValues_length (xs : List α) : (sortValues xs).length = xs.length :=
  (sortValues_perm xs).length_eq

/-- Zero-based selection. An index outside the list has no result. -/
def select (k : Nat) (xs : List α) : Option α := (sortValues xs)[k]?

/-- The lower of the two middle elements when the length is even. -/
def median (xs : List α) : Option α := select ((xs.length - 1) / 2) xs

def lower (p : α) (xs : List α) : List α := xs.filter fun x => decide (x < p)

def equal (p : α) (xs : List α) : List α := xs.filter fun x => decide (x = p)

def upper (p : α) (xs : List α) : List α := xs.filter fun x => decide (p < x)

@[simp] theorem mem_lower {p x : α} {xs : List α} :
    x ∈ lower p xs ↔ x ∈ xs ∧ x < p := by simp [lower]

@[simp] theorem mem_equal {p x : α} {xs : List α} :
    x ∈ equal p xs ↔ x ∈ xs ∧ x = p := by simp [equal]

@[simp] theorem mem_upper {p x : α} {xs : List α} :
    x ∈ upper p xs ↔ x ∈ xs ∧ p < x := by simp [upper]

theorem lower_length_le (p : α) (xs : List α) : (lower p xs).length ≤ xs.length :=
  List.filter_sublist.length_le

theorem upper_length_le (p : α) (xs : List α) : (upper p xs).length ≤ xs.length :=
  List.filter_sublist.length_le

theorem lower_length_lt {p : α} {xs : List α} (h : p ∈ xs) :
    (lower p xs).length < xs.length := by
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨p, h, by simp⟩

theorem upper_length_lt {p : α} {xs : List α} (h : p ∈ xs) :
    (upper p xs).length < xs.length := by
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨p, h, by simp⟩

theorem select_mem {k : Nat} {xs : List α} {a : α} (h : select k xs = some a) :
    a ∈ xs := (sortValues_perm xs).mem_iff.mp (List.mem_of_getElem? h)

theorem select_some_of_lt {k : Nat} {xs : List α} (h : k < xs.length) :
    ∃ a, select k xs = some a := by
  have hk : k < (sortValues xs).length := by simpa using h
  exact ⟨(sortValues xs)[k], by simp [select, getElem?_pos, hk]⟩

@[simp] theorem select_eq_none_iff {k : Nat} {xs : List α} :
    select k xs = none ↔ xs.length ≤ k := by
  simp [select, List.getElem?_eq_none_iff]

theorem select_index_lt {k : Nat} {xs : List α} {a : α} (h : select k xs = some a) :
    k < xs.length := by
  by_contra hn
  rw [select_eq_none_iff.mpr (le_of_not_gt hn)] at h
  cases h

theorem median_mem {xs : List α} {a : α} (h : median xs = some a) : a ∈ xs := select_mem h

theorem median_some_of_ne_nil {xs : List α} (h : xs ≠ []) : ∃ a, median xs = some a := by
  have hlen := List.length_pos_iff.mpr h
  exact select_some_of_lt (by omega)

/-- The sorted representative is invariant under permutation (Lemma 3.3). -/
theorem sortValues_eq_of_perm {xs ys : List α} (h : xs.Perm ys) :
    sortValues xs = sortValues ys :=
  FunctionalDataStructures.Sorting.sorted_perm_unique (sortValues_sorted xs) (sortValues_sorted ys)
    ((sortValues_perm xs).trans (h.trans (sortValues_perm ys).symm))

theorem select_perm (k : Nat) {xs ys : List α} (h : xs.Perm ys) :
    select k xs = select k ys := by simp only [select, sortValues_eq_of_perm h]

theorem select_of_sorted_perm (k : Nat) {xs ys : List α} (hp : ys.Perm xs)
    (hs : ys.Pairwise (· ≤ ·)) : select k xs = ys[k]? := by
  have h := FunctionalDataStructures.Sorting.sorted_perm_unique (sortValues_sorted xs) hs ((sortValues_perm xs).trans hp.symm)
  simp only [select, h]

theorem select_sorted (k : Nat) {xs : List α} (h : xs.Pairwise (· ≤ ·)) :
    select k xs = xs[k]? :=
  select_of_sorted_perm k (List.Perm.refl _) h

theorem sortValues_eq_of_multiset_eq {xs ys : List α} (h : (xs : Multiset α) = ys) :
    sortValues xs = sortValues ys := sortValues_eq_of_perm (Multiset.coe_eq_coe.mp h)

theorem select_of_multiset_eq (k : Nat) {xs ys : List α} (h : (xs : Multiset α) = ys) :
    select k xs = select k ys := select_perm k (Multiset.coe_eq_coe.mp h)


/-- The strict lower and upper slices lie before and after the selected position. -/
theorem rank_sublist_of_sorted {xs : List α} {k : Nat} {a : α}
    (hs : xs.Pairwise (· ≤ ·)) (ha : xs[k]? = some a) :
    (lower a xs).Sublist (xs.take k) ∧ (upper a xs).Sublist (xs.drop (k + 1)) := by
  induction xs generalizing k with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    cases k with
    | zero =>
      have heq : x = a := by simpa using ha
      subst x
      have hlo : lower a xs = [] := by
        apply List.filter_eq_nil_iff.mpr
        exact fun y hy => by simpa using not_lt_of_ge (hhead y hy)
      refine ⟨?_, ?_⟩
      · rw [show lower a (a :: xs) = lower a xs by simp [lower], hlo]
        exact List.nil_sublist _
      · rw [show upper a (a :: xs) = upper a xs by simp [upper]]
        exact List.filter_sublist
    | succ k =>
      have h : xs[k]? = some a := ha
      obtain ⟨hl, hu⟩ := ih htail h
      have hxa : x ≤ a := hhead a (List.mem_of_getElem? h)
      constructor
      · by_cases hlt : x < a
        · simpa [lower, hlt] using hl.cons₂ x
        · simpa [lower, hlt] using hl.cons x
      · simpa [upper, not_lt_of_ge hxa] using hu

theorem select_rank {k : Nat} {xs : List α} {a : α} (h : select k xs = some a) :
    (lower a xs).length ≤ k ∧ (upper a xs).length < xs.length - k := by
  have hp := sortValues_perm xs
  have hl := (hp.filter fun x => decide (x < a)).length_eq
  have hu := (hp.filter fun x => decide (a < x)).length_eq
  change (lower a (sortValues xs)).length = (lower a xs).length at hl
  change (upper a (sortValues xs)).length = (upper a xs).length at hu
  obtain ⟨hlo, hhi⟩ := rank_sublist_of_sorted (sortValues_sorted xs) h
  have hlo' := hlo.length_le
  have hhi' := hhi.length_le
  simp only [hl, hu, List.length_take, List.length_drop, sortValues_length] at hlo' hhi'
  have hk := select_index_lt h
  omega

/-- The rank specification uses strict counts and respects duplicate entries. -/
def HasRank (a : α) (k : Nat) (xs : List α) : Prop :=
  (lower a xs).length ≤ k ∧ (upper a xs).length < xs.length - k

theorem hasRank_iff_multiset (a : α) (k : Nat) (xs : List α) :
    HasRank a k xs ↔
      ((xs : Multiset α).filter fun z => z < a).card ≤ k ∧
        ((xs : Multiset α).filter fun z => a < z).card < xs.length - k := by
  simp [HasRank, lower, upper]

private theorem not_two_ranks_of_lt {x y : α} {xs : List α} {k : Nat} (hxy : x < y)
    (hx : HasRank x k xs) (hy : HasRank y k xs) : False := by
  let p : α → Bool := fun z => decide (x < z)
  have hc := (List.filter_append_perm p xs).length_eq
  simp only [List.length_append] at hc
  change (upper x xs).length + (xs.filter fun z => !p z).length = xs.length at hc
  have hm : (xs.filter fun z => !p z).length ≤ (lower y xs).length := by
    change (xs.filter fun z => !p z).length ≤ (xs.filter fun z => decide (z < y)).length
    simp only [← List.countP_eq_length_filter]
    apply List.countP_mono_left
    intro z _ hz
    have hz' : z ≤ x := by simpa [p, not_lt] using hz
    simpa using lt_of_le_of_lt hz' hxy
  unfold HasRank at hx hy
  omega

/-- Theorem 3.1. The multiplicity-sensitive rank determines a unique value. -/
theorem rank_unique {k : Nat} {xs : List α} {x y : α}
    (hx : HasRank x k xs) (hy : HasRank y k xs) : x = y := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact (not_two_ranks_of_lt hlt hx hy).elim
  · rfl
  · exact (not_two_ranks_of_lt hgt hy hx).elim

/-- Theorem 3.2 and its converse. -/
theorem select_eq_some_iff_rank {k : Nat} {xs : List α} {a : α} :
    select k xs = some a ↔ HasRank a k xs := by
  constructor
  · exact select_rank
  · intro h
    have h' := h.2
    have hk : k < xs.length := by omega
    obtain ⟨b, hb⟩ := select_some_of_lt hk
    simpa only [rank_unique (select_rank hb) h] using hb

theorem median_halves {xs : List α} {a : α} (h : median xs = some a) :
    (lower a xs).length ≤ xs.length / 2 ∧ (upper a xs).length ≤ xs.length / 2 := by
  have h' : select ((xs.length - 1) / 2) xs = some a := h
  obtain ⟨hl, hu⟩ := select_rank h'
  omega

theorem sortValues_append {xs ys : List α} (h : ∀ a ∈ xs, ∀ b ∈ ys, a ≤ b) :
    sortValues (xs ++ ys) = sortValues xs ++ sortValues ys := by
  apply FunctionalDataStructures.Sorting.sorted_perm_unique (sortValues_sorted _)
  · refine List.pairwise_append.mpr ⟨sortValues_sorted xs, sortValues_sorted ys, ?_⟩
    exact fun a ha b hb => h a ((sortValues_perm xs).mem_iff.mp ha)
      b ((sortValues_perm ys).mem_iff.mp hb)
  · exact (sortValues_perm _).trans ((sortValues_perm xs).append (sortValues_perm ys)).symm

/-- Lemma 3.4. Selection in an ordered concatenation. -/
theorem select_append (k : Nat) (xs ys : List α) (h : ∀ a ∈ xs, ∀ b ∈ ys, a ≤ b) :
    select k (xs ++ ys) = if k < xs.length then select k xs else select (k - xs.length) ys := by
  simp only [select, sortValues_append h, List.getElem?_append, sortValues_length]

theorem partition_perm (p : α) (xs : List α) :
    (lower p xs ++ equal p xs ++ upper p xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    rcases lt_trichotomy x p with hlt | rfl | hgt
    · simpa [lower, equal, upper, hlt, ne_of_lt hlt, not_lt_of_ge (le_of_lt hlt)] using ih.cons x
    · have h := List.perm_cons_append_cons x (l₁ := lower x xs)
          (l₂ := equal x xs ++ upper x xs) (List.Perm.refl _)
      have hi := h.symm.trans ((List.append_assoc .. ▸ ih).cons x)
      simpa [lower, equal, upper, List.append_assoc] using hi
    · have h := List.perm_cons_append_cons x (l₁ := lower p xs ++ equal p xs)
          (l₂ := upper p xs) (List.Perm.refl _)
      simpa [lower, equal, upper, hgt, ne_of_gt hgt, not_lt_of_ge (le_of_lt hgt)]
        using h.symm.trans (ih.cons x)

theorem partition_lengths (p : α) (xs : List α) :
    (lower p xs).length + (equal p xs).length + (upper p xs).length = xs.length := by
  simpa only [List.length_append] using (partition_perm p xs).length_eq

theorem select_equal {p : α} {k : Nat} {xs : List α} (h : k < (equal p xs).length) :
    select k (equal p xs) = some p := by
  obtain ⟨a, ha⟩ := select_some_of_lt h
  have he := (mem_equal.mp (select_mem ha)).2
  simpa only [he] using ha

/-- Theorem 3.5. This identity allows a pivot that does not occur in the input. -/
theorem select_partition_all {k : Nat} {xs : List α} (p : α) :
    select k xs =
      if k < (lower p xs).length then select k (lower p xs)
      else if k < (lower p xs).length + (equal p xs).length then some p
      else select (k - (lower p xs).length - (equal p xs).length) (upper p xs) := by
  have h1 : ∀ a ∈ lower p xs, ∀ b ∈ equal p xs ++ upper p xs, a ≤ b := by
    intro a ha b hb
    have hap := (mem_lower.mp ha).2
    rcases List.mem_append.mp hb with hb | hb
    · exact le_of_lt ((mem_equal.mp hb).2.symm ▸ hap)
    · exact le_of_lt (lt_trans hap (mem_upper.mp hb).2)
  have h2 : ∀ a ∈ equal p xs, ∀ b ∈ upper p xs, a ≤ b := by
    intro a ha b hb
    rw [(mem_equal.mp ha).2]
    exact le_of_lt (mem_upper.mp hb).2
  have hp := select_perm k (partition_perm p xs).symm
  rw [List.append_assoc] at hp
  rw [hp, select_append k _ _ h1]
  split
  · rfl
  · rename_i hn
    rw [select_append (k - (lower p xs).length) _ _ h2]
    split <;> rename_i hm
    · have ht : k < (lower p xs).length + (equal p xs).length := by omega
      simp only [if_pos ht]
      exact select_equal hm
    · have ht : ¬ k < (lower p xs).length + (equal p xs).length := by omega
      simp only [if_neg ht]

theorem select_partition {k : Nat} {xs : List α} (_h : k < xs.length) (p : α) :
    select k xs =
      if k < (lower p xs).length then select k (lower p xs)
      else if k < (lower p xs).length + (equal p xs).length then some p
      else select (k - (lower p xs).length - (equal p xs).length) (upper p xs) :=
  select_partition_all p

end FunctionalDataStructures.Selection
