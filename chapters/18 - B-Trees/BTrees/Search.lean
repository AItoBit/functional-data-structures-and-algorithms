import Mathlib.Data.List.Sort

namespace CLRS.BTrees.Search

/- A page has a first child and an ordered chain of separator/right-child
pairs. The sentinel represents the absence of a child at leaf level. -/
mutual
  inductive Page (α : Type)
    | absent
    | node (first : Page α) (entries : Entries α)

  inductive Entries (α : Type)
    | endPage
    | link (key : α) (right : Page α) (next : Entries α)
end

mutual
  def Page.keys : Page α → List α
    | .absent => []
    | .node c es => es.keys c
  termination_by p => sizeOf p
  decreasing_by simp_wf; omega

  def Entries.keys : Entries α → Page α → List α
    | .endPage, c => c.keys
    | .link k r es, c => c.keys ++ k :: es.keys r
  -- Each step consumes either a page or one entry.
  termination_by es c => sizeOf es + sizeOf c
  decreasing_by all_goals simp_all <;> omega
end


mutual
  def Page.find [LinearOrder α] (x : α) : Page α → Bool
    | .absent => false
    | .node c es => es.find x c
  termination_by p => sizeOf p
  decreasing_by simp_wf; omega

  def Entries.find [LinearOrder α] (x : α) : Entries α → Page α → Bool
    | .endPage, c => c.find x
    | .link k r es, c =>
      if x < k then c.find x
      else if x = k then true
      else es.find x r
  termination_by es c => sizeOf es + sizeOf c
  decreasing_by all_goals simp_all <;> omega
end

mutual
  theorem Page.find_spec [LinearOrder α] (x : α) (p : Page α)
      (ord : p.keys.Pairwise (· < ·)) : p.find x = true ↔ x ∈ p.keys := by
    cases hp : p with
    | absent => simp [Page.find, Page.keys]
    | node c es =>
      simpa only [Page.find, Page.keys] using Entries.find_spec x es c (by rw [hp, Page.keys] at ord; exact ord)
  termination_by sizeOf p
  decreasing_by simp_all; omega

  theorem Entries.find_spec [LinearOrder α] (x : α) (es : Entries α) (c : Page α)
      (ord : (es.keys c).Pairwise (· < ·)) : es.find x c = true ↔ x ∈ es.keys c := by
    cases he : es with
    | endPage =>
      simpa only [Entries.find, Entries.keys] using Page.find_spec x c (by rw [he, Entries.keys] at ord; exact ord)
    | link k r es =>
      rw [he, Entries.keys, List.pairwise_append, List.pairwise_cons] at ord
      obtain ⟨left, ⟨rightKeys, right⟩, cross⟩ := ord
      rw [Entries.find, Entries.keys, List.mem_append, List.mem_cons]
      by_cases h : x < k
      · rw [if_pos h, Page.find_spec x c left]
        have hr : x ∉ es.keys r := fun hx => (lt_asymm h (rightKeys x hx))
        simp [ne_of_lt h, hr]
      · rw [if_neg h]
        by_cases e : x = k
        · simp [e]
        · rw [if_neg e, Entries.find_spec x es r right]
          have hl : x ∉ c.keys := fun hx => h (cross x hx k (by simp))
          simp [e, hl]
  termination_by sizeOf es + sizeOf c
  decreasing_by all_goals simp_all <;> omega
end


/-- Descend through first-child pointers, with the first separator as
the answer on a leaf. -/
def Page.minimum : Page α → Option α
  | .absent => none
  | .node c .endPage => c.minimum
  | .node c (.link k _ _) => c.minimum.or (some k)

theorem Page.minimum_spec (p : Page α) : p.minimum = p.keys.head? := by
  cases hp : p with
  | absent => simp [Page.minimum, Page.keys]
  | node c es =>
    cases es with
    | endPage => simpa [Page.minimum, Page.keys, Entries.keys] using c.minimum_spec
    | link k r es => simp [Page.minimum, Page.keys, Entries.keys, c.minimum_spec]
termination_by sizeOf p
decreasing_by all_goals simp_all; omega

mutual
  def Page.predecessor [LinearOrder α] (x : α) : Page α → Option α
    | .absent => none
    | .node c es => es.predecessor x c
  termination_by p => sizeOf p
  decreasing_by simp_wf; omega

  def Entries.predecessor [LinearOrder α] (x : α) : Entries α → Page α → Option α
    | .endPage, c => c.predecessor x
    | .link k r es, c =>
      if k < x then (es.predecessor x r).or (some k)
      else c.predecessor x
  termination_by es c => sizeOf es + sizeOf c
  decreasing_by all_goals simp_all <;> omega
end

mutual
  theorem Page.predecessor_spec [LinearOrder α] (x : α) (p : Page α)
      (ord : p.keys.Pairwise (· < ·)) :
      p.predecessor x = (p.keys.filter fun y => decide (y < x)).getLast? := by
    cases hp : p with
    | absent => simp [Page.predecessor, Page.keys]
    | node c es =>
      have ho : (es.keys c).Pairwise (· < ·) := by rw [hp, Page.keys] at ord; exact ord
      simpa only [Page.predecessor, Page.keys] using Entries.predecessor_spec x es c ho
  termination_by sizeOf p
  decreasing_by simp_all; omega

  theorem Entries.predecessor_spec [LinearOrder α] (x : α) (es : Entries α) (c : Page α)
      (ord : (es.keys c).Pairwise (· < ·)) :
      es.predecessor x c = ((es.keys c).filter fun y => decide (y < x)).getLast? := by
    cases he : es with
    | endPage =>
      have ho : c.keys.Pairwise (· < ·) := by rw [he, Entries.keys] at ord; exact ord
      simpa only [Entries.predecessor, Entries.keys] using Page.predecessor_spec x c ho
    | link k r es =>
      rw [he, Entries.keys, List.pairwise_append, List.pairwise_cons] at ord
      obtain ⟨left, ⟨rightKeys, right⟩, cross⟩ := ord
      rw [Entries.predecessor, Entries.keys, List.filter_append, List.getLast?_append]
      by_cases h : k < x
      · rw [if_pos h, Entries.predecessor_spec x es r right]
        simp only [List.filter_cons, decide_eq_true h, if_true]
        cases hr : (List.filter (fun y => decide (y < x)) (es.keys r)) with
        | nil => simp
        | cons z zs =>
          cases hz : (z :: zs).getLast? with
          | none => have := List.getLast?_eq_none_iff.mp hz; contradiction
          | some v => simp [hz]
      · have hr : ((es.keys r).filter fun y => decide (y < x)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro y hy hb
          exact h ((rightKeys y hy).trans (of_decide_eq_true hb))
        simp [h, hr, Page.predecessor_spec x c left]
  termination_by sizeOf es + sizeOf c
  decreasing_by all_goals simp_all <;> omega
end


/-- The selected child or the index of the separator that matched the key.
Child and separator indices are zero-based. -/
def Entries.select [LinearOrder α] (x : α) : Entries α → Page α → ℕ → Sum ℕ (ℕ × Page α)
  | .endPage, c, i => .inr (i,c)
  | .link k r es, c, i =>
    if x < k then .inr (i,c)
    else if x = k then .inl i
    else es.select x r (i+1)

theorem Entries.select_spec [LinearOrder α] (x : α) (es : Entries α) (c : Page α) (i : ℕ) :
    (match es.select x c i with
      | .inl _ => true
      | .inr (_, child) => child.find x) = es.find x c := by
  cases hs : es with
  | endPage => simp [Entries.select, Entries.find]
  | link k r es =>
    by_cases h : x < k
    · simp [Entries.select, Entries.find, h]
    · by_cases eq : x = k
      · simp [Entries.select, Entries.find, h, eq]
      · simpa [Entries.select, Entries.find, h, eq] using Entries.select_spec x es r (i+1)
termination_by sizeOf es
decreasing_by simp_all; omega

theorem Entries.selected_child_smaller [LinearOrder α] (x : α) (es : Entries α)
    (c : Page α) (i j : ℕ) (child : Page α)
    (eq : es.select x c i = .inr (j,child)) :
    sizeOf child ≤ sizeOf es + sizeOf c := by
  cases hs : es with
  | endPage =>
    simp [hs, Entries.select] at eq
    rw [← eq.2]
    omega
  | link k r es =>
    by_cases h : x < k
    · simp [hs, Entries.select, h] at eq
      rw [← eq.2]
      omega
    · by_cases he : x = k
      · simp [hs, Entries.select, h, he] at eq
      · simp only [hs, Entries.select, if_neg h, if_neg he] at eq
        have := Entries.selected_child_smaller x es r (i+1) j child eq
        simp_wf
        omega
termination_by sizeOf es
decreasing_by simp_all; omega

/-- Return the path of child indices from the root and the slot in the
matching page, as in B-TREE-SEARCH. -/
def Page.lookup [LinearOrder α] (x : α) : Page α → Option (List ℕ × ℕ)
  | .absent => none
  | .node c es =>
    match _he : es.select x c 0 with
    | .inl i => some ([],i)
    | .inr (i,child) => (child.lookup x).map fun (path,j) => (i::path,j)
termination_by p => sizeOf p
decreasing_by
  have := Entries.selected_child_smaller _ _ _ _ _ _ _he
  simp_wf
  omega

theorem Page.lookup_spec [LinearOrder α] (x : α) (p : Page α) :
    (p.lookup x).isSome = p.find x := by
  cases hp : p with
  | absent => simp [Page.lookup, Page.find]
  | node c es =>
    have e := Entries.select_spec x es c 0
    rw [Page.lookup, Page.find]
    cases he : es.select x c 0 with
    | inl i => simpa [he] using e
    | inr pair =>
      rcases pair with ⟨i,child⟩
      have := Entries.selected_child_smaller x es c 0 i child he
      rw [he] at e
      have hc := (Page.lookup_spec x child).trans e
      cases hl : Page.lookup x child <;> simpa [hl] using hc
termination_by sizeOf p
decreasing_by simp_all; omega

end CLRS.BTrees.Search
