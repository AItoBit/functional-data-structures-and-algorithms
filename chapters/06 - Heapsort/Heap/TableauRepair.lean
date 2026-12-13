import Heap.Tableau

namespace CLRS.Heap.Tableau

variable {α : Type*} [LinearOrder α]

theorem before_trans {p q r} (h : Before p q) (g : Before q r) : Before p r :=
  ⟨h.1.trans g.1,h.2.trans g.2⟩

theorem before_antisymm {p q} (h : Before p q) (g : Before q p) : p = q :=
  Prod.ext (Nat.le_antisymm h.1 g.1) (Nat.le_antisymm h.2 g.2)

theorem inside_before {m n p q} (h : Before p q) (g : Inside m n q) : Inside m n p :=
  ⟨h.1.trans_lt g.1,h.2.trans_lt g.2⟩

def put (A : Grid α) (p : Cell) (v : α) : Grid α :=
  fun q => if q = p then v else A q

def swap (A : Grid α) (p q : Cell) : Grid α := put (put A p (A q)) q (A p)

def down (p : Cell) : Cell := (p.1+1,p.2)
def right (p : Cell) : Cell := (p.1,p.2+1)

instance (m n : ℕ) (p : Cell) : Decidable (Inside m n p) := by
  unfold Inside; infer_instance

/-- Among existing southeast neighbors, choose the smaller one. -/
def next (m n : ℕ) (A : Grid α) (p : Cell) : Option Cell :=
  if Inside m n (down p) then
    if Inside m n (right p) then
      if A (down p) ≤ A (right p) then some (down p) else some (right p)
    else some (down p)
  else if Inside m n (right p) then some (right p) else none

def Gap (m n : ℕ) (A : Grid α) (p : Cell) : Prop :=
  (∀ a b, Inside m n b → Before a b → a ≠ p → b ≠ p → A a ≤ A b) ∧
  (∀ a, Before a p → a ≠ p → A a ≤ A p)

theorem next_inside {m n} {A : Grid α} {p q} (h : next m n A p = some q) :
    Inside m n q ∧ (q = down p ∨ q = right p) := by
  unfold next at h
  split at h
  · next hd =>
    split at h
    · next hr =>
      split at h
      · exact ⟨(Option.some.inj h) ▸ hd,Or.inl (Option.some.inj h).symm⟩
      · exact ⟨(Option.some.inj h) ▸ hr,Or.inr (Option.some.inj h).symm⟩
    · exact ⟨(Option.some.inj h) ▸ hd,Or.inl (Option.some.inj h).symm⟩
  · split at h
    · next hr => exact ⟨(Option.some.inj h) ▸ hr,Or.inr (Option.some.inj h).symm⟩
    · contradiction

theorem next_min {m n} {A : Grid α} {p q} (h : next m n A p = some q)
    (t : Cell) (ht : Inside m n t) (ht' : t = down p ∨ t = right p) : A q ≤ A t := by
  unfold next at h
  split at h
  · next hd =>
    split at h
    · next hr =>
      split at h
      · next hle => cases Option.some.inj h; rcases ht' with e|e <;> subst t <;> first | exact le_rfl | assumption
      · next hle =>
        cases Option.some.inj h
        rcases ht' with e|e <;> subst t
        · exact le_of_not_ge hle
        · exact le_rfl
    · next hr =>
      cases Option.some.inj h
      rcases ht' with e|e <;> subst t
      · exact le_rfl
      · contradiction
  · next hd =>
    split at h
    · cases Option.some.inj h
      rcases ht' with e|e <;> subst t
      · contradiction
      · exact le_rfl
    · contradiction

theorem down_before (p) : Before p (down p) := ⟨Nat.le_succ _,le_rfl⟩
theorem right_before (p) : Before p (right p) := ⟨le_rfl,Nat.le_succ _⟩
theorem down_ne (p) : down p ≠ p := fun h => by have := congrArg Prod.fst h; simp [down] at this
theorem right_ne (p) : right p ≠ p := fun h => by have := congrArg Prod.snd h; simp [right] at this

theorem cover {p b} (h : Before p b) (ne : b ≠ p) :
    Before (down p) b ∨ Before (right p) b := by
  obtain ⟨h1,h2⟩ := h
  by_cases t : p.1 < b.1
  · exact Or.inl ⟨t,h2⟩
  right
  refine ⟨h1,?_⟩
  have hn := fun z : b.2 = p.2 => ne (Prod.ext (by omega) z)
  have t : b.2 ≠ p.2 := hn
  exact (show p.2 < b.2 by omega)

theorem next_exists {m n} {A : Grid α} {p b}
    (hb : Inside m n b) (pb : Before p b) (hn : b ≠ p) :
    ∃ q, next m n A p = some q := by
  rcases cover pb hn with h|h
  · have hd := inside_before h hb
    unfold next; rw [if_pos hd]
    split <;> first | split <;> exact ⟨_,rfl⟩ | exact ⟨_,rfl⟩
  · have hr := inside_before h hb
    unfold next; rw [if_pos hr]
    split <;> first | split <;> exact ⟨_,rfl⟩ | exact ⟨_,rfl⟩

theorem next_le {m n} {A : Grid α} {p q b}
    (h : Gap m n A p) (e : next m n A p = some q)
    (hb : Inside m n b) (pb : Before p b) (ne : b ≠ p) : A q ≤ A b := by
  rcases cover pb ne with h₁|h₁
  · exact (next_min e _ (inside_before h₁ hb) (Or.inl rfl)).trans (h.1 _ _ hb h₁ (down_ne _) ne)
  · exact (next_min e _ (inside_before h₁ hb) (Or.inr rfl)).trans (h.1 _ _ hb h₁ (right_ne _) ne)

theorem advance {m n} {A : Grid α} {p q}
    (h : Gap m n A p) (e : next m n A p = some q) (hlt : A q < A p) :
    Gap m n (swap A p q) q := by
  obtain ⟨hq,he⟩ := next_inside e
  have pq : Before p q := he.elim (fun t => t ▸ down_before p) (fun t => t ▸ right_before p)
  have ne : q ≠ p := he.elim (fun t => t ▸ down_ne p) (fun t => t ▸ right_ne p)
  constructor
  · intro a b hb ab ha hbq
    by_cases hap : a = p
    · subst a
      by_cases hbp : b = p
      · subst b; exact le_rfl
      simpa [swap,put,ne.symm,hbq,hbp] using next_le h e hb ab hbp
    by_cases hbp : b = p
    · subst b
      simpa [swap,put,ne.symm,ha,hap] using h.1 a q hq (before_trans ab pq) hap ne
    simpa [swap,put,ha,hap,hbq,hbp] using h.1 a b hb ab hap hbp
  · intro a aq ha
    by_cases hap : a = p
    · subst a
      simpa [swap,put,ne.symm] using hlt.le
    have hh := h.1 a q hq aq hap ne
    simpa [swap,put,ha,hap] using hh.trans hlt.le


def budget (m n : ℕ) (p : Cell) := (m-p.1)+(n-p.2)

theorem next_decrease {m n} {A : Grid α} {p q}
    (h : next m n A p = some q) : budget m n q + 1 = budget m n p := by
  obtain ⟨hb,he⟩ := next_inside h
  rcases he with e|e <;> subst q <;> simp only [budget, Inside, down, right] at * <;> omega

/-- Descend through the smaller neighboring entry. The count charges one
constant-size local operation, including the final examination. -/
def repair (m n : ℕ) (A : Grid α) (p : Cell) : Grid α × ℕ :=
  match h : next m n A p with
  | none => (A,1)
  | some q =>
    if A q < A p then
      let z := repair m n (swap A p q) q
      (z.1,z.2+1)
    else (A,1)
termination_by budget m n p
decreasing_by have := next_decrease h; omega

theorem close_gap {m n} {A : Grid α} {p}
    (h : Gap m n A p) (e : ∀ b, Inside m n b → Before p b → b ≠ p → A p ≤ A b) :
    Valid m n A := by
  intro a b hb ab
  by_cases ha : a = p
  · subst a
    by_cases hbp : b = p
    · subst b; exact le_rfl
    exact e b hb ab hbp
  by_cases hbp : b = p
  · subst b; exact h.2 a ab ha
  exact h.1 a b hb ab ha hbp

theorem repair_spec {m n} (A : Grid α) (p : Cell)
    (hp : Inside m n p) (hg : Gap m n A p) :
    Valid m n (repair m n A p).1 ∧ (repair m n A p).2 ≤ budget m n p := by
  have pos : 1 ≤ budget m n p := by obtain ⟨h₁,h₂⟩ := hp; unfold budget; omega
  rw [repair]
  split
  · next e =>
    refine ⟨close_gap hg ?_,pos⟩
    intro b hb pb ne
    obtain ⟨q,hq⟩ := next_exists (A:=A) hb pb ne
    rw [e] at hq; contradiction
  · next q e =>
    split
    · next lt =>
      obtain ⟨hv,hb⟩ := repair_spec (swap A p q) q (next_inside e).1 (advance hg e lt)
      exact ⟨hv,by have := next_decrease e; dsimp; omega⟩
    · next lt =>
      exact ⟨close_gap hg (fun b hb pb ne => (le_of_not_gt lt).trans (next_le hg e hb pb ne)),pos⟩
termination_by budget m n p
decreasing_by have := next_decrease (by assumption : next m n A p = some _); omega

theorem first_gap [OrderTop α] {m n} {A : Grid α}
    (h : Valid m n A) : Gap m n (put A (0,0) ⊤) (0,0) := by
  constructor
  · intro a b hb ab h₁ h₂
    unfold put; rw [if_neg h₁,if_neg h₂]; exact h a b hb ab
  · intro a _ _
    simp [put]

def extract [OrderTop α] (m n : ℕ) (A : Grid α) : α × Grid α × ℕ :=
  (A (0,0),repair m n (put A (0,0) ⊤) (0,0))

theorem extract_spec [OrderTop α] {m n} {A : Grid α}
    (hm : 0 < m) (hn : 0 < n) (h : Valid m n A) :
    (∀ p, Inside m n p → (extract m n A).1 ≤ A p) ∧
    Valid m n (extract m n A).2.1 ∧ (extract m n A).2.2 ≤ m+n :=
  ⟨fun p hp => h _ p hp ⟨Nat.zero_le _,Nat.zero_le _⟩,
    by simpa [extract,budget] using repair_spec (put A (0,0) ⊤) (0,0) ⟨hm,hn⟩ (first_gap h)⟩

end CLRS.Heap.Tableau
