import VEB.Tree

namespace CLRS.VEB.VanEmdeBoas

/-- Extensional key semantics. At internal nodes the cached maximum is
represented in a cluster unless it is also the minimum. -/
def Key (w : ℕ) (t : Tree) (x : ℕ) : Prop :=
  match t with
  | .empty => False
  | .node a b _ ts =>
    x = a ∨ if _h : 1 < w then Key (lowWidth w) (cluster ts (high w x)) (low w x) else x = b
termination_by w
decreasing_by exact lowWidth_lt _h

/-- Local constraints on cached extrema; cluster membership excludes the
minimum. A recursive invariant also requires summary occupancy to be exact. -/
def Local (w : ℕ) (t : Tree) : Prop :=
  match t with
  | .empty => True
  | .node a b s ts =>
    a ≤ b ∧ b < 2^w ∧ Key w t b ∧
      (∀ x, Key w t x → a ≤ x ∧ x ≤ b) ∧
      (1 < w → (
        (∀ i l, Key (lowWidth w) (cluster ts i) l →
          i < 2^highWidth w ∧ l < base w ∧ a < index w i l) ∧
        (∀ i, Key (highWidth w) s i ↔ (minimum (cluster ts i)).isSome)))

def Valid (w : ℕ) (t : Tree) : Prop :=
  Local w t ∧ match t with
  | .empty => True
  | .node _ _ s ts =>
    if _h : 1 < w then
      Valid (highWidth w) s ∧ ∀ i, Valid (lowWidth w) (cluster ts i)
    else True
termination_by w
decreasing_by all_goals first | exact lowWidth_lt _h | exact highWidth_lt _h

@[simp] theorem key_empty (w x : ℕ) : ¬Key w .empty x := by simp [Key]

theorem key_node (w a b : ℕ) (s : Tree) (ts : List (ℕ × Tree)) (x : ℕ) :
    Key w (.node a b s ts) x ↔
      x = a ∨ if 1 < w then Key (lowWidth w) (cluster ts (high w x)) (low w x) else x = b := by
  by_cases h : 1 < w <;> simp [Key,h]

theorem local_extrema (w a b : ℕ) (s : Tree) (ts : List (ℕ × Tree))
    (v : Valid w (.node a b s ts)) :
    a ≤ b ∧ b < 2^w ∧ Key w (.node a b s ts) b ∧
      (∀ x, Key w (.node a b s ts) x → a ≤ x ∧ x ≤ b) := by
  rw [Valid] at v
  exact ⟨v.1.1,v.1.2.1,v.1.2.2.1,v.1.2.2.2.1⟩

theorem valid_children (w a b : ℕ) (s : Tree) (ts : List (ℕ × Tree))
    (h : 1 < w) (v : Valid w (.node a b s ts)) :
    Valid (highWidth w) s ∧ ∀ i, Valid (lowWidth w) (cluster ts i) := by
  rw [Valid] at v
  simpa only [dif_pos h] using v.2

theorem valid_clusters (w a b : ℕ) (s : Tree) (ts : List (ℕ × Tree))
    (h : 1 < w) (v : Valid w (.node a b s ts)) :
    (∀ i l, Key (lowWidth w) (cluster ts i) l →
          i < 2^highWidth w ∧ l < base w ∧ a < index w i l) ∧
        (∀ i, Key (highWidth w) s i ↔ (minimum (cluster ts i)).isSome) := by
  rw [Valid] at v
  exact v.1.2.2.2.2 h

theorem valid_empty (w : ℕ) : Valid w .empty := by
  rw [Valid]
  exact ⟨trivial,trivial⟩

theorem key_singleton (w x y : ℕ) : Key w (singleton x) y ↔ y = x := by
  change Key w (.node x x .empty []) y ↔ y = x
  rw [key_node]
  by_cases h : 1 < w <;> simp [h,cluster,key_empty]

theorem valid_singleton (w x : ℕ) (h : x < 2^w) : Valid w (singleton x) := by
  change Valid w (.node x x .empty [])
  rw [Valid]
  change (x ≤ x ∧ x < 2^w ∧ Key w (singleton x) x ∧
      (∀ y, Key w (singleton x) y → x ≤ y ∧ y ≤ x) ∧ _) ∧ _
  refine ⟨⟨le_rfl,h,(key_singleton w x x).mpr rfl,?_,?_⟩,?_⟩
  · intro y hy
    simp [(key_singleton w x y).mp hy]
  · intro _
    simp [cluster,minimum,key_empty]
  · split
    · exact ⟨valid_empty _, fun _ => valid_empty _⟩
    · trivial

theorem minimum_spec (w : ℕ) (t : Tree) (v : Valid w t) (x : ℕ) :
    minimum t = some x ↔ Key w t x ∧ ∀ y, Key w t y → x ≤ y := by
  cases t with
  | empty => simp [minimum,key_empty]
  | node a b s ts =>
    have e := local_extrema w a b s ts v
    constructor
    · intro h
      have eq : a = x := Option.some.inj h
      subst x
      exact ⟨(key_node ..).mpr (.inl rfl), fun y hy => (e.2.2.2 y hy).1⟩
    · rintro ⟨hx,least⟩
      have q := least a ((key_node ..).mpr (.inl rfl))
      have l := (e.2.2.2 x hx).1
      simp [minimum,Nat.le_antisymm l q]

theorem maximum_spec (w : ℕ) (t : Tree) (v : Valid w t) (x : ℕ) :
    maximum t = some x ↔ Key w t x ∧ ∀ y, Key w t y → y ≤ x := by
  cases t with
  | empty => simp [maximum,key_empty]
  | node a b s ts =>
    have e := local_extrema w a b s ts v
    constructor
    · intro h
      have eq : b = x := Option.some.inj h
      subst x
      exact ⟨e.2.2.1, fun y hy => (e.2.2.2 y hy).2⟩
    · rintro ⟨hx,largest⟩
      have q := largest b e.2.2.1
      have l := (e.2.2.2 x hx).2
      simp [maximum,Nat.le_antisymm q l]

theorem bounded (w : ℕ) (t : Tree) (v : Valid w t) (x : ℕ) (h : Key w t x) :
    x < 2^w := by
  cases t with
  | empty => exact (key_empty w x h).elim
  | node a b s ts =>
    have e := local_extrema w a b s ts v
    exact (e.2.2.2 x h).2.trans_lt e.2.1

theorem member_correct (w : ℕ) (t : Tree) (x : ℕ) (v : Valid w t) :
    member w t x = true ↔ Key w t x := by
  cases t with
  | empty => simp [member,key_empty]
  | node a b s ts =>
    rw [member]
    by_cases eq : x = a ∨ x = b
    · rw [if_pos eq]
      simpa using eq.elim (fun h => (key_node ..).mpr (.inl h))
        (fun h => h ▸ (local_extrema w a b s ts v).2.2.1)
    · rw [if_neg eq, key_node]
      have ea : x ≠ a := fun e => eq (.inl e)
      have eb : x ≠ b := fun e => eq (.inr e)
      by_cases h : 1 < w
      · simp only [ea,false_or,dif_pos h,if_pos h]
        exact member_correct _ _ _ ((valid_children w a b s ts h v).2 _)
      · simp [ea,eb,h]
termination_by w
decreasing_by exact lowWidth_lt h

end CLRS.VEB.VanEmdeBoas
