import AllPairs.ClosureDynamic

namespace CLRS.AllPairs.Closure

/-- Two disjoint complete digraphs of equal size. -/
def blocks (m : ℕ) : Relation (Fin (2*(m+1))) :=
  fun i j => decide ((i.val < m+1) ↔ (j.val < m+1))

def lower (m : ℕ) (i : Fin (m+1)) : Fin (2*(m+1)) := ⟨i.val,by omega⟩
def upper (m : ℕ) (i : Fin (m+1)) : Fin (2*(m+1)) := ⟨m+1+i.val,by omega⟩

theorem blocks_invariant (m : ℕ) {i j : Fin (2*(m+1))}
    (h : Reach (blocks m) i j) : (i.val < m+1 ↔ j.val < m+1) := by
  induction h with
  | refl => rfl
  | arc e => simpa [blocks] using e
  | trans _ _ l r => exact l.trans r

def changed (a b : Matrix n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => view a p.1 p.2 ≠ view b p.1 p.2

theorem blocks_changed (m : ℕ) (i j : Fin (m+1)) :
    (lower m i, upper m j) ∈ changed (run (blocks m))
      (insert (run (blocks m)) (lower m 0) (upper m 0)) := by
  have ha (a : Fin (m+1)) : (lower m a).val < m+1 := a.isLt
  have hb (b : Fin (m+1)) : ¬ (upper m b).val < m+1 := by simp [upper]
  have no : ¬ Reach (blocks m) (lower m i) (upper m j) :=
    fun p => hb j ((blocks_invariant m p).mp (ha i))
  have p : Reach (blocks m) (lower m i) (lower m 0) := .arc (by simp [blocks,ha])
  have q : Reach (blocks m) (upper m 0) (upper m j) := .arc (by simp [blocks,hb])
  have old : view (run (blocks m)) (lower m i) (upper m j) = false :=
    Bool.eq_false_iff.mpr (fun h => no ((run_correct _ _ _).mp h))
  have new : view (insert (run (blocks m)) (lower m 0) (upper m 0)) (lower m i) (upper m j) = true :=
    (insert_correct (run_correct (blocks m)) _ _ _ _).mpr ((reach_addArc _ _ _ _ _).mpr (.inr ⟨p,q⟩))
  simp [changed,old,new]

/-- At least one quarter of all entries flip in this family. -/
theorem one_insertion_quadratic (m : ℕ) :
    (m+1)*(m+1) ≤ (changed (run (blocks m))
      (insert (run (blocks m)) (lower m 0) (upper m 0))).card := by
  let f : Fin (m+1) × Fin (m+1) → Fin (2*(m+1)) × Fin (2*(m+1)) :=
    fun (i,j) => (lower m i, upper m j)
  have inj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    have e₁ : a.val = c.val := congrArg (fun p => p.1.val) e
    have e₂ : m+1+b.val = m+1+d.val := congrArg (fun p => p.2.val) e
    exact Prod.ext (Fin.ext e₁) (Fin.ext (Nat.add_left_cancel e₂))
  have sub : (Finset.univ.image f) ⊆ changed (run (blocks m))
      (insert (run (blocks m)) (lower m 0) (upper m 0)) := by
    intro x h
    obtain ⟨⟨a,b⟩,_,rfl⟩ := Finset.mem_image.mp h
    exact blocks_changed m a b
  have h := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj] at h
  simpa [Fintype.card_prod] using h

end CLRS.AllPairs.Closure
