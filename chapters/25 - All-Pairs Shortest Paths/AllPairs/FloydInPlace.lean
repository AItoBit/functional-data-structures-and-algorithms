import AllPairs.FloydCycles

namespace CLRS.AllPairs.Floyd

def setCell (d : Matrix n) (i j : Fin n) (x : Option ℤ) : Matrix n :=
  d.set i.val ((d.get i).set j.val x j.isLt) i.isLt

@[simp] theorem view_setCell (d : Matrix n) (i j a b : Fin n) (x : Option ℤ) :
    view (setCell d i j x) a b = if a=i ∧ b=j then x else view d a b := by
  change ((d.set i.val (d[i.val].set j.val x j.isLt) i.isLt)[a.val])[b.val] =
    if a=i ∧ b=j then x else d[a.val][b.val]
  by_cases ai : a=i
  · subst a
    rw [Vector.getElem_set_self]
    by_cases bj : b=j
    · subst b
      simp
    · have h : j.val ≠ b.val := fun h => bj (Fin.ext h.symm)
      rw [Vector.getElem_set_ne j.isLt b.isLt h]
      simp [bj]
  · have h : i.val ≠ a.val := fun h => ai (Fin.ext h.symm)
    rw [Vector.getElem_set_ne i.isLt a.isLt h]
    simp [ai]

def inplaceCell (k : Fin n) (d : Matrix n) (p : Fin n × Fin n) : Matrix n :=
  setCell d p.1 p.2 (pivot k (view d) p.1 p.2)

private theorem update_row (d : Matrix n) (k a : Fin n) (z : view d k k = some 0) :
    pivot k (view d) k a = view d k a := by
  simp only [pivot,z]
  cases h : view d k a <;> simp [plus,least]

private theorem update_col (d : Matrix n) (k a : Fin n) (z : view d k k = some 0) :
    pivot k (view d) a k = view d a k := by
  simp only [pivot,z]
  cases h : view d a k <;> simp [plus,least]

private theorem absorb (x y : Option ℤ) : least (least x y) y = least x y := by
  cases x <;> cases y <;> simp [least]

/-- Every processed cell is reduced exactly once semantically, even
if the schedule repeats cells. The row and column of the pivot remain
unchanged throughout a zero-diagonal sweep. -/
theorem fold_cells (k : Fin n) (d : Matrix n) (ps : List (Fin n × Fin n))
    (z : view d k k = some 0) (a b : Fin n) :
    view (ps.foldl (inplaceCell k) d) a b =
      if (a,b) ∈ ps then pivot k (view d) a b else view d a b := by
  induction ps generalizing d a b with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    have row (l : Fin n) : view (inplaceCell k d (i,j)) k l = view d k l := by
      by_cases h : k=i ∧ l=j
      · obtain ⟨rfl,rfl⟩ := h
        simp [inplaceCell,update_row d k l z]
      · simp [inplaceCell,h]
    have col (l : Fin n) : view (inplaceCell k d (i,j)) l k = view d l k := by
      by_cases h : l=i ∧ k=j
      · obtain ⟨rfl,rfl⟩ := h
        simp [inplaceCell,update_col d k l z]
      · simp [inplaceCell,h]
    change view (ps.foldl (inplaceCell k) (inplaceCell k d (i,j))) a b = _
    rw [ih _ ((row k).trans z)]
    simp only [pivot,row,col]
    rw [inplaceCell,view_setCell]
    by_cases h : a=i ∧ b=j
    · obtain ⟨rfl,rfl⟩ := h
      by_cases t : (a,b) ∈ ps <;> simp [t,pivot,absorb]
    · have neq : (a,b) ≠ (i,j) := fun hp => h ⟨congrArg Prod.fst hp,congrArg Prod.snd hp⟩
      by_cases t : (a,b) ∈ ps <;> simp [h,t,neq,pivot]

def allCells (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun a => (List.finRange n).map fun b => (a,b)

theorem allCells_mem (a b : Fin n) : (a,b) ∈ allCells n := by simp [allCells]

def inplacePivot (k : Fin n) (d : Matrix n) : Matrix n :=
  (allCells n).foldl (inplaceCell k) d

theorem inplace_agrees (k : Fin n) (d : Matrix n) (z : view d k k = some 0) (a b : Fin n) :
    view (inplacePivot k d) a b = view (indexedPivot k d) a b := by
  simp [inplacePivot,fold_cells,z,allCells_mem,indexedPivot]

theorem indexed_zero_diagonal (w : Weights (Fin n)) (nonneg : NoNegativeClosed w)
    (ps : List (Fin n)) (k : Fin n) : view (indexed w ps) k k = some 0 := by
  rw [indexed_agrees]
  obtain ⟨x,hx,le⟩ := (recurrence_correct w nonneg ps k k 0).mpr ⟨0,.empty k,le_rfl⟩
  have lower : 0 ≤ x := by
    obtain ⟨v,p,vl⟩ := (recurrence_correct w nonneg ps k k x).mp ⟨x,hx,le_rfl⟩
    exact (nonneg k _ p.walk).trans vl
  rwa [le_antisymm le lower] at hx

def inplace (w : Weights (Fin n)) (ps : List (Fin n)) : Matrix n :=
  ps.foldr inplacePivot (tabulate (initial w))

theorem inplace_same (w : Weights (Fin n)) (nonneg : NoNegativeClosed w) (ps : List (Fin n)) :
    inplace w ps = indexed w ps := by
  induction ps with
  | nil => rfl
  | cons k ks ih =>
    change inplacePivot k (inplace w ks) = indexedPivot k (indexed w ks)
    rw [ih]
    apply Vector.ext
    intro i hi
    apply Vector.ext
    intro j hj
    exact inplace_agrees k (indexed w ks) (indexed_zero_diagonal w nonneg ks k) ⟨i,hi⟩ ⟨j,hj⟩

end CLRS.AllPairs.Floyd
