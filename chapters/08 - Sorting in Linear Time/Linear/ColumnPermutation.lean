import Linear.ColumnWidth

namespace CLRS.Linear.Column

def SortsPermutation {α : Type*} (n : ℕ) (a b : Seq α) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, b i.val = a (σ i).val

theorem SortsPermutation.trans {α : Type*} {n : ℕ} {a b c : Seq α}
    (h : SortsPermutation n a b) (h' : SortsPermutation n b c) :
    SortsPermutation n a c := by
  obtain ⟨σ,hs⟩ := h
  obtain ⟨τ,ht⟩ := h'
  exact ⟨τ.trans σ,fun i => (ht i).trans (hs _ )⟩

/-- A disjoint family of blocks, with an explicit position/slot bijection. -/
theorem blocks_perm {α : Type*} [LinearOrder α] {κ : Type*} {n : ℕ}
    (size : κ → ℕ) (get : ∀ g, Fin (size g) → ℕ) (group : ℕ → κ)
    (loc : ∀ i : Fin n, Fin (size (group i.val)))
    (bound : ∀ g j, get g j < n) (belongs : ∀ g j, group (get g j) = g)
    (get_loc : ∀ i : Fin n, get (group i.val) (loc i) = i.val)
    (get_inj : ∀ g, Function.Injective (get g))
    (a b : Seq α)
    (values : ∀ i : Fin n, b i.val =
      sorted (fun j => a (get (group i.val) j)) (loc i)) :
    SortsPermutation n a b := by
  have lift {g d : κ} (h : d = g) (j : Fin (size g)) :
      ∃ z : Fin (size d), HEq z j ∧ get d z = get g j := by
    subst g
    exact ⟨j,HEq.rfl,rfl⟩
  let e : Fin n ≃ (Σ g : κ, Fin (size g)) :=
    { toFun := fun i => ⟨group i.val,loc i⟩
      invFun := fun j => ⟨get j.1 j.2,bound j.1 j.2⟩
      left_inv := fun i => Fin.ext (get_loc i)
      right_inv := by
        rintro ⟨g,j⟩
        let i : Fin n := ⟨get g j,bound g j⟩
        have h : group i.val = g := belongs g j
        have eq : HEq (loc i) j := by
          obtain ⟨z,hz,hget⟩ := lift h j
          have ee : loc i = z := get_inj _ ((get_loc i).trans hget.symm)
          exact ee ▸ hz
        exact Sigma.ext h eq }
  let R : Equiv.Perm (Σ g : κ, Fin (size g)) :=
    Equiv.sigmaCongrRight (fun g => Tuple.sort (fun j => a (get g j)))
  exact ⟨e.trans (R.trans e.symm), values⟩

theorem columns_perm {α : Type*} [LinearOrder α] {r s : ℕ} (hr : 0 < r)
    (a : Seq α) : SortsPermutation (r*s) a (columns r a) := by
  by_cases hs : 0 < s
  · let group (i : ℕ) : Fin s := ⟨i/r % s,Nat.mod_lt _ hs⟩
    have sm (i : Fin (r*s)) : i.val/r < s :=
      (Nat.div_lt_iff_lt_mul hr).mpr (by simpa only [Nat.mul_comm s r] using i.isLt)
    have gs (i : Fin (r*s)) : (group i.val).val = i.val/r := Nat.mod_eq_of_lt (sm i)
    refine blocks_perm (fun _ : Fin s => r) (fun j i => j.val*r+i.val) group
      (fun i => ⟨i.val%r,Nat.mod_lt _ hr⟩) ?_ ?_ ?_ ?_ a _ ?_
    · intro j i
      have q := Nat.mul_le_mul_right r (show j.val+1 ≤ s from j.isLt)
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm s r] at q
      have k : i.val < r := i.isLt
      dsimp
      omega
    · intro j i
      apply Fin.ext
      change ((j.val*r+i.val)/r)%s = j.val
      rw [Nat.mul_comm j.val r,Nat.add_comm,Nat.add_mul_div_left _ _ hr,Nat.div_eq_of_lt i.isLt,
        Nat.zero_add,Nat.mod_eq_of_lt j.isLt]
    · intro i
      change (group i.val).val*r+i.val%r = i.val
      rw [gs,Nat.mul_comm]
      exact Nat.div_add_mod _ _
    · intro j x y e
      exact Fin.ext (by change j.val*r+x.val = j.val*r+y.val at e; omega)
    · intro i
      simp only [columns,dif_pos hr,contiguous, gs i]
  · have h : s = 0 := by omega
    subst s
    simp only [Nat.mul_zero]
    exact ⟨Equiv.refl _,fun i => i.elim0⟩


theorem strided_perm {α : Type*} [LinearOrder α] {r s : ℕ} (hs : 0 < s)
    (a : Seq α) : SortsPermutation (r*s) a (strided r s a) := by
  let group (i : ℕ) : Fin s := ⟨i%s,Nat.mod_lt _ hs⟩
  have sm (i : Fin (r*s)) : i.val/s < r := (Nat.div_lt_iff_lt_mul hs).mpr i.isLt
  refine blocks_perm (fun _ : Fin s => r) (fun j i => i.val*s+j.val) group
    (fun i => ⟨i.val/s,sm i⟩) ?_ ?_ ?_ ?_ a _ ?_
  · intro j i
    have q := Nat.mul_le_mul_right s (show i.val+1 ≤ r from i.isLt)
    rw [Nat.add_mul,Nat.one_mul] at q
    have k := j.isLt
    dsimp
    omega
  · intro j i
    apply Fin.ext
    change (i.val*s+j.val)%s = j.val
    rw [Nat.mul_comm i.val s,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]
  · intro i
    change i.val/s*s+i.val%s = i.val
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _
  · intro j x y e
    apply Fin.ext
    have d := congrArg (fun u : ℕ => u/s) e
    change (x.val*s+j.val)/s = (y.val*s+j.val)/s at d
    rwa [Nat.add_comm (x.val*s),Nat.add_comm (y.val*s),Nat.add_mul_div_right _ _ hs,
      Nat.add_mul_div_right _ _ hs,Nat.div_eq_of_lt j.isLt,Nat.zero_add,Nat.zero_add] at d
  · intro i
    simp [strided,sm i,group]

/-- Index zero is the initial half-column. Later blocks are shifted by
half a column, and are truncated at the original domain boundary. -/
def shiftStart (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => r/2+k*r

def shiftSize (r n : ℕ) : ℕ → ℕ
  | 0 => min (r/2) n
  | k+1 => min r (n-shiftStart r (k+1))

def shiftGroup (r i : ℕ) := if i < r/2 then 0 else (i-r/2)/r+1
def shiftOffset (r i : ℕ) := if i < r/2 then i else (i-r/2)%r

theorem shift_read_bound {r n g : ℕ} (i : Fin (shiftSize r n g)) :
    shiftStart r g+i.val < n := by
  cases g with
  | zero =>
    have e := i.isLt
    change i.val < min (r/2) n at e
    simpa [shiftStart] using e.trans_le (min_le_right _ _)
  | succ k =>
    have e := i.isLt
    change i.val < min r (n-(r/2+k*r)) at e
    have q := e.trans_le (min_le_right _ _)
    change r/2+k*r+i.val < n
    omega

theorem shift_belongs {r n g : ℕ} (hr : 0 < r) (j : Fin (shiftSize r n g)) :
    shiftGroup r (shiftStart r g+j.val) = g := by
  cases g with
  | zero =>
    have e := j.isLt
    change j.val < min (r/2) n at e
    simp [shiftGroup,shiftStart,e.trans_le (min_le_left _ _)]
  | succ k =>
    have v := j.isLt.trans_le (show shiftSize r n (k+1) ≤ r from min_le_left _ _)
    change (if r/2+k*r+j.val < r/2 then 0 else (r/2+k*r+j.val-r/2)/r+1) = k+1
    rw [if_neg (by omega),show r/2+k*r+j.val-r/2 = j.val+r*k by rw [Nat.mul_comm r k]; omega,
      Nat.add_mul_div_left _ _ hr,Nat.div_eq_of_lt v,Nat.zero_add]

theorem shift_offset_bound {r n : ℕ} (hr : 0 < r) (i : Fin n) :
    shiftOffset r i.val < shiftSize r n (shiftGroup r i.val) := by
  by_cases e : i.val < r/2
  · simp [shiftOffset,shiftGroup,e,shiftSize,lt_min e i.isLt]
  · rw [shiftOffset,shiftGroup,if_neg e,if_neg e]
    simp only [shiftSize,shiftStart]
    have E := Nat.mod_add_div (i.val-r/2) r
    rw [Nat.mul_comm r] at E
    have v := i.isLt
    exact lt_min (Nat.mod_lt _ hr) (by omega)

theorem shift_loc {r n : ℕ} (i : Fin n) :
    shiftStart r (shiftGroup r i.val)+shiftOffset r i.val = i.val := by
  by_cases e : i.val < r/2
  · simp [shiftGroup,shiftOffset,e,shiftStart]
  · simp only [shiftGroup,shiftOffset,if_neg e,shiftStart]
    have E := Nat.mod_add_div (i.val-r/2) r
    rw [Nat.mul_comm r] at E
    omega

theorem contiguous_congr {α : Type*} [LinearOrder α] {m n b c : ℕ}
    (a : Seq α) {i : Fin m} {j : Fin n} (e : m = n) (start : b = c)
    (idx : i.val = j.val) : contiguous m b a i = contiguous n c a j := by
  subst n
  subst c
  rw [show i = j from Fin.ext idx]

theorem shifted_perm {α : Type*} [LinearOrder α] {r n : ℕ} (hr : 0 < r) (hh : r/2 ≤ n)
    (a : Seq α) : SortsPermutation n a (shifted r n a) := by
  refine blocks_perm (shiftSize r n) (fun j i => shiftStart r j + i.val) (shiftGroup r)
    (fun i => ⟨shiftOffset r i.val,shift_offset_bound hr i⟩)
    (fun _ => shift_read_bound) (fun _ => shift_belongs hr) shift_loc ?_ a _ ?_
  · intro j x y e
    apply Fin.ext
    dsimp at e
    omega
  · intro i
    change shifted r n a i.val = contiguous (shiftSize r n (shiftGroup r i.val))
      (shiftStart r (shiftGroup r i.val)) a ⟨shiftOffset r i.val,shift_offset_bound hr i⟩
    by_cases e : i.val < r/2
    · rw [shifted_half e]
      apply contiguous_congr a
      · simp [shiftGroup,e,shiftSize,min_eq_left hh]
      · simp [shiftGroup,e,shiftStart]
      · simp [shiftOffset,e]
    · obtain ⟨h,E⟩ := shifted_block hr (Nat.le_of_not_gt e) i.isLt a
      rw [E]
      apply contiguous_congr a
      · simp [shiftGroup,e,shiftSize,shiftStart]
      · simp [shiftGroup,e,shiftStart]
      · simp [shiftOffset,e]

theorem columnsort_perm {α : Type*} [LinearOrder α] {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (a : Seq α) : SortsPermutation (r*s) a (columnsort r s a) := by
  have half : r/2 ≤ r*s := (Nat.div_le_self _ _).trans (Nat.le_mul_of_pos_right _ hs)
  exact (columns_perm hr a).trans ((strided_perm hs _).trans
    ((columns_perm hr _).trans (shifted_perm hr half _)))

theorem columnsort_spec {α : Type*} [LinearOrder α] {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (even : r%2 = 0) (big : 2*s*s ≤ r) (a : Seq α) :
    SortsPermutation (r*s) a (columnsort r s a) ∧
      ∀ i j, i ≤ j → j < r*s → columnsort r s a i ≤ columnsort r s a j :=
  ⟨columnsort_perm hr hs a,columnsort_correct hr hs even big a⟩

end CLRS.Linear.Column
