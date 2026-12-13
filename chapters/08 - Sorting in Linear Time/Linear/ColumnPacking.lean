import Linear.ColumnNetwork

namespace CLRS.Linear.Column

/-- Step 2 reads the flat input as a row-major rectangular array and
packs its columns contiguously. This is defined for all dimensions,
including when column boundaries cross a row of the reshape. -/
def packIndex (r s i : ℕ) := (i%r)*s+i/r

/-- Step 4 uses the inverse permutation. -/
def unpackIndex (r s i : ℕ) := (i%s)*r+i/s

private theorem grid_bound {r s i j : ℕ} (hi : i < r) (hj : j < s) : i*s+j < r*s := by
  have E := Nat.mul_le_mul_right s (show i+1 ≤ r from hi)
  rw [Nat.add_mul,Nat.one_mul] at E
  omega

theorem pack_bound {r s i : ℕ} (hr : 0 < r) (hi : i < r*s) :
    packIndex r s i < r*s :=
  grid_bound (Nat.mod_lt _ hr) ((Nat.div_lt_iff_lt_mul hr).mpr
    (by simpa only [Nat.mul_comm s r] using hi))

theorem unpack_bound {r s i : ℕ} (hs : 0 < s) (hi : i < r*s) :
    unpackIndex r s i < r*s := by
  simpa only [unpackIndex,Nat.mul_comm s r] using
    (grid_bound (Nat.mod_lt i hs) ((Nat.div_lt_iff_lt_mul hs).mpr hi) :
      i%s*r+i/s < s*r)

private theorem div_mod_block {r i c : ℕ} (hr : 0 < r) (hc : c < r) :
    (i*r+c)/r = i ∧ (i*r+c)%r = c := by
  constructor
  · rw [Nat.add_comm,Nat.add_mul_div_right _ _ hr,Nat.div_eq_of_lt hc,Nat.zero_add]
  · rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hc]

theorem unpack_pack {r s i : ℕ} (hr : 0 < r) (hs : 0 < s) (hi : i < r*s) :
    unpackIndex r s (packIndex r s i) = i := by
  have h : i/r < s := (Nat.div_lt_iff_lt_mul hr).mpr
    (by simpa only [Nat.mul_comm s r] using hi)
  obtain ⟨d,m⟩ := div_mod_block (i:=i%r) hs h
  rw [unpackIndex,packIndex,m,d,Nat.mul_comm (i/r),Nat.div_add_mod]

theorem pack_unpack {r s i : ℕ} (hr : 0 < r) (hi : i < r*s) :
    packIndex r s (unpackIndex r s i) = i := by
  have h : i/s < r := (Nat.div_lt_iff_lt_mul (by
    by_contra! h
    have e : s = 0 := by omega
    simp [e] at hi)).mpr hi
  obtain ⟨d,m⟩ := div_mod_block (i:=i%s) hr h
  rw [packIndex,unpackIndex,m,d,Nat.mul_comm (i/s),Nat.div_add_mod]

/-- Packed reshape is an actual bijection of storage slots. -/
def packPerm {r s : ℕ} (hr : 0 < r) (hs : 0 < s) : Equiv.Perm (Fin (r*s)) where
  toFun i := ⟨packIndex r s i,pack_bound hr i.isLt⟩
  invFun i := ⟨unpackIndex r s i,unpack_bound hs i.isLt⟩
  left_inv i := Fin.ext (unpack_pack hr hs i.isLt)
  right_inv i := Fin.ext (pack_unpack hr i.isLt)

/-- Steps 2–4 as implemented by `strided` agree exactly with a reorder,
an ordinary column sort, and the inverse reorder. -/
theorem strided_eq_pack_sort_unpack {α : Type*} [LinearOrder α] {r s i : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hi : i < r*s) (a : Seq α) :
    strided r s a i = columns r (a ∘ packIndex r s) (unpackIndex r s i) := by
  have b : i/s < r := (Nat.div_lt_iff_lt_mul hs).mpr hi
  obtain ⟨d,m⟩ := div_mod_block (i:=i%s) hr b
  rw [strided,dif_pos b,columns,dif_pos hr,unpackIndex,d]
  -- Compare the input vectors of the contiguous and strided column sorts.
  unfold contiguous
  have eq : (fun j : Fin r => a (j.val*s+i%s)) =
      (fun j : Fin r => (a ∘ packIndex r s) ((i%s)*r+j.val)) := by
    funext j
    obtain ⟨dj,mj⟩ := div_mod_block (i:=i%s) hr j.isLt
    simp [Function.comp_apply,packIndex,dj,mj]
  rw [eq]
  exact congrArg (sorted _) (Fin.ext m.symm)

/-- In the nondivisible case it is enough to specify the reshape
as the packed permutation above. In fact no extra preprocessing
of the columns is required. This is stronger than the 2s−1 row bound. -/
theorem nondivisible {α : Type*} [LinearOrder α] {r s : ℕ}
    (hr : 0 < r) (hs : 0 < s) (even : r%2 = 0) (large : 2*s*s ≤ r) (a : Seq α) :
    SortsPermutation (r*s) a (columnsort r s a) ∧
      ∀ i j, i ≤ j → j < r*s → columnsort r s a i ≤ columnsort r s a j :=
  columnsort_spec hr hs even large a

end CLRS.Linear.Column
