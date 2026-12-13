import Linear.ColumnStages

namespace CLRS.Linear.Column

def Band (a : Seq Bool) (n lo hi : ℕ) :=
  lo ≤ hi ∧ hi ≤ n ∧ (∀ i < lo, a i = false) ∧ (∀ i, hi ≤ i → i < n → a i = true)

theorem contiguous_band {a : Seq Bool} {n lo hi start size : ℕ}
    (h : Band a n lo hi) (b : start+size ≤ n) (i : Fin size) :
    (start+i.val < lo → contiguous size start a i = false) ∧
    (hi ≤ start+i.val → contiguous size start a i = true) := by
  constructor
  · intro e
    apply (sorted_zero _ _).mpr
    let k := min size (lo-start)
    have kk : i.val < k := by have := i.isLt; omega
    refine kk.trans_le (zeros_lower _ (show k ≤ size by omega) ?_)
    intro j hj
    exact h.2.2.1 _ (by omega)
  · intro e
    apply (sorted_one _ _).mpr
    exact (zeros_upper (z:=hi-start) _ (fun j hj => h.2.2.2 _
      (by omega) (by have := j.isLt; omega))).trans (by omega)

theorem div_bounds {r : ℕ} (hr : 0 < r) (i : ℕ) :
    (i/r)*r ≤ i ∧ i < (i/r)*r+r := by
  have E := Nat.mod_add_div i r
  have L := Nat.mod_lt i hr
  rw [Nat.mul_comm r] at E
  omega

theorem columns_band {r s lo hi : ℕ} (hr : 0 < r) {a : Seq Bool}
    (h : Band a (r*s) lo hi) : Band (columns r a) (r*s) lo hi := by
  refine ⟨h.1,h.2.1,?_,?_⟩
  · intro i il
    have e : i < r*s := il.trans_le (h.1.trans h.2.1)
    have q := (Nat.div_lt_iff_lt_mul hr).mpr (by simpa [Nat.mul_comm] using e)
    have b : (i/r)*r+r ≤ r*s := by
      have hh := Nat.mul_le_mul_right r (show i/r+1 ≤ s from q)
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm s] at hh
      exact hh
    have E := Nat.mod_add_div i r
    rw [Nat.mul_comm r] at E
    rw [columns,dif_pos hr]
    exact (contiguous_band h b _).1 (by dsimp; omega)
  · intro i il e
    have q := (Nat.div_lt_iff_lt_mul hr).mpr (by simpa [Nat.mul_comm] using e)
    have b : (i/r)*r+r ≤ r*s := by
      have hh := Nat.mul_le_mul_right r (show i/r+1 ≤ s from q)
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm s] at hh
      exact hh
    have E := Nat.mod_add_div i r
    rw [Nat.mul_comm r] at E
    rw [columns,dif_pos hr]
    exact (contiguous_band h b _).2 (by dsimp; omega)

theorem columns_local {α : Type*} [LinearOrder α] {r i j : ℕ} (hr : 0 < r)
    (a : Seq α) (h : i/r = j/r) (ij : i ≤ j) :
    columns r a i ≤ columns r a j := by
  rw [columns,dif_pos hr, columns,dif_pos hr,h]
  apply sorted_mono
  have e₁ := Nat.mod_add_div i r
  have e₂ := Nat.mod_add_div j r
  rw [h] at e₁
  change i%r ≤ j%r
  omega

theorem shifted_half {α : Type*} [LinearOrder α] {r n i : ℕ}
    (e : i < r/2) (a : Seq α) :
    shifted r n a i = contiguous (r/2) 0 a ⟨i,e⟩ := by simp [shifted,e]

theorem shifted_block {α : Type*} [LinearOrder α] {r n i : ℕ}
    (hr : 0 < r) (he : r/2 ≤ i) (hn : i < n) (a : Seq α) :
    let start := r/2 + ((i-r/2)/r)*r
    let size := min r (n-start)
    ∃ h : (i-r/2)%r < size, shifted r n a i = contiguous size start a ⟨(i-r/2)%r,h⟩ := by
  dsimp
  have ee := Nat.mod_add_div (i-r/2) r
  rw [Nat.mul_comm r] at ee
  have h : (i-r/2)%r < min r (n-(r/2+(i-r/2)/r*r)) :=
    lt_min (Nat.mod_lt _ hr) (by omega)
  exact ⟨h,by simp [shifted,not_lt.mpr he,hr,h]⟩

theorem shifted_band {r n lo hi : ℕ} (hr : 0 < r) (hh : r/2 ≤ n) {a : Seq Bool}
    (h : Band a n lo hi) : Band (shifted r n a) n lo hi := by
  have both (i : ℕ) (hin : i < n) :
      (i < lo → shifted r n a i = false) ∧ (hi ≤ i → shifted r n a i = true) := by
    by_cases e : i < r/2
    · rw [shifted_half e]
      simpa only [Nat.zero_add] using contiguous_band h (start:=0) (size:=r/2) (by omega) ⟨i,e⟩
    · have he := Nat.le_of_not_gt e
      obtain ⟨j,E⟩ := shifted_block hr he hin a
      rw [E]
      have ee := Nat.mod_add_div (i-r/2) r
      rw [Nat.mul_comm r] at ee
      have st : r/2+(i-r/2)/r*r ≤ n := by omega
      have B := contiguous_band h (show r/2 + (i-r/2)/r*r +
        min r (n-(r/2+(i-r/2)/r*r)) ≤ n by omega)
        (⟨(i-r/2)%r,j⟩ : Fin (min r (n-(r/2+(i-r/2)/r*r))))
      exact ⟨fun u => B.1 (by dsimp; omega), fun u => B.2 (by dsimp; omega)⟩
  exact ⟨h.1,h.2.1, fun i e => (both i (e.trans_le (h.1.trans h.2.1))).1 e, fun i e hn => (both i hn).2 e⟩

theorem monotone_contiguous {α : Type*} [LinearOrder α] {a : Seq α} {n size start : ℕ}
    (h : ∀ i j, i ≤ j → j < n → a i ≤ a j) (b : start+size ≤ n) (i : Fin size) :
    contiguous size start a i = a (start+i.val) := by
  have hm : Monotone (fun j : Fin size => a (start+j.val)) := by
    intro x y le
    have u := y.isLt
    exact h _ _ (by change x.val ≤ y.val at le; omega) (by omega)
  unfold contiguous sorted
  have eq := Tuple.unique_monotone (Tuple.monotone_sort _) (σ:=Tuple.sort _) (τ:=Equiv.refl _)
    (show Monotone ((fun j : Fin size => a (start+j.val)) ∘ Equiv.refl _) from hm)
  exact congrFun eq i

theorem shifted_of_monotone {α : Type*} [LinearOrder α] {a : Seq α} {n r : ℕ}
    (h : ∀ i j, i ≤ j → j < n → a i ≤ a j) (hr : 0 < r) (hh : r/2 ≤ n) {i : ℕ} (hi : i < n) :
    shifted r n a i = a i := by
  by_cases e : i < r/2
  · rw [shifted_half e,monotone_contiguous h (by omega)]
    simp
  · obtain ⟨j,E⟩ := shifted_block hr (Nat.le_of_not_gt e) hi a
    have ee := Nat.mod_add_div (i-r/2) r
    rw [Nat.mul_comm r] at ee
    rw [E,monotone_contiguous h (by omega)]
    congr 1
    dsimp
    omega

theorem shifted_local {α : Type*} [LinearOrder α] {r n i j : ℕ} (hr : 0 < r)
    (a : Seq α) (hs : r/2 ≤ i) (h : (i-r/2)/r = (j-r/2)/r) (ij : i ≤ j) (hj : j < n) :
    shifted r n a i ≤ shifted r n a j := by
  obtain ⟨e,E⟩ := shifted_block hr hs (ij.trans_lt hj) a
  obtain ⟨g,G⟩ := shifted_block hr (hs.trans ij) hj a
  rw [E,G]
  generalize eq : (i-r/2)/r = k at *
  have h' : (j-r/2)/r = k := h.symm
  revert g
  rw [h']
  intro g
  intro _
  apply sorted_mono
  have e₁ := Nat.mod_add_div (i-r/2) r
  have e₂ := Nat.mod_add_div (j-r/2) r
  rw [eq] at e₁
  rw [h'] at e₂
  change (i-r/2)%r ≤ (j-r/2)%r
  omega

theorem band_comparison {a : Seq Bool} {n lo hi i j : ℕ} (h : Band a n lo hi)
    (_ij : i ≤ j) (hj : j < n)
    (inside : lo ≤ i → j < hi → a i ≤ a j) : a i ≤ a j := by
  by_cases l : i < lo
  · rw [h.2.2.1 _ l]
    cases a j <;> decide
  · by_cases rr : j < hi
    · exact inside (Nat.le_of_not_gt l) rr
    · rw [h.2.2.2 _ (Nat.le_of_not_gt rr) hj]
      cases a i <;> decide

/-- A dirty interval no wider than half a column is sorted by the two
offset column passes. -/
theorem finish_binary {r s lo hi : ℕ} (hr : 0 < r) (hs : 0 < s)
    (even : r%2 = 0) {a : Seq Bool} (h : Band a (r*s) lo hi) (width : hi-lo ≤ r/2) :
    ∀ i j, i ≤ j → j < r*s → shifted r (r*s) (columns r a) i ≤
      shifted r (r*s) (columns r a) j := by
  let k := lo/r
  let b := k*r+r
  have B := div_bounds hr lo
  change k*r ≤ lo ∧ lo < b at B
  have half : r/2 ≤ r*s := (Nat.div_le_self _ _).trans (Nat.le_mul_of_pos_right _ hs)
  have hc := columns_band hr h
  by_cases e : hi ≤ b
  · have hm (i j : ℕ) (ij : i ≤ j) (hj : j < r*s) :
        columns r a i ≤ columns r a j := by
      apply band_comparison hc ij hj
      intro li u
      have d (z : ℕ) (lz : lo ≤ z) (uz : z < hi) : z/r = k :=
        Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul,Nat.one_mul]; omega)
      exact columns_local hr a ((d i li (ij.trans_lt u)).trans (d j (li.trans ij) u).symm) ij
    intro i j ij jn
    rw [shifted_of_monotone hm hr half (ij.trans_lt jn),shifted_of_monotone hm hr half jn]
    exact hm i j ij jn
  · intro i j ij jn
    apply band_comparison (shifted_band hr half hc) ij jn
    intro li u
    have near : b-r/2 ≤ lo ∧ hi ≤ b+r/2 := by omega
    have d (z : ℕ) (lz : lo ≤ z) (uz : z < hi) : (z-r/2)/r = k := by
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [Nat.add_mul,Nat.one_mul]
        omega
    exact shifted_local hr _ (by omega)
      ((d i li (ij.trans_lt u)).trans (d j (li.trans ij) u).symm) ij jn

end CLRS.Linear.Column
