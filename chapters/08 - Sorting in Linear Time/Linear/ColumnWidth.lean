import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Linear.ColumnBand
import Mathlib.Algebra.BigOperators.Fin

namespace CLRS.Linear.Column
open Finset

/-- The first row whose index in a stride is at least the endpoint. -/
def rowCut (s c u : ℕ) := (u+(s-1-c))/s

theorem rowCut_spec {s c u i : ℕ} (hc : c < s) :
    i < rowCut s c u ↔ i*s+c < u := by
  rw [rowCut,Nat.lt_div_iff_mul_lt (by omega : 0 < s)]
  omega

theorem rowCut_add {s c u z : ℕ} (hs : 0 < s) :
    z/s ≤ rowCut s c (u+z)-rowCut s c u ∧
      rowCut s c (u+z)-rowCut s c u ≤ z/s+1 := by
  unfold rowCut
  rw [show u+z+(s-1-c) = (u+(s-1-c))+z by omega,Nat.add_div hs]
  simp only [Nat.add_assoc,Nat.add_sub_cancel_left]
  split <;> omega

theorem stride_count {s c r l u : ℕ} (hc : c < s) (_hl : l ≤ u) (hu : u ≤ r*s) :
    (∑ i ∈ range r, if l ≤ i*s+c ∧ i*s+c < u then 1 else 0) =
      rowCut s c u - rowCut s c l := by
  have b : rowCut s c u ≤ r := by
    by_contra! h
    have e := (rowCut_spec hc).mp h
    omega
  have e : (range r).filter (fun i => l ≤ i*s+c ∧ i*s+c < u) =
      Ico (rowCut s c l) (rowCut s c u) := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    have a := rowCut_spec (i:=i) (u:=l) hc
    have d := rowCut_spec (i:=i) (u:=u) hc
    omega
  rw [← card_filter,e,Nat.card_Ico]

def columnZeros (r : ℕ) (a : Seq Bool) (j : ℕ) :=
  zeros (fun i : Fin r => a (j*r+i.val))

theorem columnZeros_le (r : ℕ) (a : Seq Bool) (j : ℕ) : columnZeros r a j ≤ r :=
  zeros_le _

theorem column_zero {r : ℕ} (hr : 0 < r) (a : Seq Bool) (k : ℕ) :
    columns r a k = false ↔ k%r < columnZeros r a (k/r) := by
  simp only [columns,dif_pos hr,contiguous,columnZeros,sorted_zero]

def strideZeros (r s : ℕ) (a : Seq Bool) (j : ℕ) :=
  zeros (fun i : Fin r => columns r a (i.val*s+j))

theorem stride_formula {r s : ℕ} (hr : 0 < r) (a : Seq Bool) {c : ℕ} (hc : c < s) :
    strideZeros r s a c =
      ∑ j ∈ range s, (rowCut s c (j*r+columnZeros r a j)-rowCut s c (j*r)) := by
  unfold strideZeros zeros
  rw [Fin.sum_univ_eq_sum_range (fun i => if columns r a (i*s+c) then (0:ℕ) else 1)]
  have z (i : ℕ) (hi : i ∈ range r) :
      (if columns r a (i*s+c) then 0 else 1) =
        ∑ j ∈ range s, if j*r ≤ i*s+c ∧ i*s+c < j*r+columnZeros r a j then 1 else 0 := by
    let x := i*s+c
    let p := x/r
    have xr : x < r*s := by
      have q := Nat.mul_le_mul_right s (show i+1 ≤ r from mem_range.mp hi)
      rw [Nat.add_mul,Nat.one_mul] at q
      dsimp [x]
      omega
    have pr : p < s := (Nat.div_lt_iff_lt_mul hr).mpr (by simpa only [Nat.mul_comm r s] using xr)
    have E := Nat.mod_add_div x r
    rw [Nat.mul_comm r] at E
    have latter (j : ℕ) (hj : j ≠ p) :
        ¬(j*r ≤ x ∧ x < j*r+columnZeros r a j) := by
      rintro ⟨l,u⟩
      have e := columnZeros_le r a j
      exact hj ((Nat.div_eq_of_lt_le l (by rw [Nat.add_mul,Nat.one_mul]; omega)).symm)
    change (if columns r a x then 0 else 1) = _
    rw [sum_eq_single p (fun j _ hj => if_neg (latter j hj)) (by simp [pr])]
    have same : (p*r ≤ x ∧ x < p*r+columnZeros r a p) ↔ x%r < columnZeros r a p := by
      change x%r + p*r = x at E
      omega
    have E0 := column_zero hr a x
    change columns r a x = false ↔ x%r < columnZeros r a p at E0
    simp only [same,← E0]
    cases columns r a x <;> rfl
  rw [sum_congr rfl z,sum_comm]
  apply sum_congr rfl
  intro j hj
  apply stride_count hc (by omega)
  have e := columnZeros_le r a j
  have m := Nat.mul_le_mul_right r (show j+1 ≤ s from mem_range.mp hj)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm s] at m
  omega

/-- Every original column contributes either floor(z/s) or one more zero
to each stride. Consequently even an unaligned reshape has at most s
dirty rows after its column sorts. -/
theorem stride_width {r s : ℕ} (hr : 0 < r) (a : Seq Bool) {c d : ℕ}
    (hc : c < s) (hd : d < s) : strideZeros r s a c ≤ strideZeros r s a d + s := by
  have e : (∑ _j ∈ range s, (1:ℕ)) = s := by simp
  rw [stride_formula hr a hc,stride_formula hr a hd]
  calc
    _ ≤ ∑ j ∈ range s, ((rowCut s d (j*r+columnZeros r a j)-rowCut s d (j*r))+1) := by
      apply sum_le_sum
      intro j _
      have h₁ := (rowCut_add (s:=s) (c:=c) (u:=j*r) (z:=columnZeros r a j) (by omega)).2
      have h₂ := (rowCut_add (s:=s) (c:=d) (u:=j*r) (z:=columnZeros r a j) (by omega)).1
      omega
    _ = _ := by rw [sum_add_distrib,e]

theorem reshape_band {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (a : Seq Bool) :
    ∃ l u, Band (strided r s (columns r a)) (r*s) (l*s) (u*s) ∧ u-l ≤ s := by
  let marks := (range s).image (strideZeros r s a)
  have ne : marks.Nonempty := ⟨strideZeros r s a 0,mem_image.mpr ⟨0,mem_range.mpr hs,rfl⟩⟩
  let l := marks.min' ne
  let u := marks.max' ne
  have lm : l ∈ marks := min'_mem _ _
  have um : u ∈ marks := max'_mem _ _
  obtain ⟨c,hc,lc⟩ := mem_image.mp lm
  obtain ⟨d,hd,ud⟩ := mem_image.mp um
  have lim (j : ℕ) (hj : j < s) : l ≤ strideZeros r s a j ∧ strideZeros r s a j ≤ u := by
    have e : strideZeros r s a j ∈ marks := mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩
    exact ⟨min'_le _ _ e,le_max' _ _ e⟩
  have lru := (lim c (mem_range.mp hc)).2
  rw [lc] at lru
  have ur : u ≤ r := by rw [← ud]; apply zeros_le
  have w := stride_width hr a (mem_range.mp hd) (mem_range.mp hc)
  rw [lc,ud] at w
  refine ⟨l,u,⟨Nat.mul_le_mul_right _ lru,Nat.mul_le_mul_right _ ur,?_,?_⟩,by omega⟩
  · intro i e
    have hi := (Nat.div_lt_iff_lt_mul hs).mpr e
    have ir := hi.trans_le (lru.trans ur)
    rw [strided,dif_pos ir]
    exact (sorted_zero _ _).mpr (hi.trans_le (lim _ (Nat.mod_lt _ hs)).1)
  · intro i e b
    have hi := (Nat.le_div_iff_mul_le hs).mpr e
    have ir := (Nat.div_lt_iff_lt_mul hs).mpr b
    rw [strided,dif_pos ir]
    exact (sorted_one _ _).mpr ((lim _ (Nat.mod_lt _ hs)).2.trans hi)

theorem columnsort_binary {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (even : r%2 = 0) (big : 2*s*s ≤ r) (a : Seq Bool) :
    ∀ i j, i ≤ j → j < r*s → columnsort r s a i ≤ columnsort r s a j := by
  obtain ⟨l,u,band,w⟩ := reshape_band hr hs a
  apply finish_binary hr hs even band
  rw [← Nat.sub_mul]
  have H := Nat.mul_le_mul_right s w
  have rb : s*s ≤ r/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using big
  exact H.trans rb

theorem columnsort_correct {α : Type*} [LinearOrder α] {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (even : r%2 = 0) (big : 2*s*s ≤ r) (a : Seq α) :
    ∀ i j, i ≤ j → j < r*s → columnsort r s a i ≤ columnsort r s a j :=
  columnsort_reduce r s (columnsort_binary hr hs even big) a

end CLRS.Linear.Column
