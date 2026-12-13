import PolynomialFFT.BitReverse
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CLRS.PolynomialFFT

namespace Iterative

/-- Pair adjacent blocks in a conceptual layer. -/
def pair (merge : ℕ → A → A → A) (s : ℕ) (a : ℕ → A) (i : ℕ) : A :=
  merge s (a (i*2)) (a (i*2+1))

/-- The balanced tree used to specify the bottom-up traversal. -/
def tree (merge : ℕ → A → A → A) (s : ℕ) : ℕ → (ℕ → A) → ℕ → A
  | 0, a, i => a i
  | h+1, a, i => merge (h+s) (tree merge s h a i) (tree merge s h a (i+2^h))

private theorem contract (merge : ℕ → A → A → A) (a : ℕ → A)
    (s h i : ℕ) :
    tree merge (s+1) h (pair merge s a) i =
      tree merge s (h+1) a (i*2) := by
  induction h generalizing i with
  | zero => simp [tree,pair]
  | succ h ih =>
      rw [tree, ih, ih, tree]
      rw [show h+(s+1) = h+1+s by omega, Nat.add_mul, ← pow_succ]
      rfl

/-- Every loop iteration merges all adjacent blocks. The data used to merge
them are prepared once at the beginning of the iteration. -/
def sweep {T : ℕ → Type} (prepare : (s : ℕ) → T s) (merge : (s : ℕ) → T s → A → A → A) (s : ℕ) :
    (h : ℕ) → Buffer (2^h) A → A
  | 0, a => a.get 0
  | h+1, a =>
      let prepared := prepare s
      let next := Buffer.tabulate fun i =>
        merge s prepared (a.get (parityIndex i 0)) (a.get (parityIndex i 1))
      sweep prepare merge (s+1) h next

theorem sweep_tree {T : ℕ → Type} (prepare : (s : ℕ) → T s) (merge : (s : ℕ) → T s → A → A → A)
    (s h : ℕ) (a : Buffer (2^h) A) (leaf : ℕ → A)
    (rel : ∀ i : Fin (2^h), a.get i = leaf i.val) :
    sweep prepare merge s h a =
      tree (fun t => merge t (prepare t)) s h leaf 0 := by
  induction h generalizing s leaf with
  | zero => exact rel 0
  | succ h ih =>
      rw [sweep]
      rw [ih _ _ (pair (fun t => merge t (prepare t)) s leaf)]
      · simpa only [Nat.zero_mul] using contract (fun t => merge t (prepare t)) leaf s h 0
      · intro i
        simp only [Buffer.get_tabulate,rel,parityIndex_val,pair]
        have e : 2*i.val = i.val*2 := Nat.mul_comm _ _
        simp [e, Nat.add_comm]

variable {R : Type} [CommRing R]

/-- Array lookup with a zero default. The paired blocks have the expected
width throughout every execution starting with one element per block. -/
def lookup (a : Array R) (i : ℕ) : R := a[i]?.getD 0

@[simp] theorem lookup_buffer (a : Buffer n R) (i : Fin n) :
    lookup a.data i.val = a.get i := by
  have h : i.val < a.data.size := by rw [a.size_eq]; exact i.isLt
  simp [lookup,Buffer.get,h]

/-- Combine two blocks using a shared table for this stage. -/
def fuse (s : ℕ) (ws : Buffer (2^s) R) (lo hi : Array R) : Array R :=
  let pairs := Buffer.tabulate fun j : Fin (2^s) =>
    let u := lookup lo j.val
    let t := ws.get j * lookup hi j.val
    (u+t,u-t)
  (Buffer.tabulate fun k : Fin (2^(s+1)) =>
    if h : k.val < 2^s then (pairs.get ⟨k.val,h⟩).1
    else (pairs.get ⟨k.val-2^s,by have := k.isLt; omega⟩).2).data

theorem fuse_butterfly (s : ℕ) (w : R) (lo hi : Buffer (2^s) R) :
    fuse s (twiddles w (2^s)).1 lo.data hi.data = (butterfly w lo hi).data := by
  simp only [fuse,butterfly]
  have pairs : (fun j : Fin (2^s) =>
      let u := lookup lo.data j.val
      let t := (twiddles w (2^s)).1.get j * lookup hi.data j.val
      (u+t,u-t)) = (fun j =>
      let t := (twiddles w (2^s)).1.get j * hi.get j
      (lo.get j+t,lo.get j-t)) := by
    funext j
    simp only [lookup_buffer]
  rw [pairs]
  rfl

/-- The stage root at each height of the radix-two tree. -/
def stageRoot : ℕ → R → ℕ → R
  | 0, _, _ => 1
  | d+1, w, s => if s = d then w else stageRoot d (w^2) s

private theorem tree_congr (m m' : ℕ → A → A → A) (s h i : ℕ) (a a' : ℕ → A)
    (hm : ∀ t, s ≤ t → t < s+h → m t = m' t)
    (ha : ∀ t, i ≤ t → t < i+2^h → a t = a' t) :
    tree m s h a i = tree m' s h a' i := by
  induction h generalizing i with
  | zero => exact ha i (by omega) (by simp)
  | succ h ih =>
      rw [tree,tree,hm (h+s) (by omega) (by omega)]
      congr 1
      · apply ih
        · intro t h1 h2; apply hm <;> omega
        · intro t h1 h2
          apply ha t h1
          rw [pow_succ]
          omega
      · apply ih
        · intro t h1 h2; apply hm <;> omega
        · intro t h1 h2
          apply ha
          · omega
          · rw [pow_succ]
            omega

private theorem tree_offset (m : ℕ → A → A → A) (s h start i : ℕ) (a : ℕ → A) :
    tree m s h a (start+i) = tree m s h (fun t => a (start+t)) i := by
  induction h generalizing i with
  | zero => simp [tree,pair]
  | succ h ih =>
      rw [tree,tree,ih]
      rw [Nat.add_assoc,ih]

/-- The singleton leaves are laid out in the chapter's bit-reversal order. -/
def leaf (d : ℕ) (a : Fin (2^d) → R) (i : ℕ) : Array R :=
  if h : i < 2^d then #[a (bitReverse d ⟨i,h⟩)] else #[]

private theorem tree_radix (d : ℕ) (w : R) (a : Fin (2^d) → R) :
    tree (fun s => fuse s (twiddles (stageRoot d w s) (2^s)).1) 0 d (leaf d a) 0 =
      (radixFFT d w a).data := by
  induction d generalizing w with
  | zero =>
      simp only [tree,radixFFT,leaf,pow_zero,zero_lt_one,dif_pos,bitReverse]
      rfl
  | succ d ih =>
      rw [tree]
      simp only [Nat.add_zero,Nat.zero_add]
      have lastRoot : stageRoot (d+1) w d = w := by simp [stageRoot]
      rw [lastRoot]
      let a0 := fun i : Fin (2^d) => a (parityIndex i 0)
      let a1 := fun i : Fin (2^d) => a (parityIndex i 1)
      have hr (s : ℕ) (_ : 0 ≤ s) (hs : s < 0+d) :
          fuse s (twiddles (stageRoot (d+1) w s) (2^s)).1 =
          fuse s (twiddles (stageRoot d (w^2) s) (2^s)).1 := by
        have hne : s ≠ d := by omega
        simp [stageRoot,hne]
      have h0 :
          tree (fun s => fuse s (twiddles (stageRoot (d+1) w s) (2^s)).1) 0 d (leaf (d+1) a) 0 =
            (radixFFT d (w^2) a0).data := by
        rw [← ih _ a0]
        apply tree_congr _ _ _ _ _ _ _ hr
        intro j _ hj
        have lt : j < 2^d := by omega
        have big : j < 2^(d+1) := by rw [pow_succ]; omega
        simp only [leaf,lt,big,dif_pos]
        change #[a (bitReverse (d+1) (lowerHalf d ⟨j,lt⟩))] = _
        rw [bitReverse_lower]
      have h1 :
          tree (fun s => fuse s (twiddles (stageRoot (d+1) w s) (2^s)).1) 0 d
              (leaf (d+1) a) (2^d) = (radixFFT d (w^2) a1).data := by
        rw [← ih _ a1, show 2^d = 2^d+0 by omega, tree_offset]
        apply tree_congr _ _ _ _ _ _ _ hr
        intro j _ hj
        have lt : j < 2^d := by omega
        have big : 2^d+j < 2^(d+1) := by rw [pow_succ]; omega
        simp only [leaf,lt,big,dif_pos]
        change #[a (bitReverse (d+1) (upperHalf d ⟨j,lt⟩))] = _
        rw [bitReverse_upper]
      rw [h0,h1]
      exact fuse_butterfly d w (radixFFT d (w^2) a0) (radixFFT d (w^2) a1)

/-- At each iteration tabulate the twiddles once, then merge adjacent blocks
at the corresponding butterflies. -/
def fft (d : ℕ) (w : R) (a : Fin (2^d) → R) : Array R :=
  let rev := bitReverseCopy d a
  let blocks := Buffer.tabulate fun i => #[rev.get i]
  sweep (fun s => (twiddles (stageRoot d w s) (2^s)).1) fuse 0 d blocks

theorem fft_refines (d : ℕ) (w : R) (a : Fin (2^d) → R) :
    fft d w a = (radixFFT d w a).data := by
  unfold fft
  rw [sweep_tree _ _ _ _ _ (leaf d a)]
  · exact tree_radix d w a
  · intro i
    simp [leaf,i.isLt]

theorem fft_dft (d : ℕ) (w : R) (a : Fin (2^d) → R)
    (root : ∀ t, d = t+1 → w^(2^t) = -1) (k : Fin (2^d)) :
    lookup (fft d w a) k.val = dft w a k.val := by
  rw [fft_refines,lookup_buffer,radixFFT_correct _ _ _ root]

/-- The zero-based stage s has this many blocks and twiddles per block. -/
def blocksAt (d s : ℕ) : ℕ := 2^(d-(s+1))
def twiddlesAt (s : ℕ) : ℕ := 2^s

theorem butterflies_at (d : ℕ) (s : Fin d) :
    blocksAt d s.val * twiddlesAt s.val = 2^(d-1) := by
  rw [blocksAt,twiddlesAt, ← pow_add]
  congr 1
  have := s.isLt
  omega

/-- Butterfly count of all the layers, and hence the number of pointwise
twiddle multiplications. This is also the gate count of the butterfly network. -/
theorem butterflies_total (d : ℕ) :
    (∑ s : Fin d, blocksAt d s.val * twiddlesAt s.val) = d*2^(d-1) := by
  simp [butterflies_at]

/-- Building one twiddle table per stage needs only a geometric-series
number of scalar multiplications across the whole FFT. -/
theorem table_multiplications (d : ℕ) :
    (∑ s : Fin d, twiddlesAt s.val) = 2^d-1 := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Fin.sum_univ_castSucc]
      change (∑ s : Fin d, twiddlesAt s.val)+2^d = 2^(d+1)-1
      rw [ih,pow_succ]
      have h : 0 < 2^d := Nat.two_pow_pos _
      omega

/-- A unit-cost model counting three operations per butterfly, one operation
per cyclic twiddle update, one root computation step per higher layer, and
one digit test per position and bit in the preliminary copy. -/
def work (d : ℕ) : ℕ :=
  (∑ s : Fin d, 3 * (blocksAt d s.val * twiddlesAt s.val)) +
  (∑ s : Fin d, twiddlesAt s.val) +
  (∑ s : Fin d, (d - (s.val + 1))) + d*2^d

theorem work_bound (d : ℕ) : work d ≤ (5*d+1)*2^d := by
  have hroot : (∑ s : Fin d, (d - (s.val + 1))) ≤ d*2^d := by
    calc
      _ ≤ ∑ _s : Fin d, d := Finset.sum_le_sum (fun s _ => Nat.sub_le _ _)
      _ = d*d := by simp
      _ ≤ d*2^d := Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self)
  have hbf : 3 * (d*2^(d-1)) ≤ 3*(d*2^d) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
  unfold work
  rw [← Finset.mul_sum,butterflies_total,table_multiplications]
  have h : (5*d+1)*2^d = 3*(d*2^d) + d*2^d + d*2^d + 2^d := by ring
  rw [h]
  have hw : 2^d-1 ≤ 2^d := Nat.sub_le _ _
  omega

end Iterative
end CLRS.PolynomialFFT
