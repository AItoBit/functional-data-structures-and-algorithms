import PolynomialFFT.Multiply
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.Basic

open scoped BigOperators

namespace CLRS.PolynomialFFT

/-- Array storage whose length is known to the transform. -/
structure Buffer (n : ℕ) (R : Type) where
  data : Array R
  size_eq : data.size = n

namespace Buffer

def get (a : Buffer n R) (i : Fin n) : R :=
  a.data[i.val]'(by rw [a.size_eq]; exact i.isLt)

def tabulate (f : Fin n → R) : Buffer n R :=
  ⟨Array.ofFn f, Array.size_ofFn⟩

@[simp] theorem get_tabulate (f : Fin n → R) (i : Fin n) :
    (tabulate f).get i = f i := by
  simp [get,tabulate]

def push (a : Buffer n R) (x : R) : Buffer (n+1) R :=
  ⟨a.data.push x, by simp [a.size_eq]⟩

@[simp] theorem get_push_before (a : Buffer n R) (x : R) (i : Fin n) :
    (a.push x).get i.castSucc = a.get i := by
  simp [get,push,Array.getElem_push,a.size_eq,i.isLt]

@[simp] theorem get_push_last (a : Buffer n R) (x : R) :
    (a.push x).get (Fin.last n) = x := by
  simp [get,push,Array.getElem_push,a.size_eq]

end Buffer

variable {R : Type} [CommRing R]

/-- Fill the table of twiddles by multiplying by the root once per entry. -/
def twiddles (w : R) : (n : ℕ) → Buffer n R × R
  | 0 => (⟨#[],rfl⟩,1)
  | n+1 =>
      let (xs,v) := twiddles w n
      (xs.push v, v*w)

@[simp] theorem twiddles_next (w : R) (n : ℕ) : (twiddles w n).2 = w^n := by
  induction n with
  | zero => simp [twiddles]
  | succ n ih =>
      change (twiddles w n).2 * w = w^(n+1)
      rw [ih,pow_succ]

@[simp] theorem twiddles_get (w : R) (n : ℕ) (i : Fin n) :
    (twiddles w n).1.get i = w^i.val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change ((twiddles w n).1.push (twiddles w n).2).get (Fin.last n) = w^n
        rw [Buffer.get_push_last,twiddles_next]
      · change ((twiddles w n).1.push (twiddles w n).2).get (Fin.castSucc j) = w^j.val
        rw [Buffer.get_push_before,ih]

/-- Coefficient position belonging to a parity class. -/
def parityIndex (i : Fin n) (p : Fin 2) : Fin (n*2) :=
  finProdFinEquiv (i,p)

@[simp] theorem parityIndex_val (i : Fin n) (p : Fin 2) :
    (parityIndex i p).val = p.val+2*i.val := rfl

theorem dft_split (w : R) {n : ℕ} (a : Fin (n*2) → R) (k : ℕ) :
    dft w a k =
      dft (w^2) (fun i => a (parityIndex i 0)) k +
        w^k * dft (w^2) (fun i => a (parityIndex i 1)) k := by
  unfold dft
  rw [← (finProdFinEquiv : Fin n × Fin 2 ≃ Fin (n*2)).sum_comp
    (fun j : Fin (n*2) => a j * w^(j.val*k))]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  change (∑ i : Fin n, (a (parityIndex i 0) * w^((parityIndex i 0).val*k) +
    a (parityIndex i 1) * w^((parityIndex i 1).val*k))) = _
  simp only [parityIndex_val,Fin.val_zero,zero_add]
  rw [Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [← pow_mul, Nat.mul_assoc]
  · apply Finset.sum_congr rfl
    intro i _
    have hexp : ((1+2*i.val)*k) = k+2*(i.val*k) := by ring
    rw [show (1 : Fin 2).val = 1 from rfl, hexp,pow_add, ← pow_mul]
    ring

theorem dft_shift (w : R) (a : Fin n → R) (k : ℕ) (h : w^n = 1) :
    dft w a (k+n) = dft w a k := by
  unfold dft
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.mul_add,pow_add,show i.val*n = n*i.val from Nat.mul_comm _ _,pow_mul w n,h,one_pow,mul_one]

/-- Compute each butterfly once, then return the low half followed by the high half. -/
def butterfly (w : R) (lo hi : Buffer n R) : Buffer (n*2) R :=
  let ws := (twiddles w n).1
  let pairs := Buffer.tabulate fun j =>
    let t := ws.get j * hi.get j
    (lo.get j+t, lo.get j-t)
  Buffer.tabulate fun k =>
    if h : k.val < n then (pairs.get ⟨k.val,h⟩).1
    else (pairs.get ⟨k.val-n,by omega⟩).2

theorem butterfly_get (w : R) (lo hi : Buffer n R) (k : Fin (n*2)) :
    (butterfly w lo hi).get k =
      if h : k.val < n then lo.get ⟨k.val,h⟩ + w^k.val * hi.get ⟨k.val,h⟩
      else lo.get ⟨k.val-n,by omega⟩ - w^(k.val-n) * hi.get ⟨k.val-n,by omega⟩ := by
  simp only [butterfly,Buffer.get_tabulate]
  split <;> simp only [Buffer.get_tabulate,twiddles_get]

/-- Decimation in time. Keep subtransforms in arrays, so the two halves are
    produced once each and then accessed by index during the merge. -/
def radixFFT : (d : ℕ) → R → (Fin (2^d) → R) → Buffer (2^d) R
  | 0, _, a => Buffer.tabulate a
  | d+1, w, a =>
      let lo := radixFFT d (w^2) fun i => a (parityIndex i 0)
      let hi := radixFFT d (w^2) fun i => a (parityIndex i 1)
      butterfly w lo hi

theorem half_power_eq_neg_one [IsDomain R] {w : R} {n : ℕ}
    (root : w^(n*2) = 1) (half : w^n ≠ 1) : w^n = -1 := by
  have squared : (w^n)^2 = 1 := by simpa only [pow_mul] using root
  have factor : (w^n-1)*(w^n+1) = 0 := by linear_combination squared
  have sum : w^n+1 = 0 := (mul_eq_zero.mp factor).resolve_left (sub_ne_zero.mpr half)
  exact eq_neg_of_add_eq_zero_left sum

theorem radixFFT_correct (d : ℕ) (w : R) (a : Fin (2^d) → R)
    (root : ∀ t, d = t+1 → w^(2^t) = -1) (k : Fin (2^d)) :
    (radixFFT d w a).get k = dft w a k.val := by
  induction d generalizing w with
  | zero =>
      have hk : k.val = 0 := by omega
      have hzero : k = 0 := Fin.ext hk
      simp [radixFFT,dft,hzero,Fin.sum_univ_one]
  | succ d ih =>
      have h := root d rfl
      have hs : ∀ t, d = t+1 → (w^2)^(2^t) = -1 := by
        intro t ht
        rw [← pow_mul,Nat.mul_comm]
        exact (show w^(2^d) = -1 from h) ▸ (by simp [ht,pow_succ])
      let even := fun i : Fin (2^d) => a (parityIndex i 0)
      let odd := fun i : Fin (2^d) => a (parityIndex i 1)
      change (butterfly w (radixFFT d (w^2) even) (radixFFT d (w^2) odd)).get k = _
      rw [butterfly_get,dft_split]
      split
      · rename_i hlt
        rw [ih _ even hs ⟨k.val,hlt⟩, ih _ odd hs ⟨k.val,hlt⟩]
        rfl
      · rename_i hge
        let j : Fin (2^d) := ⟨k.val-2^d,by have := k.isLt; omega⟩
        have index : k.val = j.val + 2^d := by dsimp [j]; omega
        have period : (w^2)^(2^d) = 1 := by
          rw [← pow_mul,Nat.mul_comm,pow_mul,h]
          simp
        have tw : w^k.val = -w^j.val := by
          rw [index,pow_add,h,mul_neg_one]
        rw [ih _ even hs j,ih _ odd hs j,index,dft_shift _ _ _ period,
          dft_shift _ _ _ period]
        rw [← index,tw,neg_mul,sub_eq_add_neg]
        rfl

/-- Number of butterflies in the radix-two recursion tree. -/
def butterflies : ℕ → ℕ
  | 0 => 0
  | d+1 => 2 * butterflies d + 2^d

theorem butterflies_succ (d : ℕ) : butterflies (d+1) = (d+1)*2^d := by
  induction d with
  | zero => decide
  | succ d ih =>
      rw [butterflies,ih,pow_succ]
      ring

/-- Work counts three ring operations per butterfly, one twiddle update,
    and one root squaring per internal recursive call. -/
def ringWork : ℕ → ℕ
  | 0 => 0
  | d+1 => 2 * ringWork d + 4*2^d + 1

theorem ringWork_eq (d : ℕ) : ringWork d = 4 * butterflies d + (2^d - 1) := by
  induction d with
  | zero => decide
  | succ d ih =>
      rw [ringWork,ih,butterflies,pow_succ]
      have hp : 0 < 2^d := Nat.two_pow_pos _
      omega

theorem ringWork_bound (d : ℕ) : ringWork d ≤ (2*d+1)*2^d := by
  rw [ringWork_eq]
  cases d with
  | zero => decide
  | succ d =>
      rw [butterflies_succ,pow_succ]
      have h : (2*(d+1)+1) * (2^d*2) =
          4*((d+1)*2^d) + 2^d*2 := by ring
      rw [h]
      omega

theorem dft_mod (w : R) (a : Fin n → R) (k : ℕ) (h : w^n = 1) :
    dft w a (k%n) = dft w a k := by
  unfold dft
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.mul_comm i.val, Nat.mul_comm i.val, pow_mul,pow_mul, ← pow_eq_pow_mod k h]

/-- Positions in the three residue classes used by radix-three decimation. -/
def ternaryIndex (i : Fin n) (p : Fin 3) : Fin (n*3) :=
  finProdFinEquiv (i,p)

theorem dft_split_three (w : R) (a : Fin (n*3) → R) (k : ℕ) :
    dft w a k = ∑ p : Fin 3, w^(p.val*k) * dft (w^3) (fun i => a (ternaryIndex i p)) k := by
  unfold dft
  rw [← (finProdFinEquiv : Fin n × Fin 3 ≃ Fin (n*3)).sum_comp
    (fun j : Fin (n*3) => a j * w^(j.val*k)), Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change a (ternaryIndex i p) * w^((p.val+3*i.val)*k) = _
  rw [Nat.add_mul,Nat.mul_assoc,pow_add, ← pow_mul]
  ring

def radixThreeFFT : (d : ℕ) → R → (Fin (3^d) → R) → Buffer (3^d) R
  | 0, _, a => Buffer.tabulate a
  | d+1, w, a =>
      let a₀ := radixThreeFFT d (w^3) fun i => a (ternaryIndex i 0)
      let a₁ := radixThreeFFT d (w^3) fun i => a (ternaryIndex i 1)
      let a₂ := radixThreeFFT d (w^3) fun i => a (ternaryIndex i 2)
      let ws := (twiddles w (3^(d+1))).1
      Buffer.tabulate fun k =>
        let j : Fin (3^d) := ⟨k.val % 3^d,Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
        let t := ws.get k
        a₀.get j + t*(a₁.get j+t*a₂.get j)

theorem radixThreeFFT_correct (d : ℕ) (w : R) (a : Fin (3^d) → R)
    (root : w^(3^d) = 1) (k : Fin (3^d)) :
    (radixThreeFFT d w a).get k = dft w a k.val := by
  induction d generalizing w with
  | zero =>
      have hzero : k = 0 := Fin.ext (by omega)
      simp [radixThreeFFT,dft,hzero,Fin.sum_univ_one]
  | succ d ih =>
      have subroot : (w^3)^(3^d) = 1 := by
        rw [← pow_mul,Nat.mul_comm]
        exact root
      simp only [radixThreeFFT,Buffer.get_tabulate,twiddles_get]
      rw [ih _ _ subroot,ih _ _ subroot,ih _ _ subroot]
      simp only [dft_mod _ _ _ subroot]
      rw [dft_split_three]
      simp [Fin.sum_univ_succ, Fin.val_succ,Fin.val_zero, two_mul,pow_add]
      ring

/-- Two multiply-adds and one twiddle update per entry, with two root
    multiplications per internal node. -/
def ternaryWork : ℕ → ℕ
  | 0 => 0
  | d+1 => 3 * ternaryWork d + 5*3^(d+1) + 2

theorem ternaryWork_eq (d : ℕ) : ternaryWork d = 5*d*3^d + (3^d-1) := by
  induction d with
  | zero => decide
  | succ d ih =>
      rw [ternaryWork,ih,pow_succ]
      have eq : 5*(d+1)*(3^d*3) = 3*(5*d*3^d)+5*(3^d*3) := by ring
      rw [eq]
      have hp : 0 < 3^d := Nat.pow_pos (by decide)
      omega

theorem ternaryWork_bound (d : ℕ) : ternaryWork d ≤ (5*d+1)*3^d := by
  rw [ternaryWork_eq, Nat.add_mul,one_mul]
  exact Nat.add_le_add_left (Nat.sub_le _ _) _

section InverseFFT

variable {F : Type} [Field F]

theorem dyadic_half_power {d : ℕ} {w : F} (root : RootOfOrder w (2^d)) :
    ∀ t, d = t+1 → w^(2^t) = -1 := by
  intro t eq
  subst d
  have pos : 0 < 2^t := Nat.two_pow_pos _
  apply half_power_eq_neg_one root.period
  exact root.shorter _ pos (lt_mul_of_one_lt_right pos (by decide))

/-- Use the same butterflies at the reciprocal root, then normalize once. -/
def radixInverse (d : ℕ) (w : F) (b : Fin (2^d) → F) : Buffer (2^d) F :=
  let out := radixFFT d w⁻¹ b
  Buffer.tabulate fun k => out.get k / ((2^d : ℕ) : F)

theorem reciprocal_power_eq {n : ℕ} {w : F} (hw : w^n = 1) (k : Fin n) :
    w⁻¹ ^k.val = w^(n-k.val) := by
  have hpos : n ≠ 0 := by have := k.isLt; omega
  have nz : w ≠ 0 := by
    intro hz
    rw [hz,zero_pow hpos] at hw
    exact zero_ne_one hw
  have e : k.val+(n-k.val) = n := by omega
  have hmul : w^k.val * w^(n-k.val) = 1 := by rw [← pow_add,e,hw]
  calc
    w⁻¹^k.val = w⁻¹^k.val * (w^k.val*w^(n-k.val)) := by rw [hmul,mul_one]
    _ = _ := by rw [← mul_assoc,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ nz), one_mul]

theorem radixInverse_correct (d : ℕ) (w : F) (b : Fin (2^d) → F)
    (root : RootOfOrder w (2^d)) (k : Fin (2^d)) :
    (radixInverse d w b).get k = inverseDFT w b k := by
  have invRoot (t : ℕ) (eq : d=t+1) : w⁻¹^(2^t) = -1 := by
    rw [inv_pow,dyadic_half_power root t eq,inv_neg,inv_one]
  simp only [radixInverse,Buffer.get_tabulate]
  rw [radixFFT_correct _ _ _ invRoot]
  unfold dft inverseDFT
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_mul' _ _ k.val,pow_mul' _ _ (2^d-k.val),reciprocal_power_eq root.period k]

theorem radixInverse_roundTrip (d : ℕ) {w : F} (root : RootOfOrder w (2^d))
    (hn : ((2^d : ℕ) : F) ≠ 0) (a : Fin (2^d) → F) (k : Fin (2^d)) :
    (radixInverse d w (radixFFT d w a).get).get k = a k := by
  rw [radixInverse_correct _ _ _ root]
  change inverseDFT w (fun j => (radixFFT d w a).get j) k = a k
  simp_rw [radixFFT_correct _ _ _ (dyadic_half_power root)]
  exact inverse_dft root hn a k

/-- Evaluate two coefficient vectors, multiply their point values, then
    interpolate with the normalized reciprocal transform. -/
def multiplyFFT (d : ℕ) (w : F) (a b : Fin (2^d) → F) : Buffer (2^d) F :=
  let av := radixFFT d w a
  let bv := radixFFT d w b
  let cv := Buffer.tabulate fun i => av.get i * bv.get i
  radixInverse d w cv.get

theorem multiplyFFT_correct (d : ℕ) {w : F} (root : RootOfOrder w (2^d))
    (hn : ((2^d : ℕ) : F) ≠ 0) (p q : Polynomial F)
    (hp : p.natDegree < 2^d) (hq : q.natDegree < 2^d) (hprod : (p*q).natDegree < 2^d)
    (k : Fin (2^d)) :
    (multiplyFFT d w (fun j => p.coeff j.val) (fun j => q.coeff j.val)).get k =
      (p*q).coeff k.val := by
  unfold multiplyFFT
  rw [radixInverse_correct _ _ _ root]
  change inverseDFT w
    (fun j => (Buffer.tabulate fun i =>
      (radixFFT d w (fun t => p.coeff t.val)).get i *
      (radixFFT d w (fun t => q.coeff t.val)).get i).get j) k = _
  simp only [Buffer.get_tabulate,radixFFT_correct _ _ _ (dyadic_half_power root)]
  exact multiplyGrid_correct root hn p q hp hq hprod k

def multiplicationWork (d : ℕ) : ℕ := 3 * ringWork d + 2 * 2^d

theorem multiplicationWork_bound (d : ℕ) : multiplicationWork d ≤ (6*d+5)*2^d := by
  have h := Nat.mul_le_mul_left 3 (ringWork_bound d)
  have e : (6*d+5)*2^d = 3*((2*d+1)*2^d) + 2*2^d := by ring
  rw [multiplicationWork,e]
  exact Nat.add_le_add_right h _

end InverseFFT

section RootLemmas

theorem halved_root {w : R} {n : ℕ} (root : RootOfOrder w (n*2)) :
    RootOfOrder (w^2) n := by
  refine ⟨?_,fun i hi hn eq => ?_⟩
  · rw [← pow_mul,Nat.mul_comm,root.period]
  · have h := root.shorter (2*i) (by omega) (by omega)
    rw [pow_mul] at h
    exact h eq

theorem squared_powers_fibers {w : R} {n : ℕ} (root : RootOfOrder w (n*2))
    (i j : Fin (n*2)) : (w^i.val)^2 = (w^j.val)^2 ↔ i.val % n = j.val % n := by
  have hn : 0 < n := by have := i.isLt; omega
  have small := halved_root root
  have prim := IsPrimitiveRoot.mk_of_lt (w^2) hn small.period small.shorter
  have e (k : Fin (n*2)) : (w^k.val)^2 = (w^2)^(k.val % n) := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,pow_eq_pow_mod k.val small.period]
  rw [e,e]
  exact ⟨prim.pow_inj (Nat.mod_lt _ hn) (Nat.mod_lt _ hn), fun eq => congrArg (fun t => (w^2)^t) eq⟩

theorem halving_two_indices {n : ℕ} (i : Fin (n*2)) (j : Fin n) :
    i.val % n = j.val ↔ i.val = j.val ∨ i.val = j.val+n := by
  have hn : 0 < n := by have := j.isLt; omega
  constructor
  · intro hm
    have hlt : i.val < 2*n := i.isLt.trans_le (Nat.le_of_eq (Nat.mul_comm n 2))
    have q : i.val / n < 2 := (Nat.div_lt_iff_lt_mul hn).mpr hlt
    have qr := Nat.mod_add_div i.val n
    have two := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp q)
    rcases two with h | h <;> simp [h,hm] at qr
    · exact Or.inl qr.symm
    · exact Or.inr qr.symm
  · rintro (eq | eq)
    · rw [eq,Nat.mod_eq_of_lt j.isLt]
    · simpa [eq] using Nat.mod_eq_of_lt j.isLt

end RootLemmas

section ComplexFFT

/-- The chapter's positive-exponent convention. -/
noncomputable def principalRoot (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / n)

theorem principalRoot_order (n : ℕ) (hn : 0 < n) :
    RootOfOrder (principalRoot n) n := by
  have hp := Complex.isPrimitiveRoot_exp n hn.ne'
  exact ⟨hp.pow_eq_one,fun j hj hlt => hp.pow_ne_one_of_pos_of_lt hj hlt⟩

theorem principalRoot_cancel {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (k : ℕ) :
    (principalRoot (d*n))^(d*k) = (principalRoot n)^k := by
  unfold principalRoot
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  have nc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have dc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  push_cast
  field_simp [nc,dc]; ring

theorem principalRoot_half {n : ℕ} (hn : 0 < n) :
    (principalRoot (n*2))^n = -1 := by
  have h := principalRoot_order (n*2) (by omega)
  exact half_power_eq_neg_one h.period (h.shorter n hn (lt_mul_of_one_lt_right hn (by decide)))

noncomputable def complexFFT (d : ℕ) (a : Fin (2^d) → ℂ) : Buffer (2^d) ℂ :=
  radixFFT d (principalRoot (2^d)) a

theorem complexFFT_correct (d : ℕ) (a : Fin (2^d) → ℂ) (k : Fin (2^d)) :
    (complexFFT d a).get k = dft (principalRoot (2^d)) a k.val :=
  radixFFT_correct d _ a (dyadic_half_power (principalRoot_order _ (Nat.two_pow_pos _))) k

end ComplexFFT

end CLRS.PolynomialFFT
