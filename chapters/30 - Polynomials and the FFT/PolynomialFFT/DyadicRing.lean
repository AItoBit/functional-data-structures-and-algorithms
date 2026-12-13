import PolynomialFFT.Radix
import PolynomialFFT.Modular

open scoped BigOperators
namespace CLRS.PolynomialFFT

variable {R : Type} [CommRing R]

theorem dyadic_orthogonal (d : ℕ) {w : R}
    (root : ∀ t, d=t+1 → w^(2^t : ℕ) = -1)
    (period : w^(2^d : ℕ) = 1) {e : ℕ} (he : 0 < e) (hlt : e < 2^d) :
    dft w (fun _ : Fin (2^d) => (1 : R)) e = 0 := by
  induction d generalizing w e with
  | zero => simp at hlt; omega
  | succ d ih =>
    rw [pow_succ 2 d] at hlt ⊢
    rw [dft_split]
    have eq : w^(2^d : ℕ) = -1 := root d rfl
    by_cases h : e=2^d
    · simp [h,eq]
    · have hp : (w^2)^(2^d : ℕ) = 1 := by
        rw [← pow_mul,Nat.mul_comm,← pow_succ]
        exact period
      have half (t : ℕ) (ht : d=t+1) : (w^2)^(2^t : ℕ) = -1 := by
        rw [← pow_mul,Nat.mul_comm,← pow_succ,← ht]
        exact eq
      have p : 0 < 2^d := Nat.two_pow_pos _
      have hmod : 0 < e % 2^d := by
        apply Nat.pos_of_ne_zero
        intro hz
        have aux := Nat.mod_add_div e (2^d)
        have q : e / (2^d : ℕ) < 2 := (Nat.div_lt_iff_lt_mul p).mpr (by simpa [Nat.mul_comm] using hlt)
        rcases Nat.eq_zero_or_pos (e / (2^d : ℕ)) with h0 | h1
        · simp [h0,hz] at aux
          omega
        · have e1 : e / (2^d : ℕ) = 1 := Nat.le_antisymm (Nat.le_of_lt_succ q) h1
          simp [e1,hz] at aux
          exact h aux.symm
      have zero := ih half hp hmod (Nat.mod_lt _ p)
      have z : dft (w^2) (fun _ : Fin (2^d) => (1 : R)) e = 0 := (dft_mod _ _ e hp).symm.trans zero
      rw [z,mul_zero,add_zero]

/-- Over a ring, inverse normalization uses an explicit multiplicative inverse of n. -/
def ringInverseDFT {n : ℕ} (w scale : R) (a : Fin n → R) (k : Fin n) : R :=
  (∑ j : Fin n, a j*w^(j.val*(n-k.val))) * scale

theorem unit_normalized_inverse {n : ℕ} {w c : R} (wp : w^n = 1) (hc : (n : R)*c=1)
    (orth : ∀ e, 0 < e → e < n → dft w (fun _ : Fin n => (1 : R)) e = 0)
    (a : Fin n → R) (k : Fin n) :
    ringInverseDFT w c (fun j => dft w a j.val) k = a k := by
  have sums (i : Fin n) :
      ∑ j : Fin n, w^(j.val*(i.val+(n-k.val))) = if i=k then (n : R) else 0 := by
    have eq : dft w (fun _ : Fin n => 1) (i.val+(n-k.val)) =
        ∑ j : Fin n, w^(j.val*(i.val+(n-k.val))) := by simp [dft]
    rw [← eq]
    by_cases equal : i=k
    · subst i
      have a : k.val+(n-k.val) = n := by omega
      simp [a,dft,pow_mul' _ _ n,wp]
    · rw [if_neg equal]
      have hv : i.val ≠ k.val := fun e => equal (Fin.ext e)
      by_cases small : i.val < k.val
      · exact orth _ (by omega) (by omega)
      · have a : i.val+(n-k.val) = i.val-k.val+n := by omega
        rw [a,dft_shift _ _ _ wp]
        exact orth _ (by omega) (by omega)
  unfold ringInverseDFT dft
  have convert (j : Fin n) :
      (∑ i : Fin n, a i*w^(i.val*j.val))*w^(j.val*(n-k.val)) =
        ∑ i : Fin n, a i*w^(j.val*(i.val+(n-k.val))) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc, ← pow_add]
    congr 2
    rw [Nat.mul_add,Nat.mul_comm i.val j.val]
  simp_rw [convert]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,sums,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [mul_assoc,hc,mul_one]

/-- The composite-modulus construction with length 2^(d+1). -/
def compositeModulus (d t : ℕ) : ℕ := 2^(t*2^d)+1

def compositeRoot (d t : ℕ) : ZMod (compositeModulus d t) := 2^t

theorem composite_half (d t : ℕ) :
    compositeRoot d t ^ (2^d : ℕ) = -1 := by
  rw [compositeRoot,← pow_mul]
  have z := ZMod.natCast_self (compositeModulus d t)
  simp only [compositeModulus,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] at z
  exact eq_neg_of_add_eq_zero_left z

theorem composite_period (d t : ℕ) :
    compositeRoot d t ^ (2^(d+1) : ℕ) = 1 := by
  rw [pow_succ 2 d,pow_mul,composite_half]
  simp

theorem composite_normalizer (d t : ℕ) (ht : 0 < t) :
    IsUnit ((2^(d+1) : ℕ) : ZMod (compositeModulus d t)) := by
  apply (ZMod.isUnit_iff_coprime _ _).mpr
  have odd : Odd (compositeModulus d t) := by
    have e : 0 < t*2^d := Nat.mul_pos ht (Nat.two_pow_pos _)
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero e.ne'
    unfold compositeModulus
    rw [hk,pow_succ]
    exact ⟨2^k,by omega⟩
  exact odd.coprime_two_left.pow_left _

theorem composite_inverse (d t : ℕ) (ht : 0 < t)
    (a : Fin (2^(d+1)) → ZMod (compositeModulus d t)) (k : Fin (2^(d+1))) :
    ∃ c : ZMod (compositeModulus d t),
      ((2^(d+1) : ℕ) : ZMod (compositeModulus d t))*c = 1 ∧
        ringInverseDFT (compositeRoot d t) c (fun j => dft (compositeRoot d t) a j.val) k = a k := by
  obtain ⟨u,hu⟩ := composite_normalizer d t ht
  have e : ((2^(d+1) : ℕ) : ZMod (compositeModulus d t)) * (↑u⁻¹ : ZMod (compositeModulus d t)) = 1 := by
    rw [← hu]
    exact u.mul_inv
  have half (s : ℕ) (hs : d+1=s+1) : compositeRoot d t ^ (2^s : ℕ) = -1 := by
    have eq : d=s := by omega
    rw [← eq,composite_half]
  exact ⟨↑u⁻¹,e,unit_normalized_inverse (composite_period d t) e
    (fun _ hp hlt => dyadic_orthogonal (d+1) half (composite_period d t) hp hlt) a k⟩

end CLRS.PolynomialFFT
