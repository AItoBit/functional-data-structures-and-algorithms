import NumberTheoryAlgorithms.Euclid
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.Order.Ring.Int

namespace CLRS.NumberTheoryAlgorithms

/-- Cancel a coefficient in a congruence by reducing the modulus by its gcd. -/
theorem congruence_cancel {a n x y : ℤ} (hn : n ≠ 0) :
    (a*x ≡ a*y [ZMOD n]) ↔ (x ≡ y [ZMOD n / Int.gcd a n]) := by
  let d : ℤ := Int.gcd a n
  have hd : d ≠ 0 := by
    have := Int.gcd_pos_of_ne_zero_right a hn
    change (↑(Int.gcd a n) : ℤ) ≠ 0
    exact_mod_cast this.ne'
  have na : n / d * d = n := Int.ediv_mul_cancel_of_dvd Int.gcd_dvd_right
  have aa : a / d * d = a := Int.ediv_mul_cancel_of_dvd Int.gcd_dvd_left
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, ← mul_sub]
  change n ∣ a*(y-x) ↔ n/d ∣ y-x
  constructor
  · intro hm
    have h : n ∣ (a * Int.gcdA a n + n * Int.gcdB a n) * (y-x) := by
      rw [add_mul]
      apply Int.dvd_add
      · rw [show (a * Int.gcdA a n) * (y-x) = (a*(y-x)) * Int.gcdA a n by ring]
        exact dvd_mul_of_dvd_left hm _
      · rw [mul_assoc]
        exact dvd_mul_right _ _
    rw [← Int.gcd_eq_gcd_ab] at h
    change n ∣ d*(y-x) at h
    have h' : (n / d) * d ∣ (y-x)*d := by
      rwa [na, mul_comm (y-x) d]
    exact (Int.mul_dvd_mul_iff_right hd).mp h'
  · intro h
    have h' : (n / d)*d ∣ ((a/d)*(y-x))*d :=
      (Int.mul_dvd_mul_iff_right hd).mpr (dvd_mul_of_dvd_right h _)
    rwa [na, mul_right_comm (a/d), aa] at h'

theorem congruence_solvable (a n b : ℤ) :
    (∃ x, a*x ≡ b [ZMOD n]) ↔ (Int.gcd a n : ℤ) ∣ b := by
  constructor
  · rintro ⟨x,hx⟩
    have hh := Int.modEq_iff_dvd.mp hx
    have ha := dvd_mul_of_dvd_left (Int.gcd_dvd_left : (Int.gcd a n : ℤ) ∣ a) x
    have h := Int.dvd_add ha (dvd_trans Int.gcd_dvd_right hh)
    rwa [add_sub_cancel] at h
  · rintro ⟨k,hk⟩
    refine ⟨Int.gcdA a n * k, Int.modEq_iff_dvd.mpr ?_⟩
    rw [hk, Int.gcd_eq_gcd_ab]
    rw [show (a * Int.gcdA a n + n * Int.gcdB a n) * k - a * (Int.gcdA a n * k) =
        n * (Int.gcdB a n * k) by ring]
    exact dvd_mul_right _ _

/-- Use the reduced modulus to return the least representative of the solution class. -/
def firstSolution (a n : ℕ) (b : ℤ) : ℤ :=
  let r := extendedEuclid a n
  (r.x * (b / r.d)) % ((n : ℤ) / r.d)

def congruenceSolutions (a n : ℕ) (b : ℤ) : List ℤ :=
  if n = 0 then []
  else if (a.gcd n : ℤ) ∣ b then
    (List.range (a.gcd n)).map fun i : ℕ => firstSolution a n b + (i : ℤ) * ((n : ℤ) / a.gcd n)
  else []

theorem firstSolution_correct (a n : ℕ) (b : ℤ) (hn : n ≠ 0) (hb : (a.gcd n : ℤ) ∣ b) :
    ((a : ℤ) * firstSolution a n b ≡ b [ZMOD (n : ℤ)]) := by
  let r := extendedEuclid a n
  let x := r.x * (b / r.d)
  have gcd := extendedEuclid_gcd a n
  have hb' : (r.d : ℤ) ∣ b := by simpa [r,gcd] using hb
  have h : ((a : ℤ)*x ≡ b [ZMOD (n : ℤ)]) := by
    apply Int.modEq_iff_dvd.mpr
    have e : (b / r.d) * r.d = b := Int.ediv_mul_cancel_of_dvd hb'
    change ((n : ℤ) ∣ b - (a : ℤ)*(r.x * (b / r.d)))
    have bez : (r.d : ℤ) = a * r.x + n * r.y := extendedEuclid_bezout a n
    refine ⟨r.y * (b / r.d), ?_⟩
    calc
      _ = (b / r.d) * r.d - (a : ℤ) * (r.x * (b / r.d)) := by rw [e]
      _ = (b / r.d) * ((a : ℤ) * r.x + (n : ℤ) * r.y) - (a : ℤ) * (r.x * (b / r.d)) :=
        congrArg (fun z : ℤ => (b / r.d) * z - (a : ℤ) * (r.x * (b / r.d))) bez
      _ = _ := by ring
  refine ((congruence_cancel (a := (a : ℤ)) (n := (n : ℤ)) (by exact_mod_cast hn)).mpr ?_).trans h
  have hd : Int.gcd (a : ℤ) (n : ℤ) = r.d := gcd.symm
  rw [hd]
  change (x % ((n : ℤ) / r.d) ≡ x [ZMOD (n : ℤ) / r.d])
  exact Int.modEq_iff_dvd.mpr ⟨x / ((n : ℤ) / r.d), by have := Int.emod_add_ediv x ((n : ℤ) / r.d); omega⟩

private theorem stride_pos (a n : ℕ) (hn : 0 < n) :
    0 < (n : ℤ) / a.gcd n := by
  have hd : 0 < a.gcd n := Nat.gcd_pos_of_pos_right _ hn
  have le : a.gcd n ≤ n := Nat.gcd_le_right _ hn
  have h : 0 < n / a.gcd n := Nat.div_pos le hd
  exact_mod_cast h

theorem congruenceSolutions_spec (a n : ℕ) (b x : ℤ) (hn : 0 < n) :
    x ∈ congruenceSolutions a n b ↔
      0 ≤ x ∧ x < n ∧ ((a : ℤ)*x ≡ b [ZMOD (n : ℤ)]) := by
  unfold congruenceSolutions
  rw [if_neg hn.ne']
  by_cases hb : (a.gcd n : ℤ) ∣ b
  · rw [if_pos hb, List.mem_map]
    let t : ℤ := (n : ℤ) / a.gcd n
    let x0 := firstSolution a n b
    have tend : (a.gcd n : ℤ)*t = n :=
      Int.mul_ediv_cancel' (by exact_mod_cast Nat.gcd_dvd_right a n)
    have tp : 0 < t := stride_pos a n hn
    have p0 : 0 ≤ x0 := by
      unfold x0 firstSolution
      exact Int.emod_nonneg _ (by simpa [t, extendedEuclid_gcd] using tp.ne')
    have p1 : x0 < t := by
      change (extendedEuclid a n).x * (b / (extendedEuclid a n).d) %
        ((n : ℤ) / (extendedEuclid a n).d) < t
      rw [extendedEuclid_gcd]
      exact Int.emod_lt_of_pos _ tp
    have good : (a : ℤ)*x0 ≡ b [ZMOD (n : ℤ)] := firstSolution_correct a n b hn.ne' hb
    have equiv (z : ℤ) :
        ((a : ℤ)*z ≡ b [ZMOD (n : ℤ)]) ↔ (x0 ≡ z [ZMOD t]) := by
      have hc := congruence_cancel (a := (a : ℤ)) (n := (n : ℤ)) (x := x0) (y := z)
        (by exact_mod_cast hn.ne')
      exact ⟨fun h => hc.mp (good.trans h.symm), fun h => (hc.mpr h).symm.trans good⟩
    constructor
    · rintro ⟨i,hi,rfl⟩
      change 0 ≤ x0 + (i : ℤ)*t ∧ x0 + (i : ℤ)*t < n ∧ _
      have hinc : (i : ℤ) + 1 ≤ a.gcd n := by
        exact_mod_cast Nat.succ_le_of_lt (List.mem_range.mp hi)
      have hend := mul_le_mul_of_nonneg_right hinc tp.le
      rw [add_mul, one_mul, tend] at hend
      refine ⟨add_nonneg p0 (mul_nonneg (Int.ofNat_zero_le i) tp.le), by omega, ?_⟩
      apply (equiv _).mpr
      exact Int.modEq_iff_dvd.mpr ⟨i, by ring⟩
    · rintro ⟨nonneg,lt,hx⟩
      have h := (equiv x).mp hx
      have emod : x % t = x0 := (show x % t = x0 % t from h.symm).trans (Int.emod_eq_of_lt p0 p1)
      have q0 : 0 ≤ x/t := (Int.ediv_nonneg_iff_of_pos tp).mpr nonneg
      have q1 : x/t < a.gcd n := (Int.ediv_lt_iff_lt_mul tp).mpr (tend.symm ▸ lt)
      refine ⟨(x/t).toNat, List.mem_range.mpr ?_, ?_⟩
      · have q : ((x/t).toNat : ℤ) < a.gcd n := by rwa [Int.toNat_of_nonneg q0]
        exact_mod_cast q
      · change x0 + ((x/t).toNat : ℤ)*t = x
        rw [Int.toNat_of_nonneg q0, mul_comm, ← emod]
        exact Int.emod_add_ediv x t
  · rw [if_neg hb]
    simp only [List.not_mem_nil, false_iff]
    exact fun ⟨_,_,h⟩ => hb ((congruence_solvable (a : ℤ) (n : ℤ) b).mp ⟨x,h⟩)

theorem congruenceSolutions_count (a n : ℕ) (b : ℤ) (hn : 0 < n) :
    (congruenceSolutions a n b).length = if (a.gcd n : ℤ) ∣ b then a.gcd n else 0 := by
  simp only [congruenceSolutions, if_neg hn.ne']
  split <;> simp_all

theorem congruenceSolutions_nodup (a n : ℕ) (b : ℤ) : (congruenceSolutions a n b).Nodup := by
  unfold congruenceSolutions
  split
  · simp
  · rename_i hn
    split
    · apply List.Nodup.map _ List.nodup_range
      intro i j h
      have h' := add_left_cancel h
      have eq := mul_right_cancel₀ (stride_pos a n (Nat.pos_of_ne_zero hn)).ne' h'
      exact_mod_cast eq
    · simp

end CLRS.NumberTheoryAlgorithms
