import ApproximationAlgorithms.SubsetSum
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Rat.Floor

namespace CLRS.ApproximationAlgorithms.SubsetSum

def Separated (δ : ℚ) (l : List ℕ) : Prop :=
  l.Pairwise (fun a b : ℕ => (1+δ)*(a : ℚ) < (b : ℚ))

theorem trim_separated (δ : ℚ) (h : 0 ≤ δ) (xs : List ℕ) : Separated δ (trim δ xs) := by
  have aux (l : List ℕ) (p : ℕ) : Separated δ (p::trimAfter δ p l) := by
    induction l generalizing p with
    | nil => simp [Separated,trimAfter]
    | cons a l ih =>
      rw [trimAfter]
      split
      · exact ih p
      · rename_i ge
        have tail := ih a
        refine List.pairwise_cons.mpr ⟨?_,tail⟩
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact lt_of_not_ge ge
        · have e := (List.pairwise_cons.mp tail).1 _ hv
          have lower : (a : ℚ) ≤ (1+δ)*a := by nlinarith
          exact (lt_of_not_ge ge).trans (lt_of_le_of_lt lower e)
  unfold trim
  split
  · simp [Separated]
  · exact aux _ _

theorem last_grows (δ : ℚ) (h : 0 ≤ δ) (p : ℕ) (xs : List ℕ)
    (sep : Separated δ (p::xs)) :
    ∃ z ∈ p::xs, (1+δ)^xs.length*(p : ℚ) ≤ z := by
  induction xs generalizing p with
  | nil => exact ⟨p,by simp,by simp⟩
  | cons a xs ih =>
    obtain ⟨z,hz,grow⟩ := ih a (List.pairwise_cons.mp sep).2
    have e := (List.pairwise_cons.mp sep).1 a (by simp)
    refine ⟨z,List.mem_cons_of_mem _ hz,?_⟩
    rw [List.length_cons,pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left e.le (by positivity)).trans grow

theorem bernoulli_lower (δ : ℚ) (h : 0 ≤ δ) (q : ℕ) :
    1+(q : ℚ)*δ ≤ (1+δ)^q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ,Nat.cast_succ]
    have b := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+δ by linarith)
    have q0 : (0 : ℚ) ≤ q := Nat.cast_nonneg _
    nlinarith [mul_nonneg q0 (sq_nonneg δ)]

theorem positive_length_bound (δ : ℚ) (h : 0 ≤ δ) (q target : ℕ)
    (scale : 1 ≤ (q : ℚ)*δ) (l : List ℕ) (sep : Separated δ l)
    (dom : ∀ x ∈ l, 0 < x ∧ x ≤ target) :
    l.length ≤ q*(Nat.log 2 target+1) := by
  cases l with
  | nil => simp
  | cons a xs =>
    obtain ⟨z,hz,b⟩ := last_grows δ h a xs sep
    have amin : (1 : ℚ) ≤ a := by exact_mod_cast (dom a (by simp)).1
    have grow : (1+δ)^xs.length ≤ (target : ℚ) := by
      have low := mul_le_mul_of_nonneg_left amin (show 0 ≤ (1+δ)^xs.length by positivity)
      rw [mul_one] at low
      exact low.trans (b.trans (by exact_mod_cast (dom z hz).2))
    have dbl : (2 : ℚ) ≤ (1+δ)^q := (by linarith : 2 ≤ 1+(q : ℚ)*δ).trans (bernoulli_lower δ h q)
    by_contra! contra
    have exponent : q*(Nat.log 2 target+1) ≤ xs.length := by simp only [List.length_cons] at contra; omega
    have d := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 2) dbl (Nat.log 2 target+1)
    rw [← pow_mul] at d
    have b := d.trans ((pow_le_pow_right₀ (by linarith : (1 : ℚ) ≤ 1+δ) exponent).trans grow)
    have tooBig : target < 2^(Nat.log 2 target+1) := Nat.lt_pow_succ_log_self (by decide) _
    exact (not_le_of_gt tooBig) (by exact_mod_cast b)

theorem retained_length (δ : ℚ) (h : 0 ≤ δ) (q target : ℕ)
    (scale : 1 ≤ (q : ℚ)*δ) (l : List ℕ) (sep : Separated δ l)
    (cap : ∀ x ∈ l, x ≤ target) :
    l.length ≤ 1+q*(Nat.log 2 target+1) := by
  cases l with
  | nil => simp
  | cons a xs =>
    have positive (x : ℕ) (hx : x ∈ xs) : 0 < x := by
      unfold Separated at sep
      have sep' := (List.pairwise_cons.mp sep).1 x hx
      have zero : 0 ≤ (1+δ)*(a : ℚ) := by positivity
      have bound : (0 : ℚ) < (x : ℚ) := zero.trans_lt sep'
      exact_mod_cast bound
    have hlen := positive_length_bound δ h q target scale xs
      (List.pairwise_cons.mp sep).2 (fun x hx => ⟨positive x hx,cap x (List.mem_cons_of_mem _ hx)⟩)
    simp only [List.length_cons]
    omega

theorem approximate_length (δ : ℚ) (h : 0 ≤ δ) (q target : ℕ)
    (scale : 1 ≤ (q : ℚ)*δ) (l : List ℕ) :
    (approximate δ target l).length ≤ 1+q*(Nat.log 2 target+1) := by
  cases l with
  | nil => simp [approximate]
  | cons a l =>
    apply retained_length δ h q target scale (approximate δ target (a::l))
    · rw [approximate]
      unfold Separated
      have proof := trim_separated δ h
        (approximate δ target l ++ (approximate δ target l).map (a+·))
      unfold Separated at proof
      exact List.Pairwise.sublist List.filter_sublist proof
    · intro x hx
      exact (approximate_feasible _ _ _ hx).2

theorem retained_polynomial (ε : ℚ) (positive : 0 < ε) (target : ℕ) (l : List ℕ) :
    (approximate (delta ε l.length) target l).length ≤
      1+Nat.ceil (1 / delta ε l.length)*(Nat.log 2 target+1) := by
  let δ := delta ε l.length
  have hp : 0 < δ := by
    exact div_pos positive (by positivity)
  have covers : (1 : ℚ) ≤ (Nat.ceil (1/δ) : ℚ)*δ :=
    (div_le_iff₀ hp).mp (Nat.le_ceil _)
  exact approximate_length δ hp.le _ target covers l

end CLRS.ApproximationAlgorithms.SubsetSum
