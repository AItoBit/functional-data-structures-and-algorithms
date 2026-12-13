import Linear.LowerMerge

namespace CLRS.Linear.Lower
open Finset Filter Real Asymptotics
variable {n : ℕ}

def checkIncreasing (fallback : Tree n) (m : ℕ) (h : m ≤ n-1) : Tree n :=
  match m with
  | 0 => .leaf (Equiv.refl _)
  | j+1 => .ask ⟨j,by omega⟩ ⟨j+1,by omega⟩
      (checkIncreasing fallback j (by omega)) fallback

theorem checkIncreasing_correct (T : Tree n) (hc : Correct T) (σ : Order n)
    (j : ℕ) (h : j ≤ n-1)
    (hs : ∀ i k : Fin n, j ≤ i.val → i ≤ k → input σ i ≤ input σ k) :
    Monotone (input σ ∘ (eval (input σ) (checkIncreasing T j h)).1) := by
  induction j with
  | zero =>
    simp only [checkIncreasing,eval,Equiv.refl_apply]
    exact fun i k hk => hs i k (by omega) hk
  | succ j ih =>
    let a : Fin n := ⟨j,by omega⟩
    let b : Fin n := ⟨j+1,by omega⟩
    change Monotone (input σ ∘ (eval (input σ)
      (.ask a b (checkIncreasing T j (by omega)) T)).1)
    by_cases e : input σ a ≤ input σ b
    · simp only [eval,if_pos e]
      apply ih (by omega)
      intro i k hi hk
      by_cases ji : i.val = j
      · have ei : i = a := Fin.ext ji
        by_cases kk : k.val = j
        · rw [ei,show k = a from Fin.ext kk]
        · exact (ei ▸ e).trans (hs b k le_rfl (show b.val ≤ k.val by change j+1 ≤ k.val; have : i.val ≤ k.val := hk; omega))
      · exact hs i k (by omega) hk
    · simpa only [eval,if_neg e] using hc σ

theorem checkIncreasing_depth (T : Tree n) (j : ℕ) (h : j ≤ n-1) :
    (eval (input (Equiv.refl (Fin n))) (checkIncreasing T j h)).2 = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [checkIncreasing,eval]
    have e : input (Equiv.refl (Fin n)) ⟨j,by omega⟩ ≤ input (Equiv.refl (Fin n)) ⟨j+1,by omega⟩ := by simp [input]
    rw [if_pos e]
    rw [ih]

theorem shallow_attained (T : Tree n) (hc : Correct T) :
    ∃ D : Tree n, Correct D ∧ (eval (input (Equiv.refl (Fin n))) D).2 = n-1 := by
  refine ⟨checkIncreasing T (n-1) le_rfl,fun σ => checkIncreasing_correct T hc σ _ le_rfl ?_,
    checkIncreasing_depth T _ le_rfl⟩
  intro i j h e
  have E : i = j := Fin.ext (by have := i.isLt; have := j.isLt; have : i.val ≤ j.val := e; omega)
  rw [E]

theorem log_factorial_upper (n : ℕ) (_hn : 0 < n) :
    logb 2 n.factorial ≤ (n:ℝ)*logb 2 n := by
  have E : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast n.factorial_le_pow
  simpa only [logb_pow] using logb_le_logb_of_le (b:=2) (by norm_num) (by positivity) E

theorem factorial_theta :
    (fun n : ℕ => logb 2 n.factorial) =Θ[atTop] (fun n : ℕ => n*logb 2 n) := by
  refine ⟨IsBigO.of_bound 1 ?_, IsBigO.of_bound 6 ?_⟩ <;>
  filter_upwards [eventually_ge_atTop 9] with n hn
  · have H := log_factorial_upper n (by omega)
    rw [Real.norm_of_nonneg (logb_nonneg (by norm_num) (by exact_mod_cast n.factorial_pos)),
      Real.norm_of_nonneg (mul_nonneg (by positivity)
        (logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega)))), one_mul]
    exact H
  · have H := information n hn
    rw [Real.norm_of_nonneg (logb_nonneg (by norm_num) (by exact_mod_cast n.factorial_pos)),
      Real.norm_of_nonneg (mul_nonneg (by positivity)
        (logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))))]
    exact H

theorem factorial_beats_exponential (C : ℕ) {n : ℕ} (hn : 9 ≤ n)
    (he : 2^(6*(C+2)) ≤ n) : 2^((C+1)*n) < n.factorial := by
  by_contra! h
  have H := factorial_log hn h
  have hi : (2:ℝ)^(6*(C+2)) ≤ n := by exact_mod_cast he
  have L := logb_le_logb_of_le (b:=2) (by norm_num) (by positivity) hi
  rw [logb_pow,logb_self_eq_one (by norm_num),mul_one] at L
  push_cast at L H
  have g : (0:ℝ) < n := by positivity
  have E := mul_le_mul_of_nonneg_left L g.le
  nlinarith

/-- All three target fractions are eventually too large. -/
theorem fast_fraction {T : Tree n} (hc : Correct T) (C : ℕ) (hn : 9 ≤ n)
    (he : 2^(6*(C+2)) ≤ n) :
    (shortOrders T (C*n)).card * 2^n < n.factorial ∧
    (shortOrders T (C*n)).card * n < n.factorial ∧
    (shortOrders T (C*n)).card * 2 < n.factorial := by
  have H := fast_capacity hc (C*n)
  have E := factorial_beats_exponential C hn he
  rw [Nat.add_mul,Nat.one_mul,pow_add] at E
  have M := (Nat.mul_le_mul_right (2^n) H).trans_lt E
  have h := Nat.lt_two_pow_self (n:=n)
  have e : 2 ≤ 2^n := (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ n by omega))
  exact ⟨M,(Nat.mul_le_mul_left _ h.le).trans_lt M,(Nat.mul_le_mul_left _ e).trans_lt M⟩


theorem log_factorial_sum (n : ℕ) :
    logb 2 n.factorial = ∑ i ∈ range n, logb 2 ((i:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,logb_mul (by positivity) (by positivity),
      ih,sum_range_succ,add_comm]


/-- Exhaustively compare the pairs to provide a correct comparison tree
for the fallback branch of the shallow witness. -/
noncomputable def exhaustive (n : ℕ) (S : Finset (Order n)) :
    List (Fin n × Fin n) → Tree n
  | [] => .leaf (if h : ∃ σ, σ ∈ S then h.choose else Equiv.refl _)
  | (a,b)::xs => .ask a b
      (exhaustive n (S.filter fun σ => input σ a ≤ input σ b) xs)
      (exhaustive n (S.filter fun σ => ¬input σ a ≤ input σ b) xs)

private theorem order_eq_of_answers (σ τ : Order n)
    (h : ∀ a b, input σ a ≤ input σ b ↔ input τ a ≤ input τ b) :
    σ = τ := by
  have H (a b : Fin n) (hab : a ≤ b) : input σ (τ a) ≤ input σ (τ b) :=
    (h _ _).mpr (by simpa [input] using (show a.val ≤ b.val from hab))
  have M : Monotone (input σ ∘ τ) := H
  have hi : Function.Injective (input σ) := fun _ _ e => σ.symm.injective (Fin.ext e)
  have unique (ν : Order n) (hm : Monotone (input σ ∘ ν)) : ν = sortBy (input σ) := by
    apply Tuple.eq_sort_iff.mpr
    exact ⟨hm,fun a b ha e => False.elim (ha.ne (ν.injective (hi e)))⟩
  have mono : Monotone (input σ ∘ σ) := by
    simpa [input,Function.comp_def] using (show Monotone (fun i : Fin n => i.val) from fun _ _ h => h)
  exact (unique σ mono).trans (unique τ M).symm

theorem exhaustive_spec (S : Finset (Order n)) (xs : List (Fin n × Fin n))
    (σ : Order n) (hσ : σ ∈ S)
    (agree : ∀ τ ∈ S, ∀ a b, (a,b) ∉ xs → (input σ a ≤ input σ b ↔ input τ a ≤ input τ b)) :
    (eval (input σ) (exhaustive n S xs)).1 = σ := by
  induction xs generalizing S with
  | nil =>
    classical
    have e : ∃ τ, τ ∈ S := ⟨σ,hσ⟩
    rw [exhaustive,dif_pos e,eval]
    exact (order_eq_of_answers σ e.choose (fun a b => agree _ e.choose_spec a b (by simp))).symm
  | cons p xs ih =>
    rcases p with ⟨i,j⟩
    rw [exhaustive,eval]
    by_cases h : input σ i ≤ input σ j
    · rw [if_pos h]
      apply ih _ (mem_filter.mpr ⟨hσ,h⟩)
      intro τ ht a b notmem
      by_cases e : (a,b) = (i,j)
      · obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp e
        exact iff_of_true h (mem_filter.mp ht).2
      · exact agree τ (mem_filter.mp ht).1 a b (by simp [e,notmem])
    · rw [if_neg h]
      apply ih _ (mem_filter.mpr ⟨hσ,h⟩)
      intro τ ht a b notmem
      by_cases e : (a,b) = (i,j)
      · obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp e
        exact iff_of_false h (mem_filter.mp ht).2
      · exact agree τ (mem_filter.mp ht).1 a b (by simp [e,notmem])

theorem shallow_sort (n : ℕ) :
    ∃ D : Tree n, Correct D ∧ (eval (input (Equiv.refl (Fin n))) D).2 = n-1 := by
  classical
  let pairs := (univ : Finset (Fin n × Fin n)).toList
  apply shallow_attained (exhaustive n univ pairs)
  intro σ
  have e := exhaustive_spec univ pairs σ (mem_univ _) (fun τ _ a b e =>
    False.elim (e (by simp [pairs])))
  simpa only [e,input,Function.comp_def,Equiv.symm_apply_apply] using
    (show Monotone (fun i : Fin n => i.val) from fun _ _ h => h)

end CLRS.Linear.Lower
