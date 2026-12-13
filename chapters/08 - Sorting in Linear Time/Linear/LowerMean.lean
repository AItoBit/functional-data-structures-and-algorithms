import Linear.LowerAdjacent
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

namespace CLRS.Linear.Lower
open Finset Real Filter Asymptotics
variable {n : ℕ}

inductive Shape where
  | leaf
  | branch (l r : Shape)

def leaves : Shape → ℕ
  | .leaf => 1
  | .branch l r => leaves l + leaves r

def external : Shape → ℕ
  | .leaf => 0
  | .branch l r => external l + external r + leaves l + leaves r

theorem external_step (l r : Shape) :
    external (.branch l r) = external l + external r + leaves (.branch l r) := by
  simp [external,leaves,Nat.add_assoc]

theorem leaves_pos (s : Shape) : 0 < leaves s := by
  induction s with
  | leaf => decide
  | branch l r il ir => simp [leaves]; omega

def comb : ℕ → Shape
  | 0 => .leaf
  | k+1 => .branch .leaf (comb k)

theorem comb_leaves (n : ℕ) : leaves (comb n) = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [comb,leaves,ih,Nat.add_comm]

theorem leaf_count_possible (k : ℕ) (h : 0 < k) :
    ∃ d : ℕ, ∃ t : Shape, leaves t = k ∧ external t = d :=
  ⟨_,comb (k-1),by rw [comb_leaves]; omega,rfl⟩

noncomputable def minimum (k : ℕ) : ℕ := by
  classical
  exact if h : 0 < k then Nat.find (leaf_count_possible k h) else 0

theorem minimum_attained (k : ℕ) (h : 0 < k) :
    ∃ t : Shape, leaves t = k ∧ external t = minimum k := by
  classical
  rw [minimum,dif_pos h]
  exact Nat.find_spec (leaf_count_possible k h)

theorem minimum_lower (t : Shape) : minimum (leaves t) ≤ external t := by
  classical
  rw [minimum,dif_pos (leaves_pos t)]
  exact Nat.find_min' (leaf_count_possible _ (leaves_pos t)) ⟨t,rfl,rfl⟩

/-- This pair of implications characterizes the minimum in the split recurrence. -/
theorem minimum_recurrence {k : ℕ} (hk : 1 < k) :
    (∀ i : ℕ, ∀ _hi : 0 < i, ∀ _hik : i < k,
      minimum k ≤ minimum i + minimum (k-i) + k) ∧
    ∃ (i : ℕ) (_hi : 0 < i) (_hik : i < k),
      minimum k = minimum i + minimum (k-i) + k := by
  have hp : 0 < k := by omega
  have upper (i : ℕ) (hi : 0 < i) (hik : i < k) :
      minimum k ≤ minimum i + minimum (k-i) + k := by
    obtain ⟨l,hl,el⟩ := minimum_attained i hi
    obtain ⟨r,hr,er⟩ := minimum_attained (k-i) (by omega)
    have h := minimum_lower (.branch l r)
    have e : leaves (.branch l r) = k := by simp [leaves,hl,hr]; omega
    rwa [external_step,e,el,er] at h
  refine ⟨upper,?_⟩
  obtain ⟨t,ht,et⟩ := minimum_attained k hp
  cases t with
  | leaf => simp [leaves] at ht; omega
  | branch l r =>
    have hl := leaves_pos l
    have hr := leaves_pos r
    have e : leaves l + leaves r = k := ht
    have h₁ := minimum_lower l
    have h₂ := minimum_lower r
    have ep : k - leaves l = leaves r := by omega
    have h := upper (leaves l) hl (by omega)
    rw [ep] at h
    rw [external_step,ht] at et
    refine ⟨leaves l,hl,by omega,?_⟩
    rw [ep]
    omega

theorem entropy_balance {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * (((a+b)/2) * log ((a+b)/2)) ≤ a*log a + b*log b := by
  obtain ⟨_,H⟩ := convexOn_mul_log
  have H := H (x:=a) (show a ∈ Set.Ici 0 from ha) (y:=b) (show b ∈ Set.Ici 0 from hb)
      (a:=(1:ℝ)/2) (b:=(1:ℝ)/2) (by norm_num) (by norm_num) (by norm_num)
  change (1/2*a+1/2*b)*log (1/2*a+1/2*b) ≤ 1/2*(a*log a)+1/2*(b*log b) at H
  rw [show (1:ℝ)/2*a+1/2*b = (a+b)/2 by ring] at H
  linarith

theorem entropy_split {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)*log (a+b) ≤ a*log a + b*log b + (a+b)*log 2 := by
  by_cases h : a+b = 0
  · have h₁ : a = 0 := by linarith
    have h₂ : b = 0 := by linarith
    simp [h₁,h₂]
  have H := entropy_balance ha hb
  rw [log_div h (by norm_num)] at H
  linarith

theorem external_entropy (s : Shape) :
    (leaves s : ℝ) * log (leaves s : ℝ) ≤ (external s : ℝ)*log 2 := by
  induction s with
  | leaf => simp [external,leaves]
  | branch l r il ir =>
    rw [external_step]
    have H := entropy_split (a:=(leaves l:ℝ)) (b:=(leaves r:ℝ)) (by positivity) (by positivity)
    simp only [leaves,Nat.cast_add] at *
    linarith

theorem minimum_entropy {k : ℕ} (hk : 0 < k) :
    (k:ℝ)*log k ≤ (minimum k : ℝ)*log 2 := by
  obtain ⟨t,h,e⟩ := minimum_attained k hk
  simpa only [h,e] using external_entropy t

noncomputable def weight (S : Finset (Order n)) (T : Tree n) : ℝ :=
  ∑ σ ∈ S, ((eval (input σ) T).2 : ℝ)

theorem subset_entropy (T : Tree n) (S : Finset (Order n))
    (inj : Set.InjOn (fun σ => (eval (input σ) T).1) S) :
    (S.card : ℝ)*log S.card ≤ weight S T * log 2 := by
  classical
  induction T generalizing S with
  | leaf a =>
    have cap : S.card ≤ 1 := card_le_one.mpr (fun x hx y hy => inj hx hy rfl)
    have he : S.card = 0 ∨ S.card = 1 := by omega
    rcases he with e|e <;> simp [e,weight,eval]
  | ask i j l r il ir =>
    let L := S.filter fun σ => input σ i ≤ input σ j
    let R := S.filter fun σ => ¬ input σ i ≤ input σ j
    have hL : Set.InjOn (fun σ => (eval (input σ) l).1) L := by
      intro a ha b hb e
      exact inj (mem_filter.mp ha).1 (mem_filter.mp hb).1
        (by simpa only [eval,if_pos (mem_filter.mp ha).2, if_pos (mem_filter.mp hb).2])
    have hR : Set.InjOn (fun σ => (eval (input σ) r).1) R := by
      intro a ha b hb e
      exact inj (mem_filter.mp ha).1 (mem_filter.mp hb).1
        (by simpa only [eval,if_neg (mem_filter.mp ha).2, if_neg (mem_filter.mp hb).2])
    have card : L.card + R.card = S.card := filter_card_add_filter_neg_card_eq_card _
    have w : weight S (.ask i j l r) = weight L l + weight R r + S.card := by
      have eL : (∑ σ ∈ L, ((eval (input σ) (.ask i j l r)).2 : ℝ)) = weight L l + L.card := by
        unfold weight
        have e : (∑ _σ ∈ L, (1:ℝ)) = L.card := by simp
        rw [← e,← sum_add_distrib]
        · apply sum_congr rfl
          intro σ hσ
          simp [eval,(mem_filter.mp hσ).2,Nat.cast_add]
      have eR : (∑ σ ∈ R, ((eval (input σ) (.ask i j l r)).2 : ℝ)) = weight R r + R.card := by
        unfold weight
        have e : (∑ _σ ∈ R, (1:ℝ)) = R.card := by simp
        rw [← e,← sum_add_distrib]
        · apply sum_congr rfl
          intro σ hσ
          simp [eval,(mem_filter.mp hσ).2,Nat.cast_add]
      unfold weight
      rw [← sum_filter_add_sum_filter_not S (fun σ => input σ i ≤ input σ j)]
      change _ + _ = _
      rw [eL,eR]
      unfold weight
      have hcast : (L.card:ℝ)+R.card = S.card := by exact_mod_cast card
      linarith
    have hl := il L hL
    have hr := ir R hR
    have hs := entropy_split (a:=(L.card:ℝ)) (b:=(R.card:ℝ)) (by positivity) (by positivity)
    rw [← Nat.cast_add,card] at hs
    rw [w]
    linarith


noncomputable def average (T : Tree n) : ℝ := weight univ T / (n.factorial:ℝ)

theorem average_info {T : Tree n} (h : Correct T) :
    log n.factorial ≤ average T * log 2 := by
  have E := subset_entropy T (univ : Finset (Order n)) (fun a _ b _ e => by
    change (eval (input a) T).1 = (eval (input b) T).1 at e
    rwa [output h a,output h b] at e)
  simp only [card_univ,Order,Fintype.card_perm,Fintype.card_fin] at E
  have z : (0:ℝ) < n.factorial := by positivity
  unfold average
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ z).mpr (by simpa only [mul_comm (log (n.factorial:ℝ))] using E)

theorem average_lower {T : Tree n} (h : Correct T) (hn : 9 ≤ n) :
    (n:ℝ)*logb 2 n ≤ 6 * average T := by
  have H := information n hn
  have pos := log_pos (show (1:ℝ)<2 by norm_num)
  have E : logb 2 n.factorial ≤ average T := (div_le_iff₀ pos).mpr (average_info h)
  linarith

end CLRS.Linear.Lower
