import Linear.LowerMean

namespace CLRS.Linear.Lower
open Finset
variable {n : ℕ}

/-- A random node has an arbitrary nonzero number of equiprobable branches. -/
inductive RandomTree (n : ℕ)
  | leaf (σ : Order n)
  | ask (i j : Fin n) (l r : RandomTree n)
  | draw (k : ℕ) (next : Fin (k+1) → RandomTree n)

def RandomTree.validOn (p : Fin n → ℕ) : RandomTree n → Prop
  | .leaf σ => Monotone (p ∘ σ)
  | .ask i j l r => if p i ≤ p j then validOn p l else validOn p r
  | .draw _ next => ∀ b, validOn p (next b)

noncomputable def RandomTree.weight (S : Finset (Order n)) : RandomTree n → ℝ
  | .leaf _ => 0
  | .ask i j l r =>
    weight (S.filter fun a => input a i ≤ input a j) l +
    weight (S.filter fun a => ¬input a i ≤ input a j) r + S.card
  | .draw k next => (∑ b, weight S (next b)) / ((k:ℝ)+1)

theorem weight_ask (S : Finset (Order n)) (i j : Fin n) (l r : Tree n) :
    weight S (.ask i j l r) = weight (S.filter fun a => input a i ≤ input a j) l +
    weight (S.filter fun a => ¬input a i ≤ input a j) r + S.card := by
  let L := S.filter fun a => input a i ≤ input a j
  let R := S.filter fun a => ¬input a i ≤ input a j
  have card : L.card + R.card = S.card := filter_card_add_filter_neg_card_eq_card _
  have eL : (∑ σ ∈ L, ((eval (input σ) (.ask i j l r)).2 : ℝ)) = weight L l + L.card := by
    unfold weight
    have e : (∑ _σ ∈ L, (1:ℝ)) = L.card := by simp
    rw [← e,← sum_add_distrib]
    apply sum_congr rfl
    intro σ hσ
    simp [eval,(mem_filter.mp hσ).2,Nat.cast_add]
  have eR : (∑ σ ∈ R, ((eval (input σ) (.ask i j l r)).2 : ℝ)) = weight R r + R.card := by
    unfold weight
    have e : (∑ _σ ∈ R, (1:ℝ)) = R.card := by simp
    rw [← e,← sum_add_distrib]
    apply sum_congr rfl
    intro σ hσ
    simp [eval,(mem_filter.mp hσ).2,Nat.cast_add]
  conv_lhs => unfold weight; rw [← sum_filter_add_sum_filter_not S (fun σ => input σ i ≤ input σ j)]
  change (∑ σ ∈ L, ((eval (input σ) (.ask i j l r)).2 : ℝ)) +
    (∑ σ ∈ R, ((eval (input σ) (.ask i j l r)).2 : ℝ)) = _
  rw [eL,eR]
  change _ = weight L l + weight R r + S.card
  have hcast : (L.card:ℝ)+R.card = S.card := by exact_mod_cast card
  linarith

theorem derandomize (T : RandomTree n) (S : Finset (Order n))
    (h : ∀ a ∈ S, T.validOn (input a)) :
    ∃ D : Tree n, (∀ a ∈ S, Monotone (input a ∘ (eval (input a) D).1)) ∧
      weight S D ≤ T.weight S := by
  induction T generalizing S with
  | leaf σ => exact ⟨.leaf σ,h,by simp [weight,eval,RandomTree.weight]⟩
  | ask i j l r il ir =>
    obtain ⟨L,hl,eL⟩ := il (S.filter fun a => input a i ≤ input a j) (fun a ha => by
      simpa [RandomTree.validOn,(mem_filter.mp ha).2] using h a (mem_filter.mp ha).1)
    obtain ⟨R,hr,eR⟩ := ir (S.filter fun a => ¬input a i ≤ input a j) (fun a ha => by
      simpa [RandomTree.validOn,(mem_filter.mp ha).2] using h a (mem_filter.mp ha).1)
    refine ⟨.ask i j L R,?_,?_⟩
    · intro a ha
      by_cases e : input a i ≤ input a j
      · simpa [eval,e] using hl a (mem_filter.mpr ⟨ha,e⟩)
      · simpa [eval,e] using hr a (mem_filter.mpr ⟨ha,e⟩)
    · rw [weight_ask,RandomTree.weight]
      linarith
  | draw k next ih =>
    obtain ⟨b,_,hmin⟩ := (univ : Finset (Fin (k+1))).exists_min_image
      (fun b => (next b).weight S) ⟨0,mem_univ _⟩
    obtain ⟨D,hD,eD⟩ := ih b S (fun a ha => h a ha b)
    refine ⟨D,hD,eD.trans ?_⟩
    rw [RandomTree.weight,le_div_iff₀ (by positivity)]
    calc
      _ = ∑ _i : Fin (k+1), (next b).weight S := by simp [Nat.cast_add]; ring
      _ ≤ _ := sum_le_sum hmin

noncomputable def RandomTree.average (T : RandomTree n) : ℝ :=
  T.weight univ / (n.factorial:ℝ)

theorem randomized_lower {T : RandomTree n} (h : ∀ a, T.validOn (input a)) (hn : 9 ≤ n) :
    (n:ℝ)*Real.logb 2 n ≤ 6 * T.average := by
  obtain ⟨D,hD,hcost⟩ := derandomize T univ (fun a _ => h a)
  have hc : Correct D := fun a => hD a (mem_univ _)
  have E := average_lower hc hn
  have K : average D ≤ T.average := div_le_div_of_nonneg_right hcost (by positivity)
  linarith


def shape : Tree n → Shape
  | .leaf _ => .leaf
  | .ask _ _ l r => .branch (shape l) (shape r)

theorem external_dominates (T : Tree n) (S : Finset (Order n))
    (inj : Set.InjOn (fun σ => (eval (input σ) T).1) S) :
    S.card ≤ leaves (shape T) ∧ weight S T ≤ external (shape T) := by
  induction T generalizing S with
  | leaf a =>
    have cap : S.card ≤ 1 := card_le_one.mpr (fun x hx y hy => inj hx hy rfl)
    exact ⟨cap,by simp [external,shape,weight,eval]⟩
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
    obtain ⟨a,b⟩ := il L hL
    obtain ⟨c,d⟩ := ir R hR
    have card : L.card + R.card = S.card := filter_card_add_filter_neg_card_eq_card _
    have bound : S.card ≤ leaves (shape l) + leaves (shape r) := by omega
    refine ⟨bound,?_⟩
    rw [weight_ask,shape,external_step,leaves]
    change weight L l + weight R r + S.card ≤ _
    have e : (S.card:ℝ) ≤ leaves (shape l) + leaves (shape r) := by exact_mod_cast bound
    push_cast
    linarith

theorem external_sort_lower {T : Tree n} (h : Correct T) :
    (n.factorial:ℝ)*Real.log n.factorial ≤ (external (shape T):ℝ)*Real.log 2 := by
  have E := average_info h
  have z : (0:ℝ) < n.factorial := by positivity
  have ew : weight (Finset.univ : Finset (Order n)) T ≤ external (shape T) :=
    (external_dominates T _ (fun a _ b _ e => by
      change (eval (input a) T).1 = (eval (input b) T).1 at e
      rwa [output h a,output h b] at e)).2
  unfold average at E
  rw [div_mul_eq_mul_div] at E
  simpa only [mul_comm (Real.log (n.factorial:ℝ))] using
    ((le_div_iff₀ z).mp E).trans (mul_le_mul_of_nonneg_right ew (by positivity))

end CLRS.Linear.Lower
