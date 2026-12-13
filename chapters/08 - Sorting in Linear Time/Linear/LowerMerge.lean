import Linear.LowerAdjacent
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Fin

namespace CLRS.Linear.Lower
open Finset Real Filter Asymptotics
variable {n : ℕ}

def MergeInput (σ : Order (n+n)) : Prop :=
  Monotone (fun i : Fin n => input σ (i.castAdd n)) ∧
  Monotone (fun i : Fin n => input σ (i.natAdd n))

def MergeCorrect (T : Tree (n+n)) :=
  ∀ σ, MergeInput σ → Monotone (input σ ∘ (eval (input σ) T).1)

theorem output_when {T : Tree n} {σ : Order n} (h : Monotone (input σ ∘ (eval (input σ) T).1)) :
    (eval (input σ) T).1 = σ := by
  let τ := (eval (input σ) T).1
  have i : Function.Injective (input σ) := fun _ _ e => σ.symm.injective (Fin.ext e)
  have unique (ν : Order n) (hm : Monotone (input σ ∘ ν)) : ν = sortBy (input σ) := by
    apply Tuple.eq_sort_iff.mpr
    exact ⟨hm,fun a b ha e => False.elim (ha.ne (ν.injective (i e)))⟩
  have mono : Monotone (input σ ∘ σ) := by
    simpa [input,Function.comp_def] using (show Monotone (fun i : Fin n => i.val) from fun _ _ h => h)
  exact (unique τ h).trans (unique σ mono).symm

/-- Each n-element set of red ranks gives a distinct interleaving. -/
noncomputable def interleave (S : Finset (Fin (n+n))) (h : S.card = n) : Order (n+n) :=
  have hc : Sᶜ.card = n := by simp [card_compl,h]
  let e : Fin n ⊕ Fin n ≃ Fin (n+n) :=
    ((S.orderIsoOfFin h).toEquiv.sumCongr
      ((Sᶜ.orderIsoOfFin hc).toEquiv.trans (Equiv.subtypeEquivRight fun x => mem_compl))).trans
      (Equiv.sumCompl fun x => x ∈ S)
  e.symm.trans finSumFinEquiv

theorem interleave_left (S : Finset (Fin (n+n))) (h : S.card = n) (i : Fin n) :
    (interleave S h).symm (i.castAdd n) = (S.orderIsoOfFin h i).val := by
  unfold interleave
  rw [← finSumFinEquiv_apply_left,Equiv.symm_trans_apply,Equiv.symm_symm,Equiv.symm_apply_apply]
  rfl

theorem interleave_right (S : Finset (Fin (n+n))) (h : S.card = n) (i : Fin n) :
    (interleave S h).symm (i.natAdd n) =
      (Sᶜ.orderIsoOfFin (by simp [card_compl,h] : Sᶜ.card = n) i).val := by
  unfold interleave
  rw [← finSumFinEquiv_apply_right,Equiv.symm_trans_apply,Equiv.symm_symm,Equiv.symm_apply_apply]
  rfl

theorem interleave_valid (S : Finset (Fin (n+n))) (h : S.card = n) :
    MergeInput (interleave S h) := by
  constructor <;> intro i j e
  · simp only [input,interleave_left]
    exact (S.orderIsoOfFin h).monotone e
  · simp only [input,interleave_right]
    exact (Sᶜ.orderIsoOfFin (by simp [card_compl,h])).monotone e

theorem interleave_recover (S : Finset (Fin (n+n))) (h : S.card = n) :
    (univ : Finset (Fin n)).image (fun i => (interleave S h).symm (i.castAdd n)) = S := by
  ext x
  simp only [mem_image,mem_univ,true_and, interleave_left]
  refine ⟨?_,?_⟩
  · rintro ⟨i,rfl⟩
    exact (S.orderIsoOfFin h i).property
  · intro hx
    use (S.orderIsoOfFin h).symm ⟨x,hx⟩
    exact congrArg Subtype.val ((S.orderIsoOfFin h).apply_symm_apply ⟨x,hx⟩)

theorem merge_count (n : ℕ) : by classical exact
    (Finset.univ.filter (fun σ : Order (n+n) => MergeInput σ)).card = (2*n).choose n := by
  classical
  let S := (univ : Finset (Fin (n+n))).powersetCard n
  let f (s : ↥S) : Order (n+n) := interleave s.val (mem_powersetCard.mp s.property).2
  have inj : Function.Injective f := by
    intro a b e
    have ea := interleave_recover a.val (mem_powersetCard.mp a.property).2
    have eb := interleave_recover b.val (mem_powersetCard.mp b.property).2
    change interleave a.val _ = interleave b.val _ at e
    apply Subtype.ext
    rw [← ea,← eb,e]
  let P := (univ : Finset ↥S).image f
  have eq : P = univ.filter (fun σ : Order (n+n) => MergeInput σ) := by
    ext σ
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · intro h
      obtain ⟨s,_,rfl⟩ := mem_image.mp h
      exact interleave_valid s.val _
    · intro h
      let g (i : Fin n) := σ.symm (i.castAdd n)
      let b (i : Fin n) := σ.symm (i.natAdd n)
      have gi : Function.Injective g := fun i j e => Fin.ext
        (congrArg (fun z : Fin (n+n) => z.val) (σ.symm.injective e))
      have bi : Function.Injective b := by
        intro i j e
        have E := congrArg Fin.val (σ.symm.injective e)
        simp only [Fin.coe_natAdd] at E
        exact Fin.ext (by omega)
      let s := univ.image g
      have sc : s.card = n := by simp [s,card_image_of_injective _ gi]
      have sb : s ∈ S := mem_powersetCard.mpr ⟨subset_univ _,sc⟩
      have gl : g = s.orderEmbOfFin sc :=
        orderEmbOfFin_unique sc (fun i => mem_image.mpr ⟨i,mem_univ _,rfl⟩)
          (h.1.strictMono_of_injective fun i j e => gi (Fin.ext e))
      have bs : ∀ i, b i ∈ sᶜ := by
        intro i
        rw [mem_compl]
        rintro h
        obtain ⟨j,_,e⟩ := mem_image.mp h
        have E := congrArg Fin.val (σ.symm.injective e)
        simp only [Fin.coe_natAdd,Fin.coe_castAdd] at E
        have := j.isLt
        omega
      have bc : sᶜ.card = n := by simp [card_compl,sc]
      have bl : b = sᶜ.orderEmbOfFin bc :=
        orderEmbOfFin_unique bc bs (h.2.strictMono_of_injective fun i j e => bi (Fin.ext e))
      refine mem_image.mpr ⟨⟨s,sb⟩,mem_univ _,?_⟩
      apply (Equiv.symm_bijective (α:=Fin (n+n)) (β:=Fin (n+n))).1
      ext z
      obtain ⟨x,rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n+n)).surjective z
      cases x with
      | inl i =>
        rw [finSumFinEquiv_apply_left]
        exact congrArg Fin.val ((interleave_left s sc i).trans (congrFun gl i).symm)
      | inr i =>
        rw [finSumFinEquiv_apply_right]
        exact congrArg Fin.val ((interleave_right s sc i).trans (congrFun bl i).symm)
  rw [← eq,show P.card = Fintype.card ↥S by simp [P,card_image_of_injective _ inj]]
  simp [S,Fintype.card_coe,card_powersetCard,Finset.card_fin,Nat.two_mul]

theorem merge_cardinal_bound (T : Tree (n+n)) (h : ℕ) (hc : MergeCorrect T)
    (ht : ∀ σ, MergeInput σ → (eval (input σ) T).2 ≤ h) :
    (2*n).choose n ≤ 2^h := by
  classical
  rw [← merge_count n]
  exact restricted_capacity _ h (fun σ hσ => hc σ ((mem_filter.mp hσ).2))
    (fun σ hσ => ht σ ((mem_filter.mp hσ).2))

theorem central_information (n h : ℕ) (hn : 0 < n) (hc : (2*n).choose n ≤ 2^h) :
    2*(n:ℝ) - logb 2 (2*n+1) ≤ h := by
  have e := Nat.four_pow_le_two_mul_add_one_mul_central_binom n
  have E : (4:ℝ)^n ≤ (2*n+1:ℝ)*(2:ℝ)^h := by
    exact_mod_cast e.trans (Nat.mul_le_mul_left _ hc)
  have H := logb_le_logb_of_le (b:=2) (by norm_num) (by positivity) E
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  rw [logb_mul (by positivity) (by positivity),logb_pow,logb_pow,logb_self_eq_one (by norm_num),
    show (4:ℝ)=2^2 by norm_num,logb_pow,logb_self_eq_one (by norm_num)] at H
  norm_num at H
  linarith

theorem merge_information (T : Tree (n+n)) (h : ℕ) (hn : 0 < n) (hc : MergeCorrect T)
    (ht : ∀ σ, MergeInput σ → (eval (input σ) T).2 ≤ h) :
    2*(n:ℝ) - logb 2 (2*n+1) ≤ h :=
  central_information n h hn (merge_cardinal_bound T h hc ht)


def Side (a : Fin (n+n)) := a.val < n

theorem flip_valid (σ : Order (n+n)) (hs : MergeInput σ)
    (i j : Fin (n+n)) (gap : j.val = i.val+1)
    (cross : ¬ (Side (σ i) ↔ Side (σ j))) :
    MergeInput (flipOrder σ i j) := by
  constructor
  · intro a b ab
    apply (adjacent_answers σ i j gap _ _ ?_).mp (hs.1 ab)
    intro e
    have H (a : Fin n) : Side (a.castAdd n) := a.isLt
    rcases pair_eq.mp e with ⟨e₁,e₂⟩|⟨e₁,e₂⟩
    · exact cross (iff_of_true (e₁ ▸ H a) (e₂ ▸ H b))
    · exact cross (iff_of_true (e₂ ▸ H b) (e₁ ▸ H a))
  · intro a b ab
    apply (adjacent_answers σ i j gap _ _ ?_).mp (hs.2 ab)
    intro e
    have H (a : Fin n) : ¬ Side (a.natAdd n) := by unfold Side; simp
    rcases pair_eq.mp e with ⟨e₁,e₂⟩|⟨e₁,e₂⟩
    · exact cross (iff_of_false (e₁ ▸ H a) (e₂ ▸ H b))
    · exact cross (iff_of_false (e₂ ▸ H b) (e₁ ▸ H a))

theorem cross_compared {T : Tree (n+n)} (hc : MergeCorrect T) (σ : Order (n+n))
    (hs : MergeInput σ) (i j : Fin (n+n)) (gap : j.val = i.val+1)
    (cross : ¬ (Side (σ i) ↔ Side (σ j))) :
    (min (σ i) (σ j), max (σ i) (σ j)) ∈ tests (input σ) T := by
  apply must_compare σ i j gap
  rw [output_when (hc _ hs), output_when (hc _ (flip_valid σ hs i j gap cross))]
  exact flip_ne σ i j gap

/-- Alternating rank order of two sorted lists. The first list gets the
even ranks, the second list gets the odd ranks. -/
def alternating (n : ℕ) : Order (n+n) where
  toFun i := if i.val % 2 = 0 then ⟨i.val/2, by have := i.isLt; omega⟩
    else ⟨n + i.val/2, by have := i.isLt; omega⟩
  invFun i := if h : i.val < n then ⟨2*i.val,by omega⟩ else
    ⟨2*(i.val-n)+1,by have := i.isLt; omega⟩
  left_inv := by
    intro i
    apply Fin.ext
    have hi := i.isLt
    dsimp
    split <;> simp only
    all_goals split <;> simp only <;> omega
  right_inv := by
    intro i
    apply Fin.ext
    have hi := i.isLt
    dsimp
    split <;> simp only
    all_goals split <;> simp only <;> omega

theorem alternating_valid (n : ℕ) : MergeInput (alternating n) := by
  constructor <;> intro i j h
  · have hi := i.isLt; have hj := j.isLt
    simpa [input,alternating,Fin.coe_castAdd,hi,hj] using Nat.mul_le_mul_left 2 (show i.val ≤ j.val from h)
  · simpa [input,alternating,Fin.coe_natAdd] using
      Nat.add_le_add_right (Nat.mul_le_mul_left 2 (show i.val ≤ j.val from h)) 1

theorem alternating_side (i : Fin (n+n)) : Side (alternating n i) ↔ i.val%2=0 := by
  unfold Side alternating
  dsimp only [Equiv.coe_fn_mk]
  have hi := i.isLt
  split <;> simp only <;> omega

theorem merge_exact_lower {T : Tree (n+n)} (h : MergeCorrect T) :
    2*n-1 ≤ (eval (input (alternating n)) T).2 := by
  let σ := alternating n
  have cap : ((univ : Finset (Fin (n+n-1))).image (adjacentPair σ)).card ≤
      (tests (input σ) T).toFinset.card := by
    apply card_le_card
    intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    rw [List.mem_toFinset]
    apply cross_compared h σ (alternating_valid n) _ _ rfl
    rw [alternating_side,alternating_side]
    change ¬ (i.val%2 = 0 ↔ (i.val+1)%2 = 0)
    omega
  rw [card_image_of_injective _ (adjacentPair_injective σ),card_univ,Fintype.card_fin] at cap
  rw [← tests_length,Nat.two_mul]
  exact cap.trans (List.toFinset_card_le _)



theorem merge_defect_small :
    (fun n : ℕ => logb 2 ((2:ℝ)*n+1)) =o[atTop] (fun n : ℕ => (n:ℝ)) := by
  have t : Tendsto (fun n : ℕ => 2*(n:ℝ)+1) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num)
      |>.atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
  have l := (Real.isLittleO_log_id_atTop.comp_tendsto t).const_mul_left ((Real.log 2)⁻¹)
  have f : (fun n : ℕ => 2*(n:ℝ)+1) =O[atTop] (fun n : ℕ => (n:ℝ)) := by
    apply IsBigO.of_bound 3
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
    have e : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simpa only [Real.logb,div_eq_inv_mul,Function.comp_def,id_eq] using l.trans_isBigO f

end CLRS.Linear.Lower
