import Linear.LowerLeaves

namespace CLRS.Linear.Lower
open Finset
variable {n : ℕ}

def tests (p : Fin n → ℕ) : Tree n → List (Fin n × Fin n)
  | .leaf _ => []
  | .ask i j l r => (min i j,max i j) :: (if p i ≤ p j then tests p l else tests p r)

theorem tests_length (p : Fin n → ℕ) (T : Tree n) :
    (tests p T).length = (eval p T).2 := by
  induction T with
  | leaf => simp [tests,eval]
  | ask i j l r il ir => by_cases h : p i ≤ p j <;> simp [tests,eval,h,il,ir]

theorem same_order {p q : Fin n → ℕ} (T : Tree n)
    (h : ∀ a b, (min a b,max a b) ∈ tests p T → (p a ≤ p b ↔ q a ≤ q b)) :
    eval p T = eval q T := by
  induction T with
  | leaf => rfl
  | ask a b l r il ir =>
    have h₀ := h a b (by simp [tests])
    by_cases c : p a ≤ p b
    · have c' := h₀.mp c
      simp only [eval,if_pos c,if_pos c']
      rw [il (fun i j e => h i j (by simp [tests,c,e]))]
    · have c' := fun e => c (h₀.mpr e)
      simp only [eval,if_neg c,if_neg c']
      rw [ir (fun i j e => h i j (by simp [tests,c,e]))]

theorem pair_eq {a b c d : Fin n} :
    (min a b,max a b) = (min c d,max c d) ↔ (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  constructor
  · intro e
    rcases le_total a b with h|h <;> rcases le_total c d with k|k <;>
      simp only [min_eq_left,min_eq_right,max_eq_left,max_eq_right,h,k,Prod.mk.injEq] at e <;> tauto
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · simp [min_comm,max_comm]

def flipOrder (σ : Order n) (i j : Fin n) : Order n := (Equiv.swap i j).trans σ

theorem flip_input (σ : Order n) (i j a : Fin n) :
    input (flipOrder σ i j) a = (Equiv.swap i j (σ.symm a)).val := by
  simp [input,flipOrder,Equiv.symm_swap]

theorem adjacent_answers (σ : Order n) (i j : Fin n) (gap : j.val = i.val + 1)
    (a b : Fin n)
    (different : (min a b,max a b) ≠ (min (σ i) (σ j),max (σ i) (σ j))) :
    input σ a ≤ input σ b ↔ input (flipOrder σ i j) a ≤ input (flipOrder σ i j) b := by
  rw [flip_input,flip_input]
  by_cases ai : σ.symm a = i
  · have ea : a = σ i := by rw [← ai,Equiv.apply_symm_apply]
    by_cases bi : σ.symm b = i
    · have e := σ.symm.injective (ai.trans bi.symm)
      subst b; exact iff_of_true le_rfl le_rfl
    have bj : σ.symm b ≠ j := by
      intro ee
      have eb : b = σ j := by rw [← ee,Equiv.apply_symm_apply]
      exact different (by rw [ea,eb])
    have bni : (σ.symm b).val ≠ i.val := fun e => bi (Fin.ext e)
    have bnj : (σ.symm b).val ≠ j.val := fun e => bj (Fin.ext e)
    simp only [input,ai,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne bi bj]
    omega
  by_cases aj : σ.symm a = j
  · have ea : a = σ j := by rw [← aj,Equiv.apply_symm_apply]
    by_cases bj : σ.symm b = j
    · have e := σ.symm.injective (aj.trans bj.symm)
      subst b; exact iff_of_true le_rfl le_rfl
    have bi : σ.symm b ≠ i := by
      intro ee
      have eb : b = σ i := by rw [← ee,Equiv.apply_symm_apply]
      exact different (pair_eq.mpr (Or.inr ⟨ea,eb⟩))
    have bni : (σ.symm b).val ≠ i.val := fun e => bi (Fin.ext e)
    have bnj : (σ.symm b).val ≠ j.val := fun e => bj (Fin.ext e)
    simp only [input,aj,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne bi bj]
    omega
  have ani : (σ.symm a).val ≠ i.val := fun e => ai (Fin.ext e)
  have anj : (σ.symm a).val ≠ j.val := fun e => aj (Fin.ext e)
  by_cases bi : σ.symm b = i
  · simp only [input,bi,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne ai aj]
    omega
  by_cases bj : σ.symm b = j
  · simp only [input,bj,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne ai aj]
    omega
  simp only [input,Equiv.swap_apply_of_ne_of_ne ai aj,
    Equiv.swap_apply_of_ne_of_ne bi bj]

theorem must_compare {T : Tree n} (σ : Order n) (i j : Fin n) (gap : j.val = i.val+1)
    (differentOutput : (eval (input σ) T).1 ≠ (eval (input (flipOrder σ i j)) T).1) :
    (min (σ i) (σ j), max (σ i) (σ j)) ∈ tests (input σ) T := by
  by_contra! h
  apply differentOutput
  exact congrArg Prod.fst (same_order T (fun a b ha =>
    adjacent_answers σ i j gap a b (fun e => h (e ▸ ha))))

theorem flip_ne (σ : Order n) (i j : Fin n) (gap : j.val = i.val+1) :
    σ ≠ flipOrder σ i j := by
  intro e
  have ee : σ i = σ (Equiv.swap i j i) := congrArg (fun p : Order n => p i) e
  have z := σ.injective ee
  change i = Equiv.swap i j i at z
  rw [Equiv.swap_apply_left] at z
  have := congrArg Fin.val z
  omega

theorem adjacent_distinct (σ : Order n) (i j i' j' : Fin n)
    (g : j.val = i.val+1) (g' : j'.val = i'.val+1)
    (h : (min (σ i) (σ j),max (σ i) (σ j)) = (min (σ i') (σ j'),max (σ i') (σ j'))) :
    i = i' := by
  rcases pair_eq.mp h with ⟨a,_⟩|⟨a,b⟩
  · exact σ.injective a
  · have e := congrArg Fin.val (σ.injective a)
    have e' := congrArg Fin.val (σ.injective b)
    omega

def lowerRank (i : Fin (n-1)) : Fin n := ⟨i.val,by have := i.isLt; omega⟩
def higherRank (i : Fin (n-1)) : Fin n := ⟨i.val+1,by have := i.isLt; omega⟩
def adjacentPair (σ : Order n) (i : Fin (n-1)) :=
  (min (σ (lowerRank i)) (σ (higherRank i)), max (σ (lowerRank i)) (σ (higherRank i)))

theorem adjacentPair_injective (σ : Order n) : Function.Injective (adjacentPair σ) := by
  intro i j h
  have e := adjacent_distinct σ _ _ _ _ rfl rfl h
  exact Fin.ext (congrArg (fun a : Fin n => a.val) e)

theorem leaf_depth {T : Tree n} (h : Correct T) (σ : Order n) :
    n-1 ≤ (eval (input σ) T).2 := by
  have cap : ((univ : Finset (Fin (n-1))).image (adjacentPair σ)).card ≤
      (tests (input σ) T).toFinset.card := by
    apply card_le_card
    intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    rw [List.mem_toFinset]
    exact must_compare σ _ _ rfl (by rw [output h,output h]; exact flip_ne σ _ _ rfl)
  rw [card_image_of_injective _ (adjacentPair_injective σ),card_univ,Fintype.card_fin] at cap
  rw [← tests_length]
  exact cap.trans (List.toFinset_card_le _)

end CLRS.Linear.Lower
