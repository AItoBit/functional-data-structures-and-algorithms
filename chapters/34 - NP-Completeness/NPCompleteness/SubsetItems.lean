import NPCompleteness.SubsetReduction

open scoped BigOperators
namespace CLRS.NPCompleteness.SubsetReduction

/-- Distinguish the two choices for a variable and the two slack items for a
clause. The index must be retained if any two item values coincide. -/
abbrev Item (n m : ℕ) := ((Fin n × Bool) ⊕ (Fin m × Bool))

def itemDigits {n m : ℕ} (f : Fin m → Fin 3 → Literal (Fin n)) (a : Item n m) :
    Fin n ⊕ Fin m → ℕ :=
  digits f (fun i b => decide (a = .inl (i,b))) (fun i b => decide (a = .inr (i,b)))

def itemValue {n m : ℕ} (f : Fin m → Fin 3 → Literal (Fin n)) (a : Item n m) : ℕ :=
  encode (itemDigits f a)

def picksOf {n m : ℕ} (S : Finset (Item n m)) (i : Fin n) (b : Bool) : Bool :=
  decide (Sum.inl (i,b) ∈ S)

def slacksOf {n m : ℕ} (S : Finset (Item n m)) (i : Fin m) (b : Bool) : Bool :=
  decide (Sum.inr (i,b) ∈ S)

private theorem sum_indicator {A : Type} [DecidableEq A] (S : Finset A) (x : A) :
    (∑ a ∈ S, count (decide (a=x))) = count (decide (x∈S)) := by
  by_cases h : x ∈ S
  · rw [Finset.sum_eq_single_of_mem x h (by
      intro b _ neq
      simp [count,neq])]
    simp [count,h]
  · have zeros : ∀ a ∈ S, count (decide (a=x)) = 0 := by
      intro a ha
      have neq : a≠x := fun eq => h (eq ▸ ha)
      simp [count,neq]
    rw [Finset.sum_eq_zero zeros]
    simp [count,h]

theorem sum_itemDigits {n m : ℕ} (f : Fin m → Fin 3 → Literal (Fin n))
    (S : Finset (Item n m)) (i : Fin n ⊕ Fin m) :
    ∑ a ∈ S, itemDigits f a i = digits f (picksOf S) (slacksOf S) i := by
  cases i with
  | inl i =>
    simp only [itemDigits,digits,Sum.elim_inl,Finset.sum_add_distrib,sum_indicator,picksOf]
  | inr i =>
    simp only [itemDigits,digits,Sum.elim_inr,Finset.sum_add_distrib,← Finset.mul_sum,
      sum_indicator,slacksOf]
    rw [Finset.sum_comm]
    simp only [sum_indicator,picksOf]

theorem sum_itemValue {n m : ℕ} (f : Fin m → Fin 3 → Literal (Fin n)) (S : Finset (Item n m)) :
    ∑ a ∈ S, itemValue f a = encode (digits f (picksOf S) (slacksOf S)) := by
  simp only [itemValue,encode,pack_ofFn]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul,sum_itemDigits]

/-- An executable indexed-subset reduction. A witness chooses item indices,
which also models a list of numbers with repeated values. -/
theorem subset_sum_items {n m : ℕ} (f : Fin m → Fin 3 → Literal (Fin n)) :
    (∃ a : Fin n → Bool, ∀ c, ∃ j, (f c j).sat a) ↔
      ∃ S : Finset (Item n m), ∑ a ∈ S, itemValue f a = encode (goalDigits (n:=n) (m:=m)) := by
  rw [encoded_reduction]
  constructor
  · rintro ⟨pick,slack,h⟩
    let choose : Item n m → Bool
      | .inl (i,b) => pick i b
      | .inr (i,b) => slack i b
    let s : Finset (Item n m) := Finset.univ.filter (fun a => choose a = true)
    have hp : picksOf s = pick := by
      funext i b
      simp [picksOf,s,choose]
    have hs : slacksOf s = slack := by
      funext i b
      simp [slacksOf,s,choose]
    exact ⟨s,by rwa [sum_itemValue,hp,hs]⟩
  · rintro ⟨S,h⟩
    exact ⟨picksOf S,slacksOf S,(sum_itemValue f S).symm.trans h⟩

/-- Generated numbers use at most n+m decimal positions. -/
theorem pack_bound {l : List ℕ} (h : ∀ a ∈ l, a < 10) :
    pack l < 10^l.length := by
  induction l with
  | nil => decide
  | cons a l ih =>
    have ha := h a (by simp)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [pack,List.length_cons,Nat.pow_succ]
    omega

theorem itemValue_bound {n m : ℕ} (f : Fin m → Fin 3 → Literal (Fin n)) (a : Item n m) :
    itemValue f a < 10^(n+m) := by
  unfold itemValue encode
  have b := pack_bound (l := List.ofFn (fun j : Fin (n+m) => itemDigits f a (finSumFinEquiv.symm j))) (by
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact digits_bounded _ _ _ _)
  simpa only [List.length_ofFn] using b

end CLRS.NPCompleteness.SubsetReduction
