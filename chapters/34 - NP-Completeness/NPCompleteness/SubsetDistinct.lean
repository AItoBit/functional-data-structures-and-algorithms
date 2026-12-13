import NPCompleteness.SubsetItems

open scoped BigOperators
namespace CLRS.NPCompleteness.SubsetReduction

variable {n m : ℕ}

private theorem variable_digit (f : Fin m → Fin 3 → Literal (Fin n)) (v i : Fin n) (b : Bool) :
    itemDigits f (.inl (v,b)) (.inl i) = if v=i then 1 else 0 := by
  by_cases e : v=i
  · subst i
    cases b <;> simp [itemDigits,digits,count]
  · simp [itemDigits,digits,count,e]

private theorem slack_variable_digit (f : Fin m → Fin 3 → Literal (Fin n))
    (v : Fin n) (c : Fin m) (b : Bool) :
    itemDigits f (.inr (c,b)) (.inl v) = 0 := by simp [itemDigits,digits,count]

private theorem slack_clause_digit (f : Fin m → Fin 3 → Literal (Fin n))
    (c d : Fin m) (b : Bool) :
    itemDigits f (.inr (c,b)) (.inr d) = if c=d then (if b then 2 else 1) else 0 := by
  cases b <;> by_cases e : c=d <;> simp [itemDigits,digits,count,e]

private theorem variable_clause_digit (f : Fin m → Fin 3 → Literal (Fin n))
    (v : Fin n) (b : Bool) (c : Fin m) :
    itemDigits f (.inl (v,b)) (.inr c) =
      ∑ j : Fin 3, count (decide (v=(f c j).var ∧ b=(f c j).positive)) := by
  simp [itemDigits,digits,count]

/-- Under the chapter's normalization assumptions, the indexed items have
distinct values, so the resulting instance can also be represented as a set
of numbers. -/
theorem itemValue_injective (f : Fin m → Fin 3 → Literal (Fin n))
    (occ : ∀ i, ∃ c j, (f c j).var = i)
    (noConflict : ∀ c j k, (f c j).var = (f c k).var → (f c j).positive = (f c k).positive) :
    Function.Injective (itemValue f) := by
  have eq_digit {a a' : Item n m} (e : itemValue f a = itemValue f a') (i : Fin n ⊕ Fin m) :
      itemDigits f a i = itemDigits f a' i :=
    congrFun (encoding_inj (digits_bounded _ _ _) (digits_bounded _ _ _) e) i
  have nonzero (c : Fin m) (j : Fin 3) :
      0 < itemDigits f (.inl ((f c j).var,(f c j).positive)) (.inr c) := by
    rw [variable_clause_digit]
    have b := Finset.single_le_sum (f:=fun k : Fin 3 =>
      count (decide ((f c j).var = (f c k).var ∧ (f c j).positive = (f c k).positive)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    simpa [count,Nat.succ_le_iff] using b
  have opposite (c : Fin m) (j : Fin 3) (b : Bool) (ne : b ≠ (f c j).positive) :
      itemDigits f (.inl ((f c j).var,b)) (.inr c) = 0 := by
    rw [variable_clause_digit]
    apply Finset.sum_eq_zero
    intro k _
    by_cases q : (f c j).var = (f c k).var
    · simp [count,q,← noConflict c j k q,ne]
    · simp [count,q]
  intro a a' e
  rcases a with ⟨v,b⟩ | ⟨c,b⟩ <;> rcases a' with ⟨i,d⟩ | ⟨j,d⟩
  · have eq := eq_digit e (.inl v)
    rw [variable_digit,variable_digit] at eq
    by_cases q : i=v
    · subst i
      by_cases same : b=d
      · simp [same]
      · obtain ⟨c,k,hk⟩ := occ v
        subst v
        have h := eq_digit e (.inr c)
        have cases : b=(f c k).positive ∨ d=(f c k).positive := by
          cases b <;> cases d <;> cases (f c k).positive <;> simp_all
        rcases cases with hp | hd
        · subst b
          rw [opposite _ _ _ (Ne.symm same)] at h
          exact (Nat.ne_of_gt (nonzero c k) h).elim
        · subst d
          rw [opposite _ _ _ same] at h
          exact (Nat.ne_of_gt (nonzero c k) h.symm).elim
    · simp [q] at eq
  · have h := eq_digit e (.inl v)
    simp [variable_digit,slack_variable_digit] at h
  · have h := eq_digit e (.inl i)
    simp [variable_digit,slack_variable_digit] at h
  · have h := eq_digit e (.inr c)
    rw [slack_clause_digit,slack_clause_digit] at h
    by_cases q : j=c
    · subst j
      have bd : b=d := by cases b <;> cases d <;> simpa using h
      rw [bd]
    · exfalso
      cases b <;> simp [q] at h

theorem subset_sum_set {n m : ℕ} (f : Fin m → Fin 3 → Literal (Fin n))
    (occ : ∀ i, ∃ c j, (f c j).var = i)
    (noConflict : ∀ c j k, (f c j).var = (f c k).var → (f c j).positive = (f c k).positive) :
    (∃ a : Fin n → Bool, ∀ c, ∃ k, (f c k).sat a) ↔
      ∃ s : Finset ℕ, s ⊆ Finset.univ.image (itemValue f) ∧
        ∑ x ∈ s, x = encode (goalDigits (n:=n) (m:=m)) := by
  classical
  have inj := itemValue_injective f occ noConflict
  rw [subset_sum_items]
  constructor
  · rintro ⟨s,h⟩
    refine ⟨s.image (itemValue f),Finset.image_subset_image (Finset.subset_univ _),?_⟩
    rwa [Finset.sum_image (fun x _ y _ e => inj e)]
  · rintro ⟨s,sub,h⟩
    let p : Finset (Item n m) := Finset.univ.filter (fun a => itemValue f a ∈ s)
    have img : p.image (itemValue f) = s := by
      ext y
      constructor
      · rintro h
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
        exact (Finset.mem_filter.mp ha).2
      · intro hy
        obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp (sub hy)
        exact Finset.mem_image_of_mem _ (by simp [p,hy])
    refine ⟨p,?_⟩
    have eq : (∑ x ∈ p.image (itemValue f), x) = ∑ a ∈ p, itemValue f a := by
      rw [Finset.sum_image (fun x _ y _ e => inj e)]
    rwa [← eq,img]

end CLRS.NPCompleteness.SubsetReduction
