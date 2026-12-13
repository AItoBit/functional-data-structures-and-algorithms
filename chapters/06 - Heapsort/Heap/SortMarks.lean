import Heap.SortCost

/-! # Tracking large keys during the extraction phase -/

namespace CLRS.Heap.Sort
variable {α : Type*} [LinearOrder α]
open Build

theorem sift_below (n i : ℕ) (A : Arr α) {j : ℕ} (hj : j < i) :
    (sift n i A).1 j = A j := by
  rw [sift]
  split
  · next h =>
    rw [sift_below _ _ _ (by omega),swap_other _ (by omega) (by omega)]
  · rfl
termination_by n+1-i
decreasing_by omega

def Contained (t : α) (n : ℕ) (A B : Arr α) :=
  ∀ j, 1 ≤ j → j ≤ n → t ≤ A j → t ≤ B j

theorem swap_contained {t : α} {n i c : ℕ} {A B : Arr α} (hb : HeapFrom B n 1)
    (h : Contained t n A B) (hi : 1 ≤ i) (hic : i < c) (hn : c ≤ n)
    (hc : Child i c) (ho : A i ≤ A c) : Contained t n (swap A i c) B := by
  intro j hj hjn ht
  by_cases e : j = i
  · subst j
    rw [swap,Equiv.swap_apply_left] at ht
    exact (h c (by omega) hn ht).trans (hb i hi hi (by omega) c hc hn)
  by_cases f : j = c
  · subst j
    rw [swap,Equiv.swap_apply_right] at ht
    exact h c hj hjn (ht.trans ho)
  rw [swap_other _ e f] at ht
  exact h j hj hjn ht

theorem sift_contained {t : α} {A B : Arr α} {n i : ℕ}
    (hb : HeapFrom B n 1) (h : Contained t n A B) :
    Contained t n (sift n i A).1 B := by
  rw [sift]
  split
  · next q =>
    let c := winner n A i
    have hc : Child i c := ((winner_side n A i).resolve_left q.2.1.ne').1
    exact sift_contained (i:=c) hb
      (swap_contained hb h q.1 q.2.1 q.2.2 hc (winner_self n A i))
  · exact h
termination_by n+1-i
decreasing_by omega

/-- Sifting a small replacement through a previously large position
eliminates at least one mark at a position reached within the sift depth. -/
theorem sift_loses_mark {t : α} {A B : Arr α} {n i : ℕ}
    (hb : HeapFrom B n 1) (h : Contained t n A B) (hi : 1 ≤ i) (hin : i ≤ n)
    (hBig : t ≤ B i) (hSmall : A i < t) :
    ∃ j, i ≤ j ∧ j ≤ n ∧ t ≤ B j ∧ (sift n i A).1 j < t ∧
      j+1 ≤ 2^(sift n i A).2 * (i+1) := by
  rw [sift]
  split
  · next q =>
    let c := winner n A i
    have hc : Child i c := ((winner_side n A i).resolve_left q.2.1.ne').1
    let C := swap A i c
    let r := sift n c C
    change ∃ j, i ≤ j ∧ j ≤ n ∧ t ≤ B j ∧ r.1 j < t ∧
      j+1 ≤ 2^(r.2+1) * (i+1)
    by_cases hC : t ≤ A c
    · have hB := h c (by omega) q.2.2 hC
      have hA : C c < t := by simpa [C,swap] using hSmall
      obtain ⟨j,hj,hjn,ht,hr,hd⟩ := sift_loses_mark hb
        (swap_contained hb h hi q.2.1 q.2.2 hc (winner_self n A i))
        (by omega) q.2.2 hB hA
      refine ⟨j,by omega,hjn,ht,hr,hd.trans ?_⟩
      have g : c + 1 ≤ 2*(i+1) := by unfold Child at hc; omega
      rw [Nat.pow_succ,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ g
    · have ht : r.1 i < t := by
        unfold r C
        rw [sift_below _ _ _ q.2.1,swap,Equiv.swap_apply_left]
        exact lt_of_not_ge hC
      exact ⟨i,le_rfl,hin,hBig,ht,Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))⟩
  · exact ⟨i,le_rfl,hin,hBig,hSmall,by simp⟩
termination_by n+1-i
decreasing_by omega

theorem step_exchange_contained {t : α} {n : ℕ} {A : Arr α} (h : HeapFrom A (n+1) 1) :
    Contained t n (exchange (n+1) A) A := by
  intro j hj hjn ht
  by_cases e : j = 1
  · subst j
    rw [exchange,Equiv.swap_apply_left] at ht
    exact ht.trans (root_max h (by omega) le_rfl)
  · rwa [exchange,Equiv.swap_apply_of_ne_of_ne e (by omega)] at ht

theorem step_contained {t : α} {n : ℕ} {A : Arr α} (h : HeapFrom A (n+1) 1) :
    Contained t n (step n A).1 A :=
  sift_contained (fun j a b c k d e => h j a b (by omega) k d (by omega))
    (step_exchange_contained h)

theorem step_loses_mark {t : α} {n : ℕ} {A : Arr α} (hn : 1 ≤ n)
    (h : HeapFrom A (n+1) 1) (hBig : t ≤ A 1) (hSmall : A (n+1) < t) :
    ∃ j, 1 ≤ j ∧ j ≤ n ∧ t ≤ A j ∧ (step n A).1 j < t ∧
      j+1 ≤ 2^((step n A).2+1) := by
  obtain ⟨j,h1,h2,h3,h4,h5⟩ := sift_loses_mark
    (n:=n) (i:=1) (A:=exchange (n+1) A) (B:=A)
    (fun j a b c k d e => h j a b (by omega) k d (by omega))
    (step_exchange_contained h) le_rfl hn hBig
    (by simpa [exchange] using hSmall)
  exact ⟨j,h1,h2,h3,h4,by simpa [step,Nat.pow_succ] using h5⟩

end CLRS.Heap.Sort
