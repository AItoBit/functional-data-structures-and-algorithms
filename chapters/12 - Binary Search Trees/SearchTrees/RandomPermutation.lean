import SearchTrees.RandomCode
import Mathlib.Data.Finset.Sort

namespace CLRS.SearchTrees.RandomHeight

open Finset

abbrev Positions (n k : ℕ) := {s : Finset (Fin n) // s ∈ (univ : Finset (Fin n)).powersetCard k}

noncomputable def slotSet (n k : ℕ) : Fin (n.choose k) ≃ Positions n k :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin])).symm

theorem slot_card {n k : ℕ} (p : Positions n k) : p.val.card = k :=
  (mem_powersetCard.mp p.property).2

noncomputable def positions {n : ℕ} (i : Fin (n+1)) (j : Fin (n.choose i)) :
    Fin i ⊕ Fin i.rev ≃ Fin n :=
  let s := slotSet n i j
  let l := (s.val.orderIsoOfFin (slot_card s)).toEquiv
  let r := (s.valᶜ.orderIsoOfFin (by rw [card_compl, Fintype.card_fin, slot_card, rev_val])).toEquiv
  let c : ↥(s.valᶜ) ≃ {k : Fin n // k ∉ s.val} :=
    Equiv.subtypeEquivRight (fun _ => mem_compl)
  (Equiv.sumCongr l (r.trans c)).trans (Equiv.sumCompl (fun k => k ∈ s.val))

@[simp] theorem positions_left {n : ℕ} (i : Fin (n+1)) (j : Fin (n.choose i)) (k : Fin i) :
    positions i j (.inl k) ∈ (slotSet n i j).val := by
  unfold positions
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.sumCompl_apply_inl]
  exact ((slotSet n i j).val.orderIsoOfFin (slot_card _ ) k).property

@[simp] theorem positions_right {n : ℕ} (i : Fin (n+1)) (j : Fin (n.choose i)) (k : Fin i.rev) :
    positions i j (.inr k) ∉ (slotSet n i j).val := by
  unfold positions
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.sumCompl_apply_inr]
  have hc : #(slotSet n i j).valᶜ = i.rev.val := by
    rw [card_compl, Fintype.card_fin, slot_card, rev_val]
  exact (mem_compl.mp (((slotSet n i j).valᶜ).orderIsoOfFin hc k).property)

noncomputable def ranks {n : ℕ} (i : Fin (n+1)) : Fin i ⊕ Fin i.rev ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (by rw [rev_val]; have := i.isLt; omega))

@[simp] theorem ranks_left {n : ℕ} (i : Fin (n+1)) (k : Fin i) :
    (ranks i (.inl k)).val = k.val := by simp [ranks]

@[simp] theorem ranks_right {n : ℕ} (i : Fin (n+1)) (k : Fin i.rev) :
    (ranks i (.inr k)).val = i.val + k.val := by simp [ranks]

noncomputable def restPerm {n : ℕ} (i : Fin (n+1)) (j : Fin (n.choose i))
    (p : Equiv.Perm (Fin i)) (q : Equiv.Perm (Fin i.rev)) : Equiv.Perm (Fin n) :=
  (positions i j).symm.trans ((Equiv.sumCongr p q).trans (ranks i))

theorem restPerm_slot {n : ℕ} (i : Fin (n+1)) (j : Fin (n.choose i))
    (p : Equiv.Perm (Fin i)) (q : Equiv.Perm (Fin i.rev)) (k : Fin n) :
    (restPerm i j p q k).val < i.val ↔ k ∈ (slotSet n i j).val := by
  obtain ⟨u, rfl⟩ := (positions i j).surjective k
  cases u with
  | inl a =>
    simp only [restPerm, Equiv.trans_apply, Equiv.symm_apply_apply]
    change (ranks i (.inl (p a))).val < i.val ↔ _
    rw [ranks_left, iff_true_intro (positions_left i j a)]
    exact iff_true_intro (p a).isLt
  | inr b =>
    simp only [restPerm, Equiv.trans_apply, Equiv.symm_apply_apply]
    change (ranks i (.inr (q b))).val < i.val ↔ _
    rw [ranks_right, iff_false_intro (positions_right i j b)]
    exact iff_false_intro (Nat.not_lt_of_ge (Nat.le_add_right _ _))

theorem restPerm_inj {n : ℕ} (i : Fin (n+1)) {j j' : Fin (n.choose i)}
    {p p' : Equiv.Perm (Fin i)} {q q' : Equiv.Perm (Fin i.rev)}
    (h : restPerm i j p q = restPerm i j' p' q') :
    j = j' ∧ p = p' ∧ q = q' := by
  have E : j = j' := by
    apply (slotSet n i).injective
    apply Subtype.ext
    ext k
    rw [← restPerm_slot i j p q, ← restPerm_slot i j' p' q', h]
  subst j'
  have H (k) := Equiv.congr_fun h (positions i j k)
  refine ⟨rfl, ?_, ?_⟩
  · apply Equiv.ext
    intro a
    simpa [restPerm] using H (Sum.inl a)
  · apply Equiv.ext
    intro b
    simpa [restPerm] using H (Sum.inr b)

def withRoot {n : ℕ} (i : Fin (n+1)) (e : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv' 0).trans ((Equiv.optionCongr e).trans (finSuccEquiv' i).symm)

@[simp] theorem withRoot_zero {n : ℕ} (i : Fin (n+1)) (e : Equiv.Perm (Fin n)) :
    withRoot i e 0 = i := by simp [withRoot]

@[simp] theorem withRoot_succ {n : ℕ} (i : Fin (n+1)) (e : Equiv.Perm (Fin n)) (k : Fin n) :
    withRoot i e k.succ = i.succAbove (e k) := by
  simpa only [Fin.succAbove_zero] using
    (show withRoot i e ((0 : Fin (n+1)).succAbove k) = i.succAbove (e k) by
      unfold withRoot
      rw [Equiv.trans_apply, finSuccEquiv'_succAbove]
      rfl)

theorem withRoot_rest_injective {n : ℕ} (i : Fin (n+1)) :
    Function.Injective (withRoot i) := by
  intro e f h
  apply Equiv.ext
  intro k
  apply Fin.succAbove_right_injective (p := i)
  simpa only [withRoot_succ] using Equiv.congr_fun h k.succ

/-- Decode chronologically by placing each subtree's ordered keys in the
chosen interleaving positions. The first entry is the pivot. -/
noncomputable def decode (n : ℕ) (u : Code n) : Equiv.Perm (Fin n) :=
  match n with
  | 0 => Equiv.refl _
  | n+1 =>
      let v := Code.step n u
      withRoot v.1 (restPerm v.1 v.2.1 (decode v.1 v.2.2.1) (decode v.1.rev v.2.2.2))
termination_by n
decreasing_by exact v.1.isLt; exact v.1.rev.isLt

theorem decode_step (n : ℕ) (i : Fin (n+1)) (j : Fin (n.choose i)) (l : Code i)
    (r : Code i.rev) :
    decode (n+1) ((Code.step n).symm ⟨i,j,l,r⟩) =
      withRoot i (restPerm i j (decode i l) (decode i.rev r)) := by
  rw [decode, Equiv.apply_symm_apply]

theorem decode_injective (n : ℕ) : Function.Injective (decode n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      intro u v _
      exact Code.zero.injective (Subsingleton.elim _ _)
    | succ n =>
      intro u v h
      rw [← (Code.step n).symm_apply_apply u, ← (Code.step n).symm_apply_apply v] at h ⊢
      generalize Code.step n u = u' at h ⊢
      generalize Code.step n v = v' at h ⊢
      obtain ⟨i,j,l,r⟩ := u'
      obtain ⟨i',j',l',r'⟩ := v'
      rw [decode_step, decode_step] at h
      have ei : i = i' := by simpa only [withRoot_zero] using Equiv.congr_fun h 0
      subst i'
      obtain ⟨rfl, el, er⟩ := restPerm_inj i (withRoot_rest_injective i h)
      have eql := ih i i.isLt el
      have eqr := ih i.rev i.rev.isLt er
      rw [eql, eqr]

/-- Every input permutation occurs exactly once among the rank-order codes. -/
noncomputable def decodeEquiv (n : ℕ) : Code n ≃ Equiv.Perm (Fin n) := by
  have E : Fintype.card (Code n) = Fintype.card (Equiv.Perm (Fin n)) := by
    rw [card_code, Fintype.card_perm, Fintype.card_fin]
  exact Equiv.ofBijective (decode n) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨decode_injective n, E⟩)

end CLRS.SearchTrees.RandomHeight
