import Prob.BirthdayTargets

/-! # The first triple birthday

Keep disjoint sets E and S of empty and singly occupied days. The counts
of future admissible words depend only on the two set sizes. Reducing the
exact recurrence in the kernel certifies the two threshold inequalities. -/

namespace CLRS.Prob.Birthday
open Finset
noncomputable section
variable {n k : ℕ} {E S : Finset (Fin n)}

/-- E has two free slots per day, S has one, other days have none. -/
def slots (E S : Finset (Fin n)) (d : Fin n) : ℕ :=
  if d ∈ E then 2 else if d ∈ S then 1 else 0

def placements (E S : Finset (Fin n)) (k : ℕ) : ℕ :=
  ∑ w : Word n k, if ∀ d, hits w d ≤ slots E S d then 1 else 0

def recCount : ℕ → ℕ → ℕ → ℕ
 | 0, _, _ => 1
 | _+1, 0, 0 => 0
 | k+1, 0, v+1 => (v+1) * recCount k 0 v
 | k+1, u+1, 0 => (u+1) * recCount k u 1
 | k+1, u+1, v+1 => (u+1) * recCount k u (v+2) + (v+1) * recCount k (u+1) v

theorem recCount_step (k u v : ℕ) : recCount (k+1) u v =
    u * recCount k (u-1) (v+1) + v * recCount k u (v-1) := by
  cases u <;> cases v <;> simp [recCount]

private theorem use_empty {x : Fin n} (hx : x ∈ E) (w : Word n k) :
    (∀ d, hits (Fin.cons x w : Word n (k+1)) d ≤ slots E S d) ↔
    (∀ d, hits w d ≤ slots (E.erase x) (insert x S) d) := by
  apply forall_congr'
  intro d
  rw [hits_cons]
  by_cases h : x = d
  · subst d
    simp [slots,hx]
    omega
  · simp [slots,h,Ne.symm h]

private theorem use_single {x : Fin n} (hx : x ∉ E) (hs : x ∈ S) (w : Word n k) :
    (∀ d, hits (Fin.cons x w : Word n (k+1)) d ≤ slots E S d) ↔
    (∀ d, hits w d ≤ slots E (S.erase x) d) := by
  apply forall_congr'
  intro d
  rw [hits_cons]
  by_cases h : x = d
  · subst d
    simp [slots,hx,hs]
  · simp [slots,h,Ne.symm h]

theorem placements_eq (k : ℕ) (h : Disjoint E S) :
    placements E S k = recCount k E.card S.card := by
  induction k generalizing E S with
  | zero => simp [placements,hits,recCount]
  | succ k ih =>
    rw [placements, first_letter, recCount_step]
    let a := recCount k (E.card-1) (S.card+1)
    let b := recCount k E.card (S.card-1)
    calc
      _ = ∑ x : Fin n, ((if x ∈ E then a else 0) + (if x ∈ S then b else 0)) := by
        apply sum_congr rfl
        intro x _
        by_cases hx : x ∈ E
        · have hs := disjoint_left.mp h hx
          have hd : Disjoint (E.erase x) (insert x S) := by
            refine disjoint_left.mpr fun y hy h' => ?_
            obtain ⟨hne,he⟩ := mem_erase.mp hy
            exact disjoint_left.mp h he ((mem_insert.mp h').resolve_left hne)
          simp only [use_empty hx, if_pos hx, if_neg hs, add_zero]
          change placements (E.erase x) (insert x S) k = a
          rw [ih hd, card_erase_of_mem hx, card_insert_of_not_mem hs]
        by_cases hs : x ∈ S
        · have hd : Disjoint E (S.erase x) := h.mono_right (erase_subset _ _)
          simp only [use_single hx hs, if_neg hx, if_pos hs, zero_add]
          change placements E (S.erase x) k = b
          rw [ih hd, card_erase_of_mem hs]
        · simp only [if_neg hx, if_neg hs, zero_add]
          apply sum_eq_zero
          intro w _
          apply if_neg
          intro hw
          have hh := hw x
          simp [hits_cons,slots,hx,hs] at hh
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, ← sum_filter]
        simp [a,b]

def noTriple (n : ℕ) :=
  avoid (n:=n) (fun _ w => ∀ d, hits w d ≤ 2)

theorem noTriple_antitone (hn : 0 < n) : Antitone (noTriple n) := by
  apply avoid_antitone hn
  intro k x w h d
  have hd := h d
  rw [hits_cons] at hd
  omega

theorem noTriple_eq (n k : ℕ) :
    noTriple n k = (recCount k n 0 : ℝ) / (n:ℝ)^k := by
  have e := placements_eq k (show Disjoint (univ : Finset (Fin n)) ∅ by simp)
  simp only [placements, slots, mem_univ, if_true, card_univ, Fintype.card_fin, card_empty] at e
  rw [noTriple,avoid,e]

set_option maxRecDepth 6000 in
/-- Exercise 5.4-4. Interpret likely as probability at least one half. -/
theorem triple_threshold (k : ℕ) : 1/2 ≤ 1 - noTriple 365 k ↔ 88 ≤ k :=
  (half_check (n:=365) (m:=87) (by decide) _ (noTriple_antitone (by decide : 0 < 365))
    (noTriple_eq _ _) (noTriple_eq _ _) (by decide +kernel)).1

end
end CLRS.Prob.Birthday
