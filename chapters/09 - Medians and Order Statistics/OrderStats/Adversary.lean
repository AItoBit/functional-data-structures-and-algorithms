import OrderStats.ExtremaDecision

/-! # The simultaneous extrema adversary -/
namespace CLRS.OrderStats.Extrema
open Finset
variable {n : ℕ}

structure State (n : ℕ) where
  low : Finset (Fin n)
  high : Finset (Fin n)
  minOut : Finset (Fin n)
  maxOut : Finset (Fin n)

def initial (n : ℕ) : State n := ⟨∅,∅,∅,∅⟩

def Valid (s : State n) : Prop :=
  Disjoint s.low s.high ∧ s.low ⊆ s.maxOut ∧ s.high ⊆ s.minOut

def Grows (a b : State n) : Prop :=
  a.low ⊆ b.low ∧ a.high ⊆ b.high ∧ a.minOut ⊆ b.minOut ∧ a.maxOut ⊆ b.maxOut

theorem Grows.refl (s : State n) : Grows s s := ⟨Subset.rfl,Subset.rfl,Subset.rfl,Subset.rfl⟩
theorem Grows.trans {a b c : State n} (h : Grows a b) (j : Grows b c) : Grows a c :=
  ⟨h.1.trans j.1,h.2.1.trans j.2.1,h.2.2.1.trans j.2.2.1,h.2.2.2.trans j.2.2.2⟩

def Cross (s : State n) (i j : Fin n) : Prop := i ∉ s.high ∧ j ∉ s.low

def Allowed (s : State n) (i j : Fin n) : Prop :=
  Cross s i j ∨ (i ∈ s.low ∧ j ∈ s.low ∧ i < j) ∨ (i ∈ s.high ∧ j ∈ s.high ∧ i < j)

instance (s : State n) (i j : Fin n) : Decidable (Cross s i j) := by unfold Cross; infer_instance
instance (s : State n) (i j : Fin n) : Decidable (Allowed s i j) := by unfold Allowed; infer_instance

theorem allowed_total (s : State n) (v : Valid s) {i j : Fin n} (ne : i ≠ j) :
    Allowed s i j ∨ Allowed s j i := by
  have cmp : i < j ∨ j < i := by
    have e : i.val ≠ j.val := fun e => ne (Fin.ext e)
    omega
  by_cases il : i ∈ s.low
  · have ih : i ∉ s.high := fun h => disjoint_left.mp v.1 il h
    by_cases jl : j ∈ s.low
    · rcases cmp with a|a
      · exact Or.inl (Or.inr (Or.inl ⟨il,jl,a⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨jl,il,a⟩))
    · exact Or.inl (Or.inl ⟨ih,jl⟩)
  · by_cases jh : j ∈ s.high
    · have jl : j ∉ s.low := fun h => disjoint_left.mp v.1 h jh
      by_cases ih : i ∈ s.high
      · rcases cmp with a|a
        · exact Or.inl (Or.inr (Or.inr ⟨ih,jh,a⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨jh,ih,a⟩))
      · exact Or.inl (Or.inl ⟨ih,jl⟩)
    · exact Or.inr (Or.inl ⟨jh,il⟩)

def advance (s : State n) (i j : Fin n) : State n :=
  if Cross s i j then ⟨insert i s.low,insert j s.high,insert j s.minOut,insert i s.maxOut⟩
  else ⟨s.low,s.high,insert j s.minOut,insert i s.maxOut⟩

def tags (s : State n) := s.low.card+s.high.card
def ruledOut (s : State n) := s.minOut.card+s.maxOut.card

theorem advance_valid {s : State n} (v : Valid s) {i j : Fin n} (ne : i ≠ j) :
    Valid (advance s i j) := by
  unfold advance
  split
  · next h =>
    refine ⟨disjoint_left.mpr ?_,?_,?_⟩
    · intro a ha hb
      rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with e|hb
      · exact ne e
      · exact h.1 hb
      · exact h.2 (e ▸ ha)
      · exact disjoint_left.mp v.1 ha hb
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (v.2.1 ha)
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (v.2.2 ha)
  · exact ⟨v.1,v.2.1.trans (subset_insert _ _),v.2.2.trans (subset_insert _ _)⟩

theorem advance_grows (s : State n) (i j : Fin n) : Grows s (advance s i j) := by
  unfold advance
  split
  · exact ⟨subset_insert _ _,subset_insert _ _,subset_insert _ _,subset_insert _ _⟩
  · exact ⟨Subset.rfl,Subset.rfl,subset_insert _ _,subset_insert _ _⟩

private theorem insert_growth {s t : Finset (Fin n)} (h : s ⊆ t) (i : Fin n) :
    (insert i t).card + s.card ≤ t.card + (insert i s).card := by
  by_cases h₁ : i ∈ s
  · rw [insert_eq_of_mem h₁,insert_eq_of_mem (h h₁)]
  · rw [card_insert_of_not_mem h₁]
    have I := card_insert_le i t
    omega

theorem advance_budget {s : State n} (v : Valid s) {i j : Fin n}
    (h : Allowed s i j) :
    2*ruledOut (advance s i j) + tags s ≤ 2*ruledOut s + tags (advance s i j) + 2 := by
  unfold advance
  split
  · unfold ruledOut tags
    dsimp
    have I := insert_growth v.2.1 i
    have J := insert_growth v.2.2 j
    have I' := card_insert_le i s.maxOut
    have J' := card_insert_le j s.minOut
    omega
  · next e =>
    rcases h with c|⟨a,b,_⟩|⟨a,b,_⟩
    · exact False.elim (e c)
    · have hI : i ∈ s.maxOut := v.2.1 a
      simp only [ruledOut,tags,insert_eq_of_mem hI]
      have := card_insert_le j s.minOut
      omega
    · have hJ : j ∈ s.minOut := v.2.2 b
      simp only [ruledOut,tags,insert_eq_of_mem hJ]
      have := card_insert_le i s.maxOut
      omega

def key (s : State n) : Key n := fun i =>
  if i ∈ s.high then n + i.val else i.val

theorem key_injective (s : State n) : Function.Injective (key s) := by
  intro i j e
  have I := i.isLt
  have J := j.isLt
  apply Fin.ext
  unfold key at e
  split at e <;> split at e <;> omega

theorem advance_answer {s t : State n} {i j : Fin n} (v : Valid t)
    (_ne : i ≠ j) (h : Allowed s i j) (g : Grows (advance s i j) t) :
    key t i < key t j := by
  unfold key
  by_cases hh : Cross s i j
  · have a : i ∈ t.low := g.1 (by simp [advance,hh])
    have b : j ∈ t.high := g.2.1 (by simp [advance,hh])
    rw [if_neg (fun x => disjoint_left.mp v.1 a x),if_pos b]
    have := i.isLt
    omega
  · rcases h with c|⟨a,b,e⟩|⟨a,b,e⟩
    · exact False.elim (hh c)
    · have u := (advance_grows s i j).trans g
      rw [if_neg (fun x => disjoint_left.mp v.1 (u.1 a) x),
        if_neg (fun x => disjoint_left.mp v.1 (u.1 b) x)]
      exact e
    · have u := (advance_grows s i j).trans g
      rw [if_pos (u.2.1 a),if_pos (u.2.1 b)]
      exact Nat.add_lt_add_left e _

end CLRS.OrderStats.Extrema
