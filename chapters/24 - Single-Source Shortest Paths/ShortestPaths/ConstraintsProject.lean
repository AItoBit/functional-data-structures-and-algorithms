import Mathlib.Data.Real.Archimedean
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

namespace CLRS.ShortestPaths.Constraints.Project

theorem foldMax_le (x y : ℝ) (ls : List ℝ) :
    ls.foldl max x ≤ y ↔ x ≤ y ∧ ∀ z ∈ ls, z ≤ y := by
  induction ls generalizing x with
  | nil => simp
  | cons a as ih =>
    rw [List.foldl_cons,ih,max_le_iff]
    constructor
    · rintro ⟨⟨hx,ha⟩,ht⟩
      exact ⟨hx,fun z hz => (List.mem_cons.mp hz).elim (fun hz => hz.symm ▸ ha) (ht z)⟩
    · rintro ⟨hx,h⟩
      exact ⟨⟨hx,h _ List.mem_cons_self⟩,fun z hz => h z (List.mem_cons_of_mem _ hz)⟩

theorem le_foldMin (x y : ℝ) (ls : List ℝ) :
    y ≤ ls.foldl min x ↔ y ≤ x ∧ ∀ z ∈ ls, y ≤ z := by
  induction ls generalizing x with
  | nil => simp
  | cons a as ih =>
    rw [List.foldl_cons,ih,le_min_iff]
    constructor
    · rintro ⟨⟨hx,ha⟩,ht⟩
      exact ⟨hx,fun z hz => (List.mem_cons.mp hz).elim (fun hz => hz.symm ▸ ha) (ht z)⟩
    · rintro ⟨hx,h⟩
      exact ⟨⟨hx,h _ List.mem_cons_self⟩,fun z hz => h z (List.mem_cons_of_mem _ hz)⟩

theorem interval_finite (ls us : List ℝ) :
    (∃ z, (∀ a ∈ ls, a ≤ z) ∧ (∀ b ∈ us, z ≤ b)) ↔ ∀ a ∈ ls, ∀ b ∈ us, a ≤ b := by
  constructor
  · intro ⟨z,l,u⟩ a ha b hb
    exact (l a ha).trans (u b hb)
  · intro h
    cases ls with
    | nil =>
      cases us with
      | nil => exact ⟨0,by simp⟩
      | cons b bs =>
        refine ⟨bs.foldl min b,by simp,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ((le_foldMin _ _ _).mp le_rfl).1
        · exact ((le_foldMin _ _ _).mp le_rfl).2 a ha
    | cons l ls =>
      refine ⟨ls.foldl max l,?_,?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ((foldMax_le _ _ _).mp le_rfl).1
        · exact ((foldMax_le _ _ _).mp le_rfl).2 a ha
      · intro b hb
        exact (foldMax_le _ _ _).mpr ⟨h l List.mem_cons_self b hb,
          fun a ha => h a (List.mem_cons_of_mem _ ha) b hb⟩

/-- Incoming edge `u → z` gives the upper bound `z ≤ x u + a`;
outgoing edge `z → v` gives the lower bound `x v - b ≤ z`. -/
theorem eliminate_real_variable (x : V → ℝ) (incoming outgoing : List (V × ℝ)) :
    (∃ z, (∀ e ∈ incoming, z ≤ x e.1+e.2) ∧ (∀ e ∈ outgoing, x e.1-z ≤ e.2)) ↔
      ∀ a ∈ incoming, ∀ b ∈ outgoing, x b.1-x a.1 ≤ a.2+b.2 := by
  constructor
  · intro ⟨z,up,lo⟩ a ha b hb
    have hu := up a ha
    have hl := lo b hb
    linarith
  · intro bounds
    let lo := outgoing.map fun b => x b.1-b.2
    let hi := incoming.map fun a => x a.1+a.2
    have h : ∀ a ∈ lo, ∀ b ∈ hi, a ≤ b := by
      intro c hc d hd
      obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hc
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
      have := bounds i hi o ho
      linarith
    obtain ⟨z,zl,zu⟩ := (interval_finite lo hi).mpr h
    refine ⟨z,fun a ha => zu _ (List.mem_map.mpr ⟨a,ha,rfl⟩),?_⟩
    intro b hb
    have := zl _ (List.mem_map.mpr ⟨b,hb,rfl⟩)
    linarith

def projected (incoming outgoing : List (V × ℝ)) : List (V × V × ℝ) :=
  incoming.flatMap fun a => outgoing.map fun b => (a.1,b.1,a.2+b.2)

theorem projected_spec (x : V → ℝ) (incoming outgoing : List (V × ℝ)) :
    (∃ z, (∀ e ∈ incoming, z ≤ x e.1+e.2) ∧ (∀ e ∈ outgoing, x e.1-z ≤ e.2)) ↔
      ∀ e ∈ projected incoming outgoing, x e.2.1-x e.1 ≤ e.2.2 := by
  rw [eliminate_real_variable]
  constructor
  · intro h e he
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp he
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    exact h a ha b hb
  · intro h a ha b hb
    exact h _ (List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩)

end CLRS.ShortestPaths.Constraints.Project
