import LinearProgramming.Ratio

open Matrix
namespace CLRS.LinearProgramming

variable {m n K : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Field K]
  [LinearOrder K] [IsStrictOrderedRing K]

/-- Variables are ordered as original variables followed by slacks. -/
def initial (P : Program m n K) : Dictionary (n ⊕ m) K :=
  { basic := Finset.univ.image Sum.inr
    A := fun i j => Sum.elim (fun _ => 0) (fun row => Sum.elim (P.A row) (fun _ => 0) j) i
    b := Sum.elim (fun _ => 0) P.b
    c := Sum.elim P.c (fun _ => 0)
    v := 0 }

theorem initial_valid (P : Program m n K) : (initial P).Valid := by
  intro j hj
  obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hj
  exact ⟨rfl,fun i => by cases i <;> rfl⟩

theorem initial_feasible (P : Program m n K) (x : n → K) (s : m → K) :
    (initial P).Feasible (Sum.elim x s) ↔ P.Slack x s := by
  have row (i : m) : (initial P).A (Sum.inr i) ⬝ᵥ Sum.elim x s = (P.A *ᵥ x) i := by
    simp [initial,dotProduct,mulVec,Fintype.sum_sum_type]
  constructor
  · intro ⟨hn,hs⟩
    refine ⟨fun i => hn (Sum.inl i),fun i => hn (Sum.inr i),?_⟩
    funext i
    have e := hs (Sum.inr i) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rw [row] at e
    change s i = P.b i - (P.A *ᵥ x) i at e
    change (P.A *ᵥ x) i + s i = P.b i
    linarith
  · rintro ⟨hx,hs,e⟩
    refine ⟨?_,?_⟩
    · intro i
      cases i with
      | inl j => exact hx j
      | inr j => exact hs j
    · intro i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      rw [row]
      have eq := congrFun e j
      change (P.A *ᵥ x) j + s j = P.b j at eq
      change s j = P.b j - (P.A *ᵥ x) j
      linarith

theorem initial_value (P : Program m n K) (x : n → K) (s : m → K) :
    (initial P).value (Sum.elim x s) = P.c ⬝ᵥ x := by
  simp [Dictionary.value,initial,dotProduct,Fintype.sum_sum_type]

theorem standard_optimum (fuel : ℕ) (P : Program m n K)
    (b0 : 0 ≤ P.b) {D : Dictionary (n ⊕ m) K}
    [LinearOrder (n ⊕ m)] (h : iterate fuel (initial P) = .optimum D) :
    P.Optimal (D.basicPoint ∘ Sum.inl) := by
  have hb : ∀ i ∈ (initial P).basic, 0 ≤ (initial P).b i := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact b0 j
  obtain ⟨hf,ho⟩ := iterate_optimum fuel (initial_valid P) hb h
  let x := D.basicPoint ∘ Sum.inl
  let s := D.basicPoint ∘ Sum.inr
  have eq : D.basicPoint = Sum.elim x s := by
    funext i
    cases i <;> rfl
  rw [eq] at hf ho
  have hs := (initial_feasible P x s).mp hf
  have feasible : P.Feasible x := by
    refine ⟨hs.1,fun i => ?_⟩
    have e := congrFun hs.2.2 i
    change (P.A *ᵥ x) i + s i = P.b i at e
    rw [← e]
    exact le_add_of_nonneg_right (hs.2.1 i)
  refine ⟨feasible,fun y hy => ?_⟩
  obtain ⟨r,hr,_⟩ := (standard_iff_slack P y).mp hy
  have bound := ho (Sum.elim y r) ((initial_feasible P y r).mpr hr)
  rwa [initial_value,initial_value] at bound

end CLRS.LinearProgramming
