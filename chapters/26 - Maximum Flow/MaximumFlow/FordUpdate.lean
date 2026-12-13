import MaximumFlow.Ford

namespace CLRS.MaximumFlow.Ford

variable {n : ℕ}

/-- Adjust one capacity without changing any other directed arc. -/
def adjust (c : Matrix (Fin n) ℤ) (u v : Fin n) (d : ℤ) : Matrix (Fin n) ℤ :=
  fun x y => c x y + if x = u ∧ y = v then d else 0

theorem cutCapacity_adjust (c : Matrix (Fin n) ℤ) (u v : Fin n) (d : ℤ)
    (S : Finset (Fin n)) :
    cutCapacity (adjust c u v d) S =
      cutCapacity c S + if u ∈ S ∧ v ∉ S then d else 0 := by
  classical
  unfold cutCapacity adjust
  simp only [Finset.sum_add_distrib]
  congr 1
  by_cases hu : u ∈ S
  · rw [Finset.sum_eq_single u]
    · simp only [true_and,hu, true_and, true_and, if_true]
      by_cases hv : v ∈ Finset.univ \ S
      · rw [Finset.sum_eq_single v]
        · have hv' : v ∉ S := by simpa [Finset.mem_sdiff] using hv
          simp [hv']
        · intro b _ hb
          simp [hb]
        · exact fun h => (h hv).elim
      · have hv' : v ∈ S := by simpa [Finset.mem_sdiff] using hv
        simp only [hv', not_true_eq_false, if_false]
        apply Finset.sum_eq_zero
        intro x hx
        have h : x ≠ v := fun h => hv (h ▸ hx)
        simp [h]
    · intro b _ hbu
      simp [hbu]
    · exact fun h => (h hu).elim
  · rw [if_neg (fun h => hu h.1)]
    apply Finset.sum_eq_zero
    intro x hx
    have hxu : x ≠ u := fun h => hu (h ▸ hx)
    simp [hxu]

theorem maximum_blocked {c f : Matrix (Fin n) ℤ} {s t : Fin n}
    (hne : s ≠ t) (opt : Maximum c f s t) : step c s t f = none := by
  cases h : step c s t f with
  | none => rfl
  | some g =>
    obtain ⟨valid, gain⟩ := step_some hne opt.1 h
    exact (not_lt_of_ge (opt.2 _ valid) gain).elim

/-- A unit capacity increase requires at most one successful augmentation. -/
theorem increase_one_maximum {c f : Matrix (Fin n) ℤ} {s t : Fin n}
    (hne : s ≠ t) (opt : Maximum c f s t) (u v : Fin n) :
    Maximum (adjust c u v 1) (runFuel (adjust c u v 1) s t 1 f) s t := by
  have valid : Feasible (adjust c u v 1) f s t := by
    refine ⟨opt.1.nonneg, fun x y => le_trans (opt.1.capacity x y) ?_, opt.1.conserve⟩
    unfold adjust
    split <;> omega
  obtain ⟨S,hs,ht,eq,-,-⟩ :=
    residual_cut opt.1 ((step_none_iff hne).mp (maximum_blocked hne opt))
  have cap : cutCapacity (adjust c u v 1) S ≤ value f s + 1 := by
    rw [cutCapacity_adjust,eq]
    split <;> omega
  cases h : step (adjust c u v 1) s t f with
  | none => simpa [runFuel,h] using step_none_maximum hne valid h
  | some g =>
    obtain ⟨hg,gain⟩ := step_some hne valid h
    simp only [runFuel,h]
    refine ⟨hg, fun x hx => ?_⟩
    have upper := weak_duality hx hs ht
    omega

/-- Lowering a positive capacity by one changes the maximum value by at most one. -/
theorem decrease_one_value {c f : Matrix (Fin n) ℤ} {s t : Fin n}
    (hne : s ≠ t) (opt : Maximum c f s t) {u v : Fin n} (huv : 1 ≤ c u v) :
    let g := run (adjust c u v (-1)) s t
    Maximum (adjust c u v (-1)) g s t ∧
      value f s - 1 ≤ value g s ∧ value g s ≤ value f s := by
  dsimp
  have hn (x y : Fin n) : 0 ≤ adjust c u v (-1) x y := by
    have hp := le_trans (opt.1.nonneg x y) (opt.1.capacity x y)
    unfold adjust
    split
    · rename_i h
      rw [h.1,h.2]
      omega
    · omega
  obtain ⟨S,hs,ht,eq,optimal,-⟩ := run_maximum _ s t hne hn
  have previous := weak_duality opt.1 hs ht
  have new := cutCapacity_adjust c u v (-1) S
  have hd : Feasible c (run (adjust c u v (-1)) s t) s t := by
    refine ⟨optimal.1.nonneg, fun x y => le_trans (optimal.1.capacity x y) ?_,
      optimal.1.conserve⟩
    unfold adjust
    split <;> omega
  exact ⟨optimal,by split at new <;> omega,opt.2 _ hd⟩

end CLRS.MaximumFlow.Ford
