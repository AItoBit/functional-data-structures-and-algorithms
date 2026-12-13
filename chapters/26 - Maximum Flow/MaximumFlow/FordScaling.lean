import MaximumFlow.Ford
import Mathlib.Data.Nat.Log

import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
namespace CLRS.MaximumFlow.Ford

variable {n : ℕ}

def threshold (K : ℤ) (c f : Matrix (Fin n) ℤ) (u v : Fin n) : Bool :=
  decide (K ≤ residual c f u v)

def scalingStep (K : ℤ) (c : Matrix (Fin n) ℤ) (s t : Fin n)
    (f : Matrix (Fin n) ℤ) : Option (Matrix (Fin n) ℤ) :=
  (findPath (threshold K c f) s t).bind (augmentAlong c f s)

theorem minimumWith_lower [LinearOrder R] (f : A → R) {k a : R} {xs : List A}
    (initial : k ≤ a) (rest : ∀ x ∈ xs, k ≤ f x) : k ≤ minimumWith f a xs := by
  induction xs with
  | nil => exact initial
  | cons x xs ih =>
    exact le_min (rest _ List.mem_cons_self)
      (ih fun y hy => rest _ (List.mem_cons_of_mem _ hy))

theorem scalingStep_some {K : ℤ} (pos : 0 < K) {c f g : Matrix (Fin n) ℤ}
    {s t : Fin n} (ne : s ≠ t) (h : Feasible c f s t)
    (found : scalingStep K c s t f = some g) :
    Feasible c g s t ∧ value f s + K ≤ value g s := by
  cases e : findPath (threshold K c f) s t with
  | none => simp [scalingStep,e] at found
  | some xs =>
    obtain ⟨ending,nd,_,good⟩ := search_sound e
    cases xs with
    | nil => exact (ne ending).elim
    | cons v xs =>
      have lb (p : Fin n × Fin n) (hp : p ∈ pathArcs s (v::xs)) :
          K ≤ residual c f p.1 p.2 := of_decide_eq_true (good _ _ hp)
      have hd : K ≤ bottleneck c f s v xs :=
        minimumWith_lower _ (lb _ List.mem_cons_self)
          (fun p hp => lb p (List.mem_cons_of_mem _ hp))
      have cap (u w : Fin n) (arc : (u,w) ∈ pathArcs s (v::xs)) :
          bottleneck c f s v xs ≤ residual c f u w := by
        rcases List.mem_cons.mp arc with e' | e'
        · cases e'
          exact minimumWith_le_first _ _ _
        · exact minimumWith_le_mem _ _ e'
      obtain ⟨feas, val⟩ := augment_correct ne h ending nd (pos.le.trans hd) cap
      simp [scalingStep,e,augmentAlong] at found
      subst g
      exact ⟨feas,val.symm ▸ add_le_add_left hd _⟩

theorem scalingStep_none_iff {K : ℤ} {c f : Matrix (Fin n) ℤ} {s t : Fin n}
    (ne : s ≠ t) :
    scalingStep K c s t f = none ↔
      ¬ ResidualReach (fun u v => K ≤ residual c f u v) s t := by
  have pred : (fun u v => threshold K c f u v = true) =
      fun u v => K ≤ residual c f u v := by
    funext u v
    simp [threshold]
  rw [← pred, ← findPath_none_iff]
  cases e : findPath (threshold K c f) s t with
  | none => simp [scalingStep,e]
  | some xs =>
    obtain ⟨ending,_,_,_⟩ := search_sound e
    cases xs with
    | nil => exact (ne ending).elim
    | cons v xs => simp [scalingStep,e,augmentAlong]

def scalingPhase (K : ℤ) (c : Matrix (Fin n) ℤ) (s t : Fin n) :
    ℕ → Matrix (Fin n) ℤ → Matrix (Fin n) ℤ
  | 0, f => f
  | fuel+1, f => match scalingStep K c s t f with
    | none => f
    | some g => scalingPhase K c s t fuel g

/-- Each phase exhausts its threshold when the initial gap to any cut is
less than the product of the threshold and one more than the fuel. -/
theorem scalingPhase_complete {K : ℤ} (pos : 0 < K) {c : Matrix (Fin n) ℤ}
    {s t : Fin n} (ne : s ≠ t) {S : Finset (Fin n)} (hs : s ∈ S) (ht : t ∉ S)
    (fuel : ℕ) {f : Matrix (Fin n) ℤ} (h : Feasible c f s t)
    (gap : cutCapacity c S - value f s < ((fuel : ℤ) + 1) * K) :
    Feasible c (scalingPhase K c s t fuel f) s t ∧
      scalingStep K c s t (scalingPhase K c s t fuel f) = none := by
  induction fuel generalizing f with
  | zero =>
    change Feasible c f s t ∧ scalingStep K c s t f = none
    refine ⟨h,?_⟩
    cases e : scalingStep K c s t f with
    | none => rfl
    | some g =>
      obtain ⟨valid,gain⟩ := scalingStep_some pos ne h e
      have upper := weak_duality valid hs ht
      norm_num at gap
      omega
  | succ k ih =>
    cases e : scalingStep K c s t f with
    | none => simpa [scalingPhase,e] using h
    | some g =>
      obtain ⟨valid,gain⟩ := scalingStep_some pos ne h e
      rw [Int.natCast_succ,add_mul,one_mul] at gap
      simpa [scalingPhase,e] using ih valid (by omega)

def maxCapacity (c : Matrix (Fin n) ℤ) : ℕ :=
  Finset.univ.sup (fun u => Finset.univ.sup (fun v => (c u v).toNat))

/-- Original directed arcs are the positive entries of the capacity matrix. -/
def capacityArcs (c : Matrix (Fin n) ℤ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => 0 < c p.1 p.2

def crossing (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  S ×ˢ (Finset.univ \ S)

/-- Every cut, hence also the minimum cut, has capacity at most C times E. -/
theorem cutCapacity_le_max_mul_edges (c : Matrix (Fin n) ℤ) (S : Finset (Fin n))
    (hn : ∀ u v, 0 ≤ c u v) :
    cutCapacity c S ≤ (maxCapacity c : ℤ) * (capacityArcs c).card := by
  classical
  have cap (u v : Fin n) : c u v ≤ (maxCapacity c : ℤ) := by
    have le : (c u v).toNat ≤ maxCapacity c :=
      (Finset.le_sup (f:=fun v => (c u v).toNat) (Finset.mem_univ v)).trans
        (Finset.le_sup (f:=fun u => Finset.univ.sup (fun v => (c u v).toNat))
          (Finset.mem_univ u))
    exact_mod_cast (Int.toNat_of_nonneg (hn u v) ▸ (Int.ofNat_le.mpr le))
  let active := (crossing S).filter fun p => 0 < c p.1 p.2
  have sum : cutCapacity c S = ∑ p ∈ active, c p.1 p.2 := by
    rw [show cutCapacity c S = ∑ p ∈ crossing S, c p.1 p.2 by
      exact (Finset.sum_product S (Finset.univ \ S) (fun p => c p.1 p.2)).symm]
    symm
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    split
    · rfl
    · have h := hn x.1 x.2
      omega
  rw [sum]
  calc
    _ ≤ ∑ _p ∈ active, (maxCapacity c : ℤ) := Finset.sum_le_sum (fun p _ => cap p.1 p.2)
    _ ≤ (maxCapacity c : ℤ) * (capacityArcs c).card := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [mul_comm (maxCapacity c : ℤ)]
      apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
      exact_mod_cast Finset.card_le_card (show active ⊆ capacityArcs c from
        fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩)

/-- The residual capacity crossing a cut is the gap to its original capacity. -/
theorem residual_cut_gap {c f : Matrix (Fin n) ℤ} {s t : Fin n} {S : Finset (Fin n)}
    (h : Feasible c f s t) (hs : s ∈ S) (ht : t ∉ S) :
    cutCapacity (residual c f) S = cutCapacity c S - value f s := by
  rw [← cut_identity h hs ht]
  simp only [cutCapacity, cutFlow, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  unfold residual
  omega

theorem residual_cut_below {K : ℤ} (pos : 0 < K) {c f : Matrix (Fin n) ℤ}
    {s t : Fin n} (h : Feasible c f s t)
    (blocked : ¬ ResidualReach (fun u v => K ≤ residual c f u v) s t) :
    ∃ S : Finset (Fin n), s ∈ S ∧ t ∉ S ∧
      cutCapacity c S - value f s ≤ (K - 1) * (capacityArcs c).card := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun u =>
    ResidualReach (fun u v => K ≤ residual c f u v) s u
  have hs : s ∈ S := by simpa [S] using
    (ResidualReach.refl (P:=fun u v => K ≤ residual c f u v) s)
  have ht : t ∉ S := by simpa [S] using blocked
  let active := (crossing S).filter fun p => 0 < residual c f p.1 p.2
  let toArc (p : Fin n × Fin n) := if 0 < c p.1 p.2 then p else p.swap
  have membership (p : Fin n × Fin n) (hp : p ∈ active) :
      p.1 ∈ S ∧ p.2 ∉ S := by
    have := Finset.mem_filter.mp hp
    simpa [crossing, Finset.mem_sdiff] using this.1
  have target (p : Fin n × Fin n) (hp : p ∈ active) : toArc p ∈ capacityArcs c := by
    simp only [capacityArcs, Finset.mem_filter, Finset.mem_univ, true_and, toArc]
    split
    · assumption
    · rename_i hnot
      have hr := (Finset.mem_filter.mp hp).2
      have hforward := h.nonneg p.1 p.2
      have hbackward := h.capacity p.2 p.1
      unfold residual at hr
      change 0 < c p.2 p.1
      omega
  have inject : Set.InjOn toArc ↑active := by
    intro a ha b hb he
    have ma := membership a ha
    have mb := membership b hb
    simp only [toArc] at he
    split at he <;> split at he
    · exact he
    · have eq : a.1 = b.2 := congrArg Prod.fst he
      exact (mb.2 (eq ▸ ma.1)).elim
    · have eq : a.2 = b.1 := congrArg Prod.fst he
      exact (ma.2 (eq.symm ▸ mb.1)).elim
    · exact Prod.swap_injective he
  have num : active.card ≤ (capacityArcs c).card :=
    Finset.card_le_card_of_injOn toArc target inject
  have each (p : Fin n × Fin n) (hp : p ∈ active) :
      residual c f p.1 p.2 ≤ K - 1 := by
    obtain ⟨hu,hv⟩ := membership p hp
    have reach : ResidualReach (fun u v => K ≤ residual c f u v) s p.1 := by simpa [S] using hu
    have missing : ¬ ResidualReach (fun u v => K ≤ residual c f u v) s p.2 := by simpa [S] using hv
    have small : ¬ K ≤ residual c f p.1 p.2 := fun ge =>
      missing (reach.append (.prepend ge (.refl _)))
    omega
  have total : cutCapacity (residual c f) S = ∑ p ∈ active, residual c f p.1 p.2 := by
    rw [show cutCapacity (residual c f) S = ∑ p ∈ crossing S, residual c f p.1 p.2 by
      exact (Finset.sum_product S (Finset.univ \ S) (fun p => residual c f p.1 p.2)).symm]
    symm
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    split
    · rfl
    · have hn := residual_nonneg h p.1 p.2
      omega
  refine ⟨S,hs,ht,?_⟩
  rw [← residual_cut_gap h hs ht,total]
  calc
    _ ≤ ∑ _p ∈ active, (K-1) := Finset.sum_le_sum each
    _ ≤ (K-1) * (capacityArcs c).card := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      rw [mul_comm (K-1)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast num) (by omega)

/-- A blocked phase at 2K leaves at most 2K times E units of headroom. -/
theorem next_phase_gap {K : ℤ} (pos : 0 < K) {c f : Matrix (Fin n) ℤ}
    {s t : Fin n} (h : Feasible c f s t)
    (blocked : ¬ ResidualReach (fun u v => 2 * K ≤ residual c f u v) s t) :
    ∃ S : Finset (Fin n), s ∈ S ∧ t ∉ S ∧
      cutCapacity c S - value f s ≤ 2 * K * (capacityArcs c).card := by
  obtain ⟨S,hs,ht,bound⟩ := residual_cut_below (by omega) h blocked
  exact ⟨S,hs,ht,bound.trans (mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _))⟩

/-- Twice the edge count suffices for a phase whose initial cut gap is at most 2K times E. -/
theorem scalingPhase_edge_budget {K : ℤ} (pos : 0 < K) {c f : Matrix (Fin n) ℤ}
    {s t : Fin n} (ne : s ≠ t) (h : Feasible c f s t)
    {S : Finset (Fin n)} (hs : s ∈ S) (ht : t ∉ S)
    (gap : cutCapacity c S - value f s ≤ 2 * K * (capacityArcs c).card) :
    let g := scalingPhase K c s t (2 * (capacityArcs c).card) f
    Feasible c g s t ∧ scalingStep K c s t g = none := by
  apply scalingPhase_complete pos ne hs ht _ h
  push_cast
  rw [add_mul,one_mul,mul_right_comm]
  omega

/-- Halve the threshold after each phase, reserving at most 2E augmentations per threshold. -/
def scaleFrom (c : Matrix (Fin n) ℤ) (s t : Fin n) :
    ℕ → Matrix (Fin n) ℤ → Matrix (Fin n) ℤ
  | 0, f => scalingPhase 1 c s t (2 * (capacityArcs c).card) f
  | k+1, f =>
    let g := scalingPhase (2 ^ (k+1)) c s t (2 * (capacityArcs c).card) f
    scaleFrom c s t k g

theorem scaleFrom_maximum {c f : Matrix (Fin n) ℤ} {s t : Fin n} (ne : s ≠ t)
    (k : ℕ) (h : Feasible c f s t)
    (gap : ∃ S : Finset (Fin n), s ∈ S ∧ t ∉ S ∧
      cutCapacity c S - value f s ≤ 2 * (2 : ℤ)^k * (capacityArcs c).card) :
    Maximum c (scaleFrom c s t k f) s t := by
  induction k generalizing f with
  | zero =>
    obtain ⟨S,hs,ht,bound⟩ := gap
    simp only [pow_zero] at bound
    obtain ⟨valid,blocked⟩ := scalingPhase_edge_budget (K:=1) (by decide) ne h hs ht bound
    have noPath := (scalingStep_none_iff ne).mp blocked
    have equiv : (fun u v => 1 ≤ residual c (scaleFrom c s t 0 f) u v) =
        (fun u v => 0 < residual c (scaleFrom c s t 0 f) u v) := by
      funext u v
      exact propext (by omega)
    change ¬ ResidualReach (fun u v => 1 ≤ residual c (scaleFrom c s t 0 f) u v)
      s t at noPath
    rw [equiv] at noPath
    obtain ⟨_,_,_,_,opt,_⟩ := residual_cut valid noPath
    exact opt
  | succ k ih =>
    obtain ⟨S,hs,ht,bound⟩ := gap
    have pos : 0 < (2 : ℤ)^k := pow_pos (by decide) _
    obtain ⟨valid,blocked⟩ :=
      scalingPhase_edge_budget (pow_pos (by decide : (0 : ℤ) < 2) _) ne h hs ht bound
    have lack := (scalingStep_none_iff ne).mp blocked
    have pow : (2 : ℤ)^(k+1) = 2 * 2^k := pow_succ' _ _
    exact ih valid (next_phase_gap pos valid (by simpa only [pow] using lack))

def runScaling (c : Matrix (Fin n) ℤ) (s t : Fin n) : Matrix (Fin n) ℤ :=
  scaleFrom c s t (Nat.log 2 (maxCapacity c)) (fun _ _ => 0)

theorem runScaling_maximum (c : Matrix (Fin n) ℤ) (s t : Fin n)
    (ne : s ≠ t) (hn : ∀ u v, 0 ≤ c u v) : Maximum c (runScaling c s t) s t := by
  apply scaleFrom_maximum ne _ (zero_feasible hn s t)
  refine ⟨{s},by simp,by simp [Ne.symm ne],?_⟩
  have cap := cutCapacity_le_max_mul_edges c {s} hn
  have thresh : maxCapacity c ≤ 2^(Nat.log 2 (maxCapacity c)).succ :=
    (Nat.lt_pow_succ_log_self (by decide) _).le
  have cast : (maxCapacity c : ℤ) ≤ 2 * 2^(Nat.log 2 (maxCapacity c)) := by
    rw [← pow_succ']
    exact_mod_cast thresh
  simp only [value, net, sub_self, Finset.sum_const_zero, sub_zero]
  exact cap.trans (mul_le_mul_of_nonneg_right cast (Int.natCast_nonneg _))

end CLRS.MaximumFlow.Ford
