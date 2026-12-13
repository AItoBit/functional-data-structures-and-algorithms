import Mathlib.Data.Nat.Log
import SpanningTrees.Contract

namespace CLRS.SpanningTrees.Problems

def samePair (e f : ContractedEdge) : Prop := e.src = f.src ∧ e.dst = f.dst

theorem samePair_trans {e f g : ContractedEdge}
    (a : samePair e f) (b : samePair f g) : samePair e g :=
  ⟨a.1.trans b.1,a.2.trans b.2⟩

theorem minimum_dominates (es : List ContractedEdge) (e x : ContractedEdge)
    (hx : x ∈ e :: es) :
    ∃ y ∈ addMinimum es e, samePair x y ∧ y.weight ≤ x.weight := by
  induction es generalizing x with
  | nil =>
    have eq := List.mem_singleton.mp hx
    subst x
    exact ⟨e,by simp [addMinimum],⟨rfl,rfl⟩,le_rfl⟩
  | cons f fs ih =>
    by_cases same : samePair e f
    · have hpair : (e.src == f.src && e.dst == f.dst) = true := by
        simp [same.1,same.2]
      simp only [addMinimum,hpair,if_true]
      by_cases smaller : e.weight < f.weight
      · rw [if_pos smaller]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨x,List.mem_cons_self,⟨rfl,rfl⟩,le_rfl⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨e,List.mem_cons_self,⟨same.1.symm,same.2.symm⟩,smaller.le⟩
          · exact ⟨x,List.mem_cons_of_mem _ hx,⟨rfl,rfl⟩,le_rfl⟩
      · rw [if_neg smaller]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨f,List.mem_cons_self,same,le_of_not_gt smaller⟩
        · exact ⟨x,hx,⟨rfl,rfl⟩,le_rfl⟩
    · have hpair : (e.src == f.src && e.dst == f.dst) = false := by
        apply Bool.eq_false_iff.mpr
        exact fun h => same ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1,
          beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2⟩
      simp only [addMinimum,hpair,Bool.false_eq_true,if_false]
      rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨y,ym,p,l⟩ := ih (x) List.mem_cons_self
        exact ⟨y,List.mem_cons_of_mem _ ym,p,l⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨x,List.mem_cons_self,⟨rfl,rfl⟩,le_rfl⟩
        · obtain ⟨y,ym,p,l⟩ := ih (x) (List.mem_cons_of_mem _ hx)
          exact ⟨y,List.mem_cons_of_mem _ ym,p,l⟩

theorem minimum_origin (es : List ContractedEdge) (e x : ContractedEdge)
    (h : x ∈ addMinimum es e) : x ∈ e :: es := by
  induction es generalizing x with
  | nil => simpa [addMinimum] using h
  | cons f fs ih =>
    by_cases same : (e.src == f.src && e.dst == f.dst) = true
    · simp [addMinimum,same] at h
      by_cases smaller : e.weight < f.weight
      · simp [smaller] at h
        rcases h with rfl|hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
      · simp [smaller] at h
        exact List.mem_cons_of_mem _ (List.mem_cons.mpr h)
    · simp [addMinimum,same] at h
      rcases h with rfl | h
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp (ih x h) with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem minimum_fold (acc es : List ContractedEdge) (x : ContractedEdge)
    (hx : x ∈ acc ++ es) :
    ∃ y ∈ es.foldl addMinimum acc, samePair x y ∧ y.weight ≤ x.weight := by
  induction es generalizing acc x with
  | nil => exact ⟨x,by simpa using hx,⟨rfl,rfl⟩,le_rfl⟩
  | cons e es ih =>
    rw [List.foldl_cons]
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨y,hm,sp,lt⟩ := minimum_dominates acc e x (List.mem_cons_of_mem _ h)
      obtain ⟨z,hz,sz,lz⟩ := ih _ y (List.mem_append_left _ hm)
      exact ⟨z,hz,samePair_trans sp sz,lz.trans lt⟩
    · rcases List.mem_cons.mp h with rfl | ht
      · obtain ⟨y,hm,sp,lt⟩ := minimum_dominates acc x x List.mem_cons_self
        obtain ⟨z,hz,sz,lz⟩ := ih _ y (List.mem_append_left _ hm)
        exact ⟨z,hz,samePair_trans sp sz,lz.trans lt⟩
      · exact ih _ _ (List.mem_append_right _ ht)

/-- Once-per-round halving makes a logarithmic number of bits in the
universe sufficiently large as a shrink factor. -/
theorem logarithmic_phase_budget (v m : ℕ) (sparse : v ≤ m) :
    let k := Nat.clog 2 (Nat.log 2 v+1)
    let remaining := v / 2^k
    k*m + (m+remaining*Nat.log 2 remaining) ≤ (k+2)*m := by
  let k := Nat.clog 2 (Nat.log 2 v+1)
  let r := v / 2^k
  have lg : Nat.log 2 r ≤ Nat.log 2 v := Nat.log_mono_right (Nat.div_le_self _ _)
  have grow : Nat.log 2 v+1 ≤ 2^k := Nat.le_pow_clog (by decide) _
  have small : r * Nat.log 2 r ≤ v := by
    exact (Nat.mul_le_mul_left r (by omega : Nat.log 2 r ≤ 2^k)).trans (Nat.div_mul_le_self _ _)
  change k*m + (m+r*Nat.log 2 r) ≤ (k+2)*m
  rw [Nat.add_mul, Nat.two_mul]
  omega

end CLRS.SpanningTrees.Problems
