import ApproximationAlgorithms.BinPacking
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Tactic.Ring

namespace CLRS.ApproximationAlgorithms.BinPacking

def SubsetWitness (items : List ℕ) (target : ℕ) : Prop :=
  ∃ chosen rest : List ℕ, (chosen++rest).Perm items ∧ chosen.sum=target

def TwoBins (cap : ℕ) (items : List ℕ) : Prop :=
  ∃ a b : List ℕ, (a++b).Perm items ∧ a.sum≤cap ∧ b.sum≤cap

def reductionCapacity (items : List ℕ) : ℕ := 2*items.sum+1

def reductionItems (items : List ℕ) (target : ℕ) : List ℕ :=
  (reductionCapacity items-target) ::
    (reductionCapacity items-(items.sum-target)) :: items

private theorem remove_one {x : ℕ} {l : List ℕ} (h : x ∈ l) :
    ∃ r : List ℕ, (x::r).Perm l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | m
    · exact ⟨l,List.Perm.refl _⟩
    · obtain ⟨r,p⟩ := ih m
      exact ⟨a::r,(List.Perm.swap a x r).trans (p.cons a)⟩

private theorem le_sum_mem {a : ℕ} {l : List ℕ} (h : a ∈ l) : a ≤ l.sum := by
  obtain ⟨r,p⟩ := remove_one h
  rw [← p.sum_eq,List.sum_cons]
  omega

private theorem split_reserved {cap u v : ℕ} {xs a b : List ℕ} (sep : cap < u+v)
    (pa : a.sum≤cap) (pb : b.sum≤cap) (perm : (a++b).Perm (u::v::xs))
    (hu : u ∈ a) :
    ∃ xx yy : List ℕ, (xx++yy).Perm xs ∧ u+xx.sum≤cap ∧ v+yy.sum≤cap := by
  obtain ⟨xx,p⟩ := remove_one hu
  have bndx : u+xx.sum≤cap := by
    have e := p.sum_eq
    rw [List.sum_cons] at e
    rwa [e]
  have rest : (xx++b).Perm (v::xs) := by
    have q := (p.append_right b).trans perm
    exact List.Perm.cons_inv q
  have vm : v ∈ xx++b := rest.symm.mem_iff.mp (by simp)
  have notxx : v ∉ xx := by
    intro w
    have lb := le_sum_mem w
    omega
  obtain ⟨yy,q⟩ := remove_one ((List.mem_append.mp vm).resolve_left notxx)
  have rest' := ((q.append_left xx).trans rest)
  have perm' : (xx++yy).Perm xs := (List.perm_middle.symm.trans rest').cons_inv
  refine ⟨xx,yy,perm',bndx,?_⟩
  have e := q.sum_eq
  rw [List.sum_cons] at e
  rwa [e]

/-- Two large reserves force separate bins. The total load is exactly two
capacities, so the original items placed with the first reserve sum to t. -/
theorem subset_sum_two_bins (items : List ℕ) (target : ℕ) (ht : target ≤ items.sum) :
    SubsetWitness items target ↔
      TwoBins (reductionCapacity items) (reductionItems items target) := by
  let cap := reductionCapacity items
  let u := cap-target
  let v := cap-(items.sum-target)
  have f1 : target ≤ cap := by dsimp [cap,reductionCapacity]; omega
  have f2 : items.sum-target ≤ cap := by dsimp [cap,reductionCapacity]; omega
  have sep : cap < u+v := by dsimp [u,v,cap,reductionCapacity]; omega
  change SubsetWitness items target ↔ TwoBins cap (u::v::items)
  constructor
  · intro h
    obtain ⟨l,r,perm,ts⟩ := h
    have eq := perm.sum_eq
    rw [List.sum_append] at eq
    refine ⟨u::l,v::r,?_ ,?_ ,?_⟩
    · exact (List.perm_middle.cons u).trans ((perm.cons v).cons u)
    · simp [u,ts]
      omega
    · simp [v]
      omega
  · rintro ⟨a,b,perm,aa,bb⟩
    have hu : u ∈ a++b := perm.symm.mem_iff.mp (by simp)
    have sol : ∃ l r : List ℕ, (l++r).Perm items ∧ u+l.sum≤cap ∧ v+r.sum≤cap := by
      rcases List.mem_append.mp hu with left | right
      · exact split_reserved sep aa bb perm left
      · exact split_reserved sep bb aa (List.perm_append_comm.trans perm) right
    obtain ⟨l,r,eq,ul,vr⟩ := sol
    have sums := eq.sum_eq
    rw [List.sum_append] at sums
    refine ⟨l,r,eq,?_⟩
    dsimp [u] at ul
    dsimp [v] at vr
    omega

/-- Divide all integer sizes by the capacity to obtain unit-capacity bins.
Labels (the original integer sizes) are retained for the permutation witness. -/
def normalizedWeight (cap : ℕ) (x : ℕ) : ℚ := (x : ℚ)/cap

def TwoUnitBins (cap : ℕ) (items : List ℕ) : Prop :=
  ∃ a b : List ℕ, (a++b).Perm items ∧ (a.map (normalizedWeight cap)).sum≤1 ∧
    (b.map (normalizedWeight cap)).sum≤1

theorem sum_normalized (cap : ℕ) (items : List ℕ) :
    (items.map (normalizedWeight cap)).sum = (items.sum : ℚ)/cap := by
  induction items with
  | nil => simp
  | cons x xs ih =>
    simp [normalizedWeight,List.sum_cons,ih,add_div]

theorem normalized_two_bins {cap : ℕ} (hp : 0 < cap) (items : List ℕ) :
    TwoUnitBins cap items ↔ TwoBins cap items := by
  have pos : (0 : ℚ) < cap := by exact_mod_cast hp
  have fit (l : List ℕ) : (l.map (normalizedWeight cap)).sum ≤ 1 ↔ l.sum≤cap := by
    rw [sum_normalized,div_le_iff₀ pos,one_mul]
    exact Nat.cast_le
  constructor <;> rintro ⟨a,b,h,aa,bb⟩
  · exact ⟨a,b,h,(fit a).mp aa,(fit b).mp bb⟩
  · exact ⟨a,b,h,(fit a).mpr aa,(fit b).mpr bb⟩

theorem subset_sum_unit_bins (items : List ℕ) (target : ℕ) (ht : target ≤ items.sum) :
    SubsetWitness items target ↔ TwoUnitBins (reductionCapacity items) (reductionItems items target) :=
  (subset_sum_two_bins items target ht).trans
    (normalized_two_bins (by unfold reductionCapacity; omega) _).symm

theorem reduction_sizes (items : List ℕ) (target : ℕ)
    (positive : ∀ a ∈ items, 0 < a) (target_pos : 0 < target) (target_lt : target < items.sum) :
    ∀ a ∈ reductionItems items target,
      0 < normalizedWeight (reductionCapacity items) a ∧
        normalizedWeight (reductionCapacity items) a < 1 := by
  intro a ha
  have pos : (0 : ℚ) < reductionCapacity items := by
    exact_mod_cast (show 0 < reductionCapacity items by unfold reductionCapacity; omega)
  have each : 0 < a ∧ a < reductionCapacity items := by
    simp only [reductionItems,List.mem_cons] at ha
    rcases ha with rfl | rfl | h
    · unfold reductionCapacity
      omega
    · unfold reductionCapacity
      omega
    · have h' := le_sum_mem h
      unfold reductionCapacity
      exact ⟨positive _ h,by omega⟩
  unfold normalizedWeight
  exact ⟨div_pos (by exact_mod_cast each.1) pos,
    (div_lt_iff₀ pos).mpr (by simpa using (show (a : ℚ) < reductionCapacity items by exact_mod_cast each.2))⟩

end CLRS.ApproximationAlgorithms.BinPacking
