import OrderStats.DetCost
import OrderStats.SmallCost

/-! # Small-rank selection using median of medians -/
namespace CLRS.OrderStats.Small
open Packet

variable {β : Type*} [LinearOrder β]

def ordinaryCut {α : Type*} (key : α → β) :=
  keyOracle key (Det.select 5)

theorem ordinary_valid {α : Type*} (key : α → β) (xs : List α) (i : ℕ)
    (hi : 0 < i) (hl : i ≤ xs.length) :
    ∃ c, ordinaryCut key xs i = some c ∧ c.Valid key i xs := by
  apply keyOracle_valid key _ _ hi hl
  intro ys j hj
  obtain ⟨x,e,a,b⟩ := (Det.select_five ys hj).1
  refine ⟨x,e,?_,?_⟩
  · simpa only [Det.countLT,List.countP_eq_length_filter] using a
  · simpa only [Det.countLE,List.countP_eq_length_filter] using b

theorem Cut.Valid.orderStatistic {α : Type*} {key : α → β}
    {xs : List α} {i : ℕ} {c : Cut α} (h : c.Valid key i xs) :
    Det.IsRank (xs.map key) (i-1) (key c.pivot) := by
  let v := key c.pivot
  have P := h.perm.map key
  apply (Det.rank_perm P).mp
  have lo : ((c.low.map key).filter (fun x => decide (x ≤ v))).length = c.low.length := by
    rw [List.filter_eq_self.mpr ?_,List.length_map]
    intro x hx
    obtain ⟨a,ma,e⟩ := List.mem_map.mp hx
    exact decide_eq_true (e ▸ h.low_le a ma)
  have hi : ((c.high.map key).filter (fun x => decide (x < v))).length = 0 := by
    rw [List.filter_eq_nil_iff.mpr ?_,List.length_nil]
    intro x hx e
    obtain ⟨a,ma,f⟩ := List.mem_map.mp hx
    exact (not_lt_of_ge (f ▸ h.high_ge a ma)) (of_decide_eq_true e)
  have B : ((c.low.map key).filter (fun x => decide (x < v))).length ≤ c.low.length :=
    (List.length_filter_le _ _).trans (List.length_map _).le
  unfold Det.IsRank Det.countLT Det.countLE
  simp only [List.countP_eq_length_filter,Cut.join,List.map_append,List.map_cons,List.filter_append,
    List.filter_cons,v,lt_irrefl,le_refl,decide_false,decide_true,ite_true,Bool.false_eq_true,if_false,
    List.length_append,List.length_cons]
  change ((c.low.map key).filter _).length + ((c.high.map key).filter _).length ≤ i-1 ∧
    i-1 < ((c.low.map key).filter _).length + (((c.high.map key).filter _).length+1)
  have E := h.rank
  dsimp only [v] at B lo hi
  rw [lo,hi]
  omega

/-- Two hundred comparisons per key for SELECT and three per item
to form the three partition blocks. This is a safe budget. -/
def linearCutCost (n : ℕ) := 203*n

theorem linearCutCost_mono : Monotone linearCutCost := fun _ _ h => Nat.mul_le_mul_left _ h

def selectSmall (xs : List β) (i : ℕ) :=
  run (ordinaryCut key) linearCutCost i (xs.map Packet.item)

theorem selectSmall_spec (xs : List β) {i : ℕ} (hi : 0 < i) (hl : i ≤ xs.length) :
    ∃ c, (selectSmall xs i).1 = some c ∧
      c.Valid key i (xs.map Packet.item) ∧ Det.IsRank xs (i-1) c.pivot.key := by
  obtain ⟨c,e,h⟩ := run_valid (ordinaryCut key) linearCutCost (ordinary_valid key)
    (xs:=xs.map Packet.item) hi (by simpa)
  refine ⟨c,e,h,?_⟩
  have P := h.orderStatistic
  simpa [List.map_map,Function.comp_def,key] using P

theorem selectSmall_work (xs : List β) {i : ℕ} (hi : 0 < i) :
    xs.length - 2*i ≤ (selectSmall xs i).2 ∧
      (selectSmall xs i).2 ≤ xs.length +
        (Nat.clog 2 (ratio i xs.length)+1)*linearCutCost (2*i) := by
  have h := run_cost (ordinaryCut key) linearCutCost linearCutCost_mono (ordinary_valid key)
    (xs:=xs.map Packet.item) hi
  rw [List.length_map] at h
  change xs.length - 2*i ≤ (selectSmall xs i).2 ∧ (selectSmall xs i).2 ≤ bound linearCutCost i xs.length at h
  exact ⟨h.1,h.2.trans (overhead linearCutCost linearCutCost_mono hi _)⟩

theorem bound_linear (i n : ℕ) : bound linearCutCost i n ≤ 610*n := by
  by_cases h : i = 0 ∨ n ≤ 2*i
  · rw [bound,if_pos h]
    unfold linearCutCost
    omega
  · have u := bound_linear i ((n+1)/2)
    rw [bound_step linearCutCost (by omega) (by omega)]
    change n/2 + bound linearCutCost i ((n+1)/2) + 203*(2*i) ≤ 610*n
    omega
termination_by n
decreasing_by omega

theorem selectSmall_linear (xs : List β) {i : ℕ} (hi : 0 < i) :
    (selectSmall xs i).2 ≤ 610*xs.length := by
  have h := (run_cost (ordinaryCut key) linearCutCost linearCutCost_mono
    (ordinary_valid key) (xs:=xs.map Packet.item) hi).2
  rw [List.length_map] at h
  exact h.trans (bound_linear _ _)

end CLRS.OrderStats.Small
