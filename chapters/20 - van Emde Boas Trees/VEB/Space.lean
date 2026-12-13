import VEB.Cost

namespace CLRS.VEB.Space

open Cost (lower upper)

/-- Number of words in full allocation, with a base-case charge and
a constant charge per potential cluster at every larger node. -/
def dense (base localCost : ℕ) (bits : ℕ) : ℕ :=
  if h : 1 < bits then
    2 ^ upper bits * dense base localCost (lower bits) +
      dense base localCost (upper bits) + localCost * 2 ^ upper bits
  else base
termination_by bits
decreasing_by
  · exact lt_of_le_of_lt (Cost.lower_le_upper bits) (Cost.upper_lt h)
  · exact Cost.upper_lt h

theorem dense_recurrence (base localCost bits : ℕ) (hb : 1 < bits) :
    dense base localCost bits = 2 ^ upper bits * dense base localCost (lower bits) +
      dense base localCost (upper bits) + localCost * 2 ^ upper bits := by
  rw [dense, dif_pos hb]

/-- At an even bit width both subtrees have the same universe.
This is the recurrence in Problem 20-1(a). -/
theorem dense_even (base localCost b : ℕ) (hb : 0 < b) :
    dense base localCost (2*b) =
      (2^b+1) * dense base localCost b + localCost * 2^b := by
  rw [dense_recurrence _ _ _ (by omega)]
  have l : lower (2*b) = b := by unfold lower; omega
  have u : upper (2*b) = b := by unfold upper; omega
  simp [l,u,Nat.add_mul]

theorem dense_credit (base localCost bits : ℕ) (hb : 0 < bits) :
    dense base localCost bits + (base+2*localCost) ≤ (base+localCost)*2^bits := by
  induction bits using Nat.strong_induction_on with
  | h bits ih =>
    by_cases h : 1 < bits
    · have hL : 0 < lower bits := by unfold lower; omega
      have hU : 0 < upper bits := by unfold upper; omega
      have u := Cost.upper_lt h
      have l := lt_of_le_of_lt (Cost.lower_le_upper bits) u
      have a := Nat.mul_le_mul_left (2 ^ upper bits) (ih _ l hL)
      have b := ih _ u hU
      rw [dense_recurrence _ _ _ h]
      have a' : 2 ^ upper bits * dense base localCost (lower bits) +
          (base+localCost) * 2 ^ upper bits + localCost * 2 ^ upper bits ≤ (base+localCost) * 2^bits := by
        calc
          _ = 2 ^ upper bits * (dense base localCost (lower bits) + (base+2*localCost)) := by
            rw [Nat.mul_add, Nat.mul_comm (2 ^ upper bits) (base+2*localCost)]
            rw [show base + 2 * localCost = (base + localCost) + localCost by omega, Nat.add_mul (base+localCost) localCost]
            ac_rfl
          _ ≤ 2 ^ upper bits * ((base+localCost)*2 ^ lower bits) := a
          _ = _ := by
            rw [Nat.mul_left_comm, ← Nat.pow_add, Nat.add_comm (upper bits), Cost.lower_upper]
      omega
    · have e : bits = 1 := by omega
      subst bits
      rw [dense, dif_neg (by decide : ¬ (1 : ℕ) < 1)]
      simp [Nat.mul_two]
      omega

theorem dense_linear (base localCost bits : ℕ) (hb : 0 < bits) :
    dense base localCost bits ≤ (base+localCost)*2^bits :=
  (Nat.le_add_right ..).trans (dense_credit base localCost bits hb)

end CLRS.VEB.Space
