import Amortized.Potential
import Heap.QueueDelete
import OrderStats.SmallSelect

namespace CLRS.Amortized

namespace HeapCharge

open CLRS.Heap.Queue

def credit : ℕ → ℕ
  | 0 => 0
  | n+1 => credit n + Nat.log 2 (n+1)

theorem extraction (A : ℕ → α) [LinearOrder α] (n : ℕ) :
    (extractVisits (α:=αᵒᵈ) A (n+1) : ℤ) + credit n - credit (n+1) ≤ 1 := by
  have b := extractVisits_bound (α:=αᵒᵈ) A (n+1)
  simp only [credit,Int.natCast_add]
  omega

theorem insertion (A : ℕ → α) [LinearOrder α] (x : α) (n : ℕ) :
    ((riseCount (α:=αᵒᵈ) A (n+1) x + 1 : ℕ) : ℤ) +
      credit (n+1) - credit n ≤ 2*(Nat.log 2 (n+1) : ℤ)+1 := by
  have b := riseCount_bound (α:=αᵒᵈ) A (n+1) x
  simp only [credit,Int.natCast_add]
  omega

end HeapCharge

namespace Half

open CLRS.OrderStats.Small

variable [LinearOrder α]

/-- Retain exactly the lower floor-half, with ties split by occurrence. -/
def retain (xs : List α) : List α :=
  if xs.length / 2 = 0 then []
  else match ordinaryCut id xs (xs.length / 2) with
    | none => []
    | some c => c.low ++ [c.pivot]

theorem retain_spec (xs : List α) :
    ∃ ys, (retain xs ++ ys).Perm xs ∧ (retain xs).length = xs.length/2 ∧
      ∀ a ∈ retain xs, ∀ b ∈ ys, a ≤ b := by
  unfold retain
  by_cases h : xs.length/2 = 0
  · rw [if_pos h]
    exact ⟨xs,List.Perm.refl _,h.symm,by simp⟩
  · rw [if_neg h]
    obtain ⟨c,hc,v⟩ := ordinary_valid id xs (xs.length/2) (by omega) (Nat.div_le_self ..)
    rw [hc]
    refine ⟨c.high, by simpa [List.append_assoc,Cut.join] using v.perm,
      by simpa using v.rank,?_⟩
    intro a ha b hb
    rcases List.mem_append.mp ha with hl | he
    · exact (v.low_le a hl).trans (v.high_ge b hb)
    · exact (List.mem_singleton.mp he).symm ▸ v.high_ge b hb

inductive Op (α : Type*) where
  | add (x : α)
  | halve

def step (s : List α) : Op α → List α × ℕ
  | .add x => (x::s,1)
  | .halve => (retain s,204*s.length)

def potential (xs : List α) : ℤ := 408*(xs.length : ℤ)

theorem half_charge (s : List α) (o : Op α) : charge potential step s o ≤ 409 := by
  cases o with
  | add x => simp [charge,potential,step]; omega
  | halve =>
    obtain ⟨_,_,len,_⟩ := retain_spec s
    simp only [charge,potential,step,len]
    omega

theorem total_linear (ops : List (Op α)) : (total step [] ops).2 ≤ 409*ops.length :=
  bounded_work potential step 409 half_charge [] ops (by simp [potential])

end Half
end CLRS.Amortized
