import Amortized.DynamicTables

namespace CLRS.Amortized.DynamicTables

theorem add_half (s : Size) (hf : s.num ≤ s.cap) (hh : s.cap ≤ 2*s.num) :
    (add s).1.cap ≤ 2*(add s).1.num := by
  obtain ⟨n,c⟩ := s
  change n ≤ c at hf
  change c ≤ 2*n at hh
  unfold add
  dsimp only
  split <;> (try split) <;> dsimp only <;> omega

theorem potential2_above (s : Size) (h : s.cap ≤ 2*s.num) :
    potential2 s = 2*(2*s.num-s.cap) := by
  unfold potential2
  omega

theorem expansion_only (n : ℕ) :
    (run ⟨0,0⟩ (List.replicate n Op.insert)).1.num = n ∧
    (run ⟨0,0⟩ (List.replicate n Op.insert)).1.cap ≤ 2*n ∧
    (run ⟨0,0⟩ (List.replicate n Op.insert)).2 ≤ 3*n := by
  have inv (s : Size) (n : ℕ) (h : Valid s) (hh : s.cap ≤ 2*s.num) :
      let u := run s (List.replicate n Op.insert)
      u.1.num = s.num+n ∧ u.1.cap ≤ 2*u.1.num := by
    induction n generalizing s with
    | zero => simp [run,hh]
    | succ n ih =>
      have e : (add s).1.num = s.num+1 := by
        obtain ⟨a,b⟩ := s
        have ha : a ≤ b := h.1
        unfold add
        dsimp only
        split <;> (try split) <;> dsimp only <;> omega
      have hh' := add_half s h.1 hh
      simpa [List.replicate_succ,run,move,e,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using ih _ (add_valid s h) hh'
  obtain ⟨hc,hh⟩ := inv ⟨0,0⟩ n (by simp [Valid]) (by decide)
  exact ⟨by simpa using hc,by simpa [hc] using hh,
    by simpa using initially_empty (List.replicate n Op.insert)⟩

/-- The deliberately poor policy contracts once the load falls below one half. -/
def removeHalf (s : Size) : Size × ℕ :=
  if s.num = 0 then (s,0)
  else if s.num = 1 then (⟨0,0⟩,1)
  else if 2*(s.num-1) < s.cap then (⟨s.num-1,s.cap/2⟩,s.num)
  else (⟨s.num-1,s.cap⟩,1)

def thrash (s : Size) : Size × ℕ :=
  let (s₁,c₁) := add s
  let (s₂,c₂) := removeHalf s₁
  let (s₃,c₃) := removeHalf s₂
  let (s₄,c₄) := add s₃
  (s₄,c₁+c₂+c₃+c₄)

theorem thrash_cycle (k : ℕ) (hk : 2 ≤ k) :
    thrash ⟨k,k⟩ = (⟨k,k⟩,2*k+3) := by
  have e : 2*k/2 = k := by omega
  have k0 : k ≠ 0 := by omega
  have k1 : k ≠ 1 := by omega
  have s0 : k+1 ≠ 0 := by omega
  have s1 : k+1 ≠ 1 := by omega
  simp only [thrash,add,removeHalf,k0,if_false,if_true,k1,s0,s1]
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
      dsimp only at * <;> simp_all <;> (try split) <;> dsimp only at * <;> simp_all <;> omega

def repeatThrash (s : Size) : ℕ → Size × ℕ
  | 0 => (s,0)
  | r+1 =>
    let (t,c) := thrash s
    let (u,w) := repeatThrash t r
    (u,c+w)

theorem repeat_thrash (k r : ℕ) (hk : 2 ≤ k) :
    repeatThrash ⟨k,k⟩ r = (⟨k,k⟩,r*(2*k+3)) := by
  induction r with
  | zero => simp [repeatThrash]
  | succ r ih => simp [repeatThrash,thrash_cycle k hk,ih,Nat.succ_mul,Nat.add_comm]

/-- At load threshold one half, reserve twice as many physical probe slots
as the logical capacity. This counting reduction assumes the uniform-probe
bound at this threshold. Actual rehash costs still have arbitrarily large
spikes. -/
def hashProbeCapacity (s : Size) := 2*s.cap

theorem hash_below_threshold (s : Size) (h : Valid s) :
    2*s.num ≤ hashProbeCapacity s := by
  unfold hashProbeCapacity
  have hn := h.1
  omega

theorem expected_rehash_work {n C : ℕ} (ops : List Op) (hn : ops.length = n)
    (expectedWork : ℕ) (primitives : expectedWork ≤ C * (run ⟨0,0⟩ ops).2) :
    expectedWork ≤ C*3*n := by
  exact Nat.le_trans primitives
    (by simpa [hn,Nat.mul_assoc] using Nat.mul_le_mul_left C (initially_empty ops))

theorem resize_spikes (k : ℕ) (hk : 0 < k) : (add ⟨k,k⟩).2 = k+1 := by
  simp [add,Nat.ne_of_gt hk]

end CLRS.Amortized.DynamicTables
