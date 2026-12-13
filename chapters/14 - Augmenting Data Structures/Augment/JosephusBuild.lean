import Augment.JosephusTree

namespace CLRS.Augment.Josephus

open CLRS.Augment.OrderStatistics

/-- Metered persistent insertion for building the initial tree. -/
structure InsertEngine where
  insertKey : ℕ → OTree ℕ → OTree ℕ × ℕ
  consistent : ∀ k t, Sound t → Sound (insertKey k t).1
  valid : ∀ k t, Sound t → RedBlack.Valid (forget t) → k ∉ contents t →
    RedBlack.Valid (forget (insertKey k t).1)
  keys : ∀ k t, Sound t → (contents (insertKey k t).1).Perm (k :: contents t)
  cost : ∀ k t, Sound t → RedBlack.Valid (forget t) →
    (insertKey k t).2 ≤ 2 * Nat.log 2 ((contents t).length + 1) + 1

/-- Insert the numbered people, in ascending order, starting from empty. -/
def build (ops : InsertEngine) : ℕ → OTree ℕ × ℕ
  | 0 => (.empty, 0)
  | n+1 =>
    let init := build ops n
    let out := ops.insertKey (n+1) init.1
    (out.1, init.2 + out.2)

theorem people_sorted (n : ℕ) : (people n).Pairwise (· < ·) := by
  exact List.pairwise_lt_range'

theorem people_succ (n : ℕ) : people (n+1) = people n ++ [n+1] := by
  simpa only [people, Nat.add_comm] using
    (List.range'_append_1 (s:=1) (m:=n) (n:=1)).symm

theorem build_sound (ops : InsertEngine) (n : ℕ) :
    Sound (build ops n).1 ∧ RedBlack.Valid (forget (build ops n).1) ∧
      contents (build ops n).1 = people n := by
  induction n with
  | zero =>
    exact ⟨trivial, ⟨.nil, rfl, ⟨0, .empty⟩⟩, rfl⟩
  | succ n ih =>
    obtain ⟨cache, rb, hkeys⟩ := ih
    let t := (build ops n).1
    have fresh : n+1 ∉ contents t := by
      rw [hkeys]
      simp [people, List.mem_range']
      omega
    have hv := ops.valid (n+1) t cache rb fresh
    have hp := ops.keys (n+1) t cache
    rw [hkeys] at hp
    have ps : ((n+1) :: people n).Perm (people (n+1)) := by
      rw [people_succ]
      simpa only [List.append_nil] using (List.perm_middle (a := n+1) (l₁ := people n) (l₂ := [])).symm
    exact ⟨ops.consistent (n+1) t cache, hv,
      List.eq_of_perm_of_sorted (r := (· ≤ ·)) (hp.trans ps)
        (hv.1.imp (fun h => h.le)) ((people_sorted (n+1)).imp (fun h => h.le))⟩

theorem build_work (ops : InsertEngine) (n bound : ℕ) (hb : n ≤ bound) :
    (build ops n).2 ≤ n * (2 * Nat.log 2 (bound+1)+1) := by
  induction n with
  | zero => simp [build]
  | succ n ih =>
    obtain ⟨cache, hv, keys⟩ := build_sound ops n
    have hc := ops.cost (n+1) (build ops n).1 cache hv
    have hh := ih (by omega)
    rw [keys] at hc
    simp only [people, List.length_range'] at hc
    have hlog : Nat.log 2 (n+1) ≤ Nat.log 2 (bound+1) := Nat.log_mono_right (by omega)
    rw [build, Nat.succ_mul]
    omega

def ranked (ins : InsertEngine) (del : EraseEngine ℕ) (n m : ℕ) :=
  let init := build ins n
  let out := treeRun del m n init.1 0
  (out.1, init.2 + out.2)

/-- The full rank-based implementation, including construction, agrees
with the queue algorithm and its circular-list semantics. -/
theorem ranked_correct (ins : InsertEngine) (del : EraseEngine ℕ) (n m : ℕ) :
    (ranked ins del n m).1 = (linked n m).1 := by
  obtain ⟨sound, valid, keys⟩ := build_sound ins n
  exact (treeRun_josephus del m n (build ins n).1 keys sound valid).1

theorem ranked_work (ins : InsertEngine) (del : EraseEngine ℕ) (n m : ℕ) :
    (ranked ins del n m).2 ≤ n * (6 * Nat.log 2 (n+1) + 3) := by
  obtain ⟨sound, valid, keys⟩ := build_sound ins n
  have h₁ := build_work ins n n (Nat.le_refl n)
  have h₂ := (treeRun_josephus del m n (build ins n).1 keys sound valid).2
  unfold ranked
  have e : (2 * Nat.log 2 (n+1) + 1) + (4 * Nat.log 2 (n+1) + 2) =
      6 * Nat.log 2 (n+1) + 3 := by omega
  rw [← e, Nat.mul_add]
  exact Nat.add_le_add h₁ h₂

end CLRS.Augment.Josephus
