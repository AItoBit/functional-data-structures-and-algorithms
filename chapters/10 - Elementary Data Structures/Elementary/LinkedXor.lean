import Elementary.LinkedAlgorithms

namespace CLRS.Elementary.Linked

theorem xorChain_snoc {w : Nat} (M : XorHeap w) (p q x : BitVec w)
    (xs : List (BitVec w)) :
    XorChain M p q (xs ++ [x]) ↔ XorChain M p x xs ∧ M x = xs.getLastD p ^^^ q := by
  induction xs generalizing p with
  | nil => simp [XorChain]
  | cons y ys ih =>
    have hhead : (ys ++ [x]).headD q = ys.headD x := by cases ys <;> rfl
    have hlast : (y :: ys).getLastD p = ys.getLastD y := by exact List.getLastD_cons
    simp only [List.cons_append, XorChain, hhead, ih y, hlast, and_assoc]

theorem xorChain_reverse {w : Nat} (M : XorHeap w) (p q : BitVec w)
    (xs : List (BitVec w)) (h : XorChain M p q xs) :
    XorChain M q p xs.reverse := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    rw [List.reverse_cons, xorChain_snoc]
    refine ⟨ih x h.2, ?_⟩
    have hh : xs.reverse.getLastD q = xs.headD q := by
      cases xs <;> simp [List.reverse_cons]
    rw [hh, BitVec.xor_comm]
    exact h.1

theorem xorReverse_correct {w : Nat} (M : XorHeap w) (xs : List (BitVec w))
    (h : XorChain M 0 0 xs) (nz : 0 ∉ xs) :
    xorWalk M xs.length 0 (xorReverse (xs.headD 0, xs.reverse.headD 0)).1 = xs.reverse := by
  have hn : (0 : BitVec w) ∉ xs.reverse := fun m => nz (List.mem_reverse.mp m)
  simpa [xorReverse] using xorWalk_correct M 0 xs.reverse (xorChain_reverse M 0 0 xs h) hn

/-- Search carries an incoming address and checks one key per visited node. -/
def xorSearch {w : Nat} {α : Type*} [DecidableEq α] (K : BitVec w → α)
    (M : XorHeap w) (k : α) : Nat → BitVec w → BitVec w → Option (BitVec w) × Nat
  | 0, _, _ => (none, 0)
  | n + 1, p, x =>
    if x = 0 then (none, 0)
    else if K x = k then (some x, 1)
    else let r := xorSearch K M k n x (other M p x); (r.1, r.2 + 1)

def xorSearchSpec {w : Nat} {α : Type*} [DecidableEq α] (K : BitVec w → α)
    (k : α) : List (BitVec w) → Option (BitVec w) × Nat
  | [] => (none, 0)
  | x :: xs =>
    if K x = k then (some x, 1)
    else let r := xorSearchSpec K k xs; (r.1, r.2 + 1)

theorem xorSearch_correct {w : Nat} {α : Type*} [DecidableEq α] (K : BitVec w → α)
    (M : XorHeap w) (k : α) (p : BitVec w) (xs : List (BitVec w))
    (h : XorChain M p 0 xs) (nz : 0 ∉ xs) :
    xorSearch K M k xs.length p (xs.headD 0) = xorSearchSpec K k xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ≠ 0 := fun E => nz (E ▸ List.mem_cons_self)
    have ht : 0 ∉ xs := fun E => nz (List.mem_cons_of_mem _ E)
    simp only [List.length_cons, List.headD_cons, xorSearch, hx, if_false, xorSearchSpec,
      other_of_pair M p x (xs.headD 0) h.1, ih x h.2 ht]

theorem xorSearch_bound {w : Nat} {α : Type*} [DecidableEq α] (K : BitVec w → α)
    (M : XorHeap w) (k : α) (fuel : Nat) (p x : BitVec w) :
    (xorSearch K M k fuel p x).2 ≤ fuel := by
  induction fuel generalizing p x with
  | zero => simp [xorSearch]
  | succ n ih =>
    rw [xorSearch]
    split
    · simp
    · split
      · simp
      · exact Nat.succ_le_succ (ih x (other M p x))

theorem xorInsert_links {w : Nat} (M : XorHeap w) (p x q : BitVec w)
    (hpx : p ≠ x) (hqx : q ≠ x) (sep : p = q → p = 0) :
    let M' := xorInsert M p x q
    M' x = p ^^^ q ∧
    (p ≠ 0 → ∀ a, M p = a ^^^ q → M' p = a ^^^ x) ∧
    (q ≠ 0 → ∀ b, M q = p ^^^ b → M' q = x ^^^ b) := by
  refine ⟨by simp [xorInsert], ?_, ?_⟩
  · intro hn a ha
    change p ≠ (0#w) at hn
    have hpq : p ≠ q := fun H => hn (sep H)
    by_cases hz : q = (0#w)
    · simp [xorInsert, hpx, hn, hz, replace_neighbor, ha]
    · simp [xorInsert, hpx, hn, hz, replaceNeighbor, hpq, ha, BitVec.xor_assoc]
  · intro hn b hb
    change q ≠ (0#w) at hn
    have hqp : q ≠ p := fun H => hn (H ▸ sep H.symm)
    have H : M q = b ^^^ p := hb.trans (BitVec.xor_comm _ _)
    by_cases hz : p = (0#w)
    · simp [xorInsert, hqx, hz, hn, replaceNeighbor, H, BitVec.xor_assoc, BitVec.xor_comm]
    · simp [xorInsert, hqx, hz, hn, replaceNeighbor, hqp, H, BitVec.xor_assoc, BitVec.xor_comm]
      simp [← BitVec.xor_assoc]

theorem xorDelete_links {w : Nat} (M : XorHeap w) (p x q : BitVec w)
    (hx : M x = p ^^^ q) (sep : p = q → p = 0) :
    let M' := xorDelete M p x
    (p ≠ 0 → ∀ a, M p = a ^^^ x → M' p = a ^^^ q) ∧
    (q ≠ 0 → ∀ b, M q = x ^^^ b → M' q = p ^^^ b) := by
  have Hq := other_of_pair M p x q hx
  constructor
  · intro hn a ha
    change p ≠ (0#w) at hn
    have hpq : p ≠ q := fun H => hn (sep H)
    by_cases hz : q = (0#w) <;>
      simp [xorDelete, Hq, hn, hz, hpq, replaceNeighbor, ha, BitVec.xor_assoc]
  · intro hn b hb
    change q ≠ (0#w) at hn
    have hqp : q ≠ p := fun H => hn (H ▸ sep H.symm)
    have H : M q = b ^^^ x := hb.trans (BitVec.xor_comm _ _)
    by_cases hz : p = (0#w)
    · have H0 : other M (0#w) x = q := hz ▸ Hq
      simp [xorDelete, H0, hn, hz, replaceNeighbor, H, BitVec.xor_assoc]
    · simp [xorDelete, Hq, hn, hz, hqp, replaceNeighbor, H, BitVec.xor_assoc, BitVec.xor_comm]
      simp [← BitVec.xor_assoc]

/-- Number of pointer-field writes to surviving neighbors. A null address
    is handled by changing an endpoint register instead. -/
def xorNeighborWrites {w : Nat} (p q : BitVec w) : Nat :=
  (if p = 0 then 0 else 1) + (if q = 0 then 0 else 1)

theorem xorNeighborWrites_bound {w : Nat} (p q : BitVec w) :
    xorNeighborWrites p q ≤ 2 := by
  unfold xorNeighborWrites
  split <;> split <;> decide

end CLRS.Elementary.Linked
