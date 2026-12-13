import Heap.MergeProof

namespace CLRS.Heap.Merge

open Queue Finset

/-- Count a stream inspection at each setup index and actual upward visits
for each nonempty stream. -/
def seedCost (S : Streams) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    seedCost S k + 1 + match S k with
    | [] => 0
    | x::_ => @riseWrites (OrderDual Entry) _ (seed S k).2 ((seed S k).1+1) (entry x k)

theorem seedCost_bound (S : Streams) (k K : ℕ) (hk : k ≤ K) :
    seedCost S k ≤ k + (contents S k).card * (1 + Nat.log 2 K) := by
  induction k with
  | zero => simp [seedCost,contents]
  | succ k ih =>
    have prev := ih (by omega)
    rw [seedCost,contents,sum_range_succ,← contents,Multiset.card_add]
    cases hs : S k with
    | nil => simp [hs]; omega
    | cons x xs =>
      simp only [hs,List.length_cons,Multiset.coe_card]
      have h := (seed_bounds S k).2
      have j : (seed S k).1+1 ≤ K := by omega
      have w := (@riseWrites_bound (OrderDual Entry) _ (seed S k).2
        ((seed S k).1+1) (entry x k)).trans
        (Nat.add_le_add_right (Nat.log_mono_right j : Nat.log 2 _ ≤ Nat.log 2 _) 1)
      simp only [Nat.add_mul,Nat.one_mul]
      omega

/-- The measured operations follow the same states as drain. A step
extracts once, updates a stream and optionally inserts a new head. -/
def drainCost : ℕ → Streams → (ℕ → Entry) → ℕ → ℕ
  | 0,_,_,_ => 0
  | f+1,S,A,n =>
    match step S A n with
    | none => 0
    | some (_,T,B,m) =>
      let C := @Build.heapify (OrderDual Entry) _ (n-1) 1 (put A 1 (A n))
      let r := match T (source (A 1)) with
        | [] => 0
        | y::_ => @riseWrites (OrderDual Entry) _ C (n-1+1) (entry y (source (A 1)))
      1 + @extractVisits (OrderDual Entry) _ A n + r + drainCost f T B m

theorem drainCost_bound (S : Streams) (A : ℕ → Entry) (n k f : ℕ)
    (H : MinHeap A n) (hn : n ≤ k) :
    drainCost f S A n ≤ f * (1 + 2*(1+Nat.log 2 k)) := by
  induction f generalizing S A n with
  | zero => simp [drainCost]
  | succ f ih =>
    rw [drainCost]
    cases hp : step S A n with
    | none => simp [drainCost,hp]
    | some p =>
      rcases p with ⟨x,T,B,m⟩
      obtain ⟨hb,hm⟩ := step_bound H hp
      have tail_bound := ih T B m hb (hm.trans hn)
      have ex := (@extractVisits_bound (OrderDual Entry) _ A n).trans
        (Nat.add_le_add_right (Nat.log_mono_right hn : Nat.log 2 n ≤ Nat.log 2 k) 1)
      have nz : 0 < n := by
        by_contra ng
        have nz : n = 0 := by omega
        simp [step,extract,nz] at hp
      have ad : n-1+1 = n := by omega
      rw [Nat.two_mul] at tail_bound
      simp only [ad, Nat.succ_mul, Nat.zero_mul, Nat.zero_add] at *
      cases he : T (source (A 1)) with
      | nil =>
        simp only [he]
        omega
      | cons y ys =>
        simp only [he]
        have w := (@riseWrites_bound (OrderDual Entry) _
          (@Build.heapify (OrderDual Entry) _ (n-1) 1 (put A 1 (A n))) n (entry y (source (A 1)))).trans
          (Nat.add_le_add_right (Nat.log_mono_right hn : Nat.log 2 n ≤ Nat.log 2 k) 1)
        omega

def runCost (xs : List (List ℕ)) : ℕ :=
  let S : Streams := fun i => xs[i]?.getD []
  let (n,A) := seed S xs.length
  let f := (xs.map List.length).sum
  (xs.length + f) + seedCost S xs.length + drainCost f S A n

/-- One scan for lengths, initialization and the actual measured heap visits.
The additive k term accounts for potentially empty input streams. -/
theorem runCost_bound (xs : List (List ℕ)) :
    runCost xs ≤ 2*xs.length + (xs.map List.length).sum * (2+3*(1+Nat.log 2 xs.length)) := by
  let S : Streams := fun i => xs[i]?.getD []
  let k := xs.length
  let f := (xs.map List.length).sum
  have C : (contents S k).card = f := by
    rw [show contents S k = (xs.flatten : Multiset ℕ) from contents_list xs,
      Multiset.coe_card,List.length_flatten]
  have z := seedCost_bound S k k le_rfl
  rw [C] at z
  have h := seed_bounds S k
  have d := drainCost_bound S (seed S k).2 (seed S k).1 k f h.1 h.2
  change k + f + seedCost S k + drainCost f S (seed S k).2 (seed S k).1 ≤ _
  change _ ≤ 2*k + f*(2 + 3*(1+Nat.log 2 k))
  simp only [Nat.mul_add,Nat.mul_one,Nat.two_mul,← Nat.add_assoc] at *
  have t : 3 * Nat.log 2 k = Nat.log 2 k + Nat.log 2 k + Nat.log 2 k := by omega
  rw [t,Nat.mul_add,Nat.mul_add]
  omega

end CLRS.Heap.Merge
