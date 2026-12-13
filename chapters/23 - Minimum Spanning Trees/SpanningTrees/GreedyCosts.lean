import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

/-! Complexity comparisons for §23.2. The costs abstract heap primitives,
bucket inspections, and integer-key record updates. -/
namespace CLRS.SpanningTrees

def binaryCharge (n m L : ℕ) := (n+m)*L
def fibonacciCharge (n m L : ℕ) := n*L+m

/-- Exercise 23.2-3, sparse case. Here L is the heap-height cost. -/
theorem sparse_queue_costs (n m L C : ℕ) (sparse : m ≤ C*n) (hL : 1 ≤ L) :
    fibonacciCharge n m L ≤ binaryCharge n m L ∧
      binaryCharge n m L ≤ (C+1)*fibonacciCharge n m L := by
  unfold fibonacciCharge binaryCharge
  rw [Nat.add_mul]
  have h₁ := Nat.mul_le_mul_left m hL
  have h₂ := Nat.mul_le_mul_right L sparse
  simp only [Nat.mul_one,Nat.mul_assoc] at h₁ h₂
  rw [Nat.mul_add,Nat.add_mul,Nat.one_mul]
  omega

/-- If m dominates nL, the Fibonacci bound is linear in m while
the binary expression is at least mL. -/
theorem dense_queue_costs (n m L C : ℕ) (dense : n*L ≤ C*m) :
    fibonacciCharge n m L ≤ (C+1)*m ∧ m*L ≤ binaryCharge n m L := by
  unfold fibonacciCharge binaryCharge
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  omega

/-- An arbitrary comparison factor R is obtained once both L and m/n
are at least 2R. The sparse comparison gives the converse threshold. -/
theorem growing_density_advantage (n m L R : ℕ) (h₁ : 2*R ≤ L)
    (h₂ : (2*R)*n ≤ m) : R*fibonacciCharge n m L ≤ binaryCharge n m L := by
  have a := Nat.mul_le_mul_right m h₁
  have b := Nat.mul_le_mul_right L h₂
  have ba : (2*R)*m ≤ m*L := by rwa [Nat.mul_comm L m] at a
  unfold fibonacciCharge binaryCharge
  rw [Nat.mul_add,Nat.add_mul,← Nat.mul_assoc]
  rw [Nat.mul_assoc 2 R m] at ba
  rw [Nat.mul_assoc 2 R n, Nat.mul_assoc 2 (R*n) L] at b
  omega

/-- Exercise 23.2-5. A scan of W+1 buckets per extraction and one record
per edge update gives linear work for fixed W. Restart the scan at zero:
new priorities may be lower than the most recently extracted priority. -/
def bucketQueueCharge (W extracts updates : ℕ) := (W+1)*extracts + updates

theorem bucket_queue_bound (W v e extracts updates : ℕ)
    (a : extracts ≤ v) (b : updates ≤ e) :
    bucketQueueCharge W extracts updates ≤ (W+1)*v+e :=
  Nat.add_le_add (Nat.mul_le_mul_left (W+1) a) b

/-- Exercise 23.2-6, bucket placement lemma. For two independent uniformly
distributed bucket indices there are exactly B colliding outcomes among
the B² equally likely pairs. Thus B proportional to the edge count makes
the expected number of within-bucket pairs linear. The statement concerns
the sort, separately from the MST scan's union-find charges. -/
theorem collision_count (B : ℕ) :
    ((Finset.univ : Finset (Fin B × Fin B)).filter fun p => p.1 = p.2).card = B := by
  let diag : Fin B → Fin B × Fin B := fun i => (i,i)
  have eq :
      ((Finset.univ : Finset (Fin B × Fin B)).filter fun p => p.1 = p.2) =
        Finset.univ.image diag := by
    ext p
    obtain ⟨x,y⟩ := p
    constructor
    · intro h
      have ex : x=y := (Finset.mem_filter.mp h).2
      subst y
      exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩
    · intro h
      obtain ⟨i,_,h⟩ := Finset.mem_image.mp h
      have hx : i=x := congrArg Prod.fst h
      have hy : i=y := congrArg Prod.snd h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx.symm.trans hy⟩
  rw [eq,Finset.card_image_of_injective]
  · simp
  · intro a b h
    exact congrArg Prod.fst h

end CLRS.SpanningTrees
