import Quick.HoareSort

namespace CLRS.Quick.Hoare

variable {α : Type*} [LinearOrder α]

/-- Every position passed to the sentinel test during a right scan. -/
def rightReads (A : ℕ → α) (x : α) (l j : ℕ) : List ℕ :=
  j :: (if h : j > l ∧ x < A j then rightReads A x l (j-1) else [])
termination_by j
decreasing_by omega

def leftReads (A : ℕ → α) (x : α) (i r : ℕ) : List ℕ :=
  i :: (if h : i < r ∧ A i < x then leftReads A x (i+1) r else [])
termination_by r-i
decreasing_by omega

theorem right_reads_safe (A : ℕ → α) (x : α) (l j : ℕ) (h : l ≤ j) :
    ∀ k ∈ rightReads A x l j, l ≤ k ∧ k ≤ j := by
  intro k hk
  rw [rightReads,List.mem_cons] at hk
  rcases hk with rfl|hk
  · exact ⟨h,le_rfl⟩
  · split at hk
    · rename_i e
      have ⟨a,b⟩ := right_reads_safe A x l (j-1) (by omega) k hk
      exact ⟨a,by omega⟩
    · simp at hk
termination_by j
decreasing_by omega

theorem left_reads_safe (A : ℕ → α) (x : α) (i r : ℕ) (h : i ≤ r) :
    ∀ k ∈ leftReads A x i r, i ≤ k ∧ k ≤ r := by
  intro k hk
  rw [leftReads,List.mem_cons] at hk
  rcases hk with rfl|hk
  · exact ⟨le_rfl,h⟩
  · split at hk
    · rename_i e
      have ⟨a,b⟩ := left_reads_safe A x (i+1) r (by omega) k hk
      exact ⟨by omega,b⟩
    · simp at hk
termination_by r-i
decreasing_by omega

def reads (A : ℕ → α) (x : α) (p r i j : ℕ) : List ℕ :=
  let u := left A x i r
  let v := right A x p j
  rightReads A x p j ++ leftReads A x i r ++
    (if h : u < v ∧ i ≤ u ∧ v ≤ j then reads (swap A u v) x p r (u+1) (v-1)
     else [])
termination_by j
decreasing_by omega

theorem reads_safe (A : ℕ → α) (x : α) (p r i j : ℕ)
    (a : p ≤ i) (b : i ≤ r) (c : p ≤ j) (d : j ≤ r) :
    ∀ k ∈ reads A x p r i j, p ≤ k ∧ k ≤ r := by
  intro k hk
  rw [reads,List.mem_append,List.mem_append] at hk
  rcases hk with (hk|hk)|hk
  · have ⟨a,b⟩ := right_reads_safe A x p j c k hk
    exact ⟨a,b.trans d⟩
  · have ⟨a',b'⟩ := left_reads_safe A x i r b k hk
    exact ⟨a.trans a',b'⟩
  · split at hk
    · rename_i e
      exact reads_safe _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) k hk
    · simp at hk
termination_by j
decreasing_by omega

theorem partition_safe (A : ℕ → α) (p r : ℕ) (h : p ≤ r) :
    ∀ k ∈ reads A (A p) p r p r, p ≤ k ∧ k ≤ r :=
  reads_safe A (A p) p r p r le_rfl h h le_rfl

end CLRS.Quick.Hoare
