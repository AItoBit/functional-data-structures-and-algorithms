import Quick.Core

namespace CLRS.Quick.Core
variable {α : Type*} [LinearOrder α]

/-- Swap a sampled position into the pivot slot, then use the same partition. -/
def randomPartition (p r : ℕ) (A : Arr α) (i : Fin (r+1-p)) :=
  partition p r (swap A (p+i.val) r)

theorem randomPartition_spec (p r : ℕ) (A : Arr α) (h : p ≤ r) (i : Fin (r+1-p)) :
    let z := randomPartition p r A i
    Parted p z.1 r z.2 ∧ z.2 z.1 = A (p+i.val) ∧ Permutes p r A z.2 := by
  let B := swap A (p+i.val) r
  have v := i.isLt
  obtain ⟨a,b,c⟩ := partition_spec p r B h
  exact ⟨a,by simpa [B] using b,(swap_perm A (by omega) (by omega) h le_rfl).trans c⟩

/-- A strategy supplies the choice for each encountered subarray. The
number of partition calls and key comparisons is recorded with the result. -/
abbrev Strategy := (p r : ℕ) → Arr α → ℕ

def select (choose : Strategy (α:=α)) (p r : ℕ) (A : Arr α) (h : p ≤ r) : Fin (r+1-p) :=
  ⟨choose p r A % (r+1-p),Nat.mod_lt _ (by omega)⟩

def SortedOn (p r : ℕ) (A : Arr α) : Prop :=
  ∀ i j, p ≤ i → i ≤ j → j ≤ r → A i ≤ A j

def quick (choose : Strategy (α:=α)) (p r : ℕ) (A : Arr α) : Arr α × ℕ × ℕ :=
  if h : 0 < p ∧ p < r then
    let z := randomPartition p r A (select choose p r A h.2.le)
    have _hz := (randomPartition_spec p r A h.2.le (select choose p r A h.2.le)).1
    let left := quick choose p (z.1-1) z.2
    let right := quick choose (z.1+1) r left.1
    (right.1, 1 + left.2.1 + right.2.1, r-p + left.2.2 + right.2.2)
  else (A,0,0)
termination_by r+1-p
decreasing_by
  all_goals have := _hz.1; have := _hz.2.1; omega

def lastPivot : Strategy (α:=α) := fun p r _ => r-p

omit [LinearOrder α] in
theorem select_last (p r : ℕ) (A : Arr α) (h : p ≤ r) :
    p + (select lastPivot p r A h).val = r := by
  simp [select,lastPivot,Nat.mod_eq_of_lt (show r-p < r+1-p by omega)]
  omega

theorem randomPartition_last (p r : ℕ) (A : Arr α) (h : p ≤ r) :
    randomPartition p r A (select lastPivot p r A h) = partition p r A := by
  unfold randomPartition
  rw [select_last _ _ _ h]
  congr 1
  funext k
  simp [swap]

def quicksort (p r : ℕ) (A : Arr α) := quick lastPivot p r A

theorem combine {p q r : ℕ} {P L R : Arr α} (hp : 0 < p)
    (h : Parted p q r P)
    (l : Permutes p (q-1) P L) (rr : Permutes (q+1) r L R)
    (sl : SortedOn p (q-1) L) (sr : SortedOn (q+1) r R) :
    SortedOn p r R := by
  obtain ⟨pq,qr,lo,hi⟩ := h
  have pivot : R q = P q :=
    (rr.fixed (Or.inl (by omega))).trans (l.fixed (Or.inr (by omega)))
  have left (i : ℕ) (ip : p ≤ i) (iq : i < q) : R i ≤ P q := by
    obtain ⟨t,pt,tq,eq⟩ := l.image ip (by omega : i ≤ q-1)
    rw [rr.fixed (Or.inl (by omega) : i < q+1 ∨ r < i), eq]
    exact lo t pt (by omega)
  have right (i : ℕ) (iq : q < i) (ir : i ≤ r) : P q ≤ R i := by
    obtain ⟨t,tq,tr,eq⟩ := rr.image (by omega : q+1 ≤ i) ir
    rw [eq,l.fixed (Or.inr (by omega) : t < p ∨ q-1 < t)]
    exact (hi t (by omega) tr).le
  intro i j ip ij jr
  rcases lt_trichotomy j q with h|h|h
  · rw [rr.fixed (Or.inl (by omega) : i < q+1 ∨ r < i),
        rr.fixed (Or.inl (by omega) : j < q+1 ∨ r < j)]
    exact sl i j ip ij (by omega)
  · subst j
    rw [pivot]
    rcases ij.eq_or_lt with e|e
    · rw [e,pivot]
    · exact left i ip e
  · rcases lt_trichotomy i q with ii|ii|ii
    · exact (left i ip ii).trans (right j h jr)
    · rw [ii,pivot]; exact right j h jr
    · exact sr i j (by omega) ij jr

theorem quick_correct (choose : Strategy (α:=α)) (p r : ℕ) (A : Arr α) (hp : 0 < p) :
    Permutes p r A (quick choose p r A).1 ∧ SortedOn p r (quick choose p r A).1 := by
  rw [quick]
  split
  · rename_i h
    let z := randomPartition p r A (select choose p r A h.2.le)
    obtain ⟨hz,_,perm⟩ := randomPartition_spec p r A h.2.le (select choose p r A h.2.le)
    change Parted p z.1 r z.2 at hz
    have pb := hz.1
    have br := hz.2.1
    have pb' := pb
    have br' := br
    dsimp [z] at pb' br'
    obtain ⟨lp,ls⟩ := quick_correct choose p (z.1-1) z.2 hp
    obtain ⟨rp,rs⟩ := quick_correct choose (z.1+1) r (quick choose p (z.1-1) z.2).1 (by omega)
    exact ⟨perm.trans ((lp.mono le_rfl (by omega)).trans (rp.mono (by omega) le_rfl)),
      combine hp hz lp rp ls rs⟩
  · refine ⟨Permutes.refl _ _ _,?_⟩
    intro i j pi ij jr
    have : p = r := by omega
    have : i = j := by omega
    rw [this]
termination_by r+1-p
decreasing_by all_goals dsimp [z] at *; omega

end CLRS.Quick.Core
