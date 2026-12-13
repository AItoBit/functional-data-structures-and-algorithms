import Heap.Dary

namespace CLRS.Heap.Dary

variable {α : Type*} [LinearOrder α]

/-- Consider the parent and then the first k of its child positions.
Positions outside the active array are skipped. -/
def largest (d n i : ℕ) (A : ℕ → α) : ℕ → ℕ
  | 0 => i
  | k+1 =>
    let j := child d i k
    let best := largest d n i A k
    if j < n ∧ A best < A j then j else best

theorem largest_spec {d n i k : ℕ} (hk : k ≤ d) (A : ℕ → α) :
    let best := largest d n i A k
    (best = i ∨ (∃ j < k, best = child d i j ∧ best < n)) ∧
    A i ≤ A best ∧ ∀ j < k, child d i j < n → A (child d i j) ≤ A best := by
  induction k with
  | zero => simp [largest]
  | succ k ih =>
    obtain ⟨hl,ha,hb⟩ := ih (by omega)
    simp only [largest]
    split
    · next hs =>
      refine ⟨Or.inr ⟨k,by omega,rfl,hs.1⟩,ha.trans hs.2.le,?_⟩
      intro j hj hjn
      rcases (show j < k ∨ j = k by omega) with h|rfl
      · exact (hb j h hjn).trans hs.2.le
      · exact le_rfl
    · next hs =>
      refine ⟨hl.imp_right (fun ⟨j,h,e,hn⟩ => ⟨j,by omega,e,hn⟩),ha,?_⟩
      intro j hj hjn
      rcases (show j < k ∨ j = k by omega) with h|rfl
      · exact hb j h hjn
      · exact le_of_not_gt fun h => hs ⟨hjn,h⟩

/-- All edge inequalities except those leaving i hold. The incoming parent
already dominates all of i's children. -/
def DownReady (d n i : ℕ) (A : ℕ → α) : Prop :=
  (∀ j, 0 < j → j < n → parent d j ≠ i → A j ≤ A (parent d j)) ∧
  (∀ j, 0 < j → j < n → parent d j = i → 0 < i → A j ≤ A (parent d i))

theorem best_spec {d n i : ℕ} (hd : 0 < d) (A : ℕ → α) :
    let j := largest d n i A d
    (j = i ∨ (i < j ∧ j < n ∧ parent d j = i)) ∧
    A i ≤ A j ∧ ∀ k, 0 < k → k < n → parent d k = i → A k ≤ A j := by
  obtain ⟨hl,ha,hb⟩ := largest_spec (d:=d) (n:=n) (i:=i) le_rfl A
  refine ⟨hl.imp_right ?_,ha,?_⟩
  · intro ⟨k,hk,e,hn⟩
    rw [e] at hn ⊢
    refine ⟨?_,hn,parent_child hk⟩
    unfold child
    have := Nat.le_mul_of_pos_left i hd
    omega
  · intro k hk hkn he
    have e : child d i ((k-1)%d) = k := he ▸ child_parent hd hk
    simpa only [e] using hb ((k-1)%d) (Nat.mod_lt _ hd) (by rw [e]; exact hkn)

theorem down_step {d n i j : ℕ} {A : ℕ → α}
    (hi : i < j) (hj : j < n) (hp : parent d j = i)
    (hr : DownReady d n i A) (ha : A i ≤ A j)
    (hb : ∀ k, 0 < k → k < n → parent d k = i → A k ≤ A j) :
    DownReady d n j (swap A i j) := by
  have hj0 : 0 < j := by omega
  constructor
  · intro k hk hkn hkp
    by_cases hki : k = i
    · subst k
      have hh := parent_lt (d:=d) hk
      rw [swap_other A hh.ne (hh.trans hi).ne]
      simpa [swap] using hr.2 j hj0 hj hp hk
    by_cases hkj : k = j
    · subst k
      rw [hp]
      simpa [swap,hi.ne'] using ha
    rw [swap_other A hki hkj]
    by_cases hpi : parent d k = i
    · rw [hpi]; simpa [swap] using hb k hk hkn hpi
    rw [swap_other A hpi hkp]
    exact hr.1 k hk hkn hpi
  · intro k hk hkn he _
    have hl := parent_lt (d:=d) hk
    have hki : k ≠ i := by omega
    have hkj : k ≠ j := by omega
    rw [hp,swap_other A hki hkj]
    have h := hr.1 k hk hkn (by omega)
    simpa [swap,he] using h

def down (d n i : ℕ) (A : ℕ → α) : (ℕ → α) × ℕ :=
  let j := largest d n i A d
  if h : i < j ∧ j < n then
    let r := down d n j (swap A i j)
    (r.1,r.2+1)
  else (A,0)
termination_by n-i
decreasing_by omega

theorem down_correct {d n i : ℕ} {A : ℕ → α} (hd : 0 < d)
    (hr : DownReady d n i A) : IsHeap d n (down d n i A).1 := by
  induction h : n-i using Nat.strong_induction_on generalizing i A with
  | h m ih =>
    obtain ⟨hl,ha,hb⟩ := best_spec (n:=n) (i:=i) hd A
    rw [down]
    split
    · rename_i ht
      rcases hl with e|⟨a,b,c⟩
      · exfalso; exact (lt_irrefl i) (show i < i by simpa only [e] using ht.1)
      · exact ih _ (by omega) (down_step a b c hr ha hb) rfl
    · rename_i ht
      have e : largest d n i A d = i := hl.resolve_right fun ⟨a,b,_⟩ => ht ⟨a,b⟩
      intro k hk hkn
      by_cases hk' : parent d k = i
      · rw [hk',← e]; exact hb k hk hkn hk'
      · exact hr.1 k hk hkn hk'

def extract (d n : ℕ) (A : ℕ → α) : Option (α × (ℕ → α) × ℕ) :=
  if n = 0 then none
  else
    let r := down d (n-1) 0 (Function.update A 0 (A (n-1)))
    some (A 0,r.1,r.2)

theorem extract_correct {d n : ℕ} {A : ℕ → α} (hd : 0 < d) (hn : 0 < n)
    (h : IsHeap d n A) :
    ∃ B t, extract d n A = some (A 0,B,t) ∧ IsHeap d (n-1) B := by
  let r := down d (n-1) 0 (Function.update A 0 (A (n-1)))
  refine ⟨r.1,r.2,by simp [extract,hn.ne',r],?_⟩
  apply down_correct hd
  refine ⟨?_,by omega⟩
  intro j hj hjn hp
  simpa [Function.update_of_ne hj.ne', Function.update_of_ne hp] using h j hj (by omega)

theorem root_max {d n : ℕ} {A : ℕ → α} (h : IsHeap d n A) :
    ∀ i < n, A i ≤ A 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hin
    by_cases hi : 0 < i
    · exact (h i hi hin).trans (ih _ (parent_lt hi) ((parent_lt hi).trans hin))
    · obtain rfl : i = 0 := by omega
      exact le_rfl

theorem depth_mono {d : ℕ} (hd : 0 < d) {i j : ℕ} (h : i ≤ j) :
    depth d i ≤ depth d j :=
  (depth_ge_iff hd _ _).mpr (((depth_ge_iff hd _ _).mp le_rfl).trans h)

theorem down_bound {d n i : ℕ} (hd : 0 < d) (hi : i < n) (A : ℕ → α) :
    (down d n i A).2 + depth d i ≤ depth d (n-1) := by
  induction h : n-i using Nat.strong_induction_on generalizing i A with
  | h m ih =>
    rw [down]
    split
    · rename_i ht
      obtain ⟨hl,_,_⟩ := best_spec (n:=n) (i:=i) hd A
      let j := largest d n i A d
      change i < j ∧ j < n at ht
      have hp : parent d j = i := by
        rcases hl with e|⟨a,b,c⟩
        · exfalso; exact (lt_irrefl i) (show i < i by simpa only [j,e] using ht.1)
        · exact c
      have hh : depth d j = 1 + depth d i := by
        rw [depth,dif_pos (show 0 < j by omega),hp]
      have hrec := ih (n-j) (by omega) ht.2 (swap A i j) rfl
      change (down d n j (swap A i j)).2+1+depth d i ≤ _
      omega
    · simpa using depth_mono hd (i:=i) (j:=n-1) (by omega)

theorem extract_depth {d n : ℕ} {A : ℕ → α} (hd : 0 < d)
    {x : α} {B : ℕ → α} {t : ℕ} (h : extract d n A = some (x,B,t)) :
    t ≤ depth d (n-1) := by
  unfold extract at h
  split at h
  · contradiction
  · obtain rfl : (down d (n-1) 0 (Function.update A 0 (A (n-1)))).2 = t :=
      (Prod.mk.inj (Prod.mk.inj (Option.some.inj h)).2).2
    by_cases hn : 1 < n
    · have h := down_bound hd (i:=0) (n:=n-1) (by omega) (Function.update A 0 (A (n-1)))
      exact (Nat.le_add_right _ _).trans (h.trans (depth_mono hd (by omega)))
    · have hn' : n-1 = 0 := by omega
      simp only [hn']
      rw [down]
      simp

/-- Each visited node scans at most d child slots, including the final
node where no downward swap is needed. -/
theorem extract_scans {d n : ℕ} {A : ℕ → α} (hd : 1 < d)
    {x : α} {B : ℕ → α} {t : ℕ} (h : extract d n A = some (x,B,t)) :
    d * (t+1) ≤ d * (Nat.log d ((d-1)*(n-1)+1)+1) := by
  rw [← depth_log hd]
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (extract_depth (by omega) h))

end CLRS.Heap.Dary
