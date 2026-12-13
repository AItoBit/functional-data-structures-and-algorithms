import GettingStarted.Search
import GettingStarted.Merge
import Mathlib.Data.Nat.Log

namespace CLRS.Amortized.BinaryBins

open CLRS.GettingStarted

abbrev Bins (α : Type*) := List (Option (Array α))

def elements : Bins α → List α
  | [] => []
  | none :: xs => elements xs
  | some a :: xs => a.toList ++ elements xs

def Sized : ℕ → Bins α → Prop
  | _, [] => True
  | i, none :: xs => Sized (i+1) xs
  | i, some a :: xs => a.size = 2^i ∧ Sized (i+1) xs

def Sorted [LE α] : Bins α → Prop
  | [] => True
  | none :: xs => Sorted xs
  | some a :: xs => a.toList.Pairwise (· ≤ ·) ∧ Sorted xs

def FullTail (xs : Bins α) := xs.getLast? ≠ some none

def combine [LinearOrder α] (a b : Array α) : Array α :=
  (merge a.toList b.toList).toArray

@[simp] theorem combine_size [LinearOrder α] (a b : Array α) : (combine a b).size = a.size+b.size := by
  simp [combine]

theorem adjacency [LinearOrder α] {a : Array α} (ha : a.toList.Pairwise (· ≤ ·)) :
    ArraySorted a := by
  intro i j hi hj ij
  rcases Nat.eq_or_lt_of_le ij with rfl | lt
  · exact le_rfl
  · simpa using List.pairwise_iff_getElem.mp ha i j (by simpa) (by simpa) lt

def carry [LinearOrder α] (a : Array α) : Bins α → Bins α × ℕ
  | [] => ([some a],0)
  | none :: xs => (some a :: xs,0)
  | some b :: xs =>
    let (t,w) := carry (combine a b) xs
    (none :: t,a.size+b.size+w)

def insert [LinearOrder α] (x : α) (xs : Bins α) := carry #[x] xs

theorem carry_perm [LinearOrder α] (a : Array α) (xs : Bins α) :
    (elements (carry a xs).1).Perm (a.toList ++ elements xs) := by
  induction xs generalizing a with
  | nil => simp [carry,elements]
  | cons b xs ih =>
    cases b with
    | none => exact List.Perm.refl _
    | some b =>
      simp only [carry,elements]
      exact (ih (combine a b)).trans (by
        simpa [combine,List.append_assoc] using (merge_perm a.toList b.toList).append_right (elements xs))

theorem carry_sized [LinearOrder α] (i : ℕ) (a : Array α) (xs : Bins α) (ha : a.size = 2^i)
    (hx : Sized i xs) : Sized i (carry a xs).1 := by
  induction xs generalizing i a with
  | nil => exact ⟨ha,trivial⟩
  | cons b xs ih =>
    cases b with
    | none => exact ⟨ha,hx⟩
    | some b =>
      exact ih (i+1) (combine a b) (by rw [combine_size,ha,hx.1,pow_succ]; omega) hx.2

theorem carry_sorted [LinearOrder α] (a : Array α) (xs : Bins α) (ha : a.toList.Pairwise (· ≤ ·))
    (hx : Sorted xs) : Sorted (carry a xs).1 := by
  induction xs generalizing a with
  | nil => exact ⟨ha,trivial⟩
  | cons b xs ih =>
    cases b with
    | none => exact ⟨ha,hx⟩
    | some b =>
      exact ih (combine a b) (by simpa [combine] using merge_sorted ha hx.1) hx.2

theorem carry_nonempty [LinearOrder α] (a : Array α) (xs : Bins α) :
    (carry a xs).1 ≠ [] := by
  cases xs with
  | nil => simp [carry]
  | cons b xs => cases b <;> simp [carry]

theorem carry_tail [LinearOrder α] (a : Array α) (xs : Bins α) (h : FullTail xs) :
    FullTail (carry a xs).1 := by
  induction xs generalizing a with
  | nil => simp [FullTail,carry]
  | cons b xs ih =>
    cases b with
    | none =>
      cases xs with
      | nil => simp [FullTail,carry]
      | cons c xs => simpa [FullTail,carry] using h
    | some b =>
      have ht : FullTail xs := by cases xs <;> simp_all [FullTail]
      have he := carry_nonempty (combine a b) xs
      unfold FullTail at *
      have eq : ∀ l : Bins α, l ≠ [] → (none::l).getLast? = l.getLast? := by
        intro l he
        cases l <;> simp_all
      simpa [carry,eq _ he] using ih (combine a b) ht

theorem top_size (i : ℕ) (xs : Bins α) (h : Sized i xs) (c : FullTail xs) (ne : xs ≠ []) :
    2^(i + (xs.length-1)) ≤ (elements xs).length := by
  induction xs generalizing i with
  | nil => simp at ne
  | cons b xs ih =>
    cases xs with
    | nil =>
      cases b with
      | none => simp [FullTail] at c
      | some a => simp [elements,h.1]
    | cons o xs =>
      have hh : Sized (i+1) (o::xs) := by cases b <;> first | exact h | exact h.2
      have hc : FullTail (o::xs) := by simpa [FullTail] using c
      have u := ih (i+1) hh hc (by simp)
      have e : i + ((b :: o :: xs).length - 1) = i+1+((o::xs).length-1) := by simp; omega
      rw [e]
      cases b with
      | none => exact u
      | some a => simpa [elements] using Nat.le_trans u (Nat.le_add_left _ a.toList.length)

theorem width_bound (xs : Bins α) (h : Sized 0 xs) (c : FullTail xs) :
    xs.length ≤ Nat.log 2 (elements xs).length + 1 := by
  by_cases e : xs = []
  · subst xs; simp
  · have H := Nat.le_log_of_pow_le (by decide : 1 < 2) (top_size 0 xs h c e)
    omega

theorem carry_work [LinearOrder α] (i : ℕ) (a : Array α) (xs : Bins α)
    (ha : a.size = 2^i) (hx : Sized i xs) :
    (carry a xs).2 ≤ 2*(elements xs).length := by
  induction xs generalizing i a with
  | nil => simp [carry]
  | cons b xs ih =>
    cases b with
    | none => simp [carry]
    | some b =>
      have u := ih (i+1) (combine a b) (by rw [combine_size,ha,hx.1,pow_succ]; omega) hx.2
      simp only [carry,elements,List.length_append,Array.length_toList]
      rw [← hx.1] at ha
      omega

/-- Credit at each full level pays for future copying before the carry reaches
the highest level allowed in the chosen operation horizon. -/
def credit : ℕ → Bins α → ℕ
  | _, [] => 0
  | k, none::xs => credit (k-1) xs
  | k, some a::xs => k*a.size + credit (k-1) xs

theorem carry_credit [LinearOrder α] (i k : ℕ) (a : Array α) (xs : Bins α)
    (ha : a.size = 2^i) (hx : Sized i xs) (room : xs.length < k) :
    (carry a xs).2 + credit k (carry a xs).1 = credit k xs+k*a.size := by
  induction xs generalizing i k a with
  | nil => simp [carry,credit]
  | cons b xs ih =>
    cases b with
    | none => simp [carry,credit,Nat.add_comm]
    | some b =>
      have e := ih (i+1) (k-1) (combine a b)
        (by rw [combine_size,ha,hx.1,pow_succ]; omega) hx.2 (by simp at room; omega)
      have hlen : a.size = b.size := ha.trans hx.1.symm
      have hk : (k-1)+1 = k := by simp at room; omega
      have hm (x : ℕ) : (k-1)*x+x = k*x := by
        calc
          _ = ((k-1)+1)*x := by rw [Nat.add_mul,Nat.one_mul]
          _ = _ := congrArg (· * x) hk
      simp only [combine_size,Nat.mul_add] at e
      have A := hm a.size
      have B := hm b.size
      simp only [carry,credit]
      omega

def search [LinearOrder α] (key : α) : Bins α → Bool × ℕ
  | [] => (false,0)
  | none :: xs => let (hit,w) := search key xs; (hit,w+1)
  | some a :: xs =>
    let tr := binarySearchRange a key 0 a.size
    if tr.index.isSome then (true,tr.probes+1)
    else let (hit,w) := search key xs; (hit,w+tr.probes+1)

theorem search_correct [LinearOrder α] (key : α) (xs : Bins α) (h : Sorted xs) :
    (search key xs).1 = true ↔ key ∈ elements xs := by
  induction xs with
  | nil => simp [search,elements]
  | cons a xs ih =>
    cases a with
    | none => simpa [search,elements] using ih h
    | some a =>
      have hit : (binarySearchRange a key 0 a.size).index.isSome ↔ key ∈ a := by
        rw [binarySearchRange_hit_iff a key (adjacency h.1) 0 a.size (by simp)]
        constructor
        · rintro ⟨i,_,_,found⟩
          exact Array.mem_iff_getElem?.mpr ⟨i,found⟩
        · rintro key_mem
          obtain ⟨i,found⟩ := Array.mem_iff_getElem?.mp key_mem
          exact ⟨i,Nat.zero_le _, by simpa using (Array.getElem?_eq_some_iff.mp found).1,found⟩
      simp only [search,elements,List.mem_append]
      split
      · rename_i he
        simp [hit.mp he]
      · rename_i he
        have hn : key ∉ a := fun e => he (hit.mpr e)
        simp [hn,ih h.2]

theorem search_bound [LinearOrder α] (key : α) (i : ℕ) (xs : Bins α)
    (h : Sized i xs) (hs : Sorted xs) :
    (search key xs).2 ≤ xs.length * (i+xs.length+1) := by
  induction xs generalizing i with
  | nil => simp [search]
  | cons a xs ih =>
    cases a with
    | none =>
      have w := ih (i+1) h hs
      simp only [search,List.length_cons]
      rw [Nat.succ_mul, show i + (xs.length+1) + 1 = i+1+xs.length+1 by omega]
      omega
    | some a =>
      have w := ih (i+1) h.2 hs.2
      have p := binarySearchRange_probes a key (adjacency hs.1) 0 a.size (by simp)
      have positive : (0:ℕ) < 2^i := Nat.pow_pos (by decide)
      have bp : binaryProbeBound a.size = i+1 := by
        simp [binaryProbeBound,h.1,Nat.log2_eq_log_two,Nat.log_pow,positive.ne']
      rw [bp] at p
      simp only [search,List.length_cons]
      rw [Nat.succ_mul, show i + (xs.length+1) + 1 = i+1+xs.length+1 by omega]
      split <;> dsimp only <;> omega

theorem search_log_squared [LinearOrder α] (key : α) (xs : Bins α)
    (h : Sized 0 xs) (hs : Sorted xs) (hc : FullTail xs) :
    (search key xs).2 ≤ (Nat.log 2 (elements xs).length + 1) *
      (Nat.log 2 (elements xs).length + 2) := by
  have B := search_bound key 0 xs h hs
  have W := width_bound xs h hc
  simp only [Nat.zero_add] at B
  exact Nat.le_trans B (Nat.mul_le_mul W (by omega))

theorem insert_perm [LinearOrder α] (x : α) (xs : Bins α) :
    (elements (insert x xs).1).Perm (x :: elements xs) := by
  simpa [insert] using carry_perm (#[x]) xs

theorem insert_size [LinearOrder α] (x : α) (xs : Bins α) :
    (elements (insert x xs).1).length = (elements xs).length+1 := by
  exact (insert_perm x xs).length_eq

def build [LinearOrder α] (bins : Bins α) : List α → Bins α × ℕ
  | [] => (bins,0)
  | x :: xs =>
    let (b,c) := insert x bins
    let (out,w) := build b xs
    (out,1+c+w)

theorem build_work [LinearOrder α] (bins : Bins α) (xs : List α) (k : ℕ)
    (hs : Sized 0 bins) (hc : FullTail bins)
    (horizon : Nat.log 2 ((elements bins).length+xs.length)+1 < k) :
    (build bins xs).2 + credit k (build bins xs).1 ≤ credit k bins + xs.length*(k+1) := by
  induction xs generalizing bins with
  | nil => simp [build]
  | cons x xs ih =>
    have H := Nat.log_mono_right (b:=2) (Nat.le_add_right (elements bins).length (x::xs).length)
    have room := width_bound bins hs hc
    have charge := carry_credit 0 k (#[x]) bins (by simp) hs (by omega)
    have sh := carry_sized 0 (#[x]) bins (by simp) hs
    have ch := carry_tail (#[x]) bins hc
    have nh : Nat.log 2 ((elements (insert x bins).1).length + xs.length) + 1 < k := by
      rw [insert_size]
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using horizon
    have z := ih (insert x bins).1 sh ch nh
    change (insert x bins).2 + credit k (insert x bins).1 = credit k bins + k*1 at charge
    simp only [build,List.length_cons,Nat.succ_mul,Nat.mul_one] at *
    omega

theorem build_initial [LinearOrder α] (xs : List α) :
    (build [] xs).2 ≤ xs.length * (Nat.log 2 xs.length + 3) := by
  have u := build_work ([] : Bins α) xs (Nat.log 2 xs.length + 2) trivial (by simp [FullTail])
    (by simp [elements])
  simp [credit,Nat.add_assoc] at u
  exact Nat.le_trans (Nat.le_add_right ..) u

def fullBins (x : α) (i : ℕ) : ℕ → Bins α
  | 0 => []
  | k+1 => some (Array.replicate (2^i) x) :: fullBins x (i+1) k

theorem fullBin_work [LinearOrder α] (x : α) (i k : ℕ) (a : Array α) (h : a.size = 2^i) :
    (carry a (fullBins x i k)).2 = 2*(elements (fullBins x i k)).length := by
  induction k generalizing i a with
  | zero => rfl
  | succ k ih =>
    have e : (combine a (Array.replicate (2^i) x)).size = 2^(i+1) := by
      simp [h,pow_succ]
      omega
    simp [fullBins,carry,elements,ih _ _ e,h]
    omega

/-- Deletion can be implemented by retaining all other items and building
a fresh canonical table. This simple rebuilding variant gives an explicit
logarithmic factor in the worst-case deletion work. -/
def delete [LinearOrder α] (x : α) (bins : Bins α) := build [] ((elements bins).erase x)

theorem build_elements [LinearOrder α] (bins : Bins α) (xs : List α) :
    (elements (build bins xs).1).Perm (xs ++ elements bins) := by
  induction xs generalizing bins with
  | nil => simp [build]
  | cons x xs ih =>
    simp only [build]
    exact (ih (insert x bins).1).trans
      (((insert_perm x bins).append_left xs).trans
        (by exact List.perm_middle))

theorem build_invariants [LinearOrder α] (bins : Bins α) (xs : List α)
    (hs : Sized 0 bins) (ht : FullTail bins) (ho : Sorted bins) :
    Sized 0 (build bins xs).1 ∧ FullTail (build bins xs).1 ∧ Sorted (build bins xs).1 := by
  induction xs generalizing bins with
  | nil => exact ⟨hs,ht,ho⟩
  | cons x xs ih =>
      exact ih (insert x bins).1
        (carry_sized 0 #[x] bins (by simp) hs)
        (carry_tail #[x] bins ht)
        (carry_sorted #[x] bins (by simp) ho)

theorem delete_invariants [LinearOrder α] (x : α) (bins : Bins α) :
    Sized 0 (delete x bins).1 ∧ FullTail (delete x bins).1 ∧ Sorted (delete x bins).1 :=
  build_invariants [] _ trivial (by simp [FullTail]) trivial

theorem delete_elements [LinearOrder α] (x : α) (bins : Bins α) :
    (elements (delete x bins).1).Perm ((elements bins).erase x) := by
  simpa [delete,elements] using build_elements [] ((elements bins).erase x)

theorem delete_work [LinearOrder α] (x : α) (bins : Bins α) :
    (delete x bins).2 ≤ (elements bins).length * (Nat.log 2 (elements bins).length + 3) := by
  have h : ((elements bins).erase x).length ≤ (elements bins).length := List.erase_sublist.length_le
  exact Nat.le_trans (build_initial ((elements bins).erase x))
    (Nat.mul_le_mul h (Nat.add_le_add_right (Nat.log_mono_right (b:=2) h) 3))

end CLRS.Amortized.BinaryBins
