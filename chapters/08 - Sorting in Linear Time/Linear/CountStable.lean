import Linear.CountBinary
import Mathlib.Data.List.OfFn

/-! # Stable in-place binary sorting by adjacent shifts -/
namespace CLRS.Linear.Count
variable {α : Type*}

def pull (i j : ℕ) (A : ℕ → α) : ℕ → α :=
  if i < j then pull i (j-1) (exchange A (j-1) j) else A
termination_by j
decreasing_by omega

theorem pull_read (i j : ℕ) (A : ℕ → α) (h : i ≤ j) (q : ℕ) :
    pull i j A q = if q = i then A j else if i < q ∧ q ≤ j then A (q-1) else A q := by
  induction j generalizing A with
  | zero =>
    have : i = 0 := by omega
    subst i
    rw [pull]
    by_cases qz : q = 0 <;> simp [qz]
  | succ j ih =>
    by_cases hj : i ≤ j
    · rw [pull,if_pos (by omega : i < j+1)]
      simp only [Nat.add_sub_cancel]
      rw [ih _ hj]
      by_cases e : q = i
      · simp [e]
      · simp only [e,if_false]
        by_cases f : i < q ∧ q ≤ j
        · rw [if_pos f,if_pos (by omega : i < q ∧ q ≤ j+1),
            exchange_other (i:=j) (j:=j+1) _ (by omega) (by omega)]
        · rw [if_neg f]
          by_cases g : i < q ∧ q ≤ j+1
          · have qj : q = j+1 := by omega
            simp [qj,show i < j+1 by omega]
          · rw [if_neg g,exchange_other (i:=j) (j:=j+1) _ (by omega) (by omega)]
    · have eq : i = j+1 := by omega
      subst i
      rw [pull, if_neg (by omega : ¬ j+1 < j+1), if_neg (by omega : ¬ (j+1 < q ∧ q ≤ j+1))]; try simp
      split <;> simp_all

def entries (A : ℕ → α) (n : ℕ) := List.ofFn fun i : Fin n => A i.val

@[simp] theorem entries_length (A : ℕ → α) (n : ℕ) : (entries A n).length = n := by simp [entries]
@[simp] theorem entries_read (A : ℕ → α) {n i : ℕ} (h : i < (entries A n).length) :
    (entries A n)[i] = A i := by simp [entries]
theorem entries_succ (A : ℕ → α) (n : ℕ) : entries A (n+1) = entries A n ++ [A n] := by
  unfold entries
  rw [List.ofFn_succ']
  simp [List.concat_eq_append]

theorem pull_entries (A : ℕ → α) {i j : ℕ} (h : i ≤ j) :
    entries (pull i j A) (j+1) = (entries A j).take i ++ A j :: (entries A j).drop i := by
  have ht : ((entries A j).take i).length = i := List.length_take_of_le (by simpa)
  apply List.ext_getElem
  · simp [h]; omega
  · intro l hl hr
    rw [entries_read,pull_read _ _ _ h]
    by_cases e : l < i
    · have hm : l < ((entries A j).take i).length := by omega
      rw [List.getElem_append_left hm]
      simp only [List.getElem_take,entries_read]
      rw [if_neg (by omega : l ≠ i),if_neg (by omega : ¬ (i < l ∧ l ≤ j))]
    · rw [List.getElem_append_right (by omega : ((entries A j).take i).length ≤ l)]
      simp only [ht]
      by_cases f : l = i
      · simp [f]
      · rw [if_neg f,if_pos (by simp only [entries_length] at hl; omega : i < l ∧ l ≤ j)]
        obtain ⟨q,hq⟩ : ∃ q, l-i = q+1 := ⟨l-i-1,by omega⟩
        simp only [hq,List.getElem_cons_succ,List.getElem_drop,entries_read]
        congr 1
        omega

def zeros (key : α → Bool) (xs : List α) := xs.filter fun x => !(key x)
def ones (key : α → Bool) (xs : List α) := xs.filter key

def stableLoop (key : α → Bool) (A : ℕ → α) : ℕ → ℕ × (ℕ → α)
  | 0 => (0,A)
  | j+1 =>
    let s := stableLoop key A j
    if key (s.2 j) then s else (s.1+1,pull s.1 j s.2)

theorem stable_loop_spec (key : α → Bool) (A : ℕ → α) (n : ℕ) :
    let s := stableLoop key A n
    s.1 = (zeros key (entries A n)).length ∧
    entries s.2 n = zeros key (entries A n) ++ ones key (entries A n) ∧
    ∀ q ≥ n, s.2 q = A q := by
  induction n with
  | zero => simp [stableLoop,entries,zeros,ones]
  | succ j ih =>
    let s := stableLoop key A j
    obtain ⟨count,ordered,rest⟩ := ih
    have r := rest j le_rfl
    have h : s.1 ≤ j := by
      change s.1 = _ at count
      rw [count]
      exact (List.length_filter_le _ _).trans_eq (entries_length A j)
    rw [stableLoop,entries_succ A]
    change (let t := if key (s.2 j) then s else (s.1+1,pull s.1 j s.2); _) 
    dsimp only
    cases e : key (s.2 j)
    · have eq : key (A j) = false := r ▸ e
      simp only [e,Bool.false_eq_true,if_false,zeros,ones,List.filter_append,
        List.filter_cons,List.filter_nil,eq,Bool.not_false,if_true,List.append_nil,
        List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
      refine ⟨congrArg (·+1) count,?_,?_⟩
      · rw [pull_entries _ h,ordered]
        rw [show s.1 = (zeros key (entries A j)).length from count, List.take_left, List.drop_left,r]
        simp [List.append_assoc,zeros,ones]
      · intro q hq
        rw [pull_read _ _ _ h, if_neg (by omega : q ≠ s.1),
          if_neg (by omega : ¬ (s.1 < q ∧ q ≤ j))]
        exact rest q (by omega)
    · have eq : key (A j) = true := r ▸ e
      simp only [e,if_true,zeros,ones,List.filter_append,List.filter_cons,List.filter_nil,
        eq,Bool.not_true,Bool.false_eq_true,if_false,List.append_nil]
      refine ⟨count,?_,fun q hq => rest q (by omega)⟩
      rw [entries_succ,ordered,r,List.append_assoc]
      rfl

/-- Count the actual adjacent swaps in the stable in-place routine. -/
def stableSwaps (key : α → Bool) (A : ℕ → α) : ℕ → ℕ
  | 0 => 0
  | j+1 =>
    let s := stableLoop key A j
    stableSwaps key A j + if key (s.2 j) then 0 else j-s.1

theorem stable_swaps_upper (key : α → Bool) (A : ℕ → α) (n : ℕ) :
    stableSwaps key A n ≤ n*n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [stableSwaps,Nat.add_mul,Nat.mul_add,Nat.mul_add]
    simp only [Nat.mul_one,Nat.one_mul]
    split <;> omega

end CLRS.Linear.Count
