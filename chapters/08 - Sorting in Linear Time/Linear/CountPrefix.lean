import Linear.Count
import Mathlib.Data.List.Scan
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! # Cumulative counts and range queries -/
namespace CLRS.Linear.Count
variable {α : Type*} {k : ℕ}

def histogram (key : α → Fin k) : List α → Vector ℕ k
  | [] => Vector.replicate k 0
  | x :: xs =>
    let c := histogram key xs
    let i := key x
    c.set i (c[i.val]+1) i.isLt

theorem histogram_eq (key : α → Fin k) (xs : List α) (i : Fin k) :
    (histogram key xs)[i.val] = (xs.filter fun x => decide (key x = i)).length := by
  induction xs with
  | nil => simp [histogram]
  | cons x xs ih =>
    by_cases h : key x = i
    · simp [histogram,h,ih]
    · have h' : (key x).val ≠ i.val := fun e => h (Fin.ext e)
      simp [histogram,h,ih,Vector.getElem_set_ne _ _ h']

def counts (key : α → Fin k) (xs : List α) : List ℕ :=
  let c := histogram key xs
  (List.finRange k).map fun i => c[i.val]

/-- Entry t counts all keys strictly below t. The leading zero makes
inclusive queries a difference of two prefix entries. -/
def prefixTable (key : α → Fin k) (xs : List α) : Array ℕ :=
  ((counts key xs).scanl (· + ·) 0).toArray

private theorem scan_sum (xs : List ℕ) (s t : ℕ) (h : t ≤ xs.length) :
    ((xs.scanl (· + ·) s)[t]?).getD 0 = s + (xs.take t).sum := by
  induction t generalizing xs s with
  | zero => simp
  | succ t ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at h
      rw [List.scanl_cons]
      simp only [List.singleton_append,List.getElem?_cons_succ,List.take_succ_cons,List.sum_cons]
      rw [ih xs (s+x) h, Nat.add_assoc]

private theorem indicator_sum (j : Fin k) (is : List (Fin k)) (h : is.Nodup) :
    (is.map fun i => if j = i then 1 else 0).sum = if j ∈ is then 1 else 0 := by
  induction is with
  | nil => simp
  | cons i is ih =>
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp h
    by_cases hj : j = i
    · subst j
      simp [hn,ih hs]
    · simp [hj,ih hs]

theorem bucket_sum (key : α → Fin k) (xs : List α) (is : List (Fin k))
    (h : is.Nodup) :
    (is.map fun i => (xs.filter fun x => decide (key x = i)).length).sum =
      (xs.filter fun x => decide (key x ∈ is)).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have step (i : Fin k) :
        ((x::xs).filter fun y => decide (key y = i)).length =
          (if key x = i then 1 else 0) +
            (xs.filter fun y => decide (key y = i)).length := by
      by_cases e : key x = i <;> simp [e, Nat.add_comm]
    simp_rw [step]
    rw [List.sum_map_add,indicator_sum _ _ h,ih]
    by_cases e : key x ∈ is <;> simp [e,Nat.add_comm]

theorem in_rank_prefix (i : Fin k) (t : ℕ) :
    i ∈ (List.finRange k).take t ↔ i.val < t := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j,hm,e⟩
    have H := congrArg Fin.val e
    have he : j = i.val := by simpa using H
    have ht := lt_of_lt_of_le hm (min_le_left _ _)
    omega
  · intro h
    exact ⟨i.val,by simp [h],by simp⟩

theorem prefix_spec (key : α → Fin k) (xs : List α) {t : ℕ} (ht : t ≤ k) :
    ((prefixTable key xs)[t]?).getD 0 =
      (xs.filter fun x => decide ((key x).val < t)).length := by
  have hc : (counts key xs).length = k := by simp [counts]
  unfold prefixTable
  rw [List.getElem?_toArray,scan_sum _ _ _ (by rwa [hc]),zero_add]
  unfold counts
  rw [← List.map_take]
  simp only [histogram_eq]
  rw [bucket_sum key _ _ ((List.take_sublist _ _).nodup (List.nodup_finRange k))]
  simp only [in_rank_prefix]

def query (C : Array ℕ) (a b : ℕ) : ℕ := C[b+1]?.getD 0 - C[a]?.getD 0

/-- Two indexed reads and one subtraction answer the inclusive query. -/
theorem query_spec (key : α → Fin k) (xs : List α) {a b : ℕ} (hab : a ≤ b) (hb : b < k) :
    query (prefixTable key xs) a b =
      (xs.filter fun x => decide (a ≤ (key x).val ∧ (key x).val ≤ b)).length := by
  unfold query
  rw [prefix_spec key xs (show b+1 ≤ k by omega),prefix_spec key xs (show a ≤ k by omega)]
  have split : (xs.filter fun x => decide ((key x).val < b+1)).length =
      (xs.filter fun x => decide ((key x).val < a)).length +
      (xs.filter fun x => decide (a ≤ (key x).val ∧ (key x).val ≤ b)).length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      by_cases lo : (key x).val < a
      · have hb' : (key x).val < b+1 := by omega
        have hn : ¬ a ≤ (key x).val := by omega
        simp [lo,hb',hn,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      · have hk : a ≤ (key x).val := by omega
        by_cases hi : (key x).val ≤ b
        · have hb' : (key x).val < b+1 := by omega
          simp [lo,hb',hk,hi,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        · have hb' : ¬ (key x).val < b+1 := by omega
          simp [lo,hb',hk,hi,ih]
  omega

end CLRS.Linear.Count
