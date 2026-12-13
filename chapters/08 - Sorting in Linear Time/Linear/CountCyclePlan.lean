import Linear.CountCycle

/-! # Constructing the block plan from the input histogram -/
namespace CLRS.Linear.Count
open Finset
variable {α : Type*} {k : ℕ}

def histogramIndexed (key : α → Fin k) (A : ℕ → α) : ℕ → Vector ℕ k
  | 0 => Vector.replicate k 0
  | j+1 => advance (histogramIndexed key A j) (key (A j))

theorem indexed_hist (key : α → Fin k) (A : ℕ → α) (n : ℕ) (i : Fin k) :
    (histogramIndexed key A n)[i.val] = ((entries A n).filter fun x => decide (key x = i)).length := by
  induction n with
  | zero => simp [histogramIndexed,entries]
  | succ n ih =>
    rw [entries_succ,histogramIndexed,List.filter_append,List.length_append]
    by_cases h : key (A n) = i
    · simp [advance,h,ih]
    · have h' : (key (A n)).val ≠ i.val := fun e => h (Fin.ext e)
      simp [advance,h,Vector.getElem_set_ne _ _ h',ih]

def indexedPrefix (key : α → Fin k) (A : ℕ → α) (n : ℕ) :=
  let c := histogramIndexed key A n
  (((List.finRange k).map fun i => c[i.val]).scanl (· + ·) 0).toArray

private theorem indexedPrefix_eq (key : α → Fin k) (A : ℕ → α) (n : ℕ) :
    indexedPrefix key A n = prefixTable key (entries A n) := by
  unfold indexedPrefix prefixTable counts
  simp only [histogram_eq,indexed_hist]

def prefixRead (key : α → Fin k) (A : ℕ → α) (n t : ℕ) :=
  ((indexedPrefix key A n)[t]?).getD 0

theorem prefixRead_spec (key : α → Fin k) (A : ℕ → α) (n : ℕ) {t : ℕ} (ht : t ≤ k) :
    prefixRead key A n t = ((entries A n).filter fun x => decide ((key x).val < t)).length := by
  unfold prefixRead
  rw [indexedPrefix_eq,prefix_spec _ _ ht]

private theorem prefix_mono (key : α → Fin k) (A : ℕ → α) (n a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ k) :
    prefixRead key A n a ≤ prefixRead key A n b := by
  rw [prefixRead_spec _ _ _ (hab.trans hb),prefixRead_spec _ _ _ hb]
  induction entries A n with
  | nil => simp
  | cons x xs ih =>
    by_cases h₁ : (key x).val < a
    · have h₂ := lt_of_lt_of_le h₁ hab
      simp only [List.filter_cons,h₁,h₂,decide_true,if_true,List.length_cons,Nat.succ_le_succ_iff]
      exact ih
    · by_cases h₂ : (key x).val < b
      · simp only [List.filter_cons,h₁,h₂,decide_false,Bool.false_eq_true,if_false,decide_true,if_true,List.length_cons]
        omega
      · simpa only [List.filter_cons,h₁,h₂,decide_false,Bool.false_eq_true,if_false] using ih

def plan (key : α → Fin k) (A : ℕ → α) (n : ℕ) : Plan k n :=
  let T := indexedPrefix key A n
  { start := fun i => T[i.val]?.getD 0
    stop := fun i => T[i.val+1]?.getD 0
    ordered := fun i j h => prefix_mono key A n (i.val+1) j.val h j.isLt.le
    valid := by
      intro i
      have H := Nat.succ_le_of_lt i.isLt
      refine ⟨prefix_mono key A n i.val (i.val+1) (by omega) H,?_⟩
      change prefixRead key A n (i.val+1) ≤ n
      rw [prefixRead_spec key A n H]
      exact (List.length_filter_le _ _).trans_eq (entries_length A n) }

theorem number_eq (key : α → Fin k) (A : ℕ → α) (n : ℕ) (i : Fin k) :
    number key A n i = ((entries A n).filter fun x => decide (key x = i)).length := by
  induction n with
  | zero => simp [number,entries]
  | succ n ih =>
    rw [entries_succ,List.filter_append,List.length_append,← ih,number,range_succ]
    by_cases h : key (A n) = i
    · simp [filter_insert,h,not_mem_range_self,number,Nat.add_comm]
    · simp [filter_insert,h,number]

theorem number_total (key : α → Fin k) (A : ℕ → α) (n : ℕ) :
    ∑ i : Fin k, number key A n i = n := by
  induction n with
  | zero => simp [number]
  | succ n ih =>
    have step (i : Fin k) :
        number key A (n+1) i = number key A n i + if key (A n) = i then 1 else 0 := by
      rw [number_eq,number_eq,entries_succ,List.filter_append,List.length_append]
      by_cases h : key (A n) = i <;> simp [h]
    simp_rw [step]
    rw [sum_add_distrib,ih]
    simp

theorem plan_size (key : α → Fin k) (A : ℕ → α) (n : ℕ) (i : Fin k) :
    (plan key A n).stop i-(plan key A n).start i = number key A n i := by
  change prefixRead key A n (i.val+1) - prefixRead key A n i.val = _
  unfold prefixRead
  rw [indexedPrefix_eq, ← show query (prefixTable key (entries A n)) i.val i.val =
      (((prefixTable key (entries A n))[i.val+1]?).getD 0-
        ((prefixTable key (entries A n))[i.val]?).getD 0) from rfl,
    query_spec _ _ le_rfl i.isLt, number_eq]
  have h (x : α) : ((i.val ≤ (key x).val ∧ (key x).val ≤ i.val) ↔ key x = i) := by
    constructor
    · exact fun ⟨a,b⟩ => Fin.ext (le_antisymm b a)
    · intro e; simp [e]
  simp only [h]

theorem plan_covers (key : α → Fin k) (A : ℕ → α) {n p : ℕ} (hp : p < n) :
    ∃ i : Fin k, (plan key A n).start i ≤ p ∧ p < (plan key A n).stop i := by
  have E : ∃ t, t ≤ k ∧ p < prefixRead key A n t := by
    refine ⟨k,le_rfl,?_⟩
    rw [prefixRead_spec _ _ _ le_rfl]
    have H : (List.filter (fun x => decide ((key x).val < k)) (entries A n)) = entries A n := by
      apply List.filter_eq_self.mpr
      intro x _
      exact decide_eq_true (key x).isLt
    rwa [H,entries_length]
  let t := Nat.find E
  obtain ⟨ht,pt⟩ := Nat.find_spec E
  change t ≤ k at ht
  change p < prefixRead key A n t at pt
  have tz : 0 < t := by
    by_contra! h
    have z : t = 0 := by omega
    rw [z,prefixRead_spec _ _ _ (Nat.zero_le k)] at pt
    simp at pt
  let i : Fin k := ⟨t-1,by omega⟩
  refine ⟨i,?_,?_⟩
  · have H := Nat.find_min E (show t-1 < t by omega)
    change ¬ (t-1 ≤ k ∧ p < prefixRead key A n (t-1)) at H
    exact not_lt.mp (fun h => H ⟨by omega,h⟩)
  · change p < prefixRead key A n (t-1+1)
    simpa [Nat.sub_add_cancel tz] using pt

def cycleSort (key : α → Fin k) (A : ℕ → α) (n : ℕ) :=
  let P := plan key A n
  let C := Vector.ofFn P.start
  drive P key (n+k) 0 C A

theorem cycle_sort_spec (key : α → Fin k) (A : ℕ → α) (n : ℕ) :
    let r := cycleSort key A n
    Permutes n A r.2.1 ∧ r.2.2 ≤ n ∧
      ∀ p q, p ≤ q → q < n → key (r.2.1 p) ≤ key (r.2.1 q) := by
  let P := plan key A n
  let C := Vector.ofFn P.start
  have base : Inv P key C A := by
    refine ⟨fun i => ?_,fun i p h₁ h₂ => ?_,fun i => (plan_size key A n i).symm⟩
    · simpa [C] using (P.valid i).1
    · simp [C] at h₂
      omega
  have count : deficit P C = n := by
    unfold deficit
    simp only [C,Vector.getElem_ofFn,Fin.eta,P, plan_size]
    exact number_total key A n
  obtain ⟨I,D,M,W⟩ := drive_spec P key (n+k) 0 C A base (by intro i h; omega) (by omega)
  refine ⟨M, W.trans_eq count,?_⟩
  intro p q hpq hq
  obtain ⟨i,lip,uip⟩ := plan_covers key A (hpq.trans_lt hq)
  obtain ⟨j,ljq,ujq⟩ := plan_covers key A hq
  let r := drive P key (n+k) 0 C A
  have di := D i i.isLt
  have dj := D j j.isLt
  have ep := I.2.1 i p lip (by rwa [di])
  have eq := I.2.1 j q ljq (by rwa [dj])
  change key (r.2.1 p) ≤ key (r.2.1 q)
  rw [ep,eq]
  by_contra! h
  have U := P.ordered j i h
  change (plan key A n).stop j ≤ (plan key A n).start i at U
  omega

end CLRS.Linear.Count
