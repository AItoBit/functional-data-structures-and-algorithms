import StringMatching.KMP

namespace CLRS.StringMatching.KMP

variable {α : Type} [DecidableEq α]

def read (tab : Array ℕ) (i : ℕ) : ℕ := tab[i]?.getD 0

@[simp] theorem read_push_self (tab : Array ℕ) (x : ℕ) :
    read (tab.push x) tab.size = x := by simp [read]

theorem read_push_before (tab : Array ℕ) (x i : ℕ) (h : i < tab.size) :
    read (tab.push x) i = read tab i := by
  unfold read
  rw [Array.getElem?_push,if_neg (by omega)]

/-- The state holds the prefix table and the number of equality comparisons.
Entry q counts a border of the prefix of length q. -/
def prepare (get : ℕ → Option α) : ℕ → Array ℕ × ℕ
  | 0 => (#[0],0)
  | i+1 =>
    let tab := prepare get i
    if i = 0 then (tab.1.push 0,tab.2) else
    match get i with
    | none => (tab.1.push 0,tab.2)
    | some x =>
      let r := advance get (read tab.1) (read tab.1 i) x
      (tab.1.push r.1,tab.2+r.2)

@[simp] theorem prepare_size (get : ℕ → Option α) (i : ℕ) :
    (prepare get i).1.size = i+1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [prepare]
    split
    · simp [ih]
    · split <;> simp [ih]

theorem prepare_correct (p : List α) (get : ℕ → Option α)
    (same : ∀ i, get i = p[i]?) (i : ℕ) (hi : i ≤ p.length) :
    TableOK p (read (prepare get i).1) i := by
  induction i with
  | zero => intro q hp hq; omega
  | succ i ih =>
    have prev := ih (by omega)
    rw [prepare]
    split
    · rename_i h
      subst i
      intro q hp hq
      have eq : q = 1 := by omega
      subst q
      simp only [Nat.reduceSubDiff, ← prepare_size get 0, read_push_self]
      exact ⟨le_rfl,List.nil_suffix,fun _ h _ => h⟩
    · rename_i inz
      have idx : i < p.length := by omega
      simp only [same i,List.getElem?_eq_getElem idx]
      intro q qp qb
      by_cases last : q = i+1
      · subst q
        rw [← prepare_size get i,read_push_self,prepare_size]
        have before := prev i (by omega) le_rfl
        have h := advance_best p (p.take i) get (read (prepare get i).1) (i-1)
          (read (prepare get i).1 i) p[i] same (by omega)
          (fun q hp hq => prev q hp (by omega)) before
        rw [List.take_succ_eq_append_getElem idx]
        simpa [show i-1+1=i by omega] using h
      · have qi : q < (prepare get i).1.size := by simp; omega
        rw [read_push_before _ _ _ qi]
        exact prev q qp (by omega)

theorem prepare_cost (p : List α) (get : ℕ → Option α)
    (same : ∀ i, get i = p[i]?) (i : ℕ) (hi : i ≤ p.length) :
    (prepare get i).2 + read (prepare get i).1 i ≤ 2*(i-1) := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have old := ih (by omega)
    rw [prepare]
    split
    · rename_i h
      subst i
      exact Nat.zero_le _
    · rename_i inz
      have idx : i < p.length := by omega
      simp only [same i,List.getElem?_eq_getElem idx,Prod.fst,Prod.snd]
      have pushed : ∀ x, read ((prepare get i).1.push x) (i+1) = x :=
        fun x => prepare_size get i ▸ read_push_self _ x
      rw [pushed]
      have cost := advance_cost get (read (prepare get i).1) (read (prepare get i).1 i) p[i]
      simp only [same i,List.getElem?_eq_getElem idx] at cost
      omega

def prefixTable (p : List α) : Array ℕ :=
  (prepare (fun i => p.toArray[i]?) p.length).1

theorem prefixTable_correct (p : List α) : TableOK p (read (prefixTable p)) p.length := by
  exact prepare_correct p _ (fun _ => List.getElem?_toArray) _ le_rfl

end CLRS.StringMatching.KMP
