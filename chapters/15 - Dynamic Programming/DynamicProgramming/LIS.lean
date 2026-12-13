import DynamicProgramming.LISBinary

namespace CLRS.DynamicProgramming.LIS
open scoped List
variable {α : Type*} [LinearOrder α] [Inhabited α]

/-- Every stored candidate is a key and the shared tail of its reversed
subsequence. Replacing a tail key allocates one witness cell. -/
abbrev Table (α : Type*) := Array (α × List α)

def atIndex (a : Table α) (i : ℕ) : α × List α := a.getD i (default,[])
def key (a : Table α) (i : ℕ) := (atIndex a i).1
def seq (a : Table α) (i : ℕ) := (atIndex a i).1 :: (atIndex a i).2

def Descending (xs : List α) := xs.Pairwise (fun a b => b < a)

def Choice (a : Table α) (xs : List α) :=
  (∀ i < a.size, (seq a i).length = i+1 ∧ Descending (seq a i) ∧ seq a i <+ xs) ∧
  (∀ i j, i < j → j < a.size → key a i < key a j) ∧
  ∀ y ys, Descending (y::ys) → y::ys <+ xs → ys.length < a.size ∧ key a ys.length ≤ y

def write (a : Table α) (x : α × List α) (p : ℕ) : Table α :=
  if p < a.size then a.setIfInBounds p x else a.push x

omit [LinearOrder α] [Inhabited α] in
theorem write_size (a : Table α) (x : α × List α) (p : ℕ) (h : p ≤ a.size) :
    (write a x p).size = max a.size (p+1) := by
  unfold write
  split
  · rw [Array.size_setIfInBounds, max_eq_left (by omega)]
  · rename_i e
    have q : p = a.size := by omega
    simp [q]

omit [LinearOrder α] in
theorem write_at (a : Table α) (x : α × List α) (p i : ℕ) (h : p ≤ a.size)
    (hi : i < (write a x p).size) :
    atIndex (write a x p) i = if p=i then x else atIndex a i := by
  by_cases hp : p < a.size
  · have hi' : i < a.size := by simpa [write, hp] using hi
    simp only [atIndex, write, if_pos hp, Array.getD, Array.size_setIfInBounds, dif_pos hi']
    exact Array.getElem_setIfInBounds hi'
  · have q : p = a.size := by omega
    subst p
    have hile : i ≤ a.size := by simp [write] at hi; omega
    by_cases eq : a.size = i
    · subst i
      simp [atIndex, write, Array.getD]
    · have hlt : i < a.size := by omega
      simp only [atIndex, write, Array.getD, if_neg (Nat.lt_irrefl _), dif_pos hlt, if_neg eq]
      simp only [Array.size_push, dif_pos (by omega : i < a.size+1)]
      exact Array.getElem_push_lt hlt

def edit (a : Table α) (x : α) (p : ℕ) : Table α :=
  write a (x, if p=0 then [] else seq a (p-1)) p

theorem edit_spec (a : Table α) (xs : List α) (x : α) (p : ℕ) (ha : Choice a xs)
    (hp : p ≤ a.size) (pre : ∀ i < p, key a i < x)
    (post : ∀ i, p ≤ i → i < a.size → x ≤ key a i) :
    Choice (edit a x p) (x::xs) := by
  let b := edit a x p
  have bsize : b.size = max a.size (p+1) := write_size _ _ _ hp
  have bp : p < b.size := by rw [bsize]; omega
  have keep (i : ℕ) (hi : i < b.size) (ne : i ≠ p) :
      atIndex b i = atIndex a i := by
    rw [show b = write a (x, if p=0 then [] else seq a (p-1)) p from rfl,
      write_at _ _ _ _ hp hi, if_neg (Ne.symm ne)]
  have changed : atIndex b p = (x, if p=0 then [] else seq a (p-1)) := by
    rw [show b = write a (x, if p=0 then [] else seq a (p-1)) p from rfl,
      write_at _ _ _ _ hp bp, if_pos rfl]
  have changeKey : key b p = x := congrArg Prod.fst changed
  have oldBound (i : ℕ) (hi : i < b.size) (ne : i ≠ p) : i < a.size := by
    rw [bsize] at hi
    omega
  have changePath : (seq b p).length = p+1 ∧ Descending (seq b p) ∧ seq b p <+ x::xs := by
    unfold seq
    rw [changed]
    by_cases e : p=0
    · subst p
      simp [Descending, (List.nil_sublist xs).cons₂ x]
    · have hprev : p-1 < a.size := by omega
      obtain ⟨len, so, sub⟩ := ha.1 (p-1) hprev
      simp only [if_neg e, Prod.fst, Prod.snd, List.length_cons]
      refine ⟨by omega, List.pairwise_cons.mpr ⟨?_,so⟩, sub.cons₂ x⟩
      intro y hy
      rcases List.mem_cons.mp hy with h | h
      · simpa [key,h] using pre (p-1) (by omega)
      · have hy' := (List.pairwise_cons.mp so).1 y h
        exact hy'.trans (pre (p-1) (by omega))
  change Choice b (x::xs)
  refine ⟨?_,?_,?_⟩
  · intro i hi
    by_cases eq : i=p
    · subst i; exact changePath
    · obtain ⟨len,ord,sub⟩ := ha.1 i (oldBound i hi eq)
      simpa only [seq, keep i hi eq] using And.intro len (And.intro ord (sub.cons x))
  · intro i j ij hj
    have hi : i < b.size := ij.trans hj
    by_cases eqj : j=p
    · subst j
      rw [changeKey]
      simpa only [key, keep i hi (by omega)] using pre i ij
    · by_cases eqi : i=p
      · subst i
        rw [changeKey]
        have hj' := oldBound j hj eqj
        have hpa : p < a.size := ij.trans hj'
        simpa only [key, keep j hj eqj] using
          (post p (Nat.le_refl _) hpa).trans_lt (ha.2.1 p j ij hj')
      · simpa only [key, keep i hi eqi, keep j hj eqj] using ha.2.1 i j ij (oldBound j hj eqj)
  · intro y ys sorted sub
    rcases List.sublist_cons_iff.mp sub with old | ⟨zs, eq, tailSub⟩
    · obtain ⟨len,ky⟩ := ha.2.2 y ys sorted old
      have len' : ys.length < b.size := by rw [bsize]; omega
      refine ⟨len',?_⟩
      by_cases eq : ys.length = p
      · rw [eq, changeKey]
        exact (post p (Nat.le_refl _) (by omega)).trans (by simpa only [eq] using ky)
      · simpa only [key, keep ys.length len' eq] using ky
    · have yx := (List.cons.inj eq).1
      have yz := (List.cons.inj eq).2
      subst y; subst zs
      have le : ys.length ≤ p := by
        cases ys with
        | nil => simp
        | cons z zs =>
          obtain ⟨len, ky⟩ := ha.2.2 z zs (List.pairwise_cons.mp sorted).2 tailSub
          have lt := (List.pairwise_cons.mp sorted).1 z (by simp)
          by_contra! h
          have bound := post zs.length (by simp at h; omega) len
          exact (lt_irrefl x) (bound.trans_lt (ky.trans_lt lt))
      have len' : ys.length < b.size := le.trans_lt bp
      refine ⟨len',?_⟩
      by_cases eq : ys.length=p
      · rw [eq,changeKey]
      · have lt := pre ys.length (by omega)
        simpa only [key, keep ys.length len' eq] using lt.le

theorem empty_choice : Choice (#[] : Table α) [] := by
  refine ⟨by simp, by simp,?_⟩
  intro y ys s sub
  cases sub

def build (seek : (ℕ → Bool) → ℕ → ℕ × ℕ) : List α → Table α → Table α × ℕ
  | [], a => (a,0)
  | x::xs, a =>
    let p := seek (fun i => decide (key a i < x)) a.size
    let r := build seek xs (edit a x p.1)
    (r.1,p.2+r.2+1)

def SearchContract (seek : (ℕ → Bool) → ℕ → ℕ × ℕ) :=
  ∀ cut n, (∀ i j, i ≤ j → j < n → cut j = true → cut i = true) →
    (seek cut n).1 ≤ n ∧ (∀ i < (seek cut n).1, cut i = true) ∧
      (∀ i, (seek cut n).1 ≤ i → i < n → cut i = false)

theorem build_choice (seek : (ℕ → Bool) → ℕ → ℕ × ℕ)
    (contract : SearchContract seek) (xs ys : List α) (a : Table α)
    (h : Choice a ys) : Choice (build seek xs a).1 (xs.reverse ++ ys) := by
  induction xs generalizing a ys with
  | nil => simpa [build] using h
  | cons x xs ih =>
    let cut := fun i => decide (key a i < x)
    have sortedCut (i j : ℕ) (ij : i ≤ j) (hj : j < a.size) (hj' : cut j = true) :
        cut i = true := by
      by_cases e : i=j
      · simpa [e] using hj'
      · exact decide_eq_true ((h.2.1 i j (by omega) hj).trans (of_decide_eq_true hj'))
    obtain ⟨hp, pre, post⟩ := contract cut a.size sortedCut
    have h' := edit_spec a ys x (seek cut a.size).1 h hp
      (fun i e => of_decide_eq_true (pre i e))
      (fun i e f => le_of_not_gt (fun g => by simpa [cut, g] using post i e f))
    simpa [build, List.reverse_cons, List.append_assoc] using ih (x::ys) _ h'

theorem binary_contract : SearchContract lowerBound := by
  intro cut n sorted
  obtain ⟨a,b,c,d⟩ := lowerBound_spec cut n sorted
  exact ⟨a,c,d⟩

def answer (a : Table α) : List α :=
  if a.size=0 then [] else (seq a (a.size-1)).reverse

theorem answer_optimal (xs : List α) (a : Table α) (h : Choice a xs.reverse) :
    (answer a).Pairwise (· < ·) ∧ answer a <+ xs ∧
      ∀ z, z.Pairwise (· < ·) → z <+ xs → z.length ≤ (answer a).length := by
  unfold answer
  by_cases zero : a.size=0
  · simp only [if_pos zero, List.nil_sublist, List.length_nil, true_and]
    refine ⟨List.Pairwise.nil, ?_⟩
    intro z ord sub
    cases zrev : z.reverse with
    | nil => simpa using List.length_eq_zero_iff.mpr (List.reverse_eq_nil_iff.mp zrev)
    | cons y ys =>
      have s : Descending z.reverse := List.pairwise_reverse.mpr ord
      have q := sub.reverse
      rw [zrev] at s q
      have len := (h.2.2 y ys s q).1
      omega
  · rw [if_neg zero]
    obtain ⟨len,dec,sub⟩ := h.1 (a.size-1) (by omega)
    refine ⟨List.pairwise_reverse.mpr dec,by simpa using sub.reverse,?_⟩
    intro z ord sub
    rw [List.length_reverse,len]
    cases zrev : z.reverse with
    | nil => have := congrArg List.length zrev; simp_all
    | cons y ys =>
      have s : Descending z.reverse := List.pairwise_reverse.mpr ord
      have q := sub.reverse
      rw [zrev] at s q
      have l := (h.2.2 y ys s q).1
      have e := congrArg List.length zrev
      simp only [List.length_reverse,List.length_cons] at e
      omega

def binary (xs : List α) : List α × ℕ :=
  let t := build lowerBound xs (#[] : Table α)
  (answer t.1,t.2)

theorem binary_optimal (xs : List α) :
    (binary xs).1.Pairwise (· < ·) ∧ (binary xs).1 <+ xs ∧
    ∀ z, z.Pairwise (· < ·) → z <+ xs → z.length ≤ (binary xs).1.length := by
  apply answer_optimal
  simpa using build_choice lowerBound binary_contract xs [] #[] empty_choice

theorem build_budget (seek : (ℕ → Bool) → ℕ → ℕ × ℕ) (charge : Nat → Nat)
    (mono : ∀ n m, n ≤ m → charge n ≤ charge m)
    (cost : ∀ cut n, (seek cut n).2 ≤ charge n)
    (contract : SearchContract seek) (xs ys : List α) (a : Table α) (h : Choice a ys) :
    (build seek xs a).2 ≤ xs.length * (charge (a.size+xs.length)+1) := by
  induction xs generalizing a ys with
  | nil => simp [build]
  | cons x xs ih =>
    let cut := fun i => decide (key a i < x)
    have so (i j : ℕ) (ij : i ≤ j) (hj : j < a.size) (hj' : cut j = true) :
        cut i = true := by
      by_cases e : i=j
      · simpa [e] using hj'
      · exact decide_eq_true ((h.2.1 i j (by omega) hj).trans (of_decide_eq_true hj'))
    obtain ⟨hp, pre, post⟩ := contract cut a.size so
    let b := edit a x (seek cut a.size).1
    have hb := edit_spec a ys x _ h hp
      (fun i e => of_decide_eq_true (pre i e))
      (fun i e f => le_of_not_gt (fun g => by simpa [cut, g] using post i e f))
    have bs : b.size ≤ a.size+1 := by
      rw [show b = write a (x,if (seek cut a.size).1=0 then [] else seq a ((seek cut a.size).1-1)) _ from rfl,
        write_size _ _ _ hp]
      omega
    have hc : charge (b.size+xs.length) ≤ charge (a.size+(x::xs).length) :=
      mono _ _ (by simp; omega)
    have ih' := (ih (x::ys) b hb).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hc 1))
    have ch := (cost cut a.size).trans (mono _ _ (by omega : a.size ≤ a.size+(x::xs).length))
    change (seek cut a.size).2 + (build seek xs b).2 + 1 ≤ _
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    simp only [List.length_cons] at ih' ch
    omega

theorem binary_work (xs : List α) : (binary xs).2 ≤ xs.length * (Nat.clog 2 (xs.length+1)+1) := by
  have bound := build_budget lowerBound (fun n => Nat.clog 2 (n+1))
    (fun n m h => Nat.clog_mono_right 2 (by omega))
    (fun cut n => by
      unfold lowerBound
      have h : ∀ fuel lo w, (bisect cut fuel lo w).2 ≤ fuel := by
        intro fuel
        induction fuel with
        | zero => intro lo w; simp [bisect]
        | succ f ih =>
          intro lo w
          cases w with
          | zero => simp [bisect]
          | succ w =>
            rw [bisect]
            split <;> exact Nat.succ_le_succ (ih _ _)
      exact h ..)
    binary_contract xs [] (#[] : Table α) empty_choice
  simpa [binary] using bound

end CLRS.DynamicProgramming.LIS
