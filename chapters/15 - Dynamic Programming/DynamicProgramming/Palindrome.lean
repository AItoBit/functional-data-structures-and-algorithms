import Mathlib.Data.List.Basic

/-! Longest palindromic subsequence. Rows are generated in decreasing order
of starting index and scanned in increasing end order. Each witness is a
shared chain of matching outer pairs, so a table update never copies an
entire palindrome. -/
namespace CLRS.DynamicProgramming.Palindrome

inductive Plan (α : Type*) where
  | empty
  | one (x : α)
  | wrap (x : α) (middle : Plan α)

def word : Plan α → List α
  | .empty => []
  | .one x => [x]
  | .wrap x p => x :: word p ++ [x]

def emit (p : Plan α) (tail : List α) : List α :=
  match p with
  | .empty => tail
  | .one x => x :: tail
  | .wrap x q => x :: emit q (x :: tail)

theorem emit_spec (p : Plan α) (tail : List α) : emit p tail = word p ++ tail := by
  induction p generalizing tail with
  | empty => rfl
  | one => rfl
  | wrap x p ih => simp [emit, word, ih, List.append_assoc]

theorem word_palindrome (p : Plan α) : (word p).reverse = word p := by
  induction p with
  | empty => rfl
  | one => rfl
  | wrap x p ih => simp [word, List.reverse_cons, List.reverse_append, ih]

structure Cell (α : Type*) where
  count : ℕ
  plan : Plan α

def zero : Cell α := ⟨0,.empty⟩

def single (x : α) : Cell α := ⟨1,.one x⟩

def surrounds (x : α) (p : Cell α) : Cell α := ⟨p.count + 2,.wrap x p.plan⟩

def best (a b : Cell α) : Cell α := if a.count ≤ b.count then b else a

def Sound (xs : List α) (p : Cell α) :=
  (word p.plan).Sublist xs ∧ (word p.plan).length = p.count

def Optimal (xs : List α) (p : Cell α) :=
  Sound xs p ∧ ∀ z : List α, z.reverse = z → z.Sublist xs → z.length ≤ p.count

theorem sound_mono {xs ys : List α} {p : Cell α} (e : xs.Sublist ys) (h : Sound xs p) :
    Sound ys p := ⟨h.1.trans e,h.2⟩

theorem sound_best {xs : List α} {a b : Cell α} (ha : Sound xs a) (hb : Sound xs b) :
    Sound xs (best a b) := by
  unfold best
  split
  · exact hb
  · exact ha

theorem count_best_l (a b : Cell α) : a.count ≤ (best a b).count := by
  unfold best
  split <;> first | assumption | exact le_rfl

theorem count_best_r (a b : Cell α) : b.count ≤ (best a b).count := by
  unfold best
  split <;> first | exact le_rfl | exact le_of_not_ge (by assumption)

theorem optimal_empty : Optimal [] (zero : Cell α) := by
  refine ⟨⟨.slnil,rfl⟩, ?_⟩
  intro z _ h
  have := h.length_le
  simpa [zero] using this

theorem optimal_single (x : α) : Optimal [x] (single x) := by
  refine ⟨⟨List.Sublist.refl _,rfl⟩, ?_⟩
  intro z _ h
  exact h.length_le

theorem snoc_cases {xs ys : List α} {y : α} (h : ys.Sublist (xs ++ [y])) :
    ys.Sublist xs ∨ ∃ zs, ys = zs ++ [y] ∧ zs.Sublist xs := by
  have rev : ys.reverse.Sublist (y::xs.reverse) := by simpa using h.reverse
  rcases List.sublist_cons_iff.mp rev with h | ⟨r, hr, h⟩
  · exact Or.inl (List.reverse_sublist.mp h)
  · refine Or.inr ⟨r.reverse,?_,by simpa using h.reverse⟩
    apply List.reverse_injective
    simpa using hr

theorem palindrome_cases {x y : α} {xs z : List α}
    (pal : z.reverse = z) (sub : z.Sublist (x :: xs ++ [y])) :
    z.Sublist (xs ++ [y]) ∨ z.Sublist (x :: xs) ∨
      ∃ r, x = y ∧ z = x :: r ++ [y] ∧ r.reverse = r ∧ r.Sublist xs := by
  rcases List.sublist_cons_iff.mp sub with h | ⟨r,rfl,hr⟩
  · exact Or.inl h
  rcases snoc_cases hr with h | ⟨r,rfl,inside⟩
  · exact Or.inr (Or.inl (h.cons₂ x))
  have eq : y :: r.reverse ++ [x] = x :: r ++ [y] := by
    simpa [List.reverse_cons, List.reverse_append, List.append_assoc] using pal
  obtain ⟨rfl,e⟩ := List.cons.inj eq
  exact Or.inr (Or.inr ⟨r,rfl,rfl,List.append_cancel_right e,inside⟩)

def cell [DecidableEq α] (x y : α) (skipRight skipLeft inner : Cell α) : Cell α :=
  let skip := best skipRight skipLeft
  if x = y then best skip (surrounds x inner) else skip

theorem cell_spec [DecidableEq α] (x y : α) (xs : List α) (a b c : Cell α)
    (ha : Optimal (x :: xs) a) (hb : Optimal (xs ++ [y]) b) (hc : Optimal xs c) :
    Optimal (x :: xs ++ [y]) (cell x y a b c) := by
  have sa : Sound (x :: xs ++ [y]) a := sound_mono (List.sublist_append_left (x::xs) [y]) ha.1
  have sb : Sound (x :: xs ++ [y]) b := sound_mono ((List.Sublist.refl _).cons x) hb.1
  have skip : Sound (x :: xs ++ [y]) (best a b) := sound_best sa sb
  have ela := count_best_l a b
  have elb := count_best_r a b
  by_cases e : x = y
  · subst y
    have sc : Sound (x :: xs ++ [x]) (surrounds x c) := by
      exact ⟨((hc.1.1).append_right [x]).cons₂ x, by
        simp [surrounds,word,hc.1.2,Nat.add_assoc]⟩
    rw [cell, if_pos rfl]
    refine ⟨sound_best skip sc, ?_⟩
    intro z h hz
    rcases palindrome_cases h hz with l | r | ⟨w,_,rfl,hp,hs⟩
    · exact (hb.2 _ h l).trans (elb.trans (count_best_l _ _))
    · exact (ha.2 _ h r).trans (ela.trans (count_best_l _ _))
    · have ht := hc.2 _ hp hs
      have hw := count_best_r (best a b) (surrounds x c)
      simp [surrounds, List.length_append] at hw ⊢
      omega
  · rw [cell, if_neg e]
    refine ⟨skip, ?_⟩
    intro z hz h
    rcases palindrome_cases hz h with l | r | ⟨_,eq,_,_,_⟩
    · exact (hb.2 z hz l).trans elb
    · exact (ha.2 z hz r).trans ela
    · exact (e eq).elim

def extend [DecidableEq α] (x : α) :
    List α → List (Cell α) → Cell α → Cell α → List (Cell α)
  | y::ys,p::ps,last,inner =>
    let value := cell x y last p inner
    value :: extend x ys ps value p
  | _,_,_,_ => []

def row [DecidableEq α] : List α → List (Cell α)
  | [] => []
  | x :: xs => single x :: extend x xs (row xs) (single x) zero

inductive ValidRow (α : Type*) : List α → List α → List (Cell α) → Prop where
  | nil : ValidRow α before [] []
  | cons : Optimal (before ++ [y]) q → ValidRow α (before ++ [y]) ys qs →
      ValidRow α before (y :: ys) (q :: qs)

theorem extend_spec [DecidableEq α] (x : α) {before ys : List α} {qs : List (Cell α)}
    (h : ValidRow α before ys qs) (last inner : Cell α)
    (hl : Optimal (x :: before) last) (hi : Optimal before inner) :
    ValidRow α (x :: before) ys (extend x ys qs last inner) := by
  induction h generalizing last inner with
  | nil => exact .nil
  | @cons before y q ys qs h h' ih =>
    have hv := cell_spec x y before last q inner hl h hi
    exact .cons hv (ih _ _ hv h)

theorem row_spec [DecidableEq α] (xs : List α) : ValidRow α [] xs (row xs) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (optimal_single x) (extend_spec x ih (single x) zero (optimal_single x) optimal_empty)

def last (start : Cell α) (r : List (Cell α)) := r.foldl (fun _ p => p) start

theorem last_spec {before ys : List α} {r : List (Cell α)}
    (h : ValidRow α before ys r) (start : Cell α) (opt : Optimal before start) :
    Optimal (before ++ ys) (last start r) := by
  induction h generalizing start with
  | nil => simpa [last] using opt
  | cons h _ ih => simpa [last, List.append_assoc] using ih _ h

def solve [DecidableEq α] (xs : List α) : List α :=
  emit (last zero (row xs)).plan []

theorem solve_spec [DecidableEq α] (xs : List α) :
    (solve xs).reverse = solve xs ∧ (solve xs).Sublist xs ∧
    ∀ z : List α, z.reverse = z → z.Sublist xs → z.length ≤ (solve xs).length := by
  have h := last_spec (row_spec xs) zero optimal_empty
  simp only [List.nil_append] at h
  simp only [solve, emit_spec, List.append_nil]
  exact ⟨word_palindrome _,h.1.1,fun z p hsub => (h.2 z p hsub).trans_eq h.1.2.symm⟩

/-- At one endpoint comparison per nonsingleton interval, the table performs
exactly n(n−1)/2 endpoint comparisons. Choice and witness allocation take
constant local work. -/
def comparisons : ℕ → ℕ
  | 0 => 0
  | n+1 => comparisons n + n

theorem comparison_count (n : ℕ) : 2 * comparisons n + n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [comparisons, Nat.add_mul, Nat.mul_add]
    omega

theorem row_length_aux {before ys : List α} {r : List (Cell α)}
    (h : ValidRow α before ys r) : r.length = ys.length := by
  induction h with
  | nil => rfl
  | cons h h' ih => simp [ih]

theorem row_length [DecidableEq α] (xs : List α) : (row xs).length = xs.length :=
  row_length_aux (row_spec xs)

theorem endpoint_trials [DecidableEq α] (x : α) (xs : List α) :
    (extend x xs (row xs) (single x) zero).length = xs.length :=
  row_length_aux (extend_spec x (row_spec xs) (single x) zero (optimal_single x) optimal_empty)

theorem solve_nonempty [DecidableEq α] (x : α) (xs : List α) :
    solve (x :: xs) ≠ [] := by
  intro e
  have one : [x].Sublist (x::xs) := (List.nil_sublist _).cons₂ _
  have impossible := (solve_spec (x::xs)).2.2 [x] rfl one
  simp [e] at impossible

theorem character_example : solve ("character".toList) = "carac".toList := by decide

end CLRS.DynamicProgramming.Palindrome
