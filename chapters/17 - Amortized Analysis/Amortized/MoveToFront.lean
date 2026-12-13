import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.SplitIfs

/-! # Competitive analysis of move-to-front (Problem 17-5)

Both lists contain the same distinct keys. The competitor can make
arbitrary adjacent transpositions between charged accesses, including
transpositions chosen with full knowledge of the remaining requests. -/
namespace CLRS.Amortized.MoveToFront

variable {α : Type*} [DecidableEq α]

/-- Does the scan encounter `a` before it encounters `b`? -/
def before (a b : α) : List α → Bool
  | [] => false
  | x :: xs => if x = b then false else if x = a then true else before a b xs

def charge (q : List α) (a b : α) : ℤ := if before b a q then 1 else 0

def pairSum (w : α → α → ℤ) : List α → ℤ
  | [] => 0
  | a :: xs => (xs.map (w a)).sum + pairSum w xs

def inversions (l q : List α) : ℤ := pairSum (charge q) l

theorem before_same (a : α) (xs : List α) : before a a xs = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : x = a <;> simp [before, h, ih]

theorem before_absent {a b : α} {xs : List α} (ha : a ∉ xs) :
    before a b xs = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at ha
    by_cases h : x = b <;> simp [before, h, Ne.symm ha.1, ih ha.2]

theorem before_present {a b : α} {xs : List α} (h : before a b xs = true) :
    a ∈ xs := by
  induction xs with
  | nil => simp [before] at h
  | cons x xs ih =>
    by_cases hb : x = b
    · simp [before, hb] at h
    · by_cases ha : x = a
      · simp [ha]
      · simp [before, hb, ha] at h
        exact List.mem_cons_of_mem _ (ih h)

theorem before_app {a b : α} (xs ys : List α) (h : a ∈ xs ∨ b ∈ xs) :
    before a b (xs ++ ys) = before a b xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hb : x = b
    · simp [before, hb]
    · by_cases ha : x = a
      · simp [before, hb, ha]
      · simp [before, hb, ha]
        apply ih
        simpa [List.mem_cons, Ne.symm hb, Ne.symm ha] using h

theorem before_pair {a b : α} (q : List α) (ne : a ≠ b) (h : a ∈ q ∨ b ∈ q) :
    before a b q = !before b a q := by
  induction q with
  | nil => simp at h
  | cons x q ih =>
    by_cases ha : x = a
    · simp [before, ha, ne]
    · by_cases hb : x = b
      · simp [before, hb, Ne.symm ne]
      · simp [before, ha, hb]
        apply ih
        simpa [List.mem_cons, Ne.symm ha, Ne.symm hb] using h

theorem before_cut (pre post : List α) (x y : α) (h : x ∉ pre) :
    before y x (pre ++ x :: post) = decide (y ∈ pre) := by
  induction pre with
  | nil => simp [before]
  | cons a pre ih =>
    simp only [List.mem_cons, not_or] at h
    simp [before, Ne.symm h.1, ih h.2, eq_comm]

def rank (x : α) (l : List α) : ℕ := l.idxOf x + 1

def front (x : α) (l : List α) : List α := x :: l.erase x

def cost (x : α) (l : List α) : ℕ := 2 * rank x l - 1

theorem access_split (x : α) (l : List α) (h : x ∈ l) :
    ∃ pre post, l = pre ++ x :: post ∧ x ∉ pre := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    by_cases eq : y = x
    · subst y
      exact ⟨[], ys, rfl, by simp⟩
    · have h' : x ∈ ys := by simpa [Ne.symm eq] using h
      obtain ⟨pre, post, rfl, hp⟩ := ih h'
      exact ⟨y :: pre, post, rfl, by simp [Ne.symm eq, hp]⟩

theorem rank_cut (pre post : List α) (x : α) (h : x ∉ pre) :
    rank x (pre ++ x :: post) = pre.length + 1 := by
  simp [rank, List.idxOf_append, h]

theorem front_cut (pre post : List α) (x : α) (h : x ∉ pre) :
    front x (pre ++ x :: post) = x :: (pre ++ post) := by
  simp [front, List.erase_append, h]

theorem front_perm (x : α) (l : List α) (h : x ∈ l) : (front x l).Perm l := by
  obtain ⟨pre, post, rfl, hp⟩ := access_split x l h
  rw [front_cut _ _ _ hp]
  exact List.perm_middle.symm

omit [DecidableEq α] in
theorem pairSum_nonneg (w : α → α → ℤ) (h : ∀ a b, 0 ≤ w a b) (l : List α) :
    0 ≤ pairSum w l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    apply add_nonneg _ ih
    exact List.sum_nonneg fun n hn => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hn
      exact h x a

theorem inversions_nonneg (l q : List α) : 0 ≤ inversions l q :=
  pairSum_nonneg _ (by intro a b; unfold charge; split <;> decide) _

omit [DecidableEq α] in
theorem pairSum_congr_on (w v : α → α → ℤ) (l : List α)
    (h : ∀ a ∈ l, ∀ b ∈ l, w a b = v a b) :
    pairSum w l = pairSum v l := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    have he : xs.map (w a) = xs.map (v a) :=
      List.map_congr_left (fun b hb => h a List.mem_cons_self b (List.mem_cons_of_mem _ hb))
    simp [pairSum, he, ih (fun b hb c hc => h b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc))]

omit [DecidableEq α] in
theorem sumZeros (xs : List α) : (xs.map (fun _ => (0:ℤ))).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; rfl

theorem pairSum_self (l : List α) (h : l.Nodup) : inversions l l = 0 := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨na, nd⟩ := List.nodup_cons.mp h
    have z : ((xs.map (charge (a :: xs) a)).sum) = 0 := by
      have e : xs.map (charge (a :: xs) a) = xs.map (fun _ => (0 : ℤ)) :=
        List.map_congr_left (fun b _ => by simp [charge, before])
      rw [e,sumZeros]
    have he : pairSum (charge (a :: xs)) xs = pairSum (charge xs) xs := by
      apply pairSum_congr_on
      intro b hb c hc
      have nb : a ≠ b := fun he => na (he ▸ hb)
      have nc : a ≠ c := fun he => na (he ▸ hc)
      simp [charge, before, nb, nc]
    simp only [inversions, pairSum, z, he, zero_add]
    exact ih nd

omit [DecidableEq α] in
theorem pairSum_move (w : α → α → ℤ) (p s : List α) (x : α) :
    pairSum w (x :: (p ++ s)) = pairSum w (p ++ x :: s) +
      (p.map (fun y => w x y - w y x)).sum := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [List.cons_append, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
      pairSum] at ⊢
    have e : pairSum w (p ++ s) + ((p.map (w x)).sum + (s.map (w x)).sum) =
        pairSum w (p ++ x :: s) + (p.map fun y => w x y - w y x).sum := by
      simpa only [pairSum, List.map_append, List.sum_append, add_comm] using ih
    omega

omit [DecidableEq α] in
theorem indicator_sum (l : List α) (p : α → Bool) :
    (l.map (fun y => if p y then (1:ℤ) else 0)).sum = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons y l ih => cases h : p y <;> simp [h, ih, add_comm]

theorem difference_count (p q : List α) (x : α) (hp : x ∉ p) (hq : x ∈ q) :
    (p.map (fun y => charge q x y - charge q y x)).sum =
      2 * ((p.filter (fun y => before y x q)).length : ℤ) - p.length := by
  induction p with
  | nil => simp
  | cons y p ih =>
    obtain ⟨hxy, hp'⟩ := not_or.mp (by simpa only [List.mem_cons] using hp)
    have e := before_pair q (Ne.symm hxy) (Or.inr hq)
    cases h : before y x q
    · have v : before x y q = true := by simpa [h] using e.symm
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      rw [ih hp']
      simp [charge, h, v]
      omega
    · have v : before x y q = false := by simpa [h] using e.symm
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      rw [ih hp']
      simp [charge, h, v]
      omega

theorem first_step (l q : List α) (x : α) (hl : l.Nodup)
    (hx : x ∈ l) (hy : x ∈ q) :
    (cost x l : ℤ) + 2 * inversions (front x l) q ≤
      4 * (rank x q : ℤ) + 2 * inversions l q := by
  obtain ⟨p, s, rfl, hp⟩ := access_split x l hx
  obtain ⟨u, v, rfl, hu⟩ := access_split x q hy
  have nd := (List.nodup_append.mp hl).1
  have nl : (p.filter (fun y => before y x (u ++ x :: v))).length ≤ u.length := by
    have sub : (p.filter (fun y => before y x (u ++ x :: v))).toFinset ⊆ u.toFinset := by
      intro y h
      simp only [List.mem_toFinset, List.mem_filter, before_cut _ _ _ _ hu, decide_eq_true_eq] at h
      simpa using h.2
    have e := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup (nd.filter _)] at e
    exact e.trans (List.toFinset_card_le u)
  have dm := difference_count p (u ++ x :: v) x hp hy
  have move := pairSum_move (charge (u ++ x :: v)) p s x
  rw [front_cut _ _ _ hp, cost, rank_cut _ _ _ hp, rank_cut _ _ _ hu]
  unfold inversions
  rw [move, dm]
  omega

theorem before_swap_rise (p s : List α) (a b x y : α) :
    before y x (p ++ b :: a :: s) = true →
    before y x (p ++ a :: b :: s) = true ∨ (x = a ∧ y = b) := by
  induction p with
  | nil =>
    by_cases ha : a = x <;> by_cases hb : b = x <;>
      by_cases hc : a = y <;> by_cases hd : b = y <;>
      simp [before, ha, hb, hc, hd] <;> aesop
  | cons z p ih =>
    by_cases hx : z = x
    · simp [before, hx]
    · by_cases hy : z = y
      · simp only [List.cons_append,before,if_neg hx, if_pos hy]
        exact fun _ => Or.inl trivial
      · simpa [before, hx, hy] using ih

omit [DecidableEq α] in
theorem pairSum_add (w v : α → α → ℤ) (l : List α) :
    pairSum (fun a b => w a b + v a b) l = pairSum w l + pairSum v l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [pairSum, ih]
    have eq (l : List α) : (l.map (fun b => w x b + v x b)).sum =
        (l.map (w x)).sum + (l.map (v x)).sum := by
      induction l with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega
    rw [eq]
    omega

omit [DecidableEq α] in
theorem pairSum_mono (w v : α → α → ℤ) (l : List α) (h : ∀ a b, w a b ≤ v a b) :
    pairSum w l ≤ pairSum v l := by
  have row (a : α) (xs : List α) : (xs.map (w a)).sum ≤ (xs.map (v a)).sum := by
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      simpa only [List.map_cons, List.sum_cons] using add_le_add (h a b) ih
  induction l with
  | nil => rfl
  | cons a l ih => exact add_le_add (row a l) ih

def pins (a b x y : α) : ℤ := if x = a ∧ y = b then 1 else 0

theorem pins_absent (a b : α) (xs : List α) (h : a ∉ xs) : pairSum (pins a b) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨neq,na⟩ := not_or.mp (by simpa only [List.mem_cons] using h)
    simp only [pairSum, ih na, add_zero]
    have e : xs.map (pins a b x) = xs.map (fun _ => (0:ℤ)) :=
      List.map_congr_left (fun y _ => by simp [pins, Ne.symm neq])
    rw [e,sumZeros]

theorem pins_single (a b : α) (xs : List α) (nd : xs.Nodup) :
    pairSum (pins a b) xs ≤ 1 := by
  induction xs with
  | nil => simp [pairSum]
  | cons x xs ih =>
    obtain ⟨nx, nx'⟩ := List.nodup_cons.mp nd
    by_cases he : x = a
    · subst x
      simp only [pairSum, pins_absent a b xs nx, add_zero, pins, true_and]
      have calcSum := indicator_sum xs (fun x => decide (x = b))
      simp only [decide_eq_true_eq] at calcSum
      change (xs.map (fun x => if a = a ∧ x = b then (1:ℤ) else 0)).sum ≤ 1
      simp only [true_and, eq_self]
      rw [calcSum]
      have hsub : (xs.filter fun x => decide (x = b)).toFinset ⊆ {b} := by
        intro x hx
        have eq := (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
        simpa using eq
      have hb := Finset.card_le_card hsub
      rw [Finset.card_singleton, List.toFinset_card_of_nodup (nx'.filter _)] at hb
      exact_mod_cast hb
    · have e : xs.map (pins a b x) = xs.map (fun _ => (0:ℤ)) :=
        List.map_congr_left (fun y _ => by simp [pins, he])
      simpa only [pairSum,e,sumZeros,zero_add] using ih nx'

theorem inv_swap_right (l p s : List α) (a b : α) (nl : l.Nodup) :
    inversions l (p ++ b :: a :: s) ≤ inversions l (p ++ a :: b :: s) + 1 := by
  have point (x y : α) : charge (p ++ b :: a :: s) x y ≤
        charge (p ++ a :: b :: s) x y + pins a b x y := by
    cases e : before y x (p ++ b :: a :: s)
    · simp only [charge,e,Bool.false_eq_true,if_false]
      unfold pins
      split <;> split <;> decide
    · rcases before_swap_rise p s a b x y e with h | ⟨rfl,rfl⟩
      · simp only [charge,e,h,if_true]
        unfold pins
        split <;> decide
      · simp only [charge,e,if_true,pins,and_self]
        split <;> decide
  unfold inversions
  calc
    _ ≤ pairSum (fun x y => charge (p ++ a :: b :: s) x y + pins a b x y) l :=
      pairSum_mono _ _ _ point
    _ ≤ _ := by rw [pairSum_add]; exact add_le_add_left (pins_single _ _ _ nl) _

/-- A competitor's reordering is an explicit sequence of swaps, one count
per adjacent transposition. -/
inductive Swaps : List α → List α → ℕ → Prop where
  | done (xs) : Swaps xs xs 0
  | step {p s : List α} {a b : α} {out} {k} :
      Swaps (p ++ b :: a :: s) out k → Swaps (p ++ a :: b :: s) out (k+1)

omit [DecidableEq α] in
theorem Swaps.perm {xs ys : List α} {n : ℕ} (h : Swaps xs ys n) : xs.Perm ys := by
  induction h with
  | done => exact .refl _
  | @step p s a b out k _ ih =>
    exact ((List.Perm.swap b a s).append_left p).trans ih

/-- A paid adjacent swap can change the scaled potential by at most two
units in either direction. -/
theorem adjacent_potential_change (l p s : List α) (a b : α) (nl : l.Nodup) :
    -2 ≤ 2 * inversions l (p ++ b :: a :: s) - 2 * inversions l (p ++ a :: b :: s) ∧
    2 * inversions l (p ++ b :: a :: s) - 2 * inversions l (p ++ a :: b :: s) ≤ 2 := by
  have h₁ := inv_swap_right l p s a b nl
  have h₂ := inv_swap_right l p s b a nl
  exact ⟨by omega, by omega⟩

theorem swaps_inversions (l : List α) (nd : l.Nodup) {xs ys : List α} {k : ℕ} (h : Swaps xs ys k) :
    inversions l ys ≤ inversions l xs + k := by
  induction h with
  | done => simp
  | @step p s a b out k _ ih =>
    have h := inv_swap_right l p s a b nd
    omega

theorem competitive_step (l q q' : List α) (x : α) (nl : l.Nodup) (hx : x ∈ l)
    (hy : x ∈ q) (j : ℕ) (s : Swaps q q' j) :
    (cost x l : ℤ) + 2 * inversions (front x l) q' ≤
      4 * (rank x q + j : ℕ) + 2 * inversions l q := by
  have c := first_step l q x nl hx hy
  have n' := (front_perm _ _ hx).nodup_iff.mpr nl
  have hs := swaps_inversions (front x l) n' s
  rw [Int.natCast_add]
  omega

/-- A run records both outputs and the two total costs. -/
inductive Run [DecidableEq α] : List α → List α → List α → List α → List α → ℕ → ℕ → Prop where
  | done (l q : List α) : Run l q [] l q 0 0
  | step {l q q' l' q'' : List α} {x : α} {xs : List α} {j mc hc : ℕ} :
      x ∈ l → x ∈ q → Swaps q q' j → Run (front x l) q' xs l' q'' mc hc →
      Run l q (x :: xs) l' q'' (cost x l + mc) (rank x q + j + hc)

theorem run_bound {l q xs l' q' : List α} {mc hc : ℕ} (h : Run l q xs l' q' mc hc)
    (nd : l.Nodup) : (mc : ℤ) + 2 * inversions l' q' ≤ 4 * hc + 2 * inversions l q := by
  induction h with
  | done => simp
  | @step l q q₀ l' q' x xs j mc hc hx hy swaps rest ih =>
    have n' := (front_perm _ _ hx).nodup_iff.mpr nd
    have e := competitive_step l q q₀ x nd hx hy j swaps
    have h := ih n'
    push_cast at e ⊢
    omega

theorem four_competitive {initial xs l q : List α} {mc hc : ℕ}
    (nd : initial.Nodup) (run : Run initial initial xs l q mc hc) :
    mc ≤ 4 * hc := by
  have h := run_bound run nd
  have hn := inversions_nonneg l q
  rw [pairSum_self _ nd] at h
  omega

/-- The adversary repeatedly requests the current final item. H's response
may depend on all past requests through its state, but it preserves keys. -/
def adversarialAccess (fallback : α) (next : α → List α → List α) :
    ℕ → List α → List α × ℕ
  | 0, _ => ([],0)
  | n+1, l =>
    let x := l.getLastD fallback
    let r := adversarialAccess fallback next n (next x l)
    (x :: r.1, rank x l + r.2)

theorem rank_last (fallback : α) (l : List α) (hn : l ≠ []) (nd : l.Nodup) :
    rank (l.getLastD fallback) l = l.length := by
  induction l using List.reverseRecOn with
  | nil => exact (hn rfl).elim
  | append_singleton pre x ih =>
    have hd := List.nodup_append.mp nd
    have hx : x ∉ pre := fun hx => hd.2.2 hx (by simp)
    rw [show (pre ++ [x]).getLastD fallback = x by simp]
    simpa using rank_cut pre [] x hx

theorem online_lower (fallback : α) (next : α → List α → List α)
    (perm : ∀ x l, (next x l).Perm l) (m : ℕ) (l : List α) (hn : l ≠ []) (nd : l.Nodup) :
    (adversarialAccess fallback next m l).2 = m * l.length := by
  induction m generalizing l with
  | zero => simp [adversarialAccess]
  | succ m ih =>
    have h := perm (l.getLastD fallback) l
    have hn' : next (l.getLastD fallback) l ≠ [] :=
      fun he => hn (List.length_eq_zero_iff.mp (h.length_eq.symm.trans (congrArg List.length he)))
    simp only [adversarialAccess, rank_last fallback l hn nd, ih _ hn' (h.nodup_iff.mpr nd),
      h.length_eq, Nat.succ_mul, Nat.add_comm]

end CLRS.Amortized.MoveToFront
