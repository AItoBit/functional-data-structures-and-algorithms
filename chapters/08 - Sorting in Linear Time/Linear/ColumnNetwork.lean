import Linear.ColumnPermutation

/-! A fixed selection network can replace any of the column sorts. -/
namespace CLRS.Linear.Column

section
variable {α : Type*} [LinearOrder α] {n : ℕ}

theorem exchange_root_min (a : Fin n → α) (i j : Fin n) :
    exchange a (i,j) i ≤ a i := by
  simp [exchange]

theorem exchange_other_grows (a : Fin n → α) (i j k : Fin n) (h : k ≠ i) :
    a k ≤ exchange a (i,j) k := by
  simp only [exchange,h,if_false]
  split
  · next e => rw [e]; exact le_max_right _ _
  · exact le_rfl

theorem exchange_pair_sorted (a : Fin n → α) (i j : Fin n) (h : i ≠ j) :
    exchange a (i,j) i ≤ exchange a (i,j) j := by
  simp only [exchange,if_pos rfl,if_neg h.symm]
  exact (min_le_right _ _).trans (le_max_right _ _)

def passNet (i : Fin n) (w : List (Fin n)) : Network n := w.map (fun j => (i,j))

theorem pass_bounds (i : Fin n) (w : List (Fin n)) (a : Fin n → α)
    (h : ∀ j ∈ w, j ≠ i) :
    execute (passNet i w) a i ≤ a i ∧
      (∀ j, j ≠ i → a j ≤ execute (passNet i w) a j) ∧
      ∀ j ∈ w, execute (passNet i w) a i ≤ execute (passNet i w) a j := by
  induction w generalizing a with
  | nil => simp [passNet,execute]
  | cons j w ih =>
    let b := exchange a (i,j)
    change execute (passNet i w) b i ≤ _ ∧
      (∀ j, j ≠ i → a j ≤ execute (passNet i w) b j) ∧
      ∀ k ∈ j::w, execute (passNet i w) b i ≤ execute (passNet i w) b k
    obtain ⟨hl,hu,mid⟩ := ih b (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have hj := h j (by simp)
    exact ⟨hl.trans (exchange_root_min a i j),fun k hk =>
      (exchange_other_grows a i j k hk).trans (hu k hk),fun k hk => by
        rcases List.mem_cons.mp hk with rfl|e
        · exact hl.trans ((exchange_pair_sorted a i k hj.symm).trans (hu k hj))
        · exact mid k e⟩

def Prefix (p : ℕ) (a : Fin n → α) :=
  ∀ i j, i.val < p → i ≤ j → a i ≤ a j

theorem exchange_prefix {p : ℕ} {a : Fin n → α} (H : Prefix p a)
    (i j : Fin n) (hi : p ≤ i.val) (hj : p ≤ j.val) :
    Prefix p (exchange a (i,j)) := by
  intro x y hx xy
  have xi : x ≠ i := by intro e; subst x; omega
  have xj : x ≠ j := by intro e; subst x; omega
  have hi' : x ≤ i := show x.val ≤ i.val by omega
  have hj' : x ≤ j := show x.val ≤ j.val by omega
  simp only [exchange,xi,xj,if_false]
  split_ifs with h h'
  · exact le_min (H x i hx hi') (H x j hx hj')
  · exact (H x j hx hj').trans (le_max_right _ _)
  · exact H x y hx xy

theorem pass_prefix {p : ℕ} (a : Fin n → α) (H : Prefix p a)
    (i : Fin n) (hi : p ≤ i.val) (w : List (Fin n)) (hw : ∀ j ∈ w, p ≤ j.val) :
    Prefix p (execute (passNet i w) a) := by
  induction w generalizing a with
  | nil => exact H
  | cons j w ih =>
    exact ih _ (exchange_prefix H i j hi (hw j (by simp)))
      (fun j h => hw j (List.mem_cons_of_mem _ h))

def targets (i : Fin n) := (List.finRange n).filter (fun j => decide (i < j))

theorem target_mem (i j : Fin n) : j ∈ targets i ↔ i < j := by
  simp [targets,List.mem_finRange]

def selectionNet (n : ℕ) : ℕ → Network n
  | 0 => []
  | k+1 => selectionNet n k ++ if e : k < n then passNet ⟨k,e⟩ (targets ⟨k,e⟩) else []

theorem selection_prefix (a : Fin n → α) (k : ℕ) (hk : k ≤ n) :
    Prefix k (execute (selectionNet n k) a) := by
  induction k with
  | zero => intro i j h; omega
  | succ k ih =>
    have kn : k < n := by omega
    let i : Fin n := ⟨k,kn⟩
    let b := execute (selectionNet n k) a
    have H := ih (by omega)
    rw [selectionNet,dif_pos kn]
    simp only [execute,List.foldl_append]
    change Prefix (k+1) (execute (passNet i (targets i)) b)
    have hne (j : Fin n) (hj : j ∈ targets i) := (target_mem i j |>.mp hj).ne'
    have hge (j : Fin n) (hj : j ∈ targets i) : k ≤ j.val :=
      Nat.le_of_lt (target_mem i j |>.mp hj)
    have old := pass_prefix b H i le_rfl (targets i) hge
    have hb := (pass_bounds i (targets i) b hne).2.2
    intro x y hx xy
    rcases lt_or_ge x.val k with h|h
    · exact old x y h xy
    · have eq : x = i := Fin.ext (by change x.val = k; omega)
      subst x
      rcases xy.eq_or_lt with rfl|h
      · exact le_rfl
      · exact hb y ((target_mem i y).mpr h)

theorem selection_sorted (a : Fin n → α) :
    execute (selectionNet n n) a = sorted a := by
  obtain ⟨σ,e⟩ := execute_perm (selectionNet n n) a
  have H := selection_prefix a n le_rfl
  have hm : Monotone (a ∘ σ) := by
    rw [← e]
    exact fun i j h => H i j i.isLt h
  rw [e]
  exact Tuple.unique_monotone hm (sorted_mono a)

end

end CLRS.Linear.Column
