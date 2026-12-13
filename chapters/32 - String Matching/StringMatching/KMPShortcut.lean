import StringMatching.KMPTable

namespace CLRS.StringMatching.KMP

variable {α : Type} [DecidableEq α]

/-- Optimized failure link π′. A link can skip comparison against a symbol
already known to disagree with the incoming symbol. -/
def shortcut (get : ℕ → Option α) (f : ℕ → ℕ) (q : ℕ) : ℕ :=
  if h : 0 < f q ∧ f q < q ∧ get (f q) = get q then
    shortcut get f (f q)
  else f q
termination_by q
decreasing_by omega

theorem shortcut_le (get : ℕ → Option α) (f : ℕ → ℕ) (q : ℕ)
    (good : ∀ i, 0 < i → i ≤ q → f i < i) :
    shortcut get f q ≤ f q := by
  rw [shortcut]
  split
  · rename_i h
    have r := shortcut_le get f (f q) (fun i ip il => good i ip (by omega))
    exact r.trans (Nat.le_of_lt (good _ h.1 (by omega)))
  · exact le_rfl
termination_by q
decreasing_by omega

theorem shortcut_skips (get : ℕ → Option α) (f : ℕ → ℕ) (q : ℕ) (x : α)
    (good : ∀ i, 0 < i → i ≤ q → f i < i) (miss : get q ≠ some x) :
    (advance get f (shortcut get f q) x).1 = (advance get f (f q) x).1 ∧
    (advance get f (shortcut get f q) x).2 ≤ (advance get f (f q) x).2 := by
  rw [shortcut]
  split
  · rename_i h
    have submiss : get (f q) ≠ some x := h.2.2.symm ▸ miss
    have subgood := good (f q) h.1 (Nat.le_of_lt h.2.1)
    have ih := shortcut_skips get f (f q) x (fun i ip il => good i ip (by omega)) submiss
    have eq : advance get f (f q) x =
        ((advance get f (f (f q)) x).1,(advance get f (f (f q)) x).2+1) := by
      rw [advance]
      simp [submiss,subgood]
    rw [eq]
    exact ⟨ih.1,ih.2.trans (Nat.le_succ _)⟩
  · exact ⟨rfl,le_rfl⟩
termination_by q
decreasing_by omega

theorem advance_shortcut (get : ℕ → Option α) (f : ℕ → ℕ) (q : ℕ) (x : α)
    (good : ∀ i, 0 < i → i ≤ q → f i < i) :
    (advance get (shortcut get f) q x).1 = (advance get f q x).1 ∧
    (advance get (shortcut get f) q x).2 ≤ (advance get f q x).2 := by
  by_cases hit : get q = some x
  · have eq (g : ℕ → ℕ) : advance get g q x = (q+1,1) := by
      rw [advance,if_pos hit]
    rw [eq,eq]
    exact ⟨rfl,le_rfl⟩
  · by_cases qz : q = 0
    · have eq (g : ℕ → ℕ) : advance get g q x = (0,1) := by
        rw [advance]
        simp [show get 0 ≠ some x by simpa [qz] using hit,qz]
      rw [eq,eq]
      exact ⟨rfl,le_rfl⟩
    · have h : f q < q := good q (by omega) le_rfl
      have l : shortcut get f q < q := lt_of_le_of_lt (shortcut_le _ _ _ good) h
      have unfoldOnce (g : ℕ → ℕ) (hg : g q < q) :
          advance get g q x = ((advance get g (g q) x).1,(advance get g (g q) x).2+1) := by
        rw [advance]
        simp [hit,hg]
      rw [unfoldOnce _ l,unfoldOnce _ h]
      have r := advance_shortcut get f (shortcut get f q) x
        (fun i ip il => good i ip (by omega))
      have sk := shortcut_skips get f q x good hit
      exact ⟨r.1.trans sk.1,Nat.add_le_add_right (r.2.trans sk.2) 1⟩
termination_by q
decreasing_by assumption

/-- Cache the optimized link for each preceding state exactly once. -/
def shortcuts (get : ℕ → Option α) (f : ℕ → ℕ) : ℕ → Array ℕ
  | 0 => #[f 0]
  | q+1 =>
    let tab := shortcuts get f q
    tab.push (if 0 < f (q+1) ∧ f (q+1) < q+1 ∧ get (f (q+1)) = get (q+1)
        then read tab (f (q+1)) else f (q+1))

@[simp] theorem shortcuts_size (get : ℕ → Option α) (f : ℕ → ℕ) (q : ℕ) :
    (shortcuts get f q).size = q+1 := by
  induction q with
  | zero => rfl
  | succ q ih => simp [shortcuts,ih]

theorem shortcuts_correct (get : ℕ → Option α) (f : ℕ → ℕ) (q i : ℕ) (h : i ≤ q) :
    read (shortcuts get f q) i = shortcut get f i := by
  induction q generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    simp [shortcuts,read,shortcut]
  | succ q ih =>
    rw [shortcuts]
    by_cases eq : i = q+1
    · subst i
      have push : ∀ x, read ((shortcuts get f q).push x) (q+1) = x :=
        fun x => shortcuts_size get f q ▸ read_push_self _ x
      rw [push,shortcut]
      split
      · rename_i c
        exact ih _ (by omega)
      · rfl
    · have li : i < (shortcuts get f q).size := by simp; omega
      rw [read_push_before _ _ _ li]
      exact ih _ (by omega)

end CLRS.StringMatching.KMP
