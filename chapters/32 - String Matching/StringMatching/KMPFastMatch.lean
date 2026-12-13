import StringMatching.KMPMatch
import StringMatching.KMPShortcut

namespace CLRS.StringMatching.KMP

variable {α : Type} [DecidableEq α]

theorem advance_agree (get : ℕ → Option α) (f g : ℕ → ℕ) (q : ℕ) (x : α)
    (same : ∀ i ≤ q, f i = g i) : advance get f q x = advance get g q x := by
  rw [advance.eq_def get f q x,advance.eq_def get g q x,same q le_rfl]
  split
  · rfl
  · split
    · rename_i h
      rw [advance_agree get f g (g q) x (fun i hi => same i (by omega))]
    · rfl
termination_by q
decreasing_by assumption

theorem advance_bound (get : ℕ → Option α) (f : ℕ → ℕ) (q : ℕ) (x : α) :
    (advance get f q x).1 ≤ q+1 := by
  rw [advance]
  split
  · exact le_rfl
  · split
    · exact (advance_bound get f (f q) x).trans (by omega)
    · exact Nat.zero_le _
termination_by q
decreasing_by assumption

/-- Only mismatch transitions use the optimized table. An accepting transition
resumes with the original border to preserve overlapping matches. -/
def scanShortcut (get : ℕ → Option α) (f g : ℕ → ℕ) (m : ℕ) :
    ℕ → ℕ → List α → List ℕ × ℕ
  | _,_,[] => ([],0)
  | i,q,x::xs =>
    let step := advance get g q x
    let tail := scanShortcut get f g m (i+1) (reset m f step.1) xs
    (if step.1 = m then (i+1)::tail.1 else tail.1,step.2+tail.2)

theorem scanShortcut_refines (get : ℕ → Option α) (f g : ℕ → ℕ) (m i q : ℕ)
    (good : ∀ j, 0 < j → j ≤ m → f j < j)
    (special : ∀ j ≤ m, g j = shortcut get f j)
    (ql : q < m) (t : List α) :
    (scanShortcut get f g m i q t).1 = (scan get f m i q t).1 ∧
    (scanShortcut get f g m i q t).2 ≤ (scan get f m i q t).2 := by
  induction t generalizing i q with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x xs ih =>
    let normal := advance get f q x
    let faster := advance get g q x
    have same : faster = advance get (shortcut get f) q x :=
      advance_agree get g _ _ _ (fun j hj => special j (by omega))
    obtain ⟨state,cost⟩ : faster.1 = normal.1 ∧ faster.2 ≤ normal.2 := by
      rw [same]
      exact advance_shortcut get f q x (fun j jp jb => good j jp (by omega))
    have stateBound : normal.1 ≤ m := (advance_bound get f q x).trans (by omega)
    have resetBound : reset m f normal.1 < m := by
      unfold reset
      split
      · rename_i h
        rw [h]
        exact good _ (by omega) le_rfl
      · omega
    obtain ⟨out,tailCost⟩ := ih (i+1) (reset m f normal.1) resetBound
    rw [scan,scanShortcut]
    change (if faster.1 = m then (i+1)::(scanShortcut get f g m (i+1) (reset m f faster.1) xs).1 else _) =
      (if normal.1 = m then (i+1)::(scan get f m (i+1) (reset m f normal.1) xs).1 else _) ∧
      faster.2+(scanShortcut get f g m (i+1) (reset m f faster.1) xs).2 ≤
        normal.2+(scan get f m (i+1) (reset m f normal.1) xs).2
    rw [state,out]
    exact ⟨rfl,Nat.add_le_add cost tailCost⟩

/-- The comparison counter here measures the matching scan. Construction
of the ordinary table and the extra shortcut table is kept separate. -/
def searchShortcut (p t : List α) : List ℕ × ℕ :=
  if p.isEmpty then (List.range (t.length+1),0) else
  let a := p.toArray
  let get := fun i => a[i]?
  let f := read (prepare get p.length).1
  let g := read (shortcuts get f p.length)
  let found := scanShortcut get f g p.length 0 0 t
  (found.1.map (· - p.length), found.2)

theorem searchShortcut_refines (p t : List α) :
    (searchShortcut p t).1 = (search p t).1 ∧ (searchShortcut p t).2 ≤ (search p t).2 := by
  rw [searchShortcut,search]
  split
  · exact ⟨rfl,le_rfl⟩
  · rename_i n
    have pos : 0 < p.length := by cases p <;> simp_all
    let get := fun i : ℕ => p.toArray[i]?
    let f := read (prepare get p.length).1
    let g := read (shortcuts get f p.length)
    have ok := prepare_correct p get (fun _ => List.getElem?_toArray) p.length le_rfl
    have good (j : ℕ) (jp : 0 < j) (jl : j ≤ p.length) : f j < j :=
      (ok j jp jl).bound.trans_lt (by omega)
    obtain ⟨state,cost⟩ := scanShortcut_refines get f g p.length 0 0 good
      (fun j jl => shortcuts_correct get f _ _ jl) pos t
    change ((scanShortcut get f g p.length 0 0 t).1.map _ =
      (scan get f p.length 0 0 t).1.map _) ∧
      (scanShortcut get f g p.length 0 0 t).2 ≤ (prepare get p.length).2+(scan get f p.length 0 0 t).2
    rw [state]
    exact ⟨rfl,cost.trans (Nat.le_add_left _ _)⟩

theorem searchShortcut_correct (p t : List α) (s : ℕ) :
    s ∈ (searchShortcut p t).1 ↔ MatchAt p t s := by
  rw [(searchShortcut_refines _ _).1,search_correct]

end CLRS.StringMatching.KMP
