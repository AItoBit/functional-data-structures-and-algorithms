import DynamicProgramming.LCSRecover

namespace CLRS.DynamicProgramming.LCS.Memo
variable {α : Type*} [DecidableEq α]

abbrev Store := Array (Array (Option ℕ))

def cell (a : Store) (i j : ℕ) := (a.getD i #[]).getD j none

def put (a : Store) (i j v : ℕ) : Store :=
  a.setIfInBounds i ((a.getD i #[]).setIfInBounds j (some v))

def Shape (a : Store) (m n : ℕ) :=
  a.size = m ∧ ∀ i < m, (a.getD i #[]).size = n

def Sound (a : Store) (xs ys : List α) :=
  Shape a (xs.length+1) (ys.length+1) ∧
  ∀ i j v, cell a i j = some v → v = (recurrence (xs.drop i) (ys.drop j)).length

theorem set_getD {β : Type*} (a : Array β) (i j : ℕ) (v d : β) (h : i < a.size) :
    (a.setIfInBounds i v).getD j d = if i=j then v else a.getD j d := by
  simp only [Array.getD, Array.size_setIfInBounds]
  by_cases hj : j < a.size
  · rw [dif_pos hj]
    change (a.setIfInBounds i v)[j]'(by simpa using hj) = _
    rw [Array.getElem_setIfInBounds hj, dif_pos hj]
    rfl
  · rw [dif_neg hj,dif_neg hj,if_neg (by omega)]

theorem put_shape (a : Store) (i j v m n : ℕ) (ha : Shape a m n) (hi : i < m) :
    Shape (put a i j v) m n := by
  refine ⟨by simpa [put] using ha.1,?_⟩
  intro u hu
  unfold put
  rw [set_getD _ _ _ _ _ (ha.1.symm ▸ hi)]
  split
  · rename_i e; subst u
    simpa using ha.2 i hi
  · exact ha.2 u hu

theorem put_cell (a : Store) (i j u w v m n : ℕ) (ha : Shape a m n) (hi : i < m) (hj : j < n) :
    cell (put a i j v) u w = if i=u ∧ j=w then some v else cell a u w := by
  unfold cell put
  rw [set_getD _ _ _ _ _ (ha.1.symm ▸ hi)]
  by_cases e : i=u
  · subst u
    rw [if_pos rfl, set_getD _ _ _ _ _ (show j < (a.getD i #[]).size by rw [ha.2 i hi]; exact hj)]
    simp
  · simp [e]

theorem put_sound (a : Store) (xs ys : List α) (i j v : ℕ) (h : Sound a xs ys)
    (hi : i ≤ xs.length) (hj : j ≤ ys.length)
    (hv : v = (recurrence (xs.drop i) (ys.drop j)).length) :
    Sound (put a i j v) xs ys := by
  refine ⟨put_shape _ _ _ _ _ _ h.1 (by omega),?_⟩
  intro u w z he
  rw [put_cell _ _ _ _ _ _ _ _ h.1 (by omega) (by omega)] at he
  split at he
  · rename_i e
    obtain ⟨rfl,rfl⟩ := e
    cases he
    exact hv
  · exact h.2 _ _ _ he

/-- Top-down length computation with a mutable rectangular memo store. Subproblems
carry suffixes of the inputs, so moving to a child does not copy either input. -/
def run (xs ys : List α) (i j : ℕ) (a : Store) : ℕ × Store :=
  match cell a i j with
  | some v => (v,a)
  | none =>
    let computed :=
      match xs, ys with
      | [], _ | _, [] => (0,a)
      | x::xt, y::yt =>
        if x=y then
          let r := run xt yt (i+1) (j+1) a
          (r.1+1,r.2)
        else
          let r := run xt (y::yt) (i+1) j a
          let q := run (x::xt) yt i (j+1) r.2
          (max r.1 q.1,q.2)
    (computed.1,put computed.2 i j computed.1)
termination_by xs.length+ys.length
decreasing_by all_goals (simp_wf <;> omega)

theorem run_spec (allX allY xs ys : List α) (i j : ℕ) (a : Store)
    (hi : i ≤ allX.length) (hj : j ≤ allY.length)
    (xi : xs = allX.drop i) (yj : ys = allY.drop j)
    (ok : Sound a allX allY) :
    (run xs ys i j a).1 = (recurrence xs ys).length ∧ Sound (run xs ys i j a).2 allX allY := by
  have finish (r : Nat × Store) (hr : r.1 = (recurrence xs ys).length)
      (hs : Sound r.2 allX allY) :
      r.1 = (recurrence xs ys).length ∧ Sound (put r.2 i j r.1) allX allY :=
    ⟨hr,put_sound _ _ _ _ _ _ hs hi hj (by simpa only [← xi,← yj] using hr)⟩
  rw [run.eq_def]
  cases e : cell a i j with
  | some v => exact ⟨by simpa only [← xi,← yj] using ok.2 i j v e,ok⟩
  | none =>
    cases xs with
    | nil =>
      cases ys <;> (exact finish (0,a) (by simp) ok)
    | cons x xt =>
      cases ys with
      | nil => exact finish (0,a) (by simp) ok
      | cons y yt =>
        have hx : i+1 ≤ allX.length := by
          have e := congrArg List.length xi
          simp only [List.length_drop, List.length_cons] at e
          omega
        have hy : j+1 ≤ allY.length := by
          have e := congrArg List.length yj
          simp only [List.length_drop, List.length_cons] at e
          omega
        have xt' : xt = allX.drop (i+1) := by
          rw [← List.drop_drop, ← xi]; rfl
        have yt' : yt = allY.drop (j+1) := by
          rw [← List.drop_drop, ← yj]; rfl
        dsimp only
        by_cases q : x=y
        · rw [if_pos q]
          obtain ⟨eq,ok'⟩ := run_spec allX allY xt yt (i+1) (j+1) a hx hy xt' yt' ok
          refine finish ((run xt yt (i+1) (j+1) a).1+1, (run xt yt (i+1) (j+1) a).2) ?_ ok'
          rw [recurrence_cons, if_pos q,List.length_cons]
          exact congrArg (·+1) eq
        · rw [if_neg q]
          obtain ⟨eq,ok'⟩ := run_spec allX allY xt (y::yt) (i+1) j a hx hj xt' yj ok
          obtain ⟨eq',ok''⟩ := run_spec allX allY (x::xt) yt i (j+1)
            (run xt (y::yt) (i+1) j a).2 hi hy xi yt' ok'
          refine finish (max (run xt (y::yt) (i+1) j a).1 (run (x::xt) yt i (j+1) (run xt (y::yt) (i+1) j a).2).1, (run (x::xt) yt i (j+1) (run xt (y::yt) (i+1) j a).2).2) ?_ ok''
          rw [recurrence_cons, if_neg q]
          dsimp only
          rw [eq,eq']
          unfold longer
          split
          · rename_i h; rw [max_eq_left h]
          · rename_i h; rw [max_eq_right (by omega)]
termination_by xs.length+ys.length
decreasing_by
  all_goals simp_wf
  all_goals
    rw [show xs = x :: xt by assumption, show ys = y :: yt by assumption]
    simp only [List.length_cons]
    omega

def blank (m n : ℕ) : Store := Array.replicate m (Array.replicate n none)

theorem blank_sound (xs ys : List α) : Sound (blank (xs.length+1) (ys.length+1)) xs ys := by
  refine ⟨⟨by simp [blank],fun i hi => by simp [blank,Array.getD,hi]⟩,?_⟩
  intro i j v h
  by_cases hi : i < xs.length+1
  · by_cases hj : j < ys.length+1
    · simp [blank,cell,Array.getD,hi,hj] at h
    · simp [blank,cell,Array.getD,hi,hj] at h
  · simp [blank,cell,Array.getD,hi] at h

def memoized (xs ys : List α) := (run xs ys 0 0 (blank (xs.length+1) (ys.length+1))).1

theorem memoized_correct (xs ys : List α) : memoized xs ys = (recurrence xs ys).length :=
  (run_spec xs ys xs ys 0 0 _ (Nat.zero_le _) (Nat.zero_le _) rfl rfl (blank_sound xs ys)).1

end CLRS.DynamicProgramming.LCS.Memo
