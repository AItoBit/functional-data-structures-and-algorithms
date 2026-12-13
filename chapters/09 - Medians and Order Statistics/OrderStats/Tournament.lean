import Mathlib.Data.List.Nodup
import OrderStats.Extrema
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.TakeDrop

/-! # Second smallest by a balanced knockout tournament -/
namespace CLRS.OrderStats.Tournament
variable {α : Type*} [LinearOrder α]

structure Result (α : Type*) where
  winner : α
  losses : List α
  comparisons : ℕ

def matchPair (l r : Result α) : Result α :=
  if l.winner ≤ r.winner then ⟨l.winner,r.winner::l.losses,l.comparisons+r.comparisons+1⟩
  else ⟨r.winner,l.winner::r.losses,l.comparisons+r.comparisons+1⟩

def play (fallback : α) (xs : List α) : Result α :=
  if h : 2 ≤ xs.length then
    let m := (xs.length+1)/2
    matchPair (play fallback (xs.take m)) (play fallback (xs.drop m))
  else ⟨xs.headD fallback,[],0⟩
termination_by xs.length
decreasing_by all_goals simp only [List.length_take,List.length_drop]; omega

structure Certificate (z : Result α) (xs : List α) : Prop where
  member : z.winner ∈ xs
  best : ∀ a ∈ xs, z.winner ≤ a
  losses : ∀ a ∈ z.losses, a ∈ xs ∧ a ≠ z.winner
  covers : ∀ a ∈ xs, a ≠ z.winner → ∃ b ∈ z.losses, b ≤ a
  cost : z.comparisons + 1 = xs.length

theorem match_spec {l r : Result α} {xs ys : List α} (hl : Certificate l xs) (hr : Certificate r ys)
    (disj : ∀ a ∈ xs, a ∉ ys) :
    Certificate (matchPair l r) (xs++ys) := by
  have ne : l.winner ≠ r.winner := fun e => disj l.winner hl.member (by rw [e]; exact hr.member)
  unfold matchPair
  split
  · next le =>
    refine ⟨List.mem_append_left _ hl.member,?_,?_,?_,?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with e|e
      · exact hl.best a e
      · exact le.trans (hr.best a e)
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|e
      · exact ⟨List.mem_append_right _ hr.member,ne.symm⟩
      · exact ⟨List.mem_append_left _ (hl.losses a e).1,(hl.losses a e).2⟩
    · intro a ha hne
      rcases List.mem_append.mp ha with e|e
      · obtain ⟨b,hb,h⟩ := hl.covers a e hne
        exact ⟨b,List.mem_cons_of_mem _ hb,h⟩
      · exact ⟨r.winner,by simp,hr.best a e⟩
    · simp only [List.length_append]
      have := hl.cost
      have := hr.cost
      change l.comparisons+r.comparisons+1+1 = _
      omega
  · next le =>
    have le' := (lt_of_not_ge le).le
    refine ⟨List.mem_append_right _ hr.member,?_,?_,?_,?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with e|e
      · exact le'.trans (hl.best a e)
      · exact hr.best a e
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|e
      · exact ⟨List.mem_append_left _ hl.member,ne⟩
      · exact ⟨List.mem_append_right _ (hr.losses a e).1,(hr.losses a e).2⟩
    · intro a ha hne
      rcases List.mem_append.mp ha with e|e
      · exact ⟨l.winner,by simp,hl.best a e⟩
      · obtain ⟨b,hb,h⟩ := hr.covers a e hne
        exact ⟨b,List.mem_cons_of_mem _ hb,h⟩
    · simp only [List.length_append]
      have := hl.cost
      have := hr.cost
      change l.comparisons+r.comparisons+1+1 = _
      omega

theorem play_spec (fallback : α) (xs : List α) (hne : xs ≠ []) (nd : xs.Nodup) :
    Certificate (play fallback xs) xs := by
  rw [play]
  split
  · rename_i h
    let m := (xs.length+1)/2
    have eq := List.take_append_drop m xs
    have nd' : (xs.take m ++ xs.drop m).Nodup := by rwa [eq]
    have H := List.nodup_append.mp nd'
    have lne : xs.take m ≠ [] := by
      intro e
      have E := congrArg List.length e
      simp only [List.length_take,List.length_nil,m] at E
      omega
    have rne : xs.drop m ≠ [] := by
      intro e
      have E := congrArg List.length e
      simp only [List.length_drop,List.length_nil,m] at E
      omega
    have L := play_spec fallback (xs.take m) lne H.1
    have R := play_spec fallback (xs.drop m) rne H.2.1
    have Q := match_spec L R H.2.2
    rw [eq] at Q
    exact Q
  · rename_i h
    cases xs with
    | nil => exact False.elim (hne rfl)
    | cons x ys =>
      cases ys with
      | nil => exact ⟨by simp,by simp,by simp,by simp,by simp⟩
      | cons y ys => simp at h
termination_by xs.length
decreasing_by all_goals simp only [List.length_take,List.length_drop,m]; omega

theorem loss_bound (fallback : α) (xs : List α) (k : ℕ) (h : xs.length ≤ 2^k) :
    (play fallback xs).losses.length ≤ k := by
  induction k generalizing xs with
  | zero =>
    rw [play,dif_neg (by simp at h; omega)]
    exact le_rfl
  | succ k ih =>
    rw [play]
    split
    · rename_i large
      let m := (xs.length+1)/2
      have p : xs.length ≤ 2^k*2 := h
      have l : (xs.take m).length ≤ 2^k := by simp only [List.length_take,m]; omega
      have r : (xs.drop m).length ≤ 2^k := by simp only [List.length_drop,m]; omega
      have L := ih (xs.take m) l
      have R := ih (xs.drop m) r
      change (matchPair (play fallback (xs.take m)) (play fallback (xs.drop m))).losses.length ≤ k+1
      unfold matchPair
      split <;> simp only [List.length_cons] <;> omega
    · simp

def second (fallback : α) (xs : List α) : Option (α × ℕ) :=
  let z := play fallback xs
  match z.losses with
  | [] => none
  | a::as =>
    let m := Extrema.minimum a as
    some (m.1,z.comparisons+m.2)

theorem second_spec (fallback : α) (xs : List α) (h : 2 ≤ xs.length) (nd : xs.Nodup) :
    ∃ a c, second fallback xs = some (a,c) ∧ a ∈ xs ∧
      a ≠ (play fallback xs).winner ∧
      (∀ y ∈ xs, y ≠ (play fallback xs).winner → a ≤ y) ∧
      c ≤ xs.length + Nat.clog 2 xs.length - 2 := by
  let z := play fallback xs
  have Z := play_spec fallback xs (by rintro rfl; simp at h) nd
  have non (e : z.losses = []) : False := by
    have all (x : α) (hx : x ∈ xs) : x = z.winner := by
      by_contra hn
      obtain ⟨b,hb,_⟩ := Z.covers x hx hn
      rw [e] at hb
      exact List.not_mem_nil hb
    cases xs with
    | nil => simp at h
    | cons x ys =>
      cases ys with
      | nil => simp at h
      | cons y ys =>
        have e : x = y := (all x (by simp)).trans (all y (by simp)).symm
        exact (List.nodup_cons.mp nd).1 (by simp [e])
  unfold second
  dsimp only
  split
  · rename_i e; exact False.elim (non e)
  · rename_i b bs e
    let m := Extrema.minimum b bs
    obtain ⟨mb,ml,mc⟩ := Extrema.minimum_spec b bs
    have ha := Z.losses m.1 (by rw [e]; exact mb)
    have bnd := loss_bound fallback xs (Nat.clog 2 xs.length) (Nat.le_pow_clog (by decide) _)
    change z.losses.length ≤ _ at bnd
    rw [e,List.length_cons] at bnd
    refine ⟨m.1,z.comparisons+m.2,rfl,ha.1,ha.2,?_,?_⟩
    · intro y hy hn
      obtain ⟨v,hv,hv'⟩ := Z.covers y hy hn
      rw [show (play fallback xs).losses = b::bs from e] at hv
      exact (ml v hv).trans hv'
    · have C := Z.cost
      change z.comparisons+1 = _ at C
      change m.2 = _ at mc
      omega

end CLRS.OrderStats.Tournament
