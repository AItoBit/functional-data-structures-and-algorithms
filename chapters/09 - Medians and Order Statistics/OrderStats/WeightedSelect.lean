import OrderStats.WeightedLocation

/-! # Weighted selection by repeated cardinal medians

In a low branch the threshold is unchanged. In a high branch the
threshold loses all weight at or below the pivot. This is equivalent
to carrying the weight of the excluded side into the surviving problem.
Equal-coordinate weights are consumed together.
-/
namespace CLRS.OrderStats.Weighted

open List
variable {α β : Type*} [LinearOrder β]

def below (key : α → β) (xs : List α) (x : β) :=
  xs.filter fun a => decide (key a < x)

def above (key : α → β) (xs : List α) (x : β) :=
  xs.filter fun a => decide (x < key a)

theorem low_below (key : α → β) (w : α → ℝ) (xs : List α) {x y : β} (hy : y < x) :
    low key w (below key xs x) y = low key w xs y := by
  unfold low part below
  rw [List.filter_filter]
  congr 2
  funext a
  by_cases h : key a < y
  · simp [h,lt_trans h hy]
  · simp [h]

theorem upto_below (key : α → β) (w : α → ℝ) (xs : List α) {x y : β} (hy : y < x) :
    upto key w (below key xs x) y = upto key w xs y := by
  unfold upto part below
  rw [List.filter_filter]
  congr 2
  funext a
  by_cases h : key a ≤ y
  · simp [h,lt_of_le_of_lt h hy]
  · simp [h]

theorem part_split (w : α → ℝ) (p q : α → Bool) (xs : List α) :
    part w p xs = part w p (xs.filter q) + part w p (xs.filter fun a => !q a) := by
  have H := part_compl w q (xs.filter p)
  unfold part at *
  rw [List.filter_filter,List.filter_filter] at *
  simp_rw [Bool.and_comm (q _) (p _)] at H
  simp_rw [Bool.and_comm (!(q _)) (p _)] at H
  exact H.symm

private theorem flip_above (key : α → β) (x : β) :
    (fun a => !decide (x < key a)) = (fun a => decide (key a ≤ x)) := by
  funext a
  by_cases h : x < key a <;> simp [h,le_of_not_gt,not_le_of_gt]

theorem low_above (key : α → β) (w : α → ℝ) (xs : List α) {x y : β} (hy : x < y) :
    low key w xs y = low key w (above key xs x) y + upto key w xs x := by
  unfold low above upto
  rw [part_split w (fun a => decide (key a < y)) (fun a => decide (x < key a)) xs,flip_above]
  congr 1
  apply part_eq_mass
  intro a ha
  have h := of_decide_eq_true (List.mem_filter.mp ha).2
  exact decide_eq_true (h.trans_lt hy)

theorem upto_above (key : α → β) (w : α → ℝ) (xs : List α) {x y : β} (hy : x < y) :
    upto key w xs y = upto key w (above key xs x) y + upto key w xs x := by
  unfold upto above
  rw [part_split w (fun a => decide (key a ≤ y)) (fun a => decide (x < key a)) xs,flip_above]
  congr 1
  apply part_eq_mass
  intro a ha
  have h := of_decide_eq_true (List.mem_filter.mp ha).2
  exact decide_eq_true (h.trans hy.le)

/-- Pivot selection with a measured comparison cost. -/
abbrev Pivot (β : Type*) := List β → Option β × ℕ

abbrev Balanced (pick : Pivot β) : Prop :=
  ∀ xs, xs ≠ [] → ∃ x ∈ xs, (pick xs).1 = some x ∧
    (below id xs x).length ≤ xs.length/2 ∧ (above id xs x).length ≤ xs.length/2

noncomputable def run (pick : Pivot β) (key : α → β) (w : α → ℝ) :
    ℕ → List α → ℝ → Option β × ℕ
  | 0,_,_ => (none,0)
  | _+1,[],_ => (none,0)
  | f+1,a::xs,t =>
    let ys := a::xs
    let x := pick (ys.map key)
    let setup := x.2 + ys.length
    match x.1 with
    | none => (none,setup)
    | some p =>
      let lo := below key ys p
      let hi := above key ys p
      let ml := mass w lo
      let mr := mass w ys - mass w hi
      if t ≤ ml then
        let child := run pick key w f lo t
        (child.1,setup + child.2)
      else if mr < t then
        let child := run pick key w f hi (t-mr)
        (child.1,setup + child.2)
      else (some p,setup)

theorem run_cons (pick : Pivot β) (key : α → β) (w : α → ℝ)
    (f : ℕ) (a : α) (xs : List α) (t : ℝ) (p : β)
    (e : (pick ((a::xs).map key)).1 = some p) :
    let ys := a::xs
    let m := (pick (ys.map key)).2 + ys.length
    run pick key w (f+1) ys t =
      if t ≤ low key w ys p then
        let child := run pick key w f (below key ys p) t
        (child.1,m+child.2)
      else if upto key w ys p < t then
        let child := run pick key w f (above key ys p) (t-upto key w ys p)
        (child.1,m+child.2)
      else (some p,m) := by
  dsimp only
  rw [run]
  dsimp only
  rw [e]
  dsimp only
  have H := upto_add_high key w (a::xs) p
  change upto key w (a::xs) p + mass w (above key (a::xs) p) = mass w (a::xs) at H
  have E : mass w (a::xs) - mass w (above key (a::xs) p) = upto key w (a::xs) p := by linarith
  rw [E]
  rfl

theorem below_map (key : α → β) (xs : List α) (x : β) :
    below id (xs.map key) x = (below key xs x).map key := by
  simp [below,List.filter_map,Function.comp_def]

theorem above_map (key : α → β) (xs : List α) (x : β) :
    above id (xs.map key) x = (above key xs x).map key := by
  simp [above,List.filter_map,Function.comp_def]

theorem run_correct (pick : Pivot β) (H : Balanced pick) (key : α → β) (w : α → ℝ)
    (fuel : ℕ) (xs : List α) (t : ℝ) (hf : xs.length ≤ fuel)
    (hw : ∀ a ∈ xs, 0 ≤ w a) (ht : 0 < t) (hm : t ≤ mass w xs) :
    ∃ a ∈ xs, (run pick key w fuel xs t).1 = some (key a) ∧ Crosses key w xs t (key a) := by
  induction fuel generalizing xs t with
  | zero =>
    have e : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [e] at hm
    linarith
  | succ f ih =>
    cases xs with
    | nil => simp at hm; linarith
    | cons a xs =>
      let ys := a::xs
      obtain ⟨p,hp,he,hlo,hhi⟩ := H (ys.map key) (by simp [ys])
      obtain ⟨b,hb,hbkey⟩ := List.mem_map.mp hp
      rw [below_map, List.length_map, List.length_map] at hlo
      rw [above_map, List.length_map, List.length_map] at hhi
      have hlow : (below key ys p).length ≤ f := by simp [ys] at hf hlo ⊢; omega
      have hhigh : (above key ys p).length ≤ f := by simp [ys] at hf hhi ⊢; omega
      have hi_mass : mass w ys - mass w (above key ys p) = upto key w ys p := by
        have h := upto_add_high key w ys p
        change upto key w ys p + mass w (above key ys p) = mass w ys at h
        linarith
      change ∃ a ∈ ys, (run pick key w (f+1) ys t).1 = some (key a) ∧ _
      rw [run_cons pick key w f a xs t p he]
      change ∃ a ∈ ys, _ ∧ Crosses key w ys t (key a)
      by_cases hl : t ≤ low key w ys p
      · have P (z) (hz : z ∈ below key ys p) := List.mem_filter.mp hz
        obtain ⟨z,hz,hzrun,hzlo,hzup⟩ := ih (below key ys p) t hlow
          (fun z hz => hw z (P z hz).1) ht hl
        have hk := of_decide_eq_true (P z hz).2
        refine ⟨z,(P z hz).1,?_,?_⟩
        · rw [if_pos (show t ≤ low key w (a::xs) p from hl)]; exact hzrun
        · rw [Crosses,← low_below key w ys hk,← upto_below key w ys hk]
          exact ⟨hzlo,hzup⟩
      · by_cases hh : upto key w ys p < t
        · have P (z) (hz : z ∈ above key ys p) := List.mem_filter.mp hz
          have hr : t-upto key w ys p ≤ mass w (above key ys p) := by
            rw [← hi_mass]
            linarith
          obtain ⟨z,hz,hzrun,hzlo,hzup⟩ := ih (above key ys p) (t-upto key w ys p) hhigh
            (fun z hz => hw z (P z hz).1) (sub_pos.mpr hh) hr
          have hk := of_decide_eq_true (P z hz).2
          refine ⟨z,(P z hz).1,?_,?_⟩
          · rw [if_neg (show ¬ t ≤ low key w (a::xs) p from hl), if_pos (show upto key w (a::xs) p < t from hh)]; exact hzrun
          · rw [Crosses,low_above key w ys hk,upto_above key w ys hk]
            exact ⟨by linarith,by linarith⟩
        · refine ⟨b,hb,?_,?_⟩
          · rw [if_neg (show ¬ t ≤ low key w (a::xs) p from hl), if_neg (show ¬ upto key w (a::xs) p < t from hh),hbkey]
          · rw [hbkey]
            exact ⟨lt_of_not_ge hl,le_of_not_gt hh⟩

theorem run_work (pick : Pivot β) (H : Balanced pick) (K : ℕ)
    (linear : ∀ xs, (pick xs).2 ≤ K*xs.length) (key : α → β) (w : α → ℝ)
    (fuel : ℕ) (xs : List α) (t : ℝ) :
    (run pick key w fuel xs t).2 ≤ 2*(K+1)*xs.length := by
  induction fuel generalizing xs t with
  | zero => simp [run]
  | succ f ih =>
    cases xs with
    | nil => simp [run]
    | cons a xs =>
      let ys := a::xs
      obtain ⟨p,_,he,hlo,hhi⟩ := H (ys.map key) (by simp [ys])
      rw [below_map,List.length_map,List.length_map] at hlo
      rw [above_map,List.length_map,List.length_map] at hhi
      have pay : (pick (ys.map key)).2 + ys.length ≤ (K+1)*ys.length := by
        have h := linear (ys.map key)
        simp only [List.length_map] at h
        rw [Nat.add_mul,Nat.one_mul]
        omega
      have scale (m : ℕ) (hm : m ≤ ys.length/2) :
          2*(K+1)*m ≤ (K+1)*ys.length := by
        have h : 2*m ≤ ys.length := by omega
        have e := Nat.mul_le_mul_left (K+1) h
        simpa only [Nat.mul_assoc,Nat.mul_comm 2 (K+1)] using e
      rw [run_cons pick key w f a xs t p he]
      change (if t ≤ low key w ys p then (_ : Option β × ℕ) else _).2 ≤ 2*(K+1)*ys.length
      split
      · have child := (ih (below key ys p) t).trans (scale _ hlo)
        change (pick (ys.map key)).2 + ys.length + (run pick key w f (below key ys p) t).2 ≤ _
        rw [Nat.mul_comm 2,Nat.mul_assoc,Nat.two_mul,Nat.mul_add]
        omega
      · split
        · have child := (ih (above key ys p) (t-upto key w ys p)).trans (scale _ hhi)
          change (pick (ys.map key)).2 + ys.length +
            (run pick key w f (above key ys p) (t-upto key w ys p)).2 ≤ _
          rw [Nat.mul_comm 2,Nat.mul_assoc,Nat.two_mul,Nat.mul_add]
          omega
        · change (pick (ys.map key)).2 + ys.length ≤ _
          rw [Nat.mul_comm 2,Nat.mul_assoc,Nat.two_mul,Nat.mul_add]
          omega

noncomputable def linearMedian (pick : Pivot β) (key : α → β) (w : α → ℝ) (xs : List α) :=
  let r := run pick key w xs.length xs (mass w xs/2)
  (r.1,xs.length+r.2)

theorem linear_median_correct (pick : Pivot β) (H : Balanced pick)
    (key : α → β) (w : α → ℝ) (xs : List α)
    (hw : ∀ a ∈ xs, 0 ≤ w a) (hp : 0 < mass w xs) :
    ∃ a ∈ xs, (linearMedian pick key w xs).1 = some (key a) ∧ LowerMedian key w xs (key a) :=
  run_correct pick H key w _ xs _ le_rfl hw (by linarith) (by linarith)

theorem linear_median_work (pick : Pivot β) (H : Balanced pick) (K : ℕ)
    (linear : ∀ xs, (pick xs).2 ≤ K*xs.length) (key : α → β) (w : α → ℝ) (xs : List α) :
    xs.length ≤ (linearMedian pick key w xs).2 ∧
      (linearMedian pick key w xs).2 ≤ (2*(K+1)+1)*xs.length := by
  have B := run_work pick H K linear key w xs.length xs (mass w xs/2)
  unfold linearMedian
  dsimp only
  rw [Nat.add_mul,Nat.one_mul]
  omega

end CLRS.OrderStats.Weighted
