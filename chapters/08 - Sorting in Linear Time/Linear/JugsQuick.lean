import Linear.Jugs

/-! # Cross-color quick partitioning -/
namespace CLRS.Linear.Jugs

variable {R B X : Type*}

structure Buckets (X : Type*) where
  low : List X
  mid : List X
  high : List X

/-- Each item gets one ternary comparison. -/
def split (tag : X → Ordering) : List X → Buckets X
  | [] => ⟨[],[],[]⟩
  | x :: xs =>
    let s := split tag xs
    match tag x with
    | .lt => ⟨x::s.low,s.mid,s.high⟩
    | .eq => ⟨s.low,x::s.mid,s.high⟩
    | .gt => ⟨s.low,s.mid,x::s.high⟩

theorem split_filters (tag : X → Ordering) (xs : List X) :
    split tag xs =
      ⟨xs.filter (fun x => tag x == .lt),xs.filter (fun x => tag x == .eq),
        xs.filter (fun x => tag x == .gt)⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : tag x <;> simp [split,h,ih]

def select (r : R) (rs : List R) (i : ℕ) : R × List R :=
  let p := i % (r::rs).length
  ((r::rs)[p]?.getD r,(r::rs).eraseIdx p)

theorem select_perm (r : R) (rs : List R) (i : ℕ) :
    ((select r rs i).1 :: (select r rs i).2).Perm (r::rs) := by
  let l := r::rs
  let k := i % l.length
  have hk : k < l.length := Nat.mod_lt _ (by simp [l])
  change (l[k]?.getD r :: l.eraseIdx k).Perm l
  rw [List.getElem?_eq_getElem hk]
  exact List.getElem_cons_eraseIdx_perm hk

theorem select_len (r : R) (rs : List R) (i : ℕ) : (select r rs i).2.length = rs.length := by
  have h := (select_perm r rs i).length_eq
  simpa only [List.length_cons,Nat.add_right_cancel_iff] using h

/-- A random index is supplied at each recursion node. Only red-blue
comparisons occur. Invalid inputs with no matching blue pivot return no
matches for that branch. The specifications below establish this case
cannot occur on valid inputs. -/
def quick (test : R → B → Ordering) (tape : ℕ → ℕ) (j : ℕ) :
    (rs : List R) → List B → List (R × B) × ℕ
  | [], _ => ([],0)
  | r::rs, bs =>
    let c := select r rs (tape j)
    let bl := split (fun b => (test c.1 b).swap) bs
    match bl.mid with
    | [] => ([],bs.length)
    | b::_ =>
      let re := split (fun r => test r b) c.2
      let l := quick test tape (2*j) re.low bl.low
      let h := quick test tape (2*j+1) re.high bl.high
      (l.1 ++ (c.1,b)::h.1, bs.length + c.2.length + l.2 + h.2)
termination_by rs => rs.length
decreasing_by
  all_goals
    simp only [split_filters]
    have a := List.length_filter_le (fun z => test z b == .lt) c.2
    have d := List.length_filter_le (fun z => test z b == .gt) c.2
    have e : c.2.length = rs.length := select_len r rs (tape j)
    dsimp only [c] at *
    simp only [List.length_cons]
    omega

theorem red_low (rv : R → ℕ) (bv : B → ℕ) (b : B) (rs : List R) :
    (split (fun r => cross rv bv r b) rs).low =
      rs.filter (fun r => decide (rv r < bv b)) := by
  rw [split_filters]
  change List.filter _ rs = List.filter _ rs
  congr 1
  funext a
  exact Bool.eq_iff_iff.mpr (by simp [cross,compare_lt_iff_lt])

theorem red_high (rv : R → ℕ) (bv : B → ℕ) (b : B) (rs : List R) :
    (split (fun r => cross rv bv r b) rs).high =
      rs.filter (fun r => decide (bv b < rv r)) := by
  rw [split_filters]
  change List.filter _ rs = List.filter _ rs
  congr 1
  funext a
  exact Bool.eq_iff_iff.mpr (by simp [cross,compare_gt_iff_gt])

theorem blue_low (rv : R → ℕ) (bv : B → ℕ) (r : R) (bs : List B) :
    (split (fun b => (cross rv bv r b).swap) bs).low =
      bs.filter (fun b => decide (bv b < rv r)) := by
  rw [split_filters]
  change List.filter _ bs = List.filter _ bs
  congr 1
  funext b
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq]
  calc
    _ ↔ cross rv bv r b = .gt := by cases cross rv bv r b <;> decide
    _ ↔ _ := compare_gt_iff_gt

theorem blue_high (rv : R → ℕ) (bv : B → ℕ) (r : R) (bs : List B) :
    (split (fun b => (cross rv bv r b).swap) bs).high =
      bs.filter (fun b => decide (rv r < bv b)) := by
  rw [split_filters]
  change List.filter _ bs = List.filter _ bs
  congr 1
  funext b
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq,← compare_lt_iff_lt (a:=rv r) (b:=bv b)]
  unfold cross
  cases compare (rv r) (bv b) <;> decide

theorem blue_mid (rv : R → ℕ) (bv : B → ℕ) (r : R) (bs : List B) :
    (split (fun b => (cross rv bv r b).swap) bs).mid =
      bs.filter (fun b => cross rv bv r b == .eq) := by
  rw [split_filters]
  change List.filter _ bs = List.filter _ bs
  congr 1
  funext b
  cases cross rv bv r b <;> rfl


theorem split_perm (tag : X → Ordering) (xs : List X) :
    let b := split tag xs
    (b.low ++ b.mid ++ b.high).Perm xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [split]
    cases h : tag x <;> simp only [h]
    · exact ih.cons x
    · rw [List.append_assoc]
      exact List.perm_middle.trans (by simpa only [List.append_assoc] using ih.cons x)
    · exact (List.perm_middle (l₁ := (split tag xs).low ++ (split tag xs).mid)).trans
        (ih.cons x)

theorem filter_input {rv : R → ℕ} {bv : B → ℕ} {rs : List R} {bs : List B}
    (h : Inputs rv bv rs bs) (P : ℕ → Bool) :
    Inputs rv bv (rs.filter (P ∘ rv)) (bs.filter (P ∘ bv)) := by
  constructor
  · rw [← List.filter_map]; exact (List.filter_sublist ..).nodup h.reds
  · rw [← List.filter_map]; exact (List.filter_sublist ..).nodup h.blues
  · rw [← List.filter_map, ← List.filter_map]; exact h.same.filter P

theorem input_perm_red {rv : R → ℕ} {bv : B → ℕ} {rs rs' : List R} {bs : List B}
    (h : Inputs rv bv rs bs) (p : rs'.Perm rs) : Inputs rv bv rs' bs :=
  ⟨(p.map rv).nodup_iff.mpr h.reds,h.blues,(p.map rv).trans h.same⟩

theorem child_specs {rv : R → ℕ} {bv : B → ℕ} {r : R} {rs : List R} {bs : List B}
    (h : Inputs rv bv (r::rs) bs) :
    let bl := split (fun b => (cross rv bv r b).swap) bs
    ∃ b, bl.mid = [b] ∧ rv r = bv b ∧
      let re := split (fun r => cross rv bv r b) rs
      Inputs rv bv re.low bl.low ∧ Inputs rv bv re.high bl.high ∧
      (re.low ++ r::re.high).Perm (r::rs) ∧ (bl.low ++ b::bl.high).Perm bs := by
  let bl := split (fun b => (cross rv bv r b).swap) bs
  obtain ⟨b,hb⟩ := left_match rv bv (r::rs) bs h r (by simp)
  have he : bl.mid = [b] := (blue_mid rv bv r bs).trans hb
  have hm : b ∈ bs.filter (fun b => cross rv bv r b == .eq) := by simp [hb]
  have hv : rv r = bv b := by simpa [eq_cross] using (List.mem_filter.mp hm).2
  let re := split (fun r => cross rv bv r b) rs
  have nd : rv r ∉ rs.map rv := (List.nodup_cons.mp h.reds).1
  have re0 : re.mid = [] := by
    change (split (fun r => cross rv bv r b) rs).mid = []
    rw [split_filters]
    apply List.filter_eq_nil_iff.mpr
    intro x hx ex
    have e : rv x = bv b := by simpa [eq_cross] using ex
    exact nd (List.mem_map.mpr ⟨x,hx,e.trans hv.symm⟩)
  have pl : Inputs rv bv re.low bl.low := by
    have hh := filter_input h (fun n => decide (n < rv r))
    simpa [re,bl,red_low,blue_low,← hv,Function.comp_def] using hh
  have pr : Inputs rv bv re.high bl.high := by
    have hh := filter_input h (fun n => decide (rv r < n))
    simpa [re,bl,red_high,blue_high,← hv,Function.comp_def] using hh
  refine ⟨b,he,hv,pl,pr,?_,?_⟩
  · have e := split_perm (fun x => cross rv bv x b) rs
    change (re.low ++ re.mid ++ re.high).Perm rs at e
    rw [re0,List.append_nil] at e
    exact List.perm_middle.trans (e.cons r)
  · have e := split_perm (fun x => (cross rv bv r x).swap) bs
    change (bl.low ++ bl.mid ++ bl.high).Perm bs at e
    simpa [he,List.append_assoc] using e

theorem quick_correct {rv : R → ℕ} {bv : B → ℕ} (tape : ℕ → ℕ) (j : ℕ)
    (rs : List R) (bs : List B) (h : Inputs rv bv rs bs) :
    Matched rv bv rs bs (quick (cross rv bv) tape j rs bs).1 := by
  cases rs with
  | nil =>
    have e := h.same.length_eq
    simp at e
    have e' : bs = [] := List.length_eq_zero_iff.mp e.symm
    subst bs
    simp [quick,Matched]
  | cons r rs =>
    rw [quick]
    let c := select r rs (tape j)
    let bl := split (fun b => (cross rv bv c.1 b).swap) bs
    obtain ⟨b,hb,hv,hl,hr,rp,bp⟩ := child_specs (input_perm_red h (select_perm r rs (tape j)))
    change bl.mid = [b] at hb
    change Matched rv bv (r::rs) bs (match bl.mid with
      | [] => ([],bs.length)
      | b::_ =>
        let re := split (fun r => cross rv bv r b) c.2
        let l := quick (cross rv bv) tape (2*j) re.low bl.low
        let q := quick (cross rv bv) tape (2*j+1) re.high bl.high
        (l.1 ++ (c.1,b)::q.1, bs.length + c.2.length + l.2 + q.2)).1
    rw [hb]
    let re := split (fun r => cross rv bv r b) c.2
    have a : re.low.length ≤ rs.length := by
      rw [show re.low = _ from red_low rv bv b c.2, ← select_len r rs (tape j)]
      exact List.length_filter_le _ _
    have d : re.high.length ≤ rs.length := by
      rw [show re.high = _ from red_high rv bv b c.2, ← select_len r rs (tape j)]
      exact List.length_filter_le _ _
    obtain ⟨h₁,h₂,h₃⟩ := quick_correct tape (2*j) re.low bl.low hl
    obtain ⟨k₁,k₂,k₃⟩ := quick_correct tape (2*j+1) re.high bl.high hr
    refine ⟨?_,?_,?_⟩
    · simp only [List.map_append,List.map_cons]
      exact ((h₁.append_cons c.1 k₁).trans rp).trans (select_perm r rs (tape j))
    · simp only [List.map_append,List.map_cons]
      exact (h₂.append_cons b k₂).trans bp
    · intro p hp
      rcases List.mem_append.mp hp with hi|hi
      · exact h₃ p hi
      · rcases List.mem_cons.mp hi with rfl|hi
        · exact hv
        · exact k₃ p hi
termination_by rs.length
decreasing_by
  all_goals
    subst_vars
    first
    | change re.low.length < (r::rs).length; simp only [List.length_cons]; omega
    | change re.high.length < (r::rs).length; simp only [List.length_cons]; omega

end CLRS.Linear.Jugs
