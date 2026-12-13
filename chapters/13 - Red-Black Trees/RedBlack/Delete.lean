import RedBlack.DeleteFix

namespace CLRS.RedBlack.Delete

def cut (c : Color) (t : Tree α) : Result α :=
  if c = .red then ⟨t,false,0⟩
  else if color t = .red then ⟨blacken t,false,0⟩
  else ⟨t,true,0⟩

theorem cut_spec (c : Color) {t : Tree α} (h : Balanced t 0) : Repair (cut c t) (charge c) c := by
  cases c with
  | red => exact ⟨⟨0,h,rfl⟩,(fun he => by cases he),(fun he => by cases he),by simp [cut]⟩
  | black =>
    by_cases ht : color t = .red
    · simp only [cut, Color.noConfusion, if_false, if_pos ht]
      exact ⟨⟨1, blacken_red h ht, rfl⟩, fun _ => blacken_color t, (fun he => by cases he), by simp⟩
    · have hblack : color t = .black := by cases hcol : color t <;> simp_all
      simp only [cut, Color.noConfusion, if_false, if_neg ht]
      exact ⟨⟨0,h,rfl⟩,fun _ => hblack,fun _ => ⟨hblack,rfl⟩,by simp⟩

@[simp] theorem cut_keys (c : Color) (t : Tree α) : inorder (cut c t).tree = inorder t := by
  unfold cut
  split
  · rfl
  · split <;> simp

def liftL (c : Color) (u : Result α) (x : α) (r : Tree α) : Result α :=
  if u.deficit then fixL c u.tree x r else ⟨.node c u.tree x r,false,u.rotations⟩

def liftR (c : Color) (l : Tree α) (x : α) (u : Result α) : Result α :=
  if u.deficit then fixR c l x u.tree else ⟨.node c l x u.tree,false,u.rotations⟩

theorem liftL_spec (c lc : Color) {r : Tree α} {x : α} {u : Result α} {n : ℕ}
    (hu : Repair u n lc) (hr : Balanced r n)
    (redParent : c = .red → lc = .black ∧ color r = .black) :
    Repair (liftL c u x r) (n + charge c) c := by
  obtain ⟨⟨m, hm, hn⟩, hb, _, hrot⟩ := hu
  unfold liftL
  split
  · rename_i h
    rw [h] at hn
    change m+1 = n at hn
    subst n
    exact fixL_spec c hm hr (fun hc => (redParent hc).2)
  · rename_i h
    have e : u.deficit = false := Bool.eq_false_iff.mpr h
    rw [e] at hn
    change m+0 = n at hn
    subst n
    refine ⟨⟨_,join_balanced c hm hr (fun hc => ⟨hb (redParent hc).1,(redParent hc).2⟩),rfl⟩,
      ?_, ?_, hrot⟩
    · intro he; simpa [color] using he
    · intro he; cases he

theorem liftR_spec (c rc : Color) {l : Tree α} {x : α} {u : Result α} {n : ℕ}
    (hl : Balanced l n) (hu : Repair u n rc)
    (redParent : c = .red → color l = .black ∧ rc = .black) :
    Repair (liftR c l x u) (n + charge c) c := by
  obtain ⟨⟨m, hm, hn⟩, hb, _, hrot⟩ := hu
  unfold liftR
  split
  · rename_i h
    rw [h] at hn
    change m+1 = n at hn
    subst n
    exact fixR_spec c hl hm (fun hc => (redParent hc).1)
  · rename_i h
    have e : u.deficit = false := Bool.eq_false_iff.mpr h
    rw [e] at hn
    change m+0 = n at hn
    subst n
    refine ⟨⟨_,join_balanced c hl hm (fun hc => ⟨(redParent hc).1,hb (redParent hc).2⟩),rfl⟩,
      ?_, ?_, hrot⟩
    · intro he; simpa [color] using he
    · intro he; cases he

@[simp] theorem liftL_keys (c : Color) (u : Result α) (x : α) (r : Tree α) :
    inorder (liftL c u x r).tree = inorder u.tree ++ x :: inorder r := by
  unfold liftL
  split <;> simp [fixL_keys, inorder]

@[simp] theorem liftR_keys (c : Color) (l : Tree α) (x : α) (u : Result α) :
    inorder (liftR c l x u).tree = inorder l ++ x :: inorder u.tree := by
  unfold liftR
  split <;> simp [fixR_keys, inorder]

structure MinResult (α : Type*) where
  key : α
  residual : Result α
  visits : Nat

def popMin : Tree α → Option (MinResult α)
  | .empty => none
  | .node c l x r =>
    match l with
    | .empty => some ⟨x, cut c r, 1⟩
    | .node _ _ _ _ => (popMin l).map fun u => ⟨u.key, liftL c u.residual x r, u.visits+1⟩

theorem popMin_empty {t : Tree α} : popMin t = none ↔ t = .empty := by
  induction t with
  | empty => simp [popMin]
  | node c l x r ihl _ =>
    cases l with
    | empty => simp [popMin]
    | node a b d e =>
      rw [popMin.eq_def]
      simp only [Option.map_eq_none_iff, ihl, reduceCtorEq]

theorem popMin_keys {t : Tree α} {u : MinResult α} (h : popMin t = some u) :
    inorder t = u.key :: inorder u.residual.tree ∧ u.visits ≤ height t := by
  induction t generalizing u with
  | empty => simp [popMin] at h
  | node c l x r ihl _ =>
    cases l with
    | empty =>
      simp only [popMin, Option.some.injEq] at h
      cases h
      simp [inorder, height]
    | node a b d e =>
      cases hl : popMin (.node a b d e) with
      | none => cases popMin_empty.mp hl
      | some v =>
        rw [popMin.eq_def] at h
        simp only [hl,Option.map_some,Option.some.injEq] at h
        cases h
        obtain ⟨hk, hw⟩ := ihl hl
        have le : height (.node a b d e) ≤ max (height (.node a b d e)) (height r) :=
          le_max_left ..
        exact ⟨by rw [inorder, hk, liftL_keys]; rfl, by simpa [height] using Nat.succ_le_succ (hw.trans le)⟩

theorem popMin_node_spec {l r : Tree α} {x : α} {c : Color} {n : ℕ}
    (hl : Balanced l n) (hr : Balanced r n)
    (redParent : c = .red → color l = .black ∧ color r = .black)
    (ih : ∀ u, popMin l = some u → Repair u.residual n (color l))
    (u : MinResult α) (h : popMin (.node c l x r) = some u) :
    Repair u.residual (n + charge c) c := by
  cases l with
  | empty =>
    cases hl
    simp only [popMin, Option.some.injEq] at h
    subst u
    simpa using cut_spec c hr
  | node a b d e =>
    cases hlm : popMin (.node a b d e) with
    | none => cases popMin_empty.mp hlm
    | some v =>
      rw [popMin.eq_def] at h
      dsimp only at h
      rw [hlm] at h
      change some ⟨v.key, liftL c v.residual x r, v.visits + 1⟩ = some u at h
      have hh := Option.some.inj h
      clear h
      subst u
      exact liftL_spec c (color (.node a b d e)) (ih v hlm) hr redParent

theorem popMin_spec {t : Tree α} {n : ℕ} (ht : Balanced t n)
    (u : MinResult α) (h : popMin t = some u) : Repair u.residual n (color t) := by
  induction ht generalizing u with
  | empty => simp [popMin] at h
  | red hl hr lc rc ihl _ =>
    exact popMin_node_spec hl hr (fun _ => ⟨lc,rc⟩) ihl u h
  | black hl hr ihl _ =>
    exact popMin_node_spec hl hr (fun he => by cases he) ihl u h

structure Run (α : Type*) where
  residual : Result α
  visits : Nat

def run [LinearOrder α] (k : α) : Tree α → Run α
  | .empty => ⟨⟨.empty,false,0⟩,0⟩
  | .node c l x r =>
    if k < x then
      let u := run k l
      ⟨liftL c u.residual x r,u.visits+1⟩
    else if x < k then
      let u := run k r
      ⟨liftR c l x u.residual,u.visits+1⟩
    else
      match l with
      | .empty => ⟨cut c r,1⟩
      | .node _ _ _ _ =>
        match popMin r with
        | none => ⟨cut c l,1⟩
        | some u => ⟨liftR c l u.key u.residual,u.visits+1⟩

theorem run_node_spec [LinearOrder α] (k : α) {l r : Tree α} {x : α} {c : Color} {n : ℕ}
    (hl : Balanced l n) (hr : Balanced r n)
    (redParent : c = .red → color l = .black ∧ color r = .black)
    (ihl : Repair (run k l).residual n (color l))
    (ihr : Repair (run k r).residual n (color r)) :
    Repair (run k (.node c l x r)).residual (n + charge c) c := by
  rw [run.eq_def]
  dsimp only
  split
  · exact liftL_spec c (color l) ihl hr redParent
  · split
    · exact liftR_spec c (color r) hl ihr redParent
    · cases l with
      | empty =>
        cases hl
        simpa using cut_spec c hr
      | node lc ll lx lr =>
        cases hm : popMin r with
        | none =>
          have he := popMin_empty.mp hm
          subst r
          cases hr
          simpa using cut_spec c hl
        | some u =>
          simp only [hm]
          exact liftR_spec c (color r) hl (popMin_spec hr u hm) redParent

theorem run_spec [LinearOrder α] (k : α) {t : Tree α} {n : ℕ} (ht : Balanced t n) :
    Repair (run k t).residual n (color t) := by
  induction ht with
  | empty => exact ⟨⟨0,.empty,rfl⟩,fun _ => rfl,(fun h => by cases h),by simp [run]⟩
  | red hl hr lc rc ihl ihr => exact run_node_spec k hl hr (fun _ => ⟨lc,rc⟩) ihl ihr
  | black hl hr ihl ihr => exact run_node_spec k hl hr (fun h => by cases h) ihl ihr

theorem run_visits [LinearOrder α] (k : α) (t : Tree α) :
    (run k t).visits ≤ height t := by
  induction t with
  | empty => simp [run,height]
  | node c l x r ihl ihr =>
    rw [run.eq_def]
    dsimp only
    split
    · exact Nat.succ_le_succ (ihl.trans (le_max_left ..))
    · split
      · exact Nat.succ_le_succ (ihr.trans (le_max_right ..))
      · cases l with
        | empty => exact Nat.succ_le_succ (Nat.zero_le _)
        | node lc ll lx lr =>
          cases hm : popMin r with
          | none => simp [height,hm]
          | some u =>
            simp only [hm]
            exact Nat.succ_le_succ ((popMin_keys hm).2.trans (le_max_right ..))


theorem run_keys [LinearOrder α] (k : α) (t : Tree α)
    (sorted : (inorder t).Pairwise (· < ·)) :
    inorder (run k t).residual.tree = (inorder t).erase k := by
  induction t with
  | empty => simp [run, inorder]
  | node c l x r ihl ihr =>
    simp only [inorder] at sorted ⊢
    obtain ⟨hl, hc, hcross⟩ := List.pairwise_append.mp sorted
    obtain ⟨hrx,hr⟩ := List.pairwise_cons.mp hc
    rw [run.eq_def]
    dsimp only
    by_cases hlt : k < x
    · simp only [if_pos hlt, liftL_keys, ihl hl]
      have hnr : k ∉ x :: inorder r := by
        intro hk
        rcases List.mem_cons.mp hk with he | hm
        · subst k; exact lt_irrefl x hlt
        · exact (lt_asymm hlt) (hrx _ hm)
      rw [List.erase_append]
      split
      · rfl
      · rename_i hnl
        simp [List.erase_of_not_mem hnl, List.erase_of_not_mem hnr]
    · rw [if_neg hlt]
      have hnl : k ∉ inorder l := fun hk => hlt (hcross k hk x (List.mem_cons_self ..))
      rw [List.erase_append_right _ hnl]
      by_cases hgt : x < k
      · simp only [if_pos hgt, liftR_keys, ihr hr]
        rw [List.erase_cons_tail (by simpa using hgt.ne)]
      · rw [if_neg hgt]
        have e : k = x := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        subst k
        rw [List.erase_cons_head]
        cases l with
        | empty => simp [inorder]
        | node lc ll lx lr =>
          cases hm : popMin r with
          | none =>
            have he := popMin_empty.mp hm
            subst r
            simp [hm, inorder]
          | some u =>

            dsimp only
            rw [liftR_keys, (popMin_keys hm).1]

/-- Root blackening implements the final recoloring even when the deficit
has propagated all the way to the root. -/
def erase [LinearOrder α] (k : α) (t : Tree α) : Tree α := blacken (run k t).residual.tree

theorem erase_keys [LinearOrder α] (k : α) (t : Tree α)
    (sorted : (inorder t).Pairwise (· < ·)) :
    inorder (erase k t) = (inorder t).erase k := by
  rw [erase, blacken_inorder, run_keys k t sorted]

theorem erase_valid [LinearOrder α] (k : α) {t : Tree α} (ht : Valid t) : Valid (erase k t) := by
  obtain ⟨hs, hc, n, hb⟩ := ht
  obtain ⟨⟨m, hm, _⟩, hbc, _⟩ := run_spec k hb
  refine ⟨?_, blacken_color _, ⟨m, blacken_black hm (hbc hc)⟩⟩
  rw [erase_keys k t hs]
  exact hs.sublist List.erase_sublist

theorem erase_rotations [LinearOrder α] (k : α) {t : Tree α} (ht : Valid t) :
    (run k t).residual.rotations ≤ 3 := by
  obtain ⟨_,_,n,hb⟩ := ht
  exact (run_spec k hb).2.2.2

theorem erase_log_visits [LinearOrder α] (k : α) {t : Tree α} (ht : Valid t) :
    (run k t).visits ≤ 2 * Nat.log 2 (size t + 1) :=
  (run_visits k t).trans (height_bound ht)

end CLRS.RedBlack.Delete
