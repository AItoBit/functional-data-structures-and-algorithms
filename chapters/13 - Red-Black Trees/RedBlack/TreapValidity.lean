import RedBlack.Treap

namespace CLRS.RedBlack.Treap

variable {κ π : Type*} [LinearOrder κ] [LinearOrder π]

theorem bubbleLeft_valid {l r : Tree κ π} {x v : Entry κ π}
    (hl : Valid l) (hr : Valid r)
    (lk : ∀ a ∈ inorder l, a.1 < x.1) (rk : ∀ a ∈ inorder r, x.1 < a.1)
    (lp : ∀ a ∈ inorder l, a ≠ v → x.2 < a.2) (rp : ∀ a ∈ inorder r, x.2 < a.2)
    (different : x.2 ≠ v.2) : Valid (bubbleLeft l x r).1 := by
  cases l with
  | empty =>
    exact ⟨hl, hr, lk, rk, fun a ha => (List.not_mem_nil ha).elim, rp⟩
  | node a y b =>
    have hy : y ∈ inorder (.node a y b) := mem_node.mpr (Or.inr (Or.inl rfl))
    have valid_a := hl.1
    have valid_b := hl.2.1
    have kay := hl.2.2.1
    have kyb := hl.2.2.2.1
    have pay := hl.2.2.2.2.1
    have pyb := hl.2.2.2.2.2
    have kyx := lk y hy
    by_cases rot : y.2 < x.2
    · have eq : y = v := by
        by_contra ne
        exact (lt_asymm rot (lp y hy ne)).elim
      have hxb (z) (hz : z ∈ inorder b) : x.2 < z.2 :=
        lp z (mem_node.mpr (Or.inr (Or.inr hz)))
          (fun h => (lt_irrefl _ (show y.2 < y.2 from (h.trans eq.symm) ▸ pyb z hz)))
      simp only [bubbleLeft, if_pos rot]
      refine ⟨valid_a, ⟨valid_b, hr, fun z hz => lk z (mem_node.mpr (Or.inr (Or.inr hz))),
        rk, hxb, rp⟩, kay, ?_, pay, ?_⟩
      · intro z hz
        rcases mem_node.mp hz with hz | rfl | hz
        · exact kyb z hz
        · exact kyx
        · exact kyx.trans (rk z hz)
      · intro z hz
        rcases mem_node.mp hz with hz | rfl | hz
        · exact pyb z hz
        · exact rot
        · exact rot.trans (rp z hz)
    · have hxy : x.2 < y.2 := by
        by_cases eq : y = v
        · exact lt_of_le_of_ne (le_of_not_gt rot) (by simpa [eq] using different)
        · exact lp y hy eq
      simp only [bubbleLeft, if_neg rot]
      refine ⟨hl, hr, lk, rk, ?_, rp⟩
      intro z hz
      rcases mem_node.mp hz with hz | rfl | hz
      · exact hxy.trans (pay z hz)
      · exact hxy
      · exact hxy.trans (pyb z hz)

theorem bubbleRight_valid {l r : Tree κ π} {x v : Entry κ π}
    (hl : Valid l) (hr : Valid r)
    (lk : ∀ a ∈ inorder l, a.1 < x.1) (rk : ∀ a ∈ inorder r, x.1 < a.1)
    (lp : ∀ a ∈ inorder l, x.2 < a.2) (rp : ∀ a ∈ inorder r, a ≠ v → x.2 < a.2)
    (different : x.2 ≠ v.2) : Valid (bubbleRight l x r).1 := by
  cases r with
  | empty =>
    exact ⟨hl, hr, lk, rk, lp, fun a ha => (List.not_mem_nil ha).elim⟩
  | node b y c =>
    have hy : y ∈ inorder (.node b y c) := mem_node.mpr (Or.inr (Or.inl rfl))
    have valid_b := hr.1
    have valid_c := hr.2.1
    have kby := hr.2.2.1
    have kyc := hr.2.2.2.1
    have pby := hr.2.2.2.2.1
    have pyc := hr.2.2.2.2.2
    have kxy := rk y hy
    by_cases rot : y.2 < x.2
    · have eq : y = v := by
        by_contra ne
        exact (lt_asymm rot (rp y hy ne)).elim
      have hxb (z) (hz : z ∈ inorder b) : x.2 < z.2 :=
        rp z (mem_node.mpr (Or.inl hz))
          (fun h => (lt_irrefl _ (show y.2 < y.2 from (h.trans eq.symm) ▸ pby z hz)))
      simp only [bubbleRight, if_pos rot]
      refine ⟨⟨hl, valid_b, lk, fun z hz => rk z (mem_node.mpr (Or.inl hz)), lp, hxb⟩,
        valid_c, ?_, kyc, ?_, pyc⟩
      · intro z hz
        rcases mem_node.mp hz with hz | rfl | hz
        · exact (lk z hz).trans kxy
        · exact kxy
        · exact kby z hz
      · intro z hz
        rcases mem_node.mp hz with hz | rfl | hz
        · exact rot.trans (lp z hz)
        · exact rot
        · exact pby z hz
    · have hxy : x.2 < y.2 := by
        by_cases eq : y = v
        · exact lt_of_le_of_ne (le_of_not_gt rot) (by simpa [eq] using different)
        · exact rp y hy eq
      simp only [bubbleRight, if_neg rot]
      refine ⟨hl, hr, lk, rk, lp, ?_⟩
      intro z hz
      rcases mem_node.mp hz with hz | rfl | hz
      · exact hxy.trans (pby z hz)
      · exact hxy
      · exact hxy.trans (pyc z hz)

theorem insert_valid (v : Entry κ π) (t : Tree κ π) (h : Valid t)
    (key_fresh : ∀ z ∈ inorder t, v.1 ≠ z.1)
    (priority_fresh : ∀ z ∈ inorder t, v.2 ≠ z.2) : Valid (insert v t).1 := by
  induction t with
  | empty => simp [insert, Valid, inorder]
  | node l x r il ir =>
    have hx : x ∈ inorder (.node l x r) := mem_node.mpr (Or.inr (Or.inl rfl))
    have keysL : ∀ z ∈ inorder l, v.1 ≠ z.1 := fun z hz => key_fresh z (mem_node.mpr (Or.inl hz))
    have keysR : ∀ z ∈ inorder r, v.1 ≠ z.1 := fun z hz => key_fresh z (mem_node.mpr (Or.inr (Or.inr hz)))
    have priL : ∀ z ∈ inorder l, v.2 ≠ z.2 := fun z hz => priority_fresh z (mem_node.mpr (Or.inl hz))
    have priR : ∀ z ∈ inorder r, v.2 ≠ z.2 := fun z hz => priority_fresh z (mem_node.mpr (Or.inr (Or.inr hz)))
    by_cases kl : v.1 < x.1
    · simp only [insert, if_pos kl]
      refine bubbleLeft_valid (v:=v) (il h.1 keysL priL) h.2.1 ?_ h.2.2.2.1 ?_ h.2.2.2.2.2
        (Ne.symm (priority_fresh x hx))
      · intro z hz
        rcases (insert_items v z l).mp hz with rfl | hzin
        · exact kl
        · exact h.2.2.1 z hzin
      · intro z hz ne
        exact h.2.2.2.2.1 z ((insert_items v z l).mp hz |>.resolve_left ne)
    · simp only [insert, if_neg kl]
      refine bubbleRight_valid (v:=v) h.1 (ir h.2.1 keysR priR) h.2.2.1 ?_ h.2.2.2.2.1 ?_
        (Ne.symm (priority_fresh x hx))
      · intro z hz
        rcases (insert_items v z r).mp hz with rfl | hzin
        · exact lt_of_le_of_ne (le_of_not_gt kl) (Ne.symm (key_fresh x hx))
        · exact h.2.2.2.1 z hzin
      · intro z hz ne
        exact h.2.2.2.2.2 z ((insert_items v z r).mp hz |>.resolve_left ne)

end CLRS.RedBlack.Treap
