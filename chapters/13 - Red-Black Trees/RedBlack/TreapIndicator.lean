import RedBlack.TreapSpines

namespace CLRS.RedBlack.Treap

variable {κ π : Type*} [LinearOrder κ] [LinearOrder π]

def rightItems : Tree κ π → List (Entry κ π)
  | .empty => []
  | .node _ x r => x :: rightItems r

omit [LinearOrder κ] [LinearOrder π] in
theorem rightItems_length (t : Tree κ π) : (rightItems t).length = rightSpine t := by
  induction t with
  | empty => rfl
  | node l x r hl hr => simp [rightItems, rightSpine, hr]

omit [LinearOrder κ] [LinearOrder π] in
theorem rightItems_mem {t : Tree κ π} {y : Entry κ π} (h : y ∈ rightItems t) : y ∈ inorder t := by
  induction t with
  | empty => exact (List.not_mem_nil h).elim
  | node l x r hl hr =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact mem_node.mpr (Or.inr (Or.inl rfl))
    · exact mem_node.mpr (Or.inr (Or.inr (hr hm)))

theorem in_left {l r : Tree κ π} {x y : Entry κ π}
    (h : Valid (.node l x r)) (hm : y ∈ inorder (.node l x r)) (hk : y.1 < x.1) :
    y ∈ inorder l := by
  rcases mem_node.mp hm with hm | eq | hm
  · exact hm
  · exact (lt_irrefl _ (eq ▸ hk)).elim
  · exact (lt_asymm hk (h.2.2.2.1 y hm)).elim

theorem in_right {l r : Tree κ π} {x y : Entry κ π}
    (h : Valid (.node l x r)) (hm : y ∈ inorder (.node l x r)) (hk : x.1 < y.1) :
    y ∈ inorder r := by
  rcases mem_node.mp hm with hm | eq | hm
  · exact (lt_asymm hk (h.2.2.1 y hm)).elim
  · exact (lt_irrefl _ (eq ▸ hk)).elim
  · exact hm

theorem root_eq_of_key {l r : Tree κ π} {x y : Entry κ π}
    (h : Valid (.node l x r)) (hm : y ∈ inorder (.node l x r)) (hk : y.1 = x.1) :
    y = x := by
  rcases mem_node.mp hm with hm | eq | hm
  · exact ((h.2.2.1 y hm).ne hk).elim
  · exact eq
  · exact ((h.2.2.2.1 y hm).ne' hk).elim

/-- On the right spine, a node has least priority among all nodes with
larger keys in the given subtree. -/
theorem rightItems_iff {t : Tree κ π} (h : Valid t) {y : Entry κ π} (hm : y ∈ inorder t) :
    y ∈ rightItems t ↔ ∀ z ∈ inorder t, y.1 < z.1 → y.2 < z.2 := by
  induction t with
  | empty => exact (List.not_mem_nil hm).elim
  | node l x r hl hr =>
    rcases mem_node.mp hm with hy | rfl | hy
    · have hkey := h.2.2.1 y hy
      constructor
      · intro hp
        rcases List.mem_cons.mp hp with he | hp
        · exact (hkey.ne (congrArg Prod.fst he)).elim
        · exact (lt_asymm hkey (h.2.2.2.1 y (rightItems_mem hp))).elim
      · intro hp
        exact (lt_asymm (hp x (mem_node.mpr (Or.inr (Or.inl rfl))) hkey) (h.2.2.2.2.1 y hy)).elim
    · refine ⟨fun _ z hz hk => h.2.2.2.2.2 z (in_right h hz hk), fun _ => ?_⟩
      simp [rightItems]
    · have hkey := h.2.2.2.1 y hy
      have ne : y ≠ x := fun he => hkey.ne' (congrArg Prod.fst he)
      simp only [rightItems, List.mem_cons, ne, false_or, hr h.2.1 hy]
      constructor
      · intro hmin z hz hk
        exact hmin z (in_right h hz (hkey.trans hk)) hk
      · intro hmin z hz hk
        exact hmin z (mem_node.mpr (Or.inr (Or.inr hz))) hk

def rightOfLeft (k : κ) : Tree κ π → List (Entry κ π)
  | .empty => []
  | .node l x r =>
    if k = x.1 then rightItems l
    else if k < x.1 then rightOfLeft k l else rightOfLeft k r

omit [LinearOrder π] in
theorem rightOfLeft_mem {t : Tree κ π} {k : κ} {y : Entry κ π}
    (hm : y ∈ rightOfLeft k t) : y ∈ inorder t := by
  induction t with
  | empty => exact (List.not_mem_nil hm).elim
  | node l x r hl hr =>
    simp only [rightOfLeft] at hm
    split at hm
    · exact mem_node.mpr (Or.inl (rightItems_mem hm))
    · split at hm
      · exact mem_node.mpr (Or.inl (hl hm))
      · exact mem_node.mpr (Or.inr (Or.inr (hr hm)))

/-- Problem 13-4(f), the two smallest priorities on the closed interval
are those of the new node and the spine node, in that order. -/
theorem right_of_left_iff {t : Tree κ π} (h : Valid t) {x y : Entry κ π}
    (hx : x ∈ inorder t) (hy : y ∈ inorder t) :
    y ∈ rightOfLeft x.1 t ↔
      x.2 < y.2 ∧ y.1 < x.1 ∧ ∀ z ∈ inorder t, y.1 < z.1 → z.1 < x.1 → y.2 < z.2 := by
  induction t with
  | empty => exact (List.not_mem_nil hx).elim
  | node l a r il ir =>
    by_cases atRoot : x.1 = a.1
    · have e := root_eq_of_key h hx atRoot
      subst x
      simp only [rightOfLeft, if_pos rfl]
      constructor
      · intro hm
        have yl := rightItems_mem hm
        exact ⟨h.2.2.2.2.1 y yl, h.2.2.1 y yl,
          fun z hz hyz hza => (rightItems_iff h.1 yl).mp hm z (in_left h hz hza) hyz⟩
      · rintro ⟨_,hk,hmin⟩
        have yl := in_left h hy hk
        exact (rightItems_iff h.1 yl).mpr
          (fun z hz hyz => hmin z (mem_node.mpr (Or.inl hz)) hyz (h.2.2.1 z hz))
    · by_cases goLeft : x.1 < a.1
      · simp only [rightOfLeft, if_neg atRoot, if_pos goLeft]
        have xl := in_left h hx goLeft
        constructor
        · intro hm
          have yl := rightOfLeft_mem hm
          obtain ⟨pri,k,hmin⟩ := (il h.1 xl yl).mp hm
          exact ⟨pri,k,fun z hz hyz hzx => hmin z (in_left h hz (hzx.trans goLeft)) hyz hzx⟩
        · rintro ⟨pri,k,hmin⟩
          have yl := in_left h hy (k.trans goLeft)
          exact (il h.1 xl yl).mpr ⟨pri,k,
            fun z hz hyz hzx => hmin z (mem_node.mpr (Or.inl hz)) hyz hzx⟩
      · simp only [rightOfLeft, if_neg atRoot, if_neg goLeft]
        have goRight := lt_of_le_of_ne (le_of_not_gt goLeft) (Ne.symm atRoot)
        have xr := in_right h hx goRight
        constructor
        · intro hm
          have yr := rightOfLeft_mem hm
          have ky := h.2.2.2.1 y yr
          obtain ⟨pri,k,hmin⟩ := (ir h.2.1 xr yr).mp hm
          exact ⟨pri,k,fun z hz hyz hzx => hmin z (in_right h hz (ky.trans hyz)) hyz hzx⟩
        · rintro ⟨pri,k,hmin⟩
          have yr : y ∈ inorder r := by
            rcases mem_node.mp hy with yl | rfl | yr
            · have := hmin a (mem_node.mpr (Or.inr (Or.inl rfl))) (h.2.2.1 y yl) goRight
              exact (lt_asymm this (h.2.2.2.2.1 y yl)).elim
            · exact (lt_asymm pri (h.2.2.2.2.2 x xr)).elim
            · exact yr
          exact (ir h.2.1 xr yr).mpr ⟨pri,k,
            fun z hz hyz hzx => hmin z (mem_node.mpr (Or.inr (Or.inr hz))) hyz hzx⟩

end CLRS.RedBlack.Treap
