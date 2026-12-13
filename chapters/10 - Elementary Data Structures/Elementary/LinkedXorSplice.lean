import Elementary.LinkedXor
import Mathlib.Data.List.Nodup

namespace CLRS.Elementary.Linked

variable {w : Nat}

theorem xorChain_append (M : XorHeap w) (a b : BitVec w) (pre post : List (BitVec w)) :
    XorChain M a b (pre ++ post) ↔
      XorChain M a (post.headD b) pre ∧ XorChain M (pre.getLastD a) b post := by
  induction pre generalizing a with
  | nil => simp [XorChain]
  | cons p ps ih =>
    have hh : (ps ++ post).headD b = ps.headD (post.headD b) := by cases ps <;> rfl
    simp only [List.cons_append, XorChain, hh, List.getLastD_cons, ih p, and_assoc]

theorem xorChain_congr {M M' : XorHeap w} {a b : BitVec w} {xs : List (BitVec w)}
    (h : XorChain M a b xs) (frame : ∀ i ∈ xs, M' i = M i) :
    XorChain M' a b xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨?_, ih h.2 (fun i hi => frame i (List.mem_cons_of_mem _ hi))⟩
    rw [frame x List.mem_cons_self]
    exact h.1

theorem xorChain_changeFirst {M M' : XorHeap w} {a a' b : BitVec w} (xs : List (BitVec w))
    (h : XorChain M a b xs)
    (update : ∀ x ys, xs = x :: ys → ∀ r, M x = a ^^^ r → M' x = a' ^^^ r)
    (frame : ∀ i ∈ xs.tail, M' i = M i) :
    XorChain M' a' b xs := by
  cases xs with
  | nil => trivial
  | cons x ys => exact ⟨update x ys rfl _ h.1, xorChain_congr h.2 frame⟩

theorem xorChain_changeLast {M M' : XorHeap w} {a b b' : BitVec w} (xs : List (BitVec w))
    (h : XorChain M a b xs)
    (update : ∀ x ys, xs.reverse = x :: ys → ∀ r, M x = r ^^^ b → M' x = r ^^^ b')
    (frame : ∀ i ∈ xs.reverse.tail, M' i = M i) :
    XorChain M' a b' xs := by
  have H := xorChain_changeFirst xs.reverse (xorChain_reverse M a b xs h)
    (a' := b') (fun x ys e r E => by
      rw [BitVec.xor_comm b' r]
      exact update x ys e r (E.trans (BitVec.xor_comm _ _))) frame
  simpa only [List.reverse_reverse] using xorChain_reverse M' b' a xs.reverse H

theorem head_eq_of_cons {xs ys : List (BitVec w)} {x z : BitVec w}
    (h : xs = x :: ys) : xs.headD z = x := by rw [h]; rfl

theorem last_eq_of_reverse_cons {xs ys : List (BitVec w)} {x z : BitVec w}
    (h : xs.reverse = x :: ys) : xs.getLastD z = x := by
  have hh : xs = ys.reverse ++ [x] := by
    simpa [List.reverse_cons] using congrArg List.reverse h
  simp [hh]

theorem xorInsert_frame {M : XorHeap w} {p x q i : BitVec w}
    (hp : i ≠ p) (hq : i ≠ q) (hx : i ≠ x) :
    xorInsert M p x q i = M i := by
  by_cases a : p = (0#w) <;> by_cases b : q = (0#w) <;>
    simp [xorInsert, replaceNeighbor, hp, hq, hx, a, b]

theorem xorDelete_frame {M : XorHeap w} {p x i : BitVec w}
    (hp : i ≠ p) (hq : i ≠ other M p x) :
    xorDelete M p x i = M i := by
  by_cases a : p = (0#w)
  · subst p
    by_cases b : other M (0#w) x = (0#w) <;> simp [xorDelete, replaceNeighbor, hq, b]
  · by_cases b : other M p x = (0#w) <;> simp [xorDelete, replaceNeighbor, hp, hq, a, b]

theorem headD_ne_of_not_mem {xs : List (BitVec w)} {i : BitVec w}
    (H : i ∉ xs) (H0 : i ≠ 0) : i ≠ xs.headD 0 := by
  cases xs with
  | nil => exact H0
  | cons x xs => exact fun he => H (he ▸ List.mem_cons_self)

theorem tail_neq_head {xs : List (BitVec w)} (h : xs.Nodup) {i : BitVec w}
    (m : i ∈ xs.tail) (z : BitVec w) : i ≠ xs.headD z := by
  cases xs with
  | nil => simp at m
  | cons x xs =>
    change i ≠ x
    exact fun he => (List.nodup_cons.mp h).1 (he ▸ m)

theorem mem_of_tail_mem {xs : List (BitVec w)} {i : BitVec w}
    (m : i ∈ xs.tail) : i ∈ xs := by
  cases xs with
  | nil => simp at m
  | cons x xs => exact List.mem_cons_of_mem _ m

theorem lastD_eq_rev_head (xs : List (BitVec w)) (z : BitVec w) :
    xs.getLastD z = xs.reverse.headD z := by
  cases xs with
  | nil => rfl
  | cons x xs => rw [List.getLastD_cons]; simp

private theorem neighbors_separated (pre post : List (BitVec w))
    (distinct : (pre ++ post).Nodup) (nz : 0 ∉ pre ++ post) :
    let p := pre.getLastD 0
    let q := post.headD 0
    (∀ i ∈ pre, i ≠ q) ∧ (∀ i ∈ post, i ≠ p) ∧ (p = q → p = 0) := by
  let p := pre.getLastD 0
  let q := post.headD 0
  have sep := (List.nodup_append.mp distinct).2.2
  have zpre : (0 : BitVec w) ∉ pre := fun H => nz (List.mem_append_left _ H)
  have zpost : (0 : BitVec w) ∉ post := fun H => nz (List.mem_append_right _ H)
  have Npre : ∀ i ∈ pre, i ≠ q := fun i H =>
    headD_ne_of_not_mem (sep H) (fun E => zpre (E ▸ H))
  have Npost : ∀ i ∈ post, i ≠ p := by
    intro i H
    rw [show p = pre.reverse.headD 0 from lastD_eq_rev_head _ _]
    exact headD_ne_of_not_mem (fun m => sep (List.mem_reverse.mp m) H)
      (fun E => zpost (E ▸ H))
  have Npq : p = q → p = 0 := by
    intro he
    cases pre with
    | nil => rfl
    | cons a as =>
      have mp : p ∈ a :: as := by
        dsimp only [p]
        rw [List.getLastD_cons]
        exact List.getLastD_mem_cons
      exact False.elim (Npre p mp he)
  exact ⟨Npre, Npost, Npq⟩

theorem xorInsert_correct (M : XorHeap w) (pre post : List (BitVec w)) (x : BitVec w)
    (valid : XorChain M 0 0 (pre ++ post)) (distinct : (pre ++ post).Nodup)
    (nz : 0 ∉ pre ++ post) (fresh : x ∉ pre ++ post) (hx : x ≠ 0) :
    XorChain (xorInsert M (pre.getLastD 0) x (post.headD 0)) 0 0
      (pre ++ x :: post) := by
  obtain ⟨ndp, ndq, _⟩ := List.nodup_append.mp distinct
  let p := pre.getLastD 0
  let q := post.headD 0
  let M' := xorInsert M p x q
  have zpre : (0 : BitVec w) ∉ pre := fun H => nz (List.mem_append_left _ H)
  have zpost : (0 : BitVec w) ∉ post := fun H => nz (List.mem_append_right _ H)
  obtain ⟨Npre, Npost, Npq⟩ := neighbors_separated pre post distinct nz
  have Nxp : p ≠ x := by
    rw [show p = pre.reverse.headD 0 from lastD_eq_rev_head _ _]
    exact Ne.symm (headD_ne_of_not_mem (fun m => fresh (List.mem_append_left _ (List.mem_reverse.mp m))) hx)
  have Nxq : q ≠ x := Ne.symm (headD_ne_of_not_mem (fun m => fresh (List.mem_append_right _ m)) hx)
  have links := xorInsert_links M p x q Nxp Nxq Npq
  obtain ⟨A, B⟩ := (xorChain_append _ _ _ _ _).mp valid
  apply (xorChain_append _ _ _ _ _).mpr
  refine ⟨?_, links.1, ?_⟩
  · apply xorChain_changeLast pre A
    · intro a as e r H
      have ep : p = a := last_eq_of_reverse_cons e
      have ma : a ∈ pre := List.mem_reverse.mp (e ▸ List.mem_cons_self)
      have za : a ≠ 0 := fun Z => zpre (Z ▸ ma)
      have Hp : M p = r ^^^ q := ep.symm ▸ H
      exact ep ▸ links.2.1 (ep.symm ▸ za) r Hp
    · intro i mi
      apply xorInsert_frame (hq := Npre i (List.mem_reverse.mp (mem_of_tail_mem mi)))
      · simpa only [p, lastD_eq_rev_head] using
          tail_neq_head ((List.reverse_perm pre).nodup_iff.mpr ndp) mi 0
      · exact fun E => fresh (E ▸ List.mem_append_left _ (List.mem_reverse.mp (mem_of_tail_mem mi)))
  · apply xorChain_changeFirst post B
    · intro a as e r H
      have eq : q = a := head_eq_of_cons e
      have ma : a ∈ post := e ▸ List.mem_cons_self
      have za : a ≠ 0 := fun Z => zpost (Z ▸ ma)
      have Hq : M q = p ^^^ r := eq.symm ▸ H
      exact eq ▸ links.2.2 (eq.symm ▸ za) r Hq
    · intro i m
      exact xorInsert_frame (Npost i (mem_of_tail_mem m)) (tail_neq_head ndq m 0)
        (fun E => fresh (E ▸ List.mem_append_right _ (mem_of_tail_mem m)))

theorem xorDelete_correct (M : XorHeap w) (pre post : List (BitVec w)) (x : BitVec w)
    (valid : XorChain M 0 0 (pre ++ x :: post)) (distinct : (pre ++ x :: post).Nodup)
    (nz : 0 ∉ pre ++ x :: post) :
    XorChain (xorDelete M (pre.getLastD 0) x) 0 0 (pre ++ post) := by
  have sub : (pre ++ post).Sublist (pre ++ x :: post) := (List.sublist_cons_self _ _).append_left _
  have dist : (pre ++ post).Nodup := distinct.sublist sub
  have zs : 0 ∉ pre ++ post := fun H => nz (sub.subset H)
  obtain ⟨ndp, ndq, _⟩ := List.nodup_append.mp dist
  let p := pre.getLastD 0
  let q := post.headD 0
  let M' := xorDelete M p x
  have zpre : (0 : BitVec w) ∉ pre := fun H => zs (List.mem_append_left _ H)
  have zpost : (0 : BitVec w) ∉ post := fun H => zs (List.mem_append_right _ H)
  obtain ⟨Npre, Npost, Npq⟩ := neighbors_separated pre post dist zs
  obtain ⟨A, X, B⟩ := (xorChain_append _ _ _ _ _).mp valid
  have next : other M p x = q := other_of_pair M p x q X
  have links := xorDelete_links M p x q X Npq
  apply (xorChain_append _ _ _ _ _).mpr
  constructor
  · apply xorChain_changeLast pre A
    · intro a as e r H
      have ep : p = a := last_eq_of_reverse_cons e
      have ma : a ∈ pre := List.mem_reverse.mp (e ▸ List.mem_cons_self)
      have za : a ≠ 0 := fun Z => zpre (Z ▸ ma)
      have Hp : M p = r ^^^ x := ep.symm ▸ H
      exact ep ▸ links.1 (ep.symm ▸ za) r Hp
    · intro i mi
      apply xorDelete_frame
      · simpa only [p, lastD_eq_rev_head] using
          tail_neq_head ((List.reverse_perm pre).nodup_iff.mpr ndp) mi 0
      · exact next.symm ▸ Npre i (List.mem_reverse.mp (mem_of_tail_mem mi))
  · apply xorChain_changeFirst post B
    · intro a as e r H
      have eq : q = a := head_eq_of_cons e
      have ma : a ∈ post := e ▸ List.mem_cons_self
      have za : a ≠ 0 := fun Z => zpost (Z ▸ ma)
      have Hq : M q = x ^^^ r := eq.symm ▸ H
      exact eq ▸ links.2 (eq.symm ▸ za) r Hq
    · intro i m
      exact xorDelete_frame (Npost i (mem_of_tail_mem m)) (next.symm ▸ tail_neq_head ndq m 0)

end CLRS.Elementary.Linked
