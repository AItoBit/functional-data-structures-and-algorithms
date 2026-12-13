import Elementary.LinkedLists
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Induction

namespace CLRS.Elementary.Linked

theorem first_append_singleton (z x : Addr) (xs : List Addr) :
    first z (xs ++ [x]) = first x xs := by cases xs <;> rfl

theorem chain_unchanged {N : Links} {tail : Addr} {xs : List Addr}
    (h : Chain N tail xs) (p v : Addr) (hp : p ∉ xs) :
    Chain (write N p v) tail xs :=
  (chain_congr (fun i hi => (write_other N p i v (fun he => hp (he ▸ hi))).symm)).mp h

/-- Deletion is a constant-size splice once the predecessor is known. -/
theorem unlink_after_chain (N : Links) (tail p x : Addr) (pre post : List Addr)
    (h : Chain N tail (pre ++ p :: x :: post)) (hn : (pre ++ p :: x :: post).Nodup) :
    Chain (unlinkAfter N p) tail (pre ++ p :: post) := by
  obtain ⟨hl, hp, hx, hr⟩ := (chain_append N tail pre (p :: x :: post)).mp h
  have hp' : N p = x := hp
  have hp1 : p ∉ pre := by
    intro hm
    have H := List.nodup_append.mp hn
    exact H.2.2 hm (by simp)
  have hp2 : p ∉ post := fun hm =>
    (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1 (List.mem_cons_of_mem _ hm)
  apply (chain_append _ _ _ _).mpr
  exact ⟨chain_unchanged hl _ _ hp1,
    by simp [Chain, unlinkAfter, hp', hx, chain_unchanged hr _ _ hp2]⟩

/-- A nonempty tail-annotated queue consists of a prefix and the recorded tail. -/
def Ends.Valid (L : Ends) (xs : List Addr) : Prop :=
  L.head = first 0 xs ∧ L.last = xs.getLastD 0 ∧ Chain L.next 0 xs ∧
  xs.Nodup ∧ 0 ∉ xs

theorem enqueue_correct (L : Ends) (xs : List Addr) (v : Ends.Valid L xs)
    (x : Addr) (hx : x ≠ 0) (hf : x ∉ xs) :
    Ends.Valid (L.enqueue x) (xs ++ [x]) := by
  rcases v with ⟨hh, ht, hc, hn, h0⟩
  have nd : (xs ++ [x]).Nodup := by
    apply List.nodup_append.mpr
    simp [hn, hf]
  have z : 0 ∉ xs ++ [x] := by simp [h0, Ne.symm hx]
  cases xs using List.reverseRecOn with
  | nil =>
    simp [Ends.Valid, Ends.enqueue, hh, first, Chain, hx, Ne.symm hx]
  | append_singleton ys a =>
    have ha : a ≠ 0 := by
      intro he
      apply h0
      simp [he]
    have hhead : first a ys ≠ 0 := by
      cases ys with
      | nil => exact ha
      | cons y ys =>
        intro he
        apply h0
        change y = 0 at he
        simp [he]
    have ht' : L.last = a := by simpa using ht
    have hha : L.head = first a ys := hh.trans (first_append_singleton _ _ _)
    have hpx : x ∉ ys := fun hm => hf (List.mem_append_left _ hm)
    have hpa : a ∉ ys := by
      intro hm
      exact (List.nodup_append.mp hn).2.2 hm (by simp)
    have hax : a ≠ x := fun he => hf (by simp [he])
    obtain ⟨hp, _⟩ := (chain_append _ _ _ _).mp hc
    refine ⟨?_, by simp [Ends.enqueue], ?_, nd, z⟩
    · simp [Ends.enqueue, hha, hhead, first_append_singleton]
      cases ys <;> rfl
    · have hnot : L.head ≠ 0 := hha ▸ hhead
      simp only [Ends.enqueue, hnot, if_false, ht', List.append_assoc]
      apply (chain_append _ _ _ _).mpr
      exact ⟨chain_unchanged (chain_unchanged hp _ _ hpa) _ _ hpx,
        by simp [Chain, first, hax]⟩

theorem union_circular_correct (N : Links) (xs ys : List Addr) (a b : Addr)
    (h : (xs ++ [a] ++ ys ++ [b]).Nodup)
    (A : Chain N (first a xs) (xs ++ [a]))
    (B : Chain N (first b ys) (ys ++ [b])) :
    Chain (unionCircular N a b) (first a xs) (xs ++ [a] ++ ys ++ [b]) := by
  have h' : (xs ++ [a] ++ (ys ++ [b])).Nodup := by simpa [List.append_assoc] using h
  obtain ⟨hxa, hyb, hd⟩ := List.nodup_append.mp h'
  have ha : a ∉ xs := fun hm => (List.nodup_append.mp hxa).2.2 hm (by simp)
  have hb : b ∉ ys := fun hm => (List.nodup_append.mp hyb).2.2 hm (by simp)
  have ha' : a ∉ ys := fun hm => hd (by simp) (List.mem_append_left _ hm)
  have hb' : b ∉ xs := fun hm => hd (List.mem_append_left _ hm) (by simp)
  have hab : a ≠ b := fun he => hd (a := a) (by simp) (by simp [he])
  obtain ⟨hx, hNa⟩ := (chain_append _ _ _ _).mp A
  obtain ⟨hy, hNb⟩ := (chain_append _ _ _ _).mp B
  have hNa' : N a = first a xs := hNa.1
  have hNb' : N b = first b ys := hNb.1
  rw [List.append_assoc (xs ++ [a]) ys [b]]
  apply (chain_append _ _ _ _).mpr
  rw [first_append_singleton]
  constructor
  · apply (chain_append _ _ _ _).mpr
    exact ⟨chain_unchanged (chain_unchanged hx _ _ ha) _ _ hb',
      by simp [Chain, first, (union_circular N a b hab).1, hNb']⟩
  · apply (chain_append _ _ _ _).mpr
    exact ⟨chain_unchanged (chain_unchanged hy _ _ ha') _ _ hb,
      by simp [Chain, first, (union_circular N a b hab).2, hNa']⟩

theorem dequeue_correct (L : Ends) (x : Addr) (xs : List Addr)
    (v : Ends.Valid L (x :: xs)) :
    ∃ R, L.dequeue = some (x, R) ∧ Ends.Valid R xs := by
  rcases v with ⟨hh, ht, hc, hn, h0⟩
  have hx : x ≠ 0 := fun h => h0 (h ▸ List.mem_cons_self)
  have hz : 0 ∉ xs := fun h => h0 (List.mem_cons_of_mem _ h)
  let R : Ends := { L with head := first 0 xs, last := if first 0 xs = 0 then 0 else L.last }
  refine ⟨R, ?_, rfl, ?_, hc.2, (List.nodup_cons.mp hn).2, hz⟩
  · have hh' : L.head = x := hh
    simp [Ends.dequeue, pop, hh', hx, hc.1, R]
  · cases xs with
    | nil => simp [R, first]
    | cons y ys =>
      have hy : y ≠ 0 := fun h => hz (h ▸ List.mem_cons_self)
      have ht' : L.last = (y :: ys).getLastD 0 := by
        simpa only [List.getLastD_cons, List.getLastD_eq_getLast?, List.getLast?_cons,
          Option.getD_some] using ht
      simpa only [R, first, List.headD_cons, if_neg hy] using ht'

theorem successor_mem {N : Links} {tail : Addr} {xs : List Addr}
    (h : Chain N tail xs) {p : Addr} (hp : p ∈ xs) :
    N p = tail ∨ N p ∈ xs := by
  induction xs with
  | nil => simp at hp
  | cons x xs ih =>
    rcases List.mem_cons.mp hp with he | hm
    · subst p
      rw [h.1]
      cases xs <;> simp [first]
    · rcases ih h.2 hm with he | hm'
      · exact Or.inl he
      · exact Or.inr (List.mem_cons_of_mem _ hm')

theorem predecessor_scan (N : Links) (tail p x : Addr) (pre post : List Addr)
    (valid : Chain N tail (pre ++ p :: x :: post))
    (distinct : (pre ++ p :: x :: post).Nodup) (endNotMem : tail ∉ pre ++ p :: x :: post) :
    search N N tail x (pre.length + 1) (first tail (pre ++ p :: x :: post)) =
      (p, pre.length + 1) := by
  have hp : Chain N p pre := ((chain_append _ _ _ _).mp valid).1
  have hpx : N p = x := ((chain_append _ _ _ _).mp valid).2.1
  have hxp : p ≠ x := fun he =>
    (List.nodup_cons.mp (List.nodup_append.mp distinct).2.1).1 (by simp [he])
  have hh : ∀ i ∈ pre, N i ≠ x := by
    intro i hi he
    rcases successor_mem hp hi with hp' | hm
    · exact hxp (hp'.symm.trans he)
    · exact (List.nodup_append.mp distinct).2.2 (he ▸ hm) (by simp)
  have hhead : first tail (pre ++ [p]) = first tail (pre ++ p :: x :: post) := by
    cases pre <;> rfl
  -- The scan has no need to inspect links following the predecessor.
  have general (pre : List Addr) (hc : Chain N p pre) (H : ∀ i ∈ pre, N i ≠ x)
      (hz : tail ∉ pre ++ [p]) :
      search N N tail x (pre.length + 1) (first tail (pre ++ [p])) = (p, pre.length + 1) := by
    induction pre with
    | nil =>
      have hn : p ≠ tail := by intro he; apply hz; simp [he]
      simp [first, search, hpx, hn]
    | cons a as ih =>
      have hn : a ≠ tail := by intro he; apply hz; simp [he]
      have ht : tail ∉ as ++ [p] := fun hm => hz (List.mem_cons_of_mem _ hm)
      have he : N a = first tail (as ++ [p]) := hc.1.trans (first_append_singleton _ _ _).symm
      change search N N tail x (as.length + 1 + 1) a = _
      rw [search, if_neg hn, if_neg (H a (by simp)), he, ih hc.2 (fun i hi => H i (by simp [hi])) ht]
      rfl
  rw [← hhead]
  apply general pre hp hh
  intro hm
  apply endNotMem
  rcases List.mem_append.mp hm with hm | hm
  · exact List.mem_append_left _ hm
  · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hm)))

/-- Search a circular dictionary from the successor of its sentinel. -/
def circularSearch {α : Type*} [DecidableEq α] (K : Addr → α) (N : Links)
    (sentinel fuel : Nat) (k : α) : Addr × Nat :=
  search K N sentinel k fuel (N sentinel)

theorem circular_search_correct {α : Type*} [DecidableEq α] (K : Addr → α)
    (N : Links) (sentinel : Addr) (k : α) (xs : List Addr)
    (valid : Chain N sentinel (sentinel :: xs)) (fresh : sentinel ∉ xs) :
    circularSearch K N sentinel xs.length k = firstMatch K sentinel k xs ∧
      (circularSearch K N sentinel xs.length k).2 ≤ xs.length := by
  have H := search_correct K k N sentinel xs valid.2 fresh xs.length (Nat.le_refl _)
  have he : circularSearch K N sentinel xs.length k = firstMatch K sentinel k xs :=
    by simpa only [circularSearch, valid.1] using H
  exact ⟨he, he ▸ firstMatch_bound K sentinel k xs⟩

theorem circular_insert_correct (N : Links) (s x : Addr) (xs : List Addr)
    (valid : Chain N s (s :: xs)) (fresh : x ∉ s :: xs) (hs : s ∉ xs) :
    Chain (circularInsert N s x) s (s :: x :: xs) := by
  have hne : s ≠ x := fun he => fresh (by simp [he])
  have writes := circular_insert N s x hne
  refine ⟨writes.1, writes.2.trans valid.1, ?_⟩
  exact chain_unchanged (chain_unchanged valid.2 s x hs) x (N s)
    (fun hm => fresh (List.mem_cons_of_mem _ hm))

end CLRS.Elementary.Linked
