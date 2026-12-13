import Elementary.LinkedSplicing

namespace CLRS.Elementary.Linked

def Doubly.Valid (L : Doubly) (xs : List Addr) : Prop :=
  L.head = first 0 xs ∧ Chain L.next 0 xs ∧ Chain L.prev 0 xs.reverse ∧
  xs.Nodup ∧ 0 ∉ xs

/-- Bypass an address in a forward chain. The empty prefix has no incoming
link and is handled by the caller's head register. -/
theorem bypass_chain (N : Links) (tail x : Addr) (pre post : List Addr)
    (h : Chain N tail (pre ++ x :: post)) (hn : (pre ++ x :: post).Nodup) :
    Chain (if pre.isEmpty then N else write N (pre.getLastD tail) (first tail post))
      tail (pre ++ post) := by
  cases pre using List.reverseRecOn with
  | nil => exact h.2
  | append_singleton ys a =>
    have h' : Chain N tail (ys ++ a :: x :: post) := by simpa [List.append_assoc] using h
    have nd : (ys ++ a :: x :: post).Nodup := by simpa [List.append_assoc] using hn
    obtain ⟨_, ha, hx, _⟩ := (chain_append _ _ _ _).mp h'
    have hax : N a = x := ha
    have W : unlinkAfter N a = write N a (first tail post) := by simp [unlinkAfter, hax, hx]
    simpa [List.append_assoc, W] using unlink_after_chain N tail a x ys post h' nd

theorem first_reverse (tail : Addr) (xs : List Addr) :
    first tail xs.reverse = xs.getLastD tail := by
  cases xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton ys a => simp [first, List.reverse_append]

theorem first_zero_iff (xs : List Addr) (h : 0 ∉ xs) :
    first 0 xs = 0 ↔ xs.isEmpty = true := by
  cases xs with
  | nil => simp [first]
  | cons x xs =>
    have hx : x ≠ 0 := fun he => h (he ▸ List.mem_cons_self)
    simp [first, hx]

theorem doubly_delete (L : Doubly) (x : Addr) (pre post : List Addr)
    (valid : L.Valid (pre ++ x :: post)) :
    (L.delete x).Valid (pre ++ post) := by
  rcases valid with ⟨hh, hf, hb, hn, hz⟩
  have hb' : Chain L.prev 0 (post.reverse ++ x :: pre.reverse) := by
    simpa [List.reverse_append, List.reverse_cons, List.append_assoc] using hb
  have nd : (post.reverse ++ x :: pre.reverse).Nodup := by
    simpa [List.reverse_append, List.reverse_cons, List.append_assoc] using (List.reverse_perm _).nodup_iff.mpr hn
  have hp : L.prev x = first 0 pre.reverse := ((chain_append _ _ _ _).mp hb').2.1
  have hq : L.next x = first 0 post := ((chain_append _ _ _ _).mp hf).2.1
  have zp : 0 ∉ pre := fun hm => hz (List.mem_append_left _ hm)
  have zq : 0 ∉ post := fun hm => hz (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
  have zpr : 0 ∉ pre.reverse := fun hm => zp (List.mem_reverse.mp hm)
  have emp : L.prev x = 0 ↔ pre.isEmpty = true := by
    rw [hp, first_zero_iff _ zpr]
    cases pre <;> simp
  have emq : L.next x = 0 ↔ post.isEmpty = true := by rw [hq, first_zero_iff _ zq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Doubly.delete, emp, hq, hh]
    cases pre <;> rfl
  · change Chain (if L.prev x = 0 then L.next else write L.next (L.prev x) (L.next x)) 0 _
    simp only [emp]
    rw [hp, hq, first_reverse]
    exact bypass_chain L.next 0 x pre post hf hn
  · have R := bypass_chain L.prev 0 x post.reverse pre.reverse hb' nd
    have e : post.reverse.isEmpty = true ↔ post.isEmpty = true := by cases post <;> simp
    change Chain (if L.next x = 0 then L.prev else write L.prev (L.next x) (L.prev x)) 0 _
    simp only [emq]
    rw [hp, hq, List.reverse_append]
    simpa only [e, ← first_reverse, List.reverse_reverse] using R
  · exact hn.sublist ((List.sublist_cons_self _ _).append_left pre)
  · intro hm
    apply hz
    rcases List.mem_append.mp hm with hm | hm
    · exact List.mem_append_left _ hm
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm)

theorem doubly_insert (L : Doubly) (xs : List Addr) (v : L.Valid xs)
    (x : Addr) (hx : x ≠ 0) (fresh : x ∉ xs) :
    (L.insert x).Valid (x :: xs) := by
  rcases v with ⟨hh, hf, hb, hn, hz⟩
  have zr : 0 ∉ xs.reverse := fun h => hz (List.mem_reverse.mp h)
  let Q : Ends := ⟨first 0 xs.reverse, L.head, L.prev⟩
  have qv : Q.Valid xs.reverse := by
    refine ⟨rfl, ?_, hb, (List.reverse_perm _).nodup_iff.mpr hn, zr⟩
    rw [← first_reverse, List.reverse_reverse]
    exact hh
  have ev := enqueue_correct Q xs.reverse qv x hx (fun h => fresh (List.mem_reverse.mp h))
  have hd : first 0 xs.reverse = 0 ↔ L.head = 0 := by
    rw [first_zero_iff _ zr, hh, first_zero_iff _ hz]
    cases xs <;> simp
  refine ⟨rfl, ?_, ?_, List.nodup_cons.mpr ⟨fresh, hn⟩, ?_⟩
  · rw [show (L.insert x).next = write L.next x L.head from rfl, hh]
    exact push_chain L.next 0 x xs hf fresh
  · have H := ev.2.2.1
    change Chain (write (if first 0 xs.reverse = 0 then L.prev else write L.prev L.head x) x 0)
      0 (xs.reverse ++ [x]) at H
    simpa only [Doubly.insert, List.reverse_cons, hd] using H
  · simp [hx.symm, hz]

end CLRS.Elementary.Linked
