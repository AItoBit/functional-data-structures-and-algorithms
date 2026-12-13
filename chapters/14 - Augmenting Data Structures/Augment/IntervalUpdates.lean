import Augment.IntervalOperations
import Augment.Updates

namespace CLRS.Augment.Interval

abbrev Invariant [LinearOrder α] (t : Cached α) := CLRS.Augment.Valid intervalSpec t

def add [LinearOrder α] (x : Entry α) (t : Cached α) : Cached α :=
  CLRS.Augment.insert intervalSpec (key x) t

def remove [LinearOrder α] (x : Entry α) (t : Cached α) : Cached α :=
  CLRS.Augment.erase intervalSpec (key x) t

def entries (t : Cached α) : List (Entry α) :=
  (CLRS.RedBlack.inorder (CLRS.Augment.forget t)).map entry

@[simp] theorem entries_view (t : Cached α) : inorder (view t) = entries t := inorder_view t

theorem mem_entries (t : Cached α) (x : Entry α) :
    x ∈ entries t ↔ key x ∈ CLRS.RedBlack.inorder (CLRS.Augment.forget t) := by
  simp only [entries,List.mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa using hy
  · intro hm
    exact ⟨key x,hm,entry_key x⟩

theorem empty_invariant [LinearOrder α] : Invariant (.empty : Cached α) :=
  CLRS.Augment.empty_valid intervalSpec

theorem add_spec [LinearOrder α] (x : Entry α) (t : Cached α) (h : Invariant t)
    (fresh : x ∉ entries t) :
    Invariant (add x t) ∧ (entries (add x t)).Perm (x :: entries t) ∧
      (CLRS.Augment.Insert.run intervalSpec (key x) t).visits ≤
        2 * Nat.log 2 (CLRS.RedBlack.size (CLRS.Augment.forget t) + 1) := by
  refine ⟨CLRS.Augment.insert_valid _ _ _ h (fun hm => fresh ((mem_entries t x).mpr hm)), ?_,
    CLRS.Augment.insert_visits _ _ _ h⟩
  simpa only [entries,add,List.map_cons,entry_key] using
    (CLRS.Augment.insert_keys intervalSpec (key x) t h.1).map entry

theorem remove_spec [LinearOrder α] (x : Entry α) (t : Cached α) (h : Invariant t) :
    Invariant (remove x t) ∧
      CLRS.RedBlack.inorder (CLRS.Augment.forget (remove x t)) =
        @List.erase _ instBEqOfDecidableEq (CLRS.RedBlack.inorder (CLRS.Augment.forget t)) (key x) ∧
      (CLRS.Augment.Erase.run intervalSpec (key x) t).visits ≤
        2 * Nat.log 2 (CLRS.RedBlack.size (CLRS.Augment.forget t) + 1) :=
  ⟨CLRS.Augment.erase_valid _ _ _ h,CLRS.Augment.erase_keys _ _ _ h,
    CLRS.Augment.erase_visits _ _ _ h⟩

theorem add_mem [LinearOrder α] (x y : Entry α) (t : Cached α) (h : Invariant t)
    (fresh : x ∉ entries t) : y ∈ entries (add x t) ↔ y = x ∨ y ∈ entries t := by
  rw [(add_spec x t h fresh).2.1.mem_iff,List.mem_cons]

theorem remove_mem [LinearOrder α] (x y : Entry α) (t : Cached α) (h : Invariant t) :
    y ∈ entries (remove x t) ↔ y ≠ x ∧ y ∈ entries t := by
  rw [mem_entries, mem_entries, (remove_spec x t h).2.1]
  have nd : (CLRS.RedBlack.inorder (CLRS.Augment.forget t)).Nodup :=
    h.2.1.imp (fun hl => ne_of_lt hl)
  letI : BEq (Key α) := instBEqOfDecidableEq
  have E := (nd.mem_erase_iff (a:=key y) (b:=key x))
  exact E.trans (and_congr (not_congr key_injective.eq_iff) Iff.rfl)

theorem exact_log [LinearOrder α] (q : Entry α) (t : Cached α) (h : Invariant t) :
    ((cachedExact q t).1 = some q ↔ q ∈ entries t) ∧
    (cachedExact q t).2 ≤ 2 * Nat.log 2 (CLRS.RedBlack.size (CLRS.Augment.forget t)+1) := by
  have H := cachedExact_spec q t (h.2.1.imp (fun e => le_of_lt e))
  exact ⟨H.1.trans (mem_entries t q).symm,H.2.trans (CLRS.RedBlack.height_bound h.2)⟩

theorem first_log [LinearOrder α] (mode : Mode) (q : Entry α) (t : Cached α) (h : Invariant t) :
    (cachedFirst mode q t).2 ≤ 2 * Nat.log 2 (CLRS.RedBlack.size (CLRS.Augment.forget t)+1) :=
  (cachedFirst_spec mode q h.1 (h.2.1.imp (fun e => le_of_lt e))).2.1.trans
    (CLRS.RedBlack.height_bound h.2)

/-- The example of §14.3. Black-height is two. -/
def sourceTree : CLRS.RedBlack.Tree (Key Nat) :=
  let n c l a b r := CLRS.RedBlack.Tree.node c l (key ⟨a,b⟩) r
  let leaf c a b := n c .empty a b .empty
  n .black
    (n .red (n .black (leaf .red 0 3) 5 8 (leaf .red 6 10)) 8 9 (leaf .black 15 23))
    16 21
    (n .red (n .black .empty 17 19 (leaf .red 19 20)) 25 30 (leaf .black 26 26))

def figure : Cached Nat := CLRS.Augment.rebuild intervalSpec sourceTree

theorem source_balanced : CLRS.RedBlack.Balanced sourceTree 2 := by
  unfold sourceTree
  repeat first | apply CLRS.RedBlack.Balanced.black | apply CLRS.RedBlack.Balanced.red |
    apply CLRS.RedBlack.Balanced.empty | rfl

theorem figure_invariant : Invariant figure := by
  have h := CLRS.Augment.rebuild_spec intervalSpec sourceTree
  refine ⟨h.1, ?_⟩
  unfold figure
  rw [h.2]
  exact ⟨by decide,rfl,2,source_balanced⟩

theorem figure_queries :
    cachedSearch .closed ⟨22,25⟩ figure = (some ⟨15,23⟩,3) ∧
    cachedSearch .closed ⟨11,14⟩ figure = (none,3) ∧
    cachedFirst .closed ⟨7,18⟩ figure = (some ⟨5,8⟩,3) ∧
    (cachedReport .closed ⟨11,18⟩ figure).1 = [⟨15,23⟩,⟨16,21⟩,⟨17,19⟩] ∧
    (cachedExact ⟨26,26⟩ figure).1 = some ⟨26,26⟩ := by decide

theorem touching_endpoints_example :
    let t := add ⟨0,3⟩ (.empty : Cached Nat)
    (cachedSearch .closed ⟨3,4⟩ t).1 = some ⟨0,3⟩ ∧
      (cachedSearch .open ⟨3,4⟩ t).1 = none := by decide

end CLRS.Augment.Interval
