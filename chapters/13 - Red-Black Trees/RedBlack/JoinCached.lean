import RedBlack.JoinSite
import RedBlack.Delete

namespace CLRS.RedBlack.Join

variable {α : Type*}

structure Indexed (α : Type*) where
  tree : Tree α
  blackHeight : ℕ

def Indexed.Valid [LT α] (t : Indexed α) :=
  CLRS.RedBlack.Valid t.tree ∧ Balanced t.tree t.blackHeight

def cachedInsert [LT α] [DecidableLT α] (k : α) (t : Indexed α) : Indexed α :=
  let u := Insertion.raw k t.tree
  ⟨Insertion.setBlack u.tree, afterBlackening t.blackHeight u.tree⟩

def cachedErase [LinearOrder α] (k : α) (t : Indexed α) : Indexed α :=
  let u := (Delete.run k t.tree).residual
  ⟨Delete.blacken u.tree, t.blackHeight - Delete.deficitCount u.deficit⟩

def cachedJoin (l : Indexed α) (k : α) (r : Indexed α) : Indexed α :=
  let u := splice l.tree l.blackHeight k r.tree r.blackHeight
  ⟨Insertion.setBlack u.tree, afterBlackening (max l.blackHeight r.blackHeight) u.tree⟩

theorem cachedInsert_valid [LinearOrder α] (k : α) {t : Indexed α}
    (ht : t.Valid) (hk : k ∉ inorder t.tree) : (cachedInsert k t).Valid :=
  ⟨Insertion.insert_valid k t.tree ht.1 hk, insert_cached_index k ht.2⟩

/-- Deletion propagates at most one deficit to the root. The root
operation reads that flag once and reduces the cached black-height
precisely when the flag is set. No tree traversal is needed. -/
theorem cachedErase_valid [LinearOrder α] (k : α) {t : Indexed α} (ht : t.Valid) :
    (cachedErase k t).Valid := by
  refine ⟨Delete.erase_valid k ht.1, ?_⟩
  obtain ⟨⟨m, hm, eq⟩, hcolor, _⟩ := Delete.run_spec k ht.2
  have e : t.blackHeight - Delete.deficitCount (Delete.run k t.tree).residual.deficit = m := by
    omega
  change Balanced (Delete.blacken (Delete.run k t.tree).residual.tree)
    (t.blackHeight - Delete.deficitCount (Delete.run k t.tree).residual.deficit)
  rw [e]
  exact Delete.blacken_black hm (hcolor ht.1.2.1)

theorem cachedJoin_valid [LinearOrder α] {l r : Indexed α} (k : α)
    (hl : l.Valid) (hr : r.Valid)
    (lk : ∀ a ∈ inorder l.tree, a < k) (kr : ∀ b ∈ inorder r.tree, k < b) :
    (cachedJoin l k r).Valid :=
  ⟨join_valid k hl.2 hr.2 hl.1 hr.1 lk kr, blacken_index (splice_almost k hl.2 hr.2 hl.1.2.1 hr.1.2.1)⟩

end CLRS.RedBlack.Join
