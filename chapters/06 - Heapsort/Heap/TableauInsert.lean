import Heap.TableauRepair
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CLRS.Heap.Tableau

open Finset
open scoped BigOperators

def flip (m n : ℕ) (p : Cell) : Cell := (m-1-p.1,n-1-p.2)
theorem flip_inside {m n p} (h : Inside m n p) : Inside m n (flip m n p) := by
  obtain ⟨a,b⟩ := h
  unfold Inside flip
  exact ⟨by omega,by omega⟩
theorem flip_flip {m n p} (h : Inside m n p) : flip m n (flip m n p) = p := by
  obtain ⟨a,b⟩ := h
  apply Prod.ext <;> simp only [flip] <;> omega
theorem flip_reverse {m n p q} (h : Inside m n q) (e : Before p q) :
    Before (flip m n q) (flip m n p) := by
  obtain ⟨a,b⟩ := h
  obtain ⟨c,d⟩ := e
  exact ⟨by unfold flip; simp; omega, by unfold flip; simp; omega⟩

def reverseGrid (m n : ℕ) (A : Grid α) : Grid αᵒᵈ :=
  fun p => OrderDual.toDual (A (flip m n p))

theorem reverse_valid [LE α] {m n} {A : Grid α} (h : Valid m n A) :
    Valid m n (reverseGrid m n A) :=
  fun _ _ hq pq => h _ _ (flip_inside (inside_before pq hq)) (flip_reverse hq pq)

theorem unreverse_valid [LE α] {m n} {A : Grid αᵒᵈ} (h : Valid m n A) :
    Valid m n (fun p => OrderDual.ofDual (A (flip m n p))) := reverse_valid (α:=αᵒᵈ) h

/-- After reversing rows, columns, and the comparison, insertion is
the same repair procedure starting at the opposite corner. -/
def insert [LinearOrder α] (m n : ℕ) (A : Grid α) (a : α) : Grid α × ℕ :=
  let z := repair (α:=αᵒᵈ) m n (put (reverseGrid m n A) (0,0) (OrderDual.toDual a)) (0,0)
  ((fun p => OrderDual.ofDual (z.1 (flip m n p))),z.2)

theorem put_first_gap [LinearOrder α] {m n} {A : Grid α}
    (h : Valid m n A) (a : α) : Gap m n (put A (0,0) a) (0,0) := by
  constructor
  · intro p q hq pq hp hq'
    unfold put
    rw [if_neg hp,if_neg hq']
    exact h p q hq pq
  · intro p hp hne
    exact (hne (before_antisymm hp ⟨Nat.zero_le _,Nat.zero_le _⟩)).elim

theorem insert_spec [LinearOrder α] {m n} {A : Grid α}
    (hm : 0 < m) (hn : 0 < n) (h : Valid m n A) (a : α) :
    Valid m n (insert m n A a).1 ∧ (insert m n A a).2 ≤ m+n := by
  obtain ⟨hv,hc⟩ := repair_spec _ (0,0) ⟨hm,hn⟩ (put_first_gap (reverse_valid h) (OrderDual.toDual a))
  exact ⟨unreverse_valid hv,by simpa [insert,budget] using hc⟩

def box (m n : ℕ) : Finset Cell := range m ×ˢ range n
theorem mem_box {m n p} : p ∈ box m n ↔ Inside m n p := by simp [box,Inside]
def quantity {α β : Type*} [AddCommMonoid β] (m n : ℕ) (A : Grid α) (f : α → β) :=
  ∑ p ∈ box m n, f (A p)

theorem put_quantity {α β : Type*} [AddCommMonoid β] {m n p}
    (A : Grid α) (a : α) (f : α → β) (hp : Inside m n p) :
    quantity m n (put A p a) f + f (A p) = quantity m n A f + f a := by
  have he (v : α) : ∑ q ∈ (box m n).erase p, f (put A p v q) =
      ∑ q ∈ (box m n).erase p, f (A q) :=
    sum_congr rfl fun q hq => by rw [put,if_neg (mem_erase.mp hq).1]
  unfold quantity
  rw [← sum_erase_add _ _ (mem_box.mpr hp), he, ← sum_erase_add (box m n) (fun q => f (A q)) (mem_box.mpr hp)]
  simp [put,add_right_comm]

theorem swap_quantity {α β : Type*} [AddCancelCommMonoid β] {m n p q}
    (A : Grid α) (f : α → β) (hp : Inside m n p) (hq : Inside m n q) (ne : q ≠ p) :
    quantity m n (swap A p q) f = quantity m n A f := by
  apply add_right_cancel (b:=f (A q) + f (A p))
  have h := put_quantity (put A p (A q)) (A p) f hq
  rw [show put A p (A q) q = A q by simp [put,ne]] at h
  simp only [swap,← add_assoc, h, add_right_comm _ (f (A p)) _, put_quantity A (A q) f hp]

theorem repair_quantity {α β : Type*} [LinearOrder α] [AddCancelCommMonoid β]
    {m n} (A : Grid α) (p : Cell) (f : α → β) (hp : Inside m n p) :
    quantity m n (repair m n A p).1 f = quantity m n A f := by
  rw [repair]
  split
  · rfl
  · next q e =>
    split
    · obtain ⟨hq,h⟩ := next_inside e
      exact (repair_quantity (swap A p q) q f hq).trans
        (swap_quantity A f hp hq (h.elim (fun t => t ▸ down_ne p) (fun t => t ▸ right_ne p)))
    · rfl
termination_by budget m n p
decreasing_by have := next_decrease (by assumption : next m n A p = some _); omega

theorem flip_sum {β : Type*} [AddCommMonoid β] (m n : ℕ) (f : Cell → β) :
    ∑ p ∈ box m n, f (flip m n p) = ∑ p ∈ box m n, f p := by
  apply sum_bij (fun p _ => flip m n p)
  · intro a ha
    exact mem_box.mpr (flip_inside (mem_box.mp ha))
  · intro a ha b hb he
    rw [← flip_flip (mem_box.mp ha), ← flip_flip (mem_box.mp hb), he]
  · intro b hb
    exact ⟨flip m n b,mem_box.mpr (flip_inside (mem_box.mp hb)),flip_flip (mem_box.mp hb)⟩
  · intro a ha
    rfl

theorem extract_quantity [LinearOrder α] [OrderTop α] {β : Type*} [AddCancelCommMonoid β]
    {m n} (A : Grid α) (f : α → β) (hm : 0 < m) (hn : 0 < n) :
    quantity m n (extract m n A).2.1 f + f (A (0,0)) = quantity m n A f + f (⊤ : α) := by
  unfold extract
  rw [repair_quantity _ _ _ ⟨hm,hn⟩]
  exact put_quantity _ _ _ ⟨hm,hn⟩

theorem insert_quantity [LinearOrder α] {β : Type*} [AddCancelCommMonoid β]
    {m n} (A : Grid α) (a : α) (f : α → β) (hm : 0 < m) (hn : 0 < n) :
    quantity m n (insert m n A a).1 f + f (A (m-1,n-1)) = quantity m n A f + f a := by
  unfold insert
  change (∑ p ∈ box m n,
    (fun j => f (OrderDual.ofDual ((repair (α:=αᵒᵈ) m n
      (put (reverseGrid m n A) (0,0) (OrderDual.toDual a)) (0,0)).1 j))) (flip m n p)) +
    f (A (m-1,n-1)) = _
  rw [flip_sum m n (fun j => f (OrderDual.ofDual ((repair (α:=αᵒᵈ) m n (put (reverseGrid m n A) (0,0) (OrderDual.toDual a)) (0,0)).1 j)))]
  change quantity m n (repair (α:=αᵒᵈ) m n
    (put (reverseGrid m n A) (0,0) (OrderDual.toDual a)) (0,0)).1 (fun t => f (OrderDual.ofDual t)) +
    f (A (m-1,n-1)) = _
  rw [repair_quantity _ _ _ ⟨hm,hn⟩]
  have z := put_quantity (reverseGrid m n A) (OrderDual.toDual a)
    (fun t => f (OrderDual.ofDual t)) (show Inside m n (0,0) from ⟨hm,hn⟩)
  simp only [quantity, reverseGrid, OrderDual.ofDual_toDual] at z ⊢
  rw [flip_sum m n (fun p => f (A p))] at z
  exact z

end CLRS.Heap.Tableau
