import Mathlib.Data.List.FinRange
import Mathlib.Order.Fin.Basic

/-! A longest-chain dynamic program over topological vertex labels.
Each table entry stores a tail of a chain and its cached length. -/
namespace CLRS.ShortestPaths.DAGChains

abbrev Adj (n : ℕ) := Fin n → List (Fin n)

inductive Chain (g : Adj n) : Fin n → List (Fin n) → Prop
  | stop : Chain g u []
  | next : v ∈ g u → Chain g v vs → Chain g u (v::vs)

structure Route (n : ℕ) where
  tail : List (Fin n)
  size : ℕ
  deriving Repr

def empty : Route n := ⟨[],0⟩
def prepend (v : Fin n) (r : Route n) : Route n := ⟨v::r.tail,r.size+1⟩
def prefer (a b : Route n) : Route n := if a.size < b.size then b else a

theorem prefer_cases (a b : Route n) : prefer a b = a ∨ prefer a b = b := by
  unfold prefer
  split <;> simp

theorem prefer_le_left (a b : Route n) : a.size ≤ (prefer a b).size := by
  unfold prefer
  split <;> omega

theorem prefer_le_right (a b : Route n) : b.size ≤ (prefer a b).size := by
  unfold prefer
  split <;> omega

def bestOf (rs : List (Route n)) : Route n := rs.foldr prefer empty

theorem bestOf_origin (rs : List (Route n)) : bestOf rs = empty ∨ bestOf rs ∈ rs := by
  induction rs with
  | nil => exact .inl rfl
  | cons r rs ih =>
    change prefer r (bestOf rs) = empty ∨ prefer r (bestOf rs) ∈ r::rs
    rcases prefer_cases r (bestOf rs) with h | h
    · simp [h]
    · rcases ih with it | it
      · exact .inl (h.trans it)
      · rw [h]; exact .inr (List.mem_cons_of_mem _ it)

theorem bestOf_bound (rs : List (Route n)) (r : Route n) (h : r ∈ rs) :
    r.size ≤ (bestOf rs).size := by
  induction rs with
  | nil => simp at h
  | cons b rs ih =>
    change r.size ≤ (prefer b (bestOf rs)).size
    rcases List.mem_cons.mp h with rfl | h
    · exact prefer_le_left _ _
    · exact (ih h).trans (prefer_le_right _ _)

abbrev Table (n : ℕ) := Vector (Route n) n

def makeTable (g : Adj n) : List (Fin n) → Table n
  | [] => Vector.replicate n empty
  | u::us =>
    let tail := makeTable g us
    let best := bestOf ((g u).map fun v => prepend v (tail.get v))
    tail.set u best u.isLt

def Valid (g : Adj n) (u : Fin n) (r : Route n) : Prop :=
  Chain g u r.tail ∧ r.size = r.tail.length

def Optimal (g : Adj n) (u : Fin n) (r : Route n) : Prop :=
  Valid g u r ∧ ∀ vs, Chain g u vs → vs.length ≤ r.size

theorem bestOf_optimal (g : Adj n) (u : Fin n) (table : Table n)
    (h : ∀ v ∈ g u, Optimal g v (table.get v)) :
    Optimal g u (bestOf ((g u).map fun v => prepend v (table.get v))) := by
  constructor
  · rcases bestOf_origin ((g u).map fun v => prepend v (table.get v)) with e | e
    · rw [e]
      exact ⟨.stop,rfl⟩
    · obtain ⟨v,vm,hv⟩ := List.mem_map.mp e
      rw [← hv]
      exact ⟨.next vm (h v vm).1.1,by simpa [prepend] using (h v vm).1.2⟩
  · intro vs chain
    cases chain with
    | stop => exact Nat.zero_le _
    | @next _ v vs edge sub =>
      have ab := (h v edge).2 vs sub
      have major := bestOf_bound ((g u).map fun v => prepend v (table.get v))
        (prepend v (table.get v)) (List.mem_map.mpr ⟨v,edge,rfl⟩)
      simp only [prepend,List.length_cons] at major ⊢
      omega

inductive Ordered (g : Adj n) : List (Fin n) → Prop
  | empty : Ordered g []
  | prepend {u : Fin n} {us : List (Fin n)} :
      u ∉ us → (∀ v ∈ g u, v ∈ us) → Ordered g us → Ordered g (u::us)

theorem table_set (a : Table n) (u v : Fin n) (r : Route n) :
    (a.set u r u.isLt).get v = if v = u then r else a.get v := by
  simp only [Vector.get,Vector.getElem_set]
  by_cases h : v = u
  · simp [h]
  · have ne : u.val ≠ v.val := fun e => h (Fin.ext e.symm)
    simp [h,ne]

theorem table_optimal {g : Adj n} {order : List (Fin n)} (h : Ordered g order) :
    ∀ u ∈ order, Optimal g u ((makeTable g order).get u) := by
  induction h with
  | empty => simp
  | @prepend u us fresh edge tail ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [makeTable,table_set,if_pos rfl]
      exact bestOf_optimal _ _ _ (fun v h => ih _ (edge _ h))
    · have hne : x ≠ u := fun e => fresh (e ▸ hx)
      simp only [makeTable,table_set,if_neg hne]
      exact ih x hx

theorem ordered_of_forward (g : Adj n) (order : List (Fin n))
    (distinct : order.Nodup) (increasing : order.Pairwise (· < ·))
    (fwd : ∀ u v, v ∈ g u → u < v)
    (closed : ∀ u ∈ order, ∀ v ∈ g u, v ∈ order) : Ordered g order := by
  induction order with
  | nil => exact .empty
  | cons a as ih =>
    have i := (List.pairwise_cons.mp increasing).1
    have nd := (List.nodup_cons.mp distinct)
    have after (u : Fin n) (h : u ∈ a::as) (v : Fin n) (edge : v ∈ g u) : v ∈ as := by
      have au : a ≤ u := by
        rcases List.mem_cons.mp h with rfl | h
        · exact le_rfl
        · exact (i _ h).le
      exact (List.mem_cons.mp (closed u h v edge)).resolve_left
        (ne_of_gt (au.trans_lt (fwd _ _ edge)))
    exact .prepend nd.1 (after a (by simp))
      (ih nd.2 increasing.tail (fun u hu => after u (List.mem_cons_of_mem _ hu)))

theorem all_ordered (g : Adj n) (fwd : ∀ u v, v ∈ g u → u < v) :
    Ordered g (List.finRange n) :=
  ordered_of_forward g _ (List.nodup_finRange _) (List.pairwise_lt_finRange _) fwd
    (by intro u _ v _; simp)

def solutions (g : Adj n) : List (List (Fin n) × ℕ) :=
  let table := makeTable g (List.finRange n)
  (List.finRange n).map fun u => (u :: (table.get u).tail, (table.get u).size+1)

def longest (g : Adj n) : List (Fin n) × ℕ :=
  (solutions g).foldr (fun a b => if a.2 < b.2 then b else a) ([],0)

theorem longest_origin (xs : List (List (Fin n) × ℕ)) :
    let b := xs.foldr (fun a b => if a.2 < b.2 then b else a) ([],0)
    b = ([],0) ∨ b ∈ xs := by
  induction xs with
  | nil => exact .inl rfl
  | cons x xs ih =>
    simp only [List.foldr_cons]
    split
    · exact ih.imp id (List.mem_cons_of_mem _)
    · exact .inr (by simp)

theorem longest_bound (xs : List (List (Fin n) × ℕ)) (x : List (Fin n) × ℕ) (h : x ∈ xs) :
    x.2 ≤ (xs.foldr (fun a b => if a.2 < b.2 then b else a) ([],0)).2 := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · split <;> omega
    · have le := ih h
      split <;> omega

theorem longest_correct (g : Adj n) (fwd : ∀ u v, v ∈ g u → u < v) :
    (longest g).2 = (longest g).1.length ∧
    ((longest g).1 = [] ∨ ∃ u vs, (longest g).1 = u::vs ∧ Chain g u vs) ∧
    ∀ u vs, Chain g u vs → vs.length+1 ≤ (longest g).2 := by
  have best (u : Fin n) := table_optimal (all_ordered g fwd) u (List.mem_finRange u)
  constructor
  · rcases longest_origin (solutions g) with h | h
    · change longest g = ([],0) at h
      simp [h]
    · change longest g ∈ solutions g at h
      obtain ⟨u,_,eq⟩ := List.mem_map.mp h
      rw [← eq]
      simpa using (best u).1.2
  · constructor
    · rcases longest_origin (solutions g) with h | h
      · change longest g = ([],0) at h
        simp [h]
      · change longest g ∈ solutions g at h
        obtain ⟨u,_,eq⟩ := List.mem_map.mp h
        exact .inr ⟨u,_,(congrArg Prod.fst eq).symm,(best u).1.1⟩
    · intro u vs h
      let r := (makeTable g (List.finRange n)).get u
      have mem : (u::r.tail,r.size+1) ∈ solutions g :=
        List.mem_map.mpr ⟨u,List.mem_finRange u,rfl⟩
      exact (Nat.succ_le_succ ((best u).2 _ h)).trans (longest_bound _ _ mem)

def probeCount (g : Adj n) : ℕ := n + ((List.finRange n).flatMap g).length

end CLRS.ShortestPaths.DAGChains
