import FibHeap.BinomialOps
import Mathlib.Order.WithBot

/-! Handle-based decrease and deletion for the binomial heap.
A handle gives the root rank and a sequence of child indices. -/

namespace CLRS.FibHeap.Binomial

/-- Modify one indexed item without measuring the length of the list. -/
def editAt (f : A → Option (A × B)) : ℕ → List A → Option (List A × B)
  | _, [] => none
  | 0, x :: xs => (f x).map fun (y,b) => (y::xs,b)
  | n+1, x :: xs => (editAt f n xs).map fun (ys,b) => (x::ys,b)

theorem editAt_spec {f : A → Option (A × B)} {n : ℕ} {xs ys : List A} {b : B}
    (h : editAt f n xs = some (ys,b)) :
    ∃ p x y s, p.length = n ∧ xs = p ++ x :: s ∧ ys = p ++ y :: s ∧ f x = some (y,b) := by
  induction n generalizing xs ys with
  | zero =>
    cases xs with
    | nil => simp [editAt] at h
    | cons x xs =>
      cases e : f x with
      | none => simp [editAt,e] at h
      | some r =>
        rcases r with ⟨y,c⟩
        simp [editAt,e] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨[],x,y,xs,rfl,rfl,rfl,e⟩
  | succ n ih =>
    cases xs with
    | nil => simp [editAt] at h
    | cons x xs =>
      cases e : editAt f n xs with
      | none => simp [editAt,e] at h
      | some r =>
        obtain ⟨tail,c⟩ := r
        simp [editAt,e] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨p,u,v,s,len,rfl,rfl,eq⟩ := ih e
        exact ⟨x::p,u,v,s,by simp [len],rfl,rfl,eq⟩

/-- Propagate a smaller key toward the root by passing the larger of the
incoming key and current key down to the next child on the target path.
At the target, return its displaced old key. -/
def decreaseTree [LinearOrder α] : List ℕ → α → Tree α → Option (Tree α × α)
  | [], k, .node x ts =>
    if k ≤ x then some (.node k ts,x) else none
  | i::is,k,.node x ts =>
    (editAt (decreaseTree is (max k x)) i ts).map fun (us,old) =>
      (.node (min k x) us,old)

private theorem list_rank {x : α} (ts : List (Tree α)) (k : ℕ)
    (ranks : ts.map Tree.degree = (List.range k).reverse)
    (all : ∀ t ∈ ts, Rank t.degree t) : Rank k (.node x ts) := by
  induction k generalizing ts with
  | zero =>
    have : ts = [] := by simpa using ranks
    subst ts
    exact .singleton _
  | succ k ih =>
    cases ts with
    | nil => simp [List.range_succ,List.reverse_append] at ranks
    | cons t ts =>
      simp only [List.range_succ,List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.singleton_append,List.map_cons,List.cons.injEq] at ranks
      have ht : Rank k t := ranks.1 ▸ all t (by simp)
      have hs := ih ts ranks.2 (fun u hu => all u (by simp [hu]))
      exact Rank.fork hs ht

theorem rekey_rank {x y : α} {ts : List (Tree α)} {k : ℕ}
    (h : Rank k (.node x ts)) : Rank k (.node y ts) :=
  list_rank ts k (rank_children h).1 (rank_children h).2

private theorem update_rank {x y : α} {p s : List (Tree α)} {u v : Tree α} {k : ℕ}
    (hr : Rank k (.node x (p ++ u :: s))) (hv : Rank u.degree v) :
    Rank k (.node y (p ++ v :: s)) := by
  obtain ⟨ranks,all⟩ := rank_children hr
  apply list_rank
  · have eq := rank_degree hv
    simpa [Tree.children,List.map_append,eq] using ranks
  · intro t ht
    rcases List.mem_append.mp ht with hp | hrs
    · exact all t (List.mem_append_left _ hp)
    · rcases List.mem_cons.mp hrs with rfl | hs
      · simpa [rank_degree hv] using hv
      · exact all t (show t ∈ p ++ u :: s from by simp [hs])

private theorem gather_append (p s : List (Tree α)) :
    keys.gather (p++s) = keys.gather p ++ keys.gather s := by
  simp [gather_eq]

private theorem root_key_lower [LinearOrder α] {p : List ℕ} {key : α} {t u : Tree α} {old : α}
    (h : decreaseTree p key t = some (u,old)) :
    u.key = min key t.key := by
  cases t with
  | node x ts =>
    cases p with
    | nil =>
      simp only [decreaseTree] at h
      split at h
      · have : u = .node key ts := (congrArg Prod.fst (Option.some.inj h)).symm
        subst u
        exact (min_eq_left (by assumption)).symm
      · contradiction
    | cons i is =>
      simp only [decreaseTree] at h
      cases eq : editAt (decreaseTree is (max key x)) i ts with
      | none => simp [eq] at h
      | some z =>
        obtain ⟨l,a⟩ := z
        simp [eq] at h
        obtain ⟨rfl,_⟩ := h
        rfl

/-- The selected key is replaced by the requested value, with tree rank
and heap order preserved. The permutation statement allows duplicates. -/
theorem decreaseTree_spec [LinearOrder α] {p : List ℕ} {key : α} {t u : Tree α} {old : α}
    (h : decreaseTree p key t = some (u,old)) (ord : Ordered t) (r : Rank k t) :
    Ordered u ∧ Rank k u ∧ (old :: keys u).Perm (key :: keys t) := by
  induction p generalizing key t u old k with
  | nil =>
    cases ord with
    | @node ts x sub le =>
      simp only [decreaseTree] at h
      split at h
      · rename_i hle
        have h' := Option.some.inj h
        injection h' with hu hk
        subst u
        subst old
        refine ⟨.node sub (fun c hm => hle.trans (le c hm)), rekey_rank r,?_⟩
        exact List.Perm.swap _ _ _
      · contradiction
  | cons i is ih =>
    cases ord with
    | @node ts x sub le =>
      simp only [decreaseTree] at h
      cases eq : editAt (decreaseTree is (max key x)) i ts with
      | none => simp [eq] at h
      | some q =>
        obtain ⟨us,val⟩ := q
        simp [eq] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨pre,a,b,post,_,rfl,rfl,sel⟩ := editAt_spec eq
        have am : a ∈ pre ++ a :: post := by simp
        have ar := (rank_children r).2 a am
        obtain ⟨ob,rb,pb⟩ := ih sel (sub a am) ar
        refine ⟨.node ?_ ?_, update_rank r rb,?_⟩
        · intro z hz
          rcases List.mem_append.mp hz with hp | ht
          · exact sub z (List.mem_append_left _ hp)
          · rcases List.mem_cons.mp ht with rfl | ht
            · exact ob
            · exact sub z (by simp [ht])
        · intro z hz
          rcases List.mem_append.mp hz with hp | ht
          · exact (min_le_right _ _).trans (le z (List.mem_append_left _ hp))
          · rcases List.mem_cons.mp ht with rfl | ht
            · rw [root_key_lower sel]
              exact le_min ((min_le_right _ _).trans (le_max_right _ _))
                ((min_le_right _ _).trans (le _ am))
            · exact (min_le_right _ _).trans (le z (by simp [ht]))
        · simp only [keys, gather_append, keys.gather]
          have cache := (pb.append_right (keys.gather post)).append_left (keys.gather pre)
          have left : (val :: min key x :: (keys.gather pre ++ (keys b ++ keys.gather post))).Perm
              (min key x :: (keys.gather pre ++ (val :: keys b) ++ keys.gather post)) := by
            refine (List.Perm.swap _ _ _).trans (.cons _ ?_)
            simpa only [List.append_assoc,List.cons_append] using
              (List.perm_append_comm (l₁:=[val]) (l₂:=keys.gather pre)).append_right (keys b ++ keys.gather post)
          have middle : (min key x :: (keys.gather pre ++ (val :: keys b) ++ keys.gather post)).Perm
              (min key x :: (keys.gather pre ++ (max key x :: keys a) ++ keys.gather post)) := by
            simpa [List.append_assoc] using cache.cons (min key x)
          have right : (min key x :: (keys.gather pre ++ (max key x :: keys a) ++ keys.gather post)).Perm
              (key :: x :: (keys.gather pre ++ (keys a ++ keys.gather post))) := by
            have rotate := (List.perm_append_comm (l₁:=keys.gather pre) (l₂:=[max key x])).append_right
              (keys a ++ keys.gather post)
            have q : (min key x :: (keys.gather pre ++ (max key x :: keys a) ++ keys.gather post)).Perm
                (min key x :: max key x :: (keys.gather pre ++ (keys a ++ keys.gather post))) := by
              simpa only [List.append_assoc,List.singleton_append,List.cons_append] using rotate.cons (min key x)
            apply q.trans
            by_cases hx : key ≤ x
            · simp [min_eq_left hx,max_eq_right hx]
            · rw [min_eq_right (le_of_not_ge hx),max_eq_left (le_of_not_ge hx)]
              exact List.Perm.swap _ _ _
          exact left.trans (middle.trans right)

/-- Decrease a located heap key. The result also reports its former key. -/
def decrease [LinearOrder α] (d : Digits α) (rank : ℕ) (path : List ℕ) (key : α) :
    Option (Digits α × α) :=
  editAt (fun s => s.bind fun t => (decreaseTree path key t).map fun (u,old) => (some u,old)) rank d

/-- Deletion uses one priority below every ordinary key, then extracts it.
The heap is stored with WithBot priorities from the start. -/
def delete [LinearOrder α] (d : Digits (WithBot α)) (rank : ℕ) (path : List ℕ) :
    Option (Digits (WithBot α) × WithBot α) :=
  (decrease d rank path ⊥).map fun (d',old) => ((extract d').2,old)



private theorem slot_decrease [LinearOrder α] (path : List ℕ) (key : α) (i : ℕ)
    (pre : Digits α) (s : Option (Tree α)) (post : Digits α) (result : Option (Tree α)) (old : α)
    (eq : s.bind (fun t => (decreaseTree path key t).map fun (u,v) => (some u,v)) = some (result,old))
    (shape : Good i (pre ++ s :: post)) (ord : HeapOrdered (pre ++ s :: post)) :
    Good i (pre ++ result :: post) ∧ HeapOrdered (pre ++ result :: post) ∧
      (old :: contents (pre ++ result :: post)).Perm (key :: contents (pre ++ s :: post)) := by
  induction pre generalizing i with
  | nil =>
    cases s with
    | none => simp at eq
    | some a =>
      cases ed : decreaseTree path key a with
      | none => simp [ed] at eq
      | some ab =>
        obtain ⟨b,v⟩ := ab
        simp [ed] at eq
        obtain ⟨rfl,rfl⟩ := eq
        obtain ⟨o,r,p⟩ := decreaseTree_spec ed (ord.1 _ rfl) (shape.1 _ rfl)
        exact ⟨⟨(good_some i b).mpr r,shape.2⟩,
          ⟨fun _ h => Option.some.inj h ▸ o,ord.2⟩,p.append_right _⟩
  | cons p ps ih =>
    obtain ⟨h,r,perm⟩ := ih (i+1) shape.2 ord.2
    refine ⟨⟨shape.1,h⟩,⟨ord.1,r⟩,?_⟩
    have q := perm.append_left (slotKeys p)
    have a₁ := (List.perm_append_comm (l₁:=[old]) (l₂:=slotKeys p)).append_right (contents (ps++result::post))
    have a₂ := (List.perm_append_comm (l₁:=slotKeys p) (l₂:=[key])).append_right (contents (ps++s::post))
    simpa [contents,List.append_assoc] using a₁.trans (by
      simpa [List.append_assoc] using q.trans (by simp [List.append_assoc, a₂]))

theorem decrease_correct [LinearOrder α] {d d' : Digits α} {rank : ℕ} {path : List ℕ}
    {key old : α} (eq : decrease d rank path key = some (d',old))
    (shape : Good 0 d) (ord : HeapOrdered d) :
    Good 0 d' ∧ HeapOrdered d' ∧ (old :: contents d').Perm (key :: contents d) := by
  obtain ⟨pre,a,b,post,_,rfl,rfl,sel⟩ := editAt_spec eq
  exact slot_decrease path key 0 pre a post b old sel shape ord


/-- A successful handle deletion removes the selected ordinary key and
preserves the rank and heap-order invariants. -/
theorem delete_correct [LinearOrder α] {d d' : Digits (WithBot α)} {rank : ℕ}
    {path : List ℕ} {old : WithBot α} (e : delete d rank path = some (d',old))
    (shape : Good 0 d) (ord : HeapOrdered d) (ordinary : old ≠ ⊥) :
    Good 0 d' ∧ HeapOrdered d' ∧ (old :: contents d').Perm (contents d) := by
  cases ed : decrease d rank path ⊥ with
  | none => simp [delete, ed] at e
  | some out =>
    obtain ⟨mid, value⟩ := out
    simp only [delete, ed, Option.map_some,Option.some.injEq,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    obtain ⟨s,o,p⟩ := decrease_correct ed shape ord
    have bm : (⊥ : WithBot α) ∈ contents mid := by
      exact (List.mem_cons.mp (p.mem_iff.mpr (List.mem_cons_self))).resolve_left (Ne.symm ordinary)
    have h := extract_correct s o
    refine ⟨h.1, extract_ordered o, ?_⟩
    cases ex : (extract mid).1 with
    | none =>
      have empty := h.2
      rw [ex] at empty
      simp [empty] at bm
    | some k =>
      have r := h.2
      rw [ex] at r
      have hk : k = ⊥ := le_bot_iff.mp (r.2 _ bm)
      rw [hk] at r
      have con := r.1.cons value
      have swap := List.Perm.swap (⊥ : WithBot α) value (contents (extract mid).2)
      exact ((swap.symm.trans con).trans p).cons_inv

end CLRS.FibHeap.Binomial
