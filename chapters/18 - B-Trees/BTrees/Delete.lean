import Mathlib.Data.List.Basic
import Mathlib.Algebra.Order.Group.Multiset

namespace CLRS.BTrees.Deletion

/-- An internal page has one initial child and one right child per separator. -/
inductive Tree (α : Type) where
  | leaf (keys : List α)
  | branch (first : Tree α) (rest : List (α × Tree α))
  deriving Inhabited

def Tree.keyCount : Tree α → Nat
  | .leaf xs => xs.length
  | .branch _ xs => xs.length

def Tree.inorder : Tree α → List α
  | .leaf xs => xs
  | .branch c cs => c.inorder ++ (cs.attach.flatMap fun p => p.1.1 :: p.1.2.inorder)
termination_by tr => sizeOf tr
decreasing_by
  · simp_wf; omega
  · have hs := List.sizeOf_lt_of_mem p.property
    have hpair : sizeOf p.1.2 < sizeOf p.1 := by cases p.1; simp_wf
    simp_wf
    omega

def unsnoc : List α → Option (List α × α)
  | [] => none
  | [x] => some ([], x)
  | x :: y :: ys => (unsnoc (y :: ys)).map (fun (pre, last) => (x :: pre, last))

theorem unsnoc_spec {xs pre : List α} {x : α} (e : unsnoc xs = some (pre,x)) :
    xs = pre ++ [x] := by
  induction xs generalizing pre with
  | nil => simp [unsnoc] at e
  | cons y ys ih =>
    cases ys with
    | nil =>
      simp [unsnoc] at e
      rcases e with ⟨rfl,rfl⟩
      rfl
    | cons z zs =>
      cases h : unsnoc (z :: zs) with
      | none => simp [unsnoc, h] at e
      | some v =>
        obtain ⟨l,w⟩ := v
        simp [unsnoc, h] at e
        rcases e with ⟨rfl,rfl⟩
        rw [ih h]
        rfl

theorem unsnoc_size {xs pre : List α} {x : α} (e : unsnoc xs = some (pre,x)) :
    xs.length = pre.length + 1 := by rw [unsnoc_spec e]; simp

/-- Merge two pages of the same kind around their parent separator. -/
def merge (left : Tree α) (k : α) (right : Tree α) : Option (Tree α) :=
  match left, right with
  | .leaf l, .leaf r => some (.leaf (l ++ k :: r))
  | .branch l ls, .branch r rs => some (.branch l (ls ++ (k,r) :: rs))
  | _, _ => none

/-- Borrow the final key of the left sibling and its outermost child pointer. -/
def borrowLeft (left : Tree α) (k : α) (right : Tree α) :
    Option (Tree α × α × Tree α) :=
  match left, right with
  | .leaf l, .leaf r => (unsnoc l).map fun (ls,x) => (.leaf ls, x, .leaf (k::r))
  | .branch l ls, .branch r rs =>
    (unsnoc ls).map fun (pre,(x,c)) => (.branch l pre, x, .branch c ((k,r)::rs))
  | _, _ => none

/-- Borrow the first key of the right sibling and its outermost child pointer. -/
def borrowRight (left : Tree α) (k : α) (right : Tree α) :
    Option (Tree α × α × Tree α) :=
  match left, right with
  | .leaf l, .leaf (x::xs) => some (.leaf (l ++ [k]), x, .leaf xs)
  | .branch l ls, .branch r ((x,c)::rs) =>
    some (.branch l (ls ++ [(k,r)]), x, .branch c rs)
  | _, _ => none

/-- A page cursor with the prefix stored in reverse, nearest neighbor first. -/
structure Cursor (α : Type) where
  before : List (Tree α × α)
  focus : Tree α
  after : List (α × Tree α)
  deriving Inhabited

def Cursor.close (z : Cursor α) : Tree α :=
  let (first, rest) := z.before.foldl
    (fun (c, rs) (l,k) => (l,(k,c)::rs)) (z.focus,z.after)
  .branch first rest

/-- Prepare a child for descent. A donation takes priority over a merge. -/
def prepare (t : Nat) (z : Cursor α) : Cursor α :=
  if t ≤ z.focus.keyCount then z else
    let l := z.before.head?
    let r := z.after.head?
    let leftDonor := l.bind fun (s,k) =>
      if t ≤ s.keyCount then borrowLeft s k z.focus else none
    let rightDonor := r.bind fun (k,s) =>
      if t ≤ s.keyCount then borrowRight z.focus k s else none
    match leftDonor, rightDonor with
    | some (s,k,c), _ => ⟨(s,k)::z.before.tail,c,z.after⟩
    | none, some (c,k,s) => ⟨z.before,c,(k,s)::z.after.tail⟩
    | none, none =>
      match r, l with
      | some (k,s), _ =>
        match merge z.focus k s with
        | some c => ⟨z.before,c,z.after.tail⟩
        | none => z
      | none, some (s,k) =>
        match merge s k z.focus with
        | some c => ⟨z.before.tail,c,z.after⟩
        | none => z
      | none, none => z

inductive Request (α : Type) where
  | key (k : α)
  | least
  | greatest

def Request.stop [LinearOrder α] : Request α → α → Bool
  | .key x, k => decide (x ≤ k)
  | .least, _ => true
  | .greatest, _ => false

def seek [LinearOrder α] (req : Request α) (before : List (Tree α × α)) (c : Tree α) :
    List (α × Tree α) → Cursor α
  | [] => ⟨before,c,[]⟩
  | (k,r)::rs =>
    if req.stop k then ⟨before,c,(k,r)::rs⟩
    else seek req ((c,k)::before) r rs

def leafDelete [LinearOrder α] (req : Request α) (xs : List α) : Option α × Tree α :=
  match req with
  | .key k => (if k ∈ xs then some k else none, .leaf (xs.erase k))
  | .least =>
    match xs with
    | [] => (none,.leaf [])
    | k::ks => (some k,.leaf ks)
  | .greatest =>
    match unsnoc xs with
    | none => (none,.leaf xs)
    | some (pre,k) => (some k,.leaf pre)

def Request.matches [DecidableEq α] : Request α → α → Bool
  | .key x, k => decide (x = k)
  | _, _ => false

/-- The returned key is the deleted key. Extreme extraction follows the same
strengthened descent rule, so predecessor and successor replacement take one pass. -/
def eraseAux [LinearOrder α] (t : Nat) : Nat → Request α → Tree α → Option α × Tree α
  | 0, _, x => (none,x)
  | _+1, req, .leaf ks => leafDelete req ks
  | fuel+1, req, .branch first rest =>
    let z := seek req [] first rest
    let descend := fun (z' : Cursor α) =>
      let (x,c) := eraseAux t fuel req z'.focus
      (x, {z' with focus := c}.close)
    match z.after with
    | [] => descend (prepare t z)
    | (k,r)::rs =>
      if req.matches k then
        if t ≤ z.focus.keyCount then
          let (p,l) := eraseAux t fuel .greatest z.focus
          if let some v := p then
            (some k, {z with focus := l, after := (v,r)::rs}.close)
          else (none, z.close)
        else if t ≤ r.keyCount then
          let (s,r') := eraseAux t fuel .least r
          if let some v := s then
            (some k, {z with after := (v,r')::rs}.close)
          else (none, z.close)
        else
          match merge z.focus k r with
          | some c => descend {z with focus := c, after := rs}
          | none => (none, z.close)
      else descend (prepare t z)

def trimRoot : Tree α → Tree α
  | .branch c [] => c
  | x => x

def erase [LinearOrder α] (t h : Nat) (k : α) (x : Tree α) : Tree α :=
  trimRoot (eraseAux t (h+1) (.key k) x).2


def suffixKeys (xs : List (α × Tree α)) : List α :=
  xs.flatMap fun p => p.1 :: p.2.inorder

@[simp] theorem inorder_leaf (xs : List α) : (Tree.leaf xs).inorder = xs := by
  rw [Tree.inorder]

@[simp] theorem inorder_branch (c : Tree α) (cs : List (α × Tree α)) :
    (Tree.branch c cs).inorder = c.inorder ++ suffixKeys cs := by
  rw [Tree.inorder]
  have h := List.attach_map_val (l := cs) (f := fun p => p.1 :: p.2.inorder)
  simpa only [suffixKeys, List.flatMap_def] using congrArg (fun x => c.inorder ++ x.flatten) h

@[simp] theorem suffixKeys_nil : suffixKeys ([] : List (α × Tree α)) = [] := rfl

@[simp] theorem suffixKeys_cons (k : α) (c : Tree α) (cs : List (α × Tree α)) :
    suffixKeys ((k,c)::cs) = k :: (c.inorder ++ suffixKeys cs) := rfl

@[simp] theorem suffixKeys_append (l r : List (α × Tree α)) :
    suffixKeys (l ++ r) = suffixKeys l ++ suffixKeys r := by
  simp [suffixKeys]

theorem merge_spec {l r u : Tree α} {k : α} (e : merge l k r = some u) :
    u.inorder = l.inorder ++ k :: r.inorder ∧
    u.keyCount = l.keyCount + 1 + r.keyCount := by
  cases l <;> cases r <;> simp [merge] at e
  · subst u; simp [Tree.keyCount]; omega
  · subst u; simp [Tree.keyCount, List.append_assoc]; omega

theorem borrowLeft_spec {l r l' r' : Tree α} {k k' : α}
    (e : borrowLeft l k r = some (l', k', r')) :
    l'.inorder ++ k' :: r'.inorder = l.inorder ++ k :: r.inorder ∧
    l'.keyCount + 1 = l.keyCount ∧ r'.keyCount = r.keyCount + 1 := by
  cases l with
  | leaf l =>
    cases r with
    | branch => simp [borrowLeft] at e
    | leaf r =>
      cases h : unsnoc l with
      | none => simp [borrowLeft, h] at e
      | some z =>
        obtain ⟨pre,v⟩ := z
        simp [borrowLeft, h] at e
        rcases e with ⟨rfl,rfl,rfl⟩
        rw [unsnoc_spec h]
        simp [Tree.keyCount, List.append_assoc]
  | branch l ls =>
    cases r with
    | leaf => simp [borrowLeft] at e
    | branch r rs =>
      cases h : unsnoc ls with
      | none => simp [borrowLeft, h] at e
      | some z =>
        obtain ⟨pre,v,c⟩ := z
        simp [borrowLeft, h] at e
        rcases e with ⟨rfl,rfl,rfl⟩
        rw [unsnoc_spec h]
        simp [Tree.keyCount, List.append_assoc]

theorem borrowRight_spec {l r l' r' : Tree α} {k k' : α}
    (e : borrowRight l k r = some (l', k', r')) :
    l'.inorder ++ k' :: r'.inorder = l.inorder ++ k :: r.inorder ∧
    l'.keyCount = l.keyCount + 1 ∧ r'.keyCount + 1 = r.keyCount := by
  cases l with
  | leaf l =>
    cases r with
    | branch => simp [borrowRight] at e
    | leaf r =>
      cases r <;> simp [borrowRight] at e
      rcases e with ⟨rfl,rfl,rfl⟩
      simp [Tree.keyCount, List.append_assoc]
  | branch l ls =>
    cases r with
    | leaf => simp [borrowRight] at e
    | branch r rs =>
      cases rs with
      | nil => simp [borrowRight] at e
      | cons p rs =>
        obtain ⟨v,c⟩ := p
        simp [borrowRight] at e
        rcases e with ⟨rfl,rfl,rfl⟩
        simp [Tree.keyCount, List.append_assoc]

theorem merge_full {t : Nat} {l r u : Tree α} {k : α}
    (ht : 2 ≤ t) (hl : l.keyCount = t-1) (hr : r.keyCount = t-1)
    (e : merge l k r = some u) : u.keyCount = 2*t-1 ∧ t ≤ u.keyCount := by
  obtain ⟨_,h⟩ := merge_spec e
  omega

theorem borrowLeft_occupancy {t : Nat} {l r l' r' : Tree α} {k k' : α}
    (ht : 2 ≤ t) (hl : t ≤ l.keyCount) (hr : r.keyCount = t-1)
    (e : borrowLeft l k r = some (l', k', r')) :
    t-1 ≤ l'.keyCount ∧ r'.keyCount = t := by
  obtain ⟨_,a,b⟩ := borrowLeft_spec e
  omega

theorem borrowRight_occupancy {t : Nat} {l r l' r' : Tree α} {k k' : α}
    (ht : 2 ≤ t) (hr : t ≤ r.keyCount) (hl : l.keyCount = t-1)
    (e : borrowRight l k r = some (l', k', r')) :
    l'.keyCount = t ∧ t-1 ≤ r'.keyCount := by
  obtain ⟨_,a,b⟩ := borrowRight_spec e
  omega

theorem trimRoot_keys (x : Tree α) : (trimRoot x).inorder = x.inorder := by
  cases x with
  | leaf => rfl
  | branch c cs => cases cs <;> simp [trimRoot]


def prefixKeys (xs : List (Tree α × α)) : List α :=
  xs.reverse.flatMap fun p => p.1.inorder ++ [p.2]

@[simp] theorem prefixKeys_nil : prefixKeys ([] : List (Tree α × α)) = [] := rfl

@[simp] theorem prefixKeys_cons (x : Tree α) (k : α) (xs : List (Tree α × α)) :
    prefixKeys ((x,k)::xs) = prefixKeys xs ++ (x.inorder ++ [k]) := by
  simp [prefixKeys, List.reverse_cons]

theorem Cursor.close_keys (z : Cursor α) :
    z.close.inorder = prefixKeys z.before ++ z.focus.inorder ++ suffixKeys z.after := by
  obtain ⟨before,c,after⟩ := z
  induction before generalizing c after with
  | nil => simp [close]
  | cons p before ih =>
    obtain ⟨l,k⟩ := p
    have e : (Cursor.mk ((l,k)::before) c after).close =
        (Cursor.mk before l ((k,c)::after)).close := rfl
    rw [e, ih]
    simp [List.append_assoc]

theorem seek_close [LinearOrder α] (req : Request α) (b : List (Tree α × α)) (c : Tree α)
    (rs : List (α × Tree α)) : (seek req b c rs).close = (Cursor.mk b c rs).close := by
  induction rs generalizing b c with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨k,d⟩ := p
    simp only [seek]
    split
    · rfl
    · rw [ih]
      rfl

private theorem leftRotate_keys {b : List (Tree α × α)} {a : List (α × Tree α)}
    {p c p' c' : Tree α} {v v' : α} (e : borrowLeft p v c = some (p',v',c')) :
    (Cursor.mk ((p',v')::b) c' a).close.inorder =
      (Cursor.mk ((p,v)::b) c a).close.inorder := by
  have eq := congrArg (fun w => prefixKeys b ++ (w ++ suffixKeys a)) (borrowLeft_spec e).1
  simpa [Cursor.close_keys, List.append_assoc] using eq

private theorem rightRotate_keys {b : List (Tree α × α)} {a : List (α × Tree α)}
    {c s c' s' : Tree α} {k k' : α} (e : borrowRight c k s = some (c',k',s')) :
    (Cursor.mk b c' ((k',s')::a)).close.inorder =
      (Cursor.mk b c ((k,s)::a)).close.inorder := by
  have eq := congrArg (fun w => prefixKeys b ++ (w ++ suffixKeys a)) (borrowRight_spec e).1
  simpa [Cursor.close_keys, List.append_assoc] using eq

private theorem merge_right_keys {b : List (Tree α × α)} {a : List (α × Tree α)}
    {c r u : Tree α} {k : α} (e : merge c k r = some u) :
    (Cursor.mk b u a).close.inorder = (Cursor.mk b c ((k,r)::a)).close.inorder := by
  simp [Cursor.close_keys, (merge_spec e).1, List.append_assoc]

private theorem merge_left_keys {b : List (Tree α × α)} {a : List (α × Tree α)}
    {p c u : Tree α} {v : α} (e : merge p v c = some u) :
    (Cursor.mk b u a).close.inorder = (Cursor.mk ((p,v)::b) c a).close.inorder := by
  simp [Cursor.close_keys, (merge_spec e).1, List.append_assoc]

theorem prepare_keys (t : Nat) (z : Cursor α) : (prepare t z).close.inorder = z.close.inorder := by
  obtain ⟨b,c,a⟩ := z
  by_cases enough : t ≤ c.keyCount
  · simp [prepare, enough]
  cases b with
  | nil =>
    cases a with
    | nil => simp [prepare, enough]
    | cons r rs =>
      obtain ⟨k,s⟩ := r
      simp [prepare, enough]
      split
      · rename_i h
        contradiction
      · rename_i c' k' s' _ h
        have h' : borrowRight c k s = some (c', k', s') := by split at h <;> simp_all
        exact rightRotate_keys h'
      · split
        · rename_i u h
          exact merge_right_keys h
        · rfl
  | cons l ls =>
    obtain ⟨p,v⟩ := l
    cases a with
    | nil =>
      simp [prepare, enough]
      split
      · rename_i p' v' c' h
        have h' : borrowLeft p v c = some (p', v', c') := by split at h <;> simp_all
        exact leftRotate_keys h'
      · rename_i h
        contradiction
      · split
        · rename_i u h
          exact merge_left_keys h
        · rfl
    | cons r rs =>
      obtain ⟨k,s⟩ := r
      simp [prepare, enough]
      split
      · rename_i p' v' c' h
        have h' : borrowLeft p v c = some (p', v', c') := by split at h <;> simp_all
        exact leftRotate_keys h'
      · rename_i c' k' s' _ h
        have h' : borrowRight c k s = some (c', k', s') := by split at h <;> simp_all
        exact rightRotate_keys h'
      · split
        · rename_i u h
          exact merge_right_keys h
        · rfl


def keys (x : Tree α) : Multiset α := x.inorder

def extracted : Option α → Multiset α
  | none => 0
  | some k => {k}

@[simp] theorem keys_leaf (ls : List α) : keys (Tree.leaf ls) = (ls : Multiset α) := by
  simp [keys]

theorem close_keys_sum (b : List (Tree α × α)) (c : Tree α) (a : List (α × Tree α)) :
    keys (Cursor.mk b c a).close =
      (prefixKeys b : Multiset α) + keys c + (suffixKeys a : Multiset α) := by
  simp [keys, Cursor.close_keys]

theorem close_keys_cons_sum (b : List (Tree α × α)) (l : Tree α) (k : α)
    (r : Tree α) (a : List (α × Tree α)) :
    keys (Cursor.mk b l ((k,r)::a)).close =
      ((prefixKeys b : Multiset α) + keys l + {k}) +
        keys r + (suffixKeys a : Multiset α) := by
  rw [close_keys_sum]
  simp only [suffixKeys_cons, ← Multiset.cons_coe, ← Multiset.coe_add, ← Multiset.singleton_add]
  unfold keys
  ac_rfl

theorem leafDelete_conserves [LinearOrder α] (req : Request α) (ls : List α) :
    keys (leafDelete req ls).2 + extracted (leafDelete req ls).1 = (ls : Multiset α) := by
  cases req with
  | key k =>
    by_cases h : k ∈ ls
    · simp only [leafDelete, if_pos h, extracted, keys_leaf, ← Multiset.coe_erase]
      rw [Multiset.add_comm, Multiset.singleton_add, Multiset.cons_erase (by simpa using h)]
    · simp [leafDelete, h, extracted, List.erase_of_not_mem h]
  | least =>
    cases ls with
    | nil => simp [leafDelete, extracted]
    | cons k ks =>
      simp only [leafDelete, extracted, keys_leaf]
      rw [Multiset.add_comm]
      rfl
  | greatest =>
    cases e : unsnoc ls with
    | none => simp [leafDelete, e, extracted]
    | some p =>
      obtain ⟨pre,k⟩ := p
      simp only [leafDelete, e, keys_leaf, extracted]
      rw [unsnoc_spec e]
      rfl

private theorem close_rebalance_keys (t : Nat) (z : Cursor α) :
    keys (prepare t z).close = keys z.close := by
  unfold keys
  rw [prepare_keys]

private theorem close_focus_change (z : Cursor α) (x : Option α × Tree α)
    (h : keys x.2 + extracted x.1 = keys z.focus) :
    keys ({z with focus := x.2}.close) + extracted x.1 = keys z.close := by
  obtain ⟨b,c,a⟩ := z
  change keys x.2 + extracted x.1 = keys c at h
  simp only [close_keys_sum]
  rw [← h]
  ac_rfl

private theorem left_replace_keys (b : List (Tree α × α)) (a : List (α × Tree α))
    (l l' r : Tree α) (k v : α)
    (h : keys l' + {v} = keys l) :
    keys (Cursor.mk b l' ((v,r)::a)).close + {k} = keys (Cursor.mk b l ((k,r)::a)).close := by
  rw [close_keys_cons_sum, close_keys_cons_sum, ← h]
  ac_rfl

private theorem right_replace_keys (b : List (Tree α × α)) (a : List (α × Tree α))
    (l r r' : Tree α) (k v : α)
    (h : keys r' + {v} = keys r) :
    keys (Cursor.mk b l ((v,r')::a)).close + {k} = keys (Cursor.mk b l ((k,r)::a)).close := by
  rw [close_keys_cons_sum, close_keys_cons_sum, ← h]
  ac_rfl

theorem eraseAux_conserves [LinearOrder α] (t fuel : Nat) (req : Request α) (x : Tree α) :
    keys (eraseAux t fuel req x).2 + extracted (eraseAux t fuel req x).1 = keys x := by
  induction fuel generalizing req x with
  | zero => simp [eraseAux, extracted]
  | succ f ih =>
    cases x with
    | leaf ls => simpa [eraseAux] using leafDelete_conserves req ls
    | branch c cs =>
      have zh := seek_close req [] c cs
      have descend (u : Cursor α) :
          keys ({u with focus := (eraseAux t f req u.focus).2}.close)
            + extracted (eraseAux t f req u.focus).1 = keys u.close :=
        close_focus_change _ _ (ih _ _)
      simp only [eraseAux]
      generalize hseek : seek req [] c cs = z at zh ⊢
      clear hseek
      change z.close = Tree.branch c cs at zh
      rw [← zh]
      split
      · exact (descend (prepare t z)).trans (close_rebalance_keys t z)
      · rename_i k r rs e
        split
        · split
          · split
            · rename_i v hv
              have hc := ih (.greatest) z.focus
              rw [hv] at hc
              obtain ⟨b,l,a⟩ := z
              dsimp only at *
              subst a
              exact left_replace_keys b rs l _ r k v hc
            · simp [extracted]
          · split
            · split
              · rename_i v hv
                have hc := ih (.least) r
                rw [hv] at hc
                obtain ⟨b,l,a⟩ := z
                dsimp only at *
                subst a
                exact right_replace_keys b rs l r _ k v hc
              · simp [extracted]
            · split
              · rename_i u hu
                have hs := descend {z with focus := u, after := rs}
                obtain ⟨b,l,a⟩ := z
                dsimp only at *
                subst a
                exact hs.trans (congrArg (fun (ls : List α) => (ls : Multiset α)) (merge_right_keys (b := b) (a := rs) hu))
              · simp [extracted]
        · exact (descend (prepare t z)).trans (close_rebalance_keys t z)

theorem erase_conserves [LinearOrder α] (t h : Nat) (k : α) (x : Tree α) :
    keys (erase t h k x) + extracted (eraseAux t (h+1) (.key k) x).1 = keys x := by
  have e : keys (erase t h k x) = keys (eraseAux t (h+1) (.key k) x).2 := by
    unfold keys erase
    rw [trimRoot_keys]
  rw [e]
  exact eraseAux_conserves ..


theorem key_result [LinearOrder α] (t fuel : Nat) (k : α) (x : Tree α) :
    (eraseAux t fuel (.key k) x).1 = none ∨ (eraseAux t fuel (.key k) x).1 = some k := by
  induction fuel generalizing x with
  | zero => exact Or.inl rfl
  | succ f ih =>
    cases x with
    | leaf ls =>
      simp only [eraseAux, leafDelete]
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
    | branch c cs =>
      simp only [eraseAux]
      split
      · exact ih _
      · rename_i v r rs _
        split
        · rename_i eq
          have h : k = v := of_decide_eq_true eq
          split
          · split
            · exact Or.inr (congrArg some h.symm)
            · exact Or.inl rfl
          · split
            · split
              · exact Or.inr (congrArg some h.symm)
              · exact Or.inl rfl
            · split
              · exact ih _
              · exact Or.inl rfl
        · exact ih _

theorem erase_multiset [LinearOrder α] (t h : Nat) (k : α) (x : Tree α) :
    let gone := (eraseAux t (h+1) (.key k) x).1
    keys (erase t h k x) = if gone.isSome then (keys x).erase k else keys x := by
  have hc := erase_conserves t h k x
  rcases key_result t (h+1) k x with e | e
  · simp [e, extracted] at hc ⊢
    exact hc
  · simp only [e, extracted, Option.isSome_some, if_true] at hc ⊢
    rw [← hc, add_comm, Multiset.singleton_add, Multiset.erase_cons_head]

section Examples

private def page (xs : String) : Tree Nat := .leaf (xs.toList.map Char.toNat)

def figure18_8 : Tree Nat :=
  .branch (.branch (page "AB") [('C'.toNat,page "DEF"),('G'.toNat,page "JKL"),('M'.toNat,page "NO")])
    [('P'.toNat,.branch (page "QRS") [('T'.toNat,page "UV"),('X'.toNat,page "YZ")])]

def figureAfterF : Tree Nat :=
  .branch (.branch (page "AB") [('C'.toNat,page "DE"),('G'.toNat,page "JKL"),('M'.toNat,page "NO")])
    [('P'.toNat,.branch (page "QRS") [('T'.toNat,page "UV"),('X'.toNat,page "YZ")])]

def figureAfterM : Tree Nat :=
  .branch (.branch (page "AB") [('C'.toNat,page "DE"),('G'.toNat,page "JK"),('L'.toNat,page "NO")])
    [('P'.toNat,.branch (page "QRS") [('T'.toNat,page "UV"),('X'.toNat,page "YZ")])]

def figureAfterG : Tree Nat :=
  .branch (.branch (page "AB") [('C'.toNat,page "DEJK"),('L'.toNat,page "NO")])
    [('P'.toNat,.branch (page "QRS") [('T'.toNat,page "UV"),('X'.toNat,page "YZ")])]

def figureAfterD : Tree Nat :=
  .branch (page "AB") [('C'.toNat,page "EJK"),('L'.toNat,page "NO"),('P'.toNat,page "QRS"),('T'.toNat,page "UV"),('X'.toNat,page "YZ")]

def figureAfterB : Tree Nat :=
  .branch (page "AC") [('E'.toNat,page "JK"),('L'.toNat,page "NO"),('P'.toNat,page "QRS"),('T'.toNat,page "UV"),('X'.toNat,page "YZ")]

theorem figure_b : erase 3 2 'F'.toNat figure18_8 = figureAfterF := by rfl

theorem figure_c : erase 3 2 'M'.toNat figureAfterF = figureAfterM := by rfl

theorem figure_d : erase 3 2 'G'.toNat figureAfterM = figureAfterG := by rfl

theorem figure_e : erase 3 2 'D'.toNat figureAfterG = figureAfterD := by rfl

theorem figure_f : erase 3 1 'B'.toNat figureAfterD = figureAfterB := by rfl

def exerciseAfterC : Tree Nat :=
  .branch (page "AEJK") [('L'.toNat,page "NO"),('P'.toNat,page "QRS"),('T'.toNat,page "UV"),('X'.toNat,page "YZ")]

def exerciseAfterP : Tree Nat :=
  .branch (page "AEJK") [('L'.toNat,page "NO"),('Q'.toNat,page "RS"),('T'.toNat,page "UV"),('X'.toNat,page "YZ")]

def exerciseAfterV : Tree Nat :=
  .branch (page "AEJK") [('L'.toNat,page "NO"),('Q'.toNat,page "RS"),('T'.toNat,page "UXYZ")]

theorem exercise18_3_1c : erase 3 1 'C'.toNat figureAfterB = exerciseAfterC := by rfl

theorem exercise18_3_1p : erase 3 1 'P'.toNat exerciseAfterC = exerciseAfterP := by rfl

theorem exercise18_3_1v : erase 3 1 'V'.toNat exerciseAfterP = exerciseAfterV := by rfl

end Examples

end CLRS.BTrees.Deletion
