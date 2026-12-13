import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort

namespace CLRS.BTrees.Insertion

/-- Each child of a branch has the same height. A branch stores its leftmost
child separately, then the remaining children paired with their separators. -/
def Page (α : Type) : ℕ → Type
  | 0 => List α
  | h+1 => Page α h × List (α × Page α h)

def Page.leaf (xs : List α) : Page α 0 := xs

def Page.branch (first : Page α h) (rest : List (α × Page α h)) : Page α (h+1) :=
  (first,rest)

abbrev Tree (α : Type) := Σ h, Page α h

def empty : Tree α := ⟨0, Page.leaf []⟩

def count : {h : ℕ} → Page α h → ℕ
  | 0, xs => xs.length
  | _+1, (_,rest) => rest.length

def tailKeys (f : Page α h → List α) (rest : List (α × Page α h)) : List α :=
  rest.flatMap fun (k, r) => k :: f r

def inorder : {h : ℕ} → Page α h → List α
  | 0, xs => xs
  | h+1, (first,rest) => inorder first ++ tailKeys (inorder (h := h)) rest

@[simp] theorem tailKeys_nil (f : Page α h → List α) :
    tailKeys f [] = [] := rfl

@[simp] theorem tailKeys_cons (f : Page α h → List α) (k : α) (p : Page α h) (ps) :
    tailKeys f ((k,p)::ps) = k :: (f p ++ tailKeys f ps) := rfl

@[simp] theorem tailKeys_append (f : Page α h → List α) (l r) :
    tailKeys f (l ++ r) = tailKeys f l ++ tailKeys f r :=
  List.flatMap_append

/-- Cut a list at the given median index. -/
def cut : ℕ → List α → Option (List α × α × List α)
  | 0, x :: xs => some ([], x, xs)
  | k+1, x :: xs => (cut k xs).map fun (pre,m,post) => (x::pre,m,post)
  | _, [] => none

theorem cut_spec {k : ℕ} {xs l r : List α} {x : α}
    (h : cut k xs = some (l,x,r)) : xs = l ++ x :: r ∧ l.length = k := by
  induction k generalizing xs l r x with
  | zero =>
    cases xs with
    | nil => simp [cut] at h
    | cons hd tl =>
      simp only [cut, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl,rfl⟩
      simp
  | succ k ih =>
    cases xs with
    | nil => simp [cut] at h
    | cons hd tl =>
      cases e : cut k tl with
      | none => simp [cut,e] at h
      | some tup =>
        rcases tup with ⟨p,m,s⟩
        simp only [cut,e,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl,rfl⟩
        obtain ⟨eq,len⟩ := ih e
        simp [eq,len]

theorem cut_exists (k : ℕ) (xs : List α) (h : k < xs.length) :
    ∃ l x r, cut k xs = some (l,x,r) := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at h
    | cons x xs => exact ⟨[],x,xs,rfl⟩
  | succ k ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      obtain ⟨l,m,r,e⟩ := ih xs (by simpa using h)
      exact ⟨x::l,m,r,by simp [cut,e]⟩

/-- Split the local keys at index `k` (zero based), preserving child heights. -/
def split (k : ℕ) : {h : ℕ} → Page α h → Option (Page α h × α × Page α h)
  | 0, xs => (cut k xs).map fun (l,x,r) => (.leaf l,x,.leaf r)
  | _+1, (first,rest) =>
    (cut k rest).map fun (l,(x,middle),r) => (.branch first l,x,.branch middle r)

theorem split_spec {k : ℕ} {p l r : Page α h} {m : α}
    (e : split k p = some (l,m,r)) :
    inorder p = inorder l ++ m :: inorder r ∧ count l = k ∧
      count p = count l + 1 + count r := by
  cases h with
  | zero =>
    let xs : List α := p
    change split k (Page.leaf xs) = _ at e
    cases c : cut k xs with
    | none => simp [split,Page.leaf,c] at e
    | some tup =>
      rcases tup with ⟨pre,x,post⟩
      simp only [split,Page.leaf,c,Option.map_some,Option.some.injEq,Prod.mk.injEq] at e
      rcases e with ⟨rfl,rfl,rfl⟩
      obtain ⟨eq,len⟩ := cut_spec c
      change xs = _ ∧ _ ∧ xs.length = _
      simp [inorder,count,Page.leaf,len,eq]
      omega
  | succ h =>
    change Page α h × List (α × Page α h) at p
    obtain ⟨first,rest⟩ := p
    cases c : cut k rest with
    | none => simp [split,Page.leaf,c] at e
    | some tup =>
      rcases tup with ⟨pre,⟨x,middle⟩,post⟩
      simp only [split,Page.leaf,c,Option.map_some,Option.some.injEq,Prod.mk.injEq] at e
      rcases e with ⟨rfl,rfl,rfl⟩
      obtain ⟨eq,len⟩ := cut_spec c
      simp [inorder,count,Page.branch,len,eq,List.append_assoc]
      omega

theorem split_exists (k : ℕ) (p : Page α h) (hk : k < count p) :
    ∃ l x r, split k p = some (l,x,r) := by
  cases h with
  | zero =>
    let xs : List α := p
    obtain ⟨l,x,r,e⟩ := cut_exists k xs hk
    exact ⟨.leaf l,x,.leaf r,by change split k (Page.leaf xs) = _; simp [split,Page.leaf,e]⟩
  | succ h =>
    change Page α h × List (α × Page α h) at p
    obtain ⟨first,rest⟩ := p
    obtain ⟨l,⟨x,m⟩,r,e⟩ := cut_exists k rest hk
    exact ⟨.branch first l,x,.branch m r,by simp [split,e]⟩

def capacity (t : ℕ) := 2*t-1

def splitFull (t : ℕ) (p : Page α h) : Option (Page α h × α × Page α h) :=
  if count p = capacity t then split (t-1) p else none

/-- The lower bound is supplied for the current page; every child is a
nonroot page and has at least `t-1` keys. -/
def Sized (t minimum : ℕ) : {h : ℕ} → Page α h → Prop
  | 0, xs => minimum ≤ xs.length ∧ xs.length ≤ capacity t
  | h+1, (first,rest) =>
    minimum ≤ rest.length ∧ rest.length ≤ capacity t ∧ Sized t (t-1) first ∧
      ∀ p ∈ rest, Sized t (t-1) (h:=h) p.2

theorem sized_bounds {t lo : ℕ} {p : Page α h} (e : Sized t lo p) :
    lo ≤ count p ∧ count p ≤ capacity t := by
  cases h with
  | zero => exact e
  | succ h =>
    change Page α h × List (α × Page α h) at p
    obtain ⟨first,rest⟩ := p
    exact ⟨e.1,e.2.1⟩

theorem splitFull_some {t : ℕ} {p l r : Page α h} {m : α}
    (e : splitFull t p = some (l,m,r)) :
    count p = capacity t ∧ split (t-1) p = some (l,m,r) := by
  unfold splitFull at e
  split at e
  · exact ⟨‹_›,e⟩
  · contradiction

theorem splitFull_exists {t : ℕ} (ht : 2 ≤ t) (p : Page α h)
    (full : count p = capacity t) : ∃ l m r, splitFull t p = some (l,m,r) := by
  have hp : t-1 < count p := by unfold capacity at full; omega
  obtain ⟨l,m,r,e⟩ := split_exists (t-1) p hp
  exact ⟨l,m,r,by simp [splitFull,full,e]⟩

theorem splitFull_none {t : ℕ} (ht : 2 ≤ t) {p : Page α h}
    (bound : count p ≤ capacity t) (e : splitFull t p = none) :
    count p < capacity t := by
  by_contra! h
  obtain ⟨l,m,r,eq⟩ := splitFull_exists ht p (by omega)
  rw [e] at eq
  contradiction

theorem splitFull_sizes {t : ℕ} (ht : 2 ≤ t) {p l r : Page α h} {m : α}
    (e : splitFull t p = some (l,m,r)) :
    count l = t-1 ∧ count r = t-1 ∧ t-1 < capacity t := by
  obtain ⟨full,hs⟩ := splitFull_some e
  obtain ⟨_,left,both⟩ := split_spec hs
  unfold capacity at *
  omega

theorem splitFull_sized {t lo : ℕ} (ht : 2 ≤ t) {p l r : Page α h} {m : α}
    (valid : Sized t lo p) (e : splitFull t p = some (l,m,r)) :
    Sized t (t-1) l ∧ Sized t (t-1) r := by
  obtain ⟨nL,nR,bound⟩ := splitFull_sizes ht e
  obtain ⟨_,hs⟩ := splitFull_some e
  cases h with
  | zero =>
    exact ⟨⟨nL.ge,by change count l ≤ _; omega⟩,
      ⟨nR.ge,by change count r ≤ _; omega⟩⟩
  | succ h =>
    change Page α h × List (α × Page α h) at p
    obtain ⟨first,rest⟩ := p
    cases hc : cut (t-1) rest with
    | none => simp [split,hc] at hs
    | some triple =>
      rcases triple with ⟨pre,⟨med,next⟩,post⟩
      simp only [split,hc,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hs
      rcases hs with ⟨rfl,rfl,rfl⟩
      obtain ⟨keySplit,_⟩ := cut_spec hc
      change count (Page.branch first pre) = t-1 at nL
      change count (Page.branch next post) = t-1 at nR
      change _ ∧ _ ∧ Sized t (t-1) first ∧ ∀ z ∈ rest, Sized t (t-1) z.2 at valid
      rw [keySplit] at valid
      refine ⟨⟨nL.ge,by change count (Page.branch first pre) ≤ _; omega,valid.2.2.1,?_⟩,
        ⟨nR.ge,by change count (Page.branch next post) ≤ _; omega,valid.2.2.2 (med,next) (by simp),?_⟩⟩
      · intro z hz
        exact valid.2.2.2 z (List.mem_append.mpr (.inl hz))
      · intro z hz
        exact valid.2.2.2 z (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ hz)))

/-- The root may be an empty leaf. An internal root has at least one key. -/
def ValidSize (t : ℕ) (p : Tree α) : Prop :=
  Sized t (if p.1 = 0 then 0 else 1) p.2

section Ordered
variable [LinearOrder α]

def insertKey (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else y :: insertKey x ys

theorem insertKey_perm (x : α) (ys : List α) : (insertKey x ys).Perm (x::ys) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [insertKey]
    split
    · exact .refl _
    · exact (ih.cons y).trans (.swap x y ys)

/-- Choose between the two nonfull halves after a full node's median is promoted. -/
def descend (t : ℕ) (x : α) (update : Page α h → Page α h)
    (child : Page α h) (rest : List (α × Page α h)) :
    Page α h × List (α × Page α h) :=
  match splitFull t child with
  | none => (update child,rest)
  | some (l,m,r) =>
    if m < x then (l,(m,update r)::rest)
    else (update l,(m,r)::rest)

/-- Scan separators to find the target child. Split only that child if full. -/
def route (t : ℕ) (x : α) (update : Page α h → Page α h) (first : Page α h) :
    List (α × Page α h) → Page α h × List (α × Page α h)
  | [] => descend t x update first []
  | (key,child)::rest =>
    if x < key then descend t x update first ((key,child)::rest)
    else
      let (next,tail) := route t x update child rest
      (first,(key,next)::tail)

def insertNonfull (t : ℕ) (x : α) : {h : ℕ} → Page α h → Page α h
  | 0, xs => .leaf (insertKey x xs)
  | h+1, (first,rest) =>
    let (a,b) := route t x (insertNonfull t x (h:=h)) first rest
    .branch a b

def insert (t : ℕ) (x : α) (p : Tree α) : Tree α :=
  match splitFull t p.2 with
  | none => ⟨p.1,insertNonfull t x p.2⟩
  | some (l,m,r) => ⟨p.1+1,insertNonfull t x (.branch l [(m,r)])⟩

def forestKeys (p : Page α h × List (α × Page α h)) : List α :=
  inorder p.1 ++ tailKeys inorder p.2

theorem descend_perm (t : ℕ) (x : α) (upd : Page α h → Page α h)
    (hu : ∀ p, (inorder (upd p)).Perm (x :: inorder p))
    (p : Page α h) (ps : List (α × Page α h)) :
    (forestKeys (descend t x upd p ps)).Perm (x :: forestKeys (p,ps)) := by
  unfold descend
  cases hs : splitFull t p with
  | none => exact (hu p).append_right _
  | some triple =>
    rcases triple with ⟨l,m,r⟩
    have how : inorder p = inorder l ++ m :: inorder r := by
      unfold splitFull at hs
      split at hs
      · exact (split_spec hs).1
      · contradiction
    rw [forestKeys]
    by_cases h : m < x
    · simp [if_pos h,forestKeys,how,List.append_assoc]
      have hmove : (inorder l ++ m :: x :: (inorder r ++ tailKeys inorder ps)).Perm
          (x :: (inorder l ++ m :: (inorder r ++ tailKeys inorder ps))) :=
        by simpa [List.append_assoc] using (List.perm_middle (a:=x) (l₁ := inorder l ++ [m])
          (l₂ := inorder r ++ tailKeys inorder ps))
      exact (((hu r).append_right _).cons m |>.append_left (inorder l)).trans hmove
    · simp [if_neg h,forestKeys,how,List.append_assoc]
      exact (hu l).append_right _

theorem route_perm (t : ℕ) (x : α) (upd : Page α h → Page α h)
    (hu : ∀ p, (inorder (upd p)).Perm (x :: inorder p))
    (p : Page α h) (ps : List (α × Page α h)) :
    (forestKeys (route t x upd p ps)).Perm (x :: forestKeys (p,ps)) := by
  induction ps generalizing p with
  | nil => exact descend_perm t x upd hu p []
  | cons entry rest ih =>
    rcases entry with ⟨k,c⟩
    by_cases h : x < k
    · simpa only [route,if_pos h] using descend_perm t x upd hu p ((k,c)::rest)
    · simp only [route,if_neg h]
      cases e : route t x upd c rest with
      | mk p' ps' =>
        have hh := ih c
        rw [e] at hh
        unfold forestKeys at hh ⊢
        simp only [tailKeys_cons]
        have hm := (hh.cons k).append_left (inorder p)
        exact hm.trans (by
          change (inorder p ++ k :: x :: (inorder c ++ tailKeys inorder rest)).Perm _
          simpa [List.append_assoc] using
            (List.perm_middle (a:=x) (l₁:=inorder p ++ [k])
              (l₂:=inorder c ++ tailKeys inorder rest)))

theorem insertNonfull_perm (t : ℕ) (x : α) (p : Page α h) :
    (inorder (insertNonfull t x p)).Perm (x :: inorder p) := by
  induction h with
  | zero => exact insertKey_perm x p
  | succ h ih =>
    change Page α h × List (α × Page α h) at p
    obtain ⟨first,rest⟩ := p
    exact route_perm t x _ ih first rest

theorem insert_perm (t : ℕ) (x : α) (p : Tree α) :
    (inorder (insert t x p).2).Perm (x :: inorder p.2) := by
  unfold insert
  cases hs : splitFull t p.2 with
  | none => exact insertNonfull_perm _ _ _
  | some triple =>
    rcases triple with ⟨l,m,r⟩
    have how : inorder p.2 = inorder l ++ m :: inorder r := by
      unfold splitFull at hs
      split at hs
      · exact (split_spec hs).1
      · contradiction
    rw [how]
    simpa [inorder,Page.branch] using insertNonfull_perm t x (.branch l [(m,r)])

theorem insert_height (t : ℕ) (x : α) (p : Tree α) :
    (insert t x p).1 = p.1 + (if (splitFull t p.2).isSome then 1 else 0) := by
  unfold insert
  cases splitFull t p.2 <;> simp

private theorem ordered_replace_left {x : α} {l n r : List α}
    (ordered : (l++r).Pairwise (· ≤ ·)) (perm : n.Perm (x::l))
    (ns : n.Pairwise (· ≤ ·)) (xb : ∀ b ∈ r, x ≤ b) :
    (n++r).Pairwise (· ≤ ·) := by
  obtain ⟨_,rs,bridge⟩ := List.pairwise_append.mp ordered
  refine List.pairwise_append.mpr ⟨ns,rs,?_⟩
  intro a ha b hb
  rcases List.mem_cons.mp (perm.mem_iff.mp ha) with rfl | ha
  · exact xb b hb
  · exact bridge a ha b hb

private theorem ordered_replace_right {x : α} {l n r : List α}
    (ordered : (l++r).Pairwise (· ≤ ·)) (perm : n.Perm (x::r))
    (ns : n.Pairwise (· ≤ ·)) (xb : ∀ a ∈ l, a ≤ x) :
    (l++n).Pairwise (· ≤ ·) := by
  obtain ⟨ls,_,bridge⟩ := List.pairwise_append.mp ordered
  refine List.pairwise_append.mpr ⟨ls,ns,?_⟩
  intro a ha b hb
  rcases List.mem_cons.mp (perm.mem_iff.mp hb) with rfl | hb
  · exact xb a ha
  · exact bridge a ha b hb

theorem insertKey_sorted (x : α) (ys : List α) (hy : ys.Pairwise (· ≤ ·)) :
    (insertKey x ys).Pairwise (· ≤ ·) := by
  induction ys with
  | nil => simp [insertKey]
  | cons y ys ih =>
    obtain ⟨b,ord⟩ := List.pairwise_cons.mp hy
    by_cases h : x < y
    · simp only [insertKey,if_pos h]
      refine List.pairwise_cons.mpr ⟨?_,hy⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact le_of_lt h
      · exact (le_of_lt h).trans (b a ha)
    · simp only [insertKey,if_neg h]
      refine List.pairwise_cons.mpr ⟨?_,ih ord⟩
      intro a ha
      rcases List.mem_cons.mp ((insertKey_perm x ys).mem_iff.mp ha) with rfl | ha
      · exact le_of_not_gt h
      · exact b a ha

theorem descend_sorted (t : ℕ) (x : α) (upd : Page α h → Page α h)
    (hu : ∀ p, (inorder (upd p)).Perm (x :: inorder p))
    (hs : ∀ p, (inorder p).Pairwise (· ≤ ·) → (inorder (upd p)).Pairwise (· ≤ ·))
    (p : Page α h) (ps : List (α × Page α h))
    (ord : (forestKeys (p,ps)).Pairwise (· ≤ ·))
    (xb : ∀ b ∈ tailKeys inorder ps, x ≤ b) :
    (forestKeys (descend t x upd p ps)).Pairwise (· ≤ ·) := by
  unfold forestKeys at ord
  unfold descend
  cases hs' : splitFull t p with
  | none =>
    exact ordered_replace_left ord (hu p) (hs p (List.pairwise_append.mp ord).1) xb
  | some triple =>
    rcases triple with ⟨l,m,r⟩
    have how : inorder p = inorder l ++ m :: inorder r := by
      unfold splitFull at hs'
      split at hs'
      · exact (split_spec hs').1
      · contradiction
    rw [how] at ord
    change ((inorder l ++ m :: inorder r) ++ tailKeys inorder ps).Pairwise (· ≤ ·) at ord
    have ord' : (inorder l ++ m :: (inorder r ++ tailKeys inorder ps)).Pairwise (· ≤ ·) := by
      simpa only [List.append_assoc,List.cons_append] using ord
    have ol := (List.pairwise_append.mp ord').1
    have om := (List.pairwise_append.mp ord').2.1
    have oright := (List.pairwise_cons.mp om).2
    have ore := (List.pairwise_append.mp oright).1
    by_cases lt : m < x
    · simp only [if_pos lt,forestKeys,tailKeys_cons]
      have hR : ((inorder (upd r)) ++ tailKeys inorder ps).Pairwise (· ≤ ·) :=
        ordered_replace_left oright (hu r) (hs r ore) xb
      have hp : (inorder (upd r) ++ tailKeys inorder ps).Perm (x::(inorder r ++ tailKeys inorder ps)) :=
        (hu r).append_right _
      have hm : (m :: (inorder (upd r) ++ tailKeys inorder ps)).Pairwise (· ≤ ·) := by
        refine List.pairwise_cons.mpr ⟨?_,hR⟩
        intro a ha
        rcases List.mem_cons.mp (hp.mem_iff.mp ha) with rfl | ha
        · exact le_of_lt lt
        · exact (List.pairwise_cons.mp om).1 a ha
      refine ordered_replace_right (x:=x) ord' (n := m :: (inorder (upd r) ++ tailKeys inorder ps)) ?_ hm ?_
      · exact (hp.cons m).trans (.swap x m _)
      · intro a ha
        exact ((List.pairwise_append.mp ord').2.2 a ha _ (by simp)).trans (le_of_lt lt)
    · simp only [if_neg lt,forestKeys,tailKeys_cons]
      refine ordered_replace_left ord' (hu l) (hs l ol) ?_
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact le_of_not_gt lt
      · exact (le_of_not_gt lt).trans ((List.pairwise_cons.mp om).1 b hb)

theorem route_sorted (t : ℕ) (x : α) (upd : Page α h → Page α h)
    (hu : ∀ p, (inorder (upd p)).Perm (x :: inorder p))
    (hs : ∀ p, (inorder p).Pairwise (· ≤ ·) → (inorder (upd p)).Pairwise (· ≤ ·))
    (p : Page α h) (ps : List (α × Page α h))
    (ord : (forestKeys (p,ps)).Pairwise (· ≤ ·)) :
    (forestKeys (route t x upd p ps)).Pairwise (· ≤ ·) := by
  induction ps generalizing p with
  | nil =>
    exact descend_sorted t x upd hu hs p [] ord (by simp)
  | cons entry rest ih =>
    rcases entry with ⟨k,c⟩
    change (inorder p ++ k :: (inorder c ++ tailKeys inorder rest)).Pairwise (· ≤ ·) at ord
    have os := (List.pairwise_append.mp ord).2.1
    by_cases lt : x < k
    · simp only [route,if_pos lt]
      apply descend_sorted t x upd hu hs p ((k,c)::rest) ord
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact le_of_lt lt
      · exact (le_of_lt lt).trans ((List.pairwise_cons.mp os).1 a ha)
    · simp only [route,if_neg lt]
      have os' : (forestKeys (c,rest)).Pairwise (· ≤ ·) := (List.pairwise_cons.mp os).2
      have rightS := ih c os'
      have rightP := route_perm t x upd hu c rest
      cases eq : route t x upd c rest with
      | mk d ds =>
        rw [eq] at rightS rightP
        change (inorder p ++ k :: forestKeys (d,ds)).Pairwise (· ≤ ·)
        rw [← List.singleton_append, ← List.append_assoc]
        refine ordered_replace_right (r:=forestKeys (c,rest)) ?_ rightP rightS ?_
        · simpa only [List.append_assoc,List.singleton_append] using ord
        · intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · exact ((List.pairwise_append.mp ord).2.2 a ha k (by simp)).trans (le_of_not_gt lt)
          · simpa using (List.mem_singleton.mp ha ▸ le_of_not_gt lt)

theorem insertNonfull_sorted (t : ℕ) (x : α) (p : Page α h)
    (ord : (inorder p).Pairwise (· ≤ ·)) :
    (inorder (insertNonfull t x p)).Pairwise (· ≤ ·) := by
  induction h with
  | zero => exact insertKey_sorted x p ord
  | succ h ih =>
    change Page α h × List (α × Page α h) at p
    obtain ⟨first,rest⟩ := p
    exact route_sorted t x _ (insertNonfull_perm t x) ih first rest ord

theorem insert_sorted (t : ℕ) (x : α) (p : Tree α) (ord : (inorder p.2).Pairwise (· ≤ ·)) :
    (inorder (insert t x p).2).Pairwise (· ≤ ·) := by
  unfold insert
  cases hs : splitFull t p.2 with
  | none => exact insertNonfull_sorted _ _ _ ord
  | some triple =>
    rcases triple with ⟨l,m,r⟩
    have how : inorder p.2 = inorder l ++ m :: inorder r := by
      unfold splitFull at hs
      split at hs
      · exact (split_spec hs).1
      · contradiction
    change (inorder (insertNonfull t x (Page.branch l [(m,r)]))).Pairwise (· ≤ ·)
    apply insertNonfull_sorted
    rw [how] at ord
    simpa [inorder,Page.branch] using ord

theorem descend_sized (t : ℕ) (ht : 2 ≤ t) (x : α)
    (upd : Page α h → Page α h)
    (hu : ∀ p, Sized t (t-1) p → count p < capacity t → Sized t (t-1) (upd p))
    (p : Page α h) (ps : List (α × Page α h))
    (hp : Sized t (t-1) p) (hs : ∀ z ∈ ps, Sized t (t-1) z.2) :
    let a := descend t x upd p ps
    Sized t (t-1) a.1 ∧ (∀ z ∈ a.2, Sized t (t-1) z.2) ∧
      ps.length ≤ a.2.length ∧ a.2.length ≤ ps.length+1 := by
  unfold descend
  cases e : splitFull t p with
  | none =>
    exact ⟨hu p hp (splitFull_none ht (sized_bounds hp).2 e),hs,le_rfl,Nat.le_succ _⟩
  | some triple =>
    rcases triple with ⟨l,m,r⟩
    obtain ⟨hl,hr⟩ := splitFull_sized ht hp e
    obtain ⟨el,er,bd⟩ := splitFull_sizes ht e
    by_cases h : m < x
    · simp only [if_pos h, List.length_cons]
      refine ⟨hl,?_,Nat.le_succ _,le_rfl⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hu r hr (er ▸ bd)
      · exact hs z hz
    · simp only [if_neg h,List.length_cons]
      refine ⟨hu l hl (el ▸ bd),?_,Nat.le_succ _,le_rfl⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hr
      · exact hs z hz

theorem route_sized (t : ℕ) (ht : 2 ≤ t) (x : α)
    (upd : Page α h → Page α h)
    (hu : ∀ p, Sized t (t-1) p → count p < capacity t → Sized t (t-1) (upd p))
    (p : Page α h) (ps : List (α × Page α h))
    (hp : Sized t (t-1) p) (hs : ∀ z ∈ ps, Sized t (t-1) z.2) :
    let a := route t x upd p ps
    Sized t (t-1) a.1 ∧ (∀ z ∈ a.2, Sized t (t-1) z.2) ∧
      ps.length ≤ a.2.length ∧ a.2.length ≤ ps.length+1 := by
  induction ps generalizing p with
  | nil => exact descend_sized t ht x upd hu p [] hp hs
  | cons head rest ih =>
    rcases head with ⟨k,c⟩
    by_cases lt : x < k
    · simpa only [route,if_pos lt] using descend_sized t ht x upd hu p ((k,c)::rest) hp hs
    · simp only [route,if_neg lt,List.length_cons]
      have h := ih c (hs (k,c) (List.mem_cons_self ..))
        (fun z hz => hs z (List.mem_cons_of_mem _ hz))
      cases e : route t x upd c rest with
      | mk d ds =>
        simp only [e,Prod.fst,Prod.snd] at h
        obtain ⟨hd,hds,lb,ub⟩ := h
        simp only [Prod.fst,Prod.snd,List.length_cons]
        refine ⟨hp,?_,by omega,by omega⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hd
        · exact hds z hz

theorem insertNonfull_size (t : ℕ) (ht : 2 ≤ t) (x : α) (p : Page α h) (lo : ℕ)
    (valid : Sized t lo p) (nonfull : count p < capacity t) :
    Sized t lo (insertNonfull t x p) := by
  induction h generalizing lo with
  | zero =>
    have len := (insertKey_perm x p).length_eq
    simp only [List.length_cons] at len
    change lo ≤ p.length ∧ p.length ≤ capacity t at valid
    change p.length < capacity t at nonfull
    change lo ≤ (insertKey x p).length ∧ (insertKey x p).length ≤ capacity t
    omega
  | succ h ih =>
    change Page α h × List (α × Page α h) at p
    obtain ⟨first,rest⟩ := p
    have low := valid.1
    have nz : rest.length < capacity t := nonfull
    have hu := route_sized t ht x (insertNonfull t x) (fun p vp b => ih p (t-1) vp b)
      first rest valid.2.2.1 valid.2.2.2
    dsimp only at hu
    change Sized t lo (Page.branch (route t x _ first rest).1 (route t x _ first rest).2)
    exact ⟨(show lo ≤ rest.length from low).trans hu.2.2.1,
      hu.2.2.2.trans (by omega), hu.1, hu.2.1⟩

theorem insert_size (t : ℕ) (ht : 2 ≤ t) (x : α) (p : Tree α) (valid : ValidSize t p) :
    ValidSize t (insert t x p) := by
  unfold insert
  cases e : splitFull t p.2 with
  | none =>
    exact insertNonfull_size t ht x p.2 _ valid (splitFull_none ht (sized_bounds valid).2 e)
  | some triple =>
    rcases triple with ⟨l,m,r⟩
    obtain ⟨hl,hr⟩ := splitFull_sized ht valid e
    have cap : 1 < capacity t := by unfold capacity; omega
    change Sized t (if p.1+1 = 0 then 0 else 1) (insertNonfull t x (.branch l [(m,r)]))
    rw [if_neg (Nat.succ_ne_zero _)]
    refine insertNonfull_size t ht x (.branch l [(m,r)]) 1 ⟨le_rfl,cap.le,hl,?_⟩ cap
    intro z hz
    rcases List.mem_singleton.mp hz with rfl
    exact hr

/-- All B-tree structural and ordering invariants are preserved by insertion. -/
theorem insert_valid (t : ℕ) (ht : 2 ≤ t) (x : α) (p : Tree α)
    (sz : ValidSize t p) (ord : (inorder p.2).Pairwise (· ≤ ·)) :
    ValidSize t (insert t x p) ∧ (inorder (insert t x p).2).Pairwise (· ≤ ·) :=
  ⟨insert_size t ht x p sz, insert_sorted t x p ord⟩

end Ordered
end CLRS.BTrees.Insertion
