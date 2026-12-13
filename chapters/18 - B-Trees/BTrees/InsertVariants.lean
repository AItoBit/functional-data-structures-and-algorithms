import BTrees.Insert

namespace CLRS.BTrees.Insertion

variable {α : Type} [LinearOrder α]

/-- Internal pages have degree `t`, and leaves have their own degree. -/
def degreeFor (t leaf : ℕ) : ℕ → ℕ
  | 0 => leaf
  | _+1 => t

def insertMixedNonfull (t leaf : ℕ) (x : α) : {h : ℕ} → Page α h → Page α h
  | 0, xs => .leaf (insertKey x xs)
  | h+1, (first, rest) =>
    let (a,b) := route (degreeFor t leaf h) x (insertMixedNonfull t leaf x (h:=h)) first rest
    .branch a b

def insertMixed (t leaf : ℕ) (x : α) (p : Tree α) : Tree α :=
  match splitFull (degreeFor t leaf p.1) p.2 with
  | none => ⟨p.1, insertMixedNonfull t leaf x p.2⟩
  | some (l,m,r) => ⟨p.1+1, insertMixedNonfull t leaf x (.branch l [(m,r)])⟩

theorem insertMixedNonfull_perm (t leaf : ℕ) (x : α) (p : Page α h) :
    (inorder (insertMixedNonfull t leaf x p)).Perm (x :: inorder p) := by
  induction h with
  | zero => exact insertKey_perm x p
  | succ h ih =>
    cases p with
    | mk first rest =>
      exact route_perm (degreeFor t leaf h) x (insertMixedNonfull t leaf x) ih first rest

theorem insertMixed_perm (t leaf : ℕ) (x : α) (p : Tree α) :
    (inorder (insertMixed t leaf x p).2).Perm (x :: inorder p.2) := by
  unfold insertMixed
  cases hs : splitFull (degreeFor t leaf p.1) p.2 with
  | none => exact insertMixedNonfull_perm t leaf x p.2
  | some triple =>
    rcases triple with ⟨l,m,r⟩
    have e : inorder p.2 = inorder l ++ m :: inorder r := by
      unfold splitFull at hs
      split at hs
      · exact (split_spec hs).1
      · contradiction
    rw [e]
    simpa [inorder,Page.branch] using insertMixedNonfull_perm t leaf x (Page.branch l [(m,r)])

theorem insertMixedNonfull_sorted (t leaf : ℕ) (x : α) (p : Page α h)
    (ord : (inorder p).Pairwise (· ≤ ·)) :
    (inorder (insertMixedNonfull t leaf x p)).Pairwise (· ≤ ·) := by
  induction h with
  | zero => exact insertKey_sorted x p ord
  | succ h ih =>
    cases p with
    | mk first rest =>
      exact route_sorted (degreeFor t leaf h) x _ (insertMixedNonfull_perm t leaf x)
        ih first rest ord

theorem insertMixed_sorted (t leaf : ℕ) (x : α) (p : Tree α)
    (ord : (inorder p.2).Pairwise (· ≤ ·)) :
    (inorder (insertMixed t leaf x p).2).Pairwise (· ≤ ·) := by
  unfold insertMixed
  cases hs : splitFull (degreeFor t leaf p.1) p.2 with
  | none => exact insertMixedNonfull_sorted _ _ _ _ ord
  | some triple =>
    rcases triple with ⟨l,m,r⟩
    have how : inorder p.2 = inorder l ++ m :: inorder r := by
      unfold splitFull at hs
      split at hs
      · exact (split_spec hs).1
      · contradiction
    rw [how] at ord
    exact insertMixedNonfull_sorted t leaf x (Page.branch l [(m,r)]) (by simpa [inorder,Page.branch] using ord)

theorem degreeFor_uniform (t h : ℕ) : degreeFor t t h = t := by cases h <;> rfl

theorem mixedNonfull_uniform (t : ℕ) (x : α) (p : Page α h) :
    insertMixedNonfull t t x p = insertNonfull t x p := by
  induction h with
  | zero => rfl
  | succ h ih =>
    cases p with
    | mk first rest =>
      simp only [insertMixedNonfull, insertNonfull, degreeFor_uniform, funext ih]

theorem mixed_uniform (t : ℕ) (x : α) (p : Tree α) : insertMixed t t x p = insert t x p := by
  simp only [insertMixed,insert,degreeFor_uniform,mixedNonfull_uniform]
  rfl

/-- Pre-insertion snapshot is retained if this insertion encounters a
full node. Selection follows the same separator rule as `route`. -/
def target (x : α) (c : Page α h) : List (α × Page α h) → Page α h
  | [] => c
  | (key,child)::rest => if x < key then c else target x child rest

def encountersFull (t : ℕ) (x : α) : {h : ℕ} → Page α h → Bool
  | 0, p => decide (count p = capacity t)
  | _+1, p => decide (count p = capacity t) || encountersFull t x (target x p.1 p.2)

def levels : {h : ℕ} → Page α h → List (List α)
  | 0, p => [p]
  | _+1, p => (p.2.map Prod.fst) :: (levels p.1 ++ p.2.flatMap fun q => levels q.2)

/-- A preorder list of pages, with each page represented by its local keys. -/
def showRun (t : ℕ) (p : Tree α) : List α → List (List (List α)) × Tree α
  | [] => ([],p)
  | x :: xs =>
    let (snapshots, result) := showRun t (insert t x p) xs
    (if encountersFull t x p.2 then levels p.2 :: snapshots else snapshots, result)

def exerciseKeys : List ℕ := "FSQKCLHTVWMRNPABXYDZE".toList.map Char.toNat

def exerciseRun := showRun 2 (empty : Tree ℕ) exerciseKeys

def nodeCount : {h : ℕ} → Page α h → ℕ
  | 0, _ => 1
  | _+1, p => 1 + nodeCount p.1 + (p.2.map fun q => nodeCount q.2).sum

def ascending (n : ℕ) : Tree ℕ :=
  (List.range n).foldl (fun p i => insert 2 (i+1) p) empty

end CLRS.BTrees.Insertion
