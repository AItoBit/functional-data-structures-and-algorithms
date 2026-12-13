import HashTables.Chaining

namespace CLRS.HashTables.Chaining.Packed

/-- A flag distinguishes a free record with two links from an occupied
record with its satellite data and a single chain link. -/
inductive Cell (ι α : Type*) where
  | free (prev next : Option ι)
  | used (value : α) (next : Option ι)
  deriving DecidableEq, Repr

structure Store (ι α : Type*) where
  get : ι → Cell ι α
  head : Option ι

variable [DecidableEq ι]

def Store.write (S : Store ι α) (i : ι) (c : Cell ι α) : Store ι α :=
  { S with get := Function.update S.get i c }

theorem write_here (S : Store ι α) (i : ι) (c : Cell ι α) : (S.write i c).get i = c := by
  simp [Store.write]

theorem write_else (S : Store ι α) {i j : ι} (h : j ≠ i) (c : Cell ι α) :
    (S.write i c).get j = S.get j := Function.update_of_ne h _ _

def prevFree (S : Store ι α) (i : Option ι) (p : Option ι) : Store ι α :=
  match i with
  | none => S
  | some i => match S.get i with
    | .free _ q => S.write i (.free p q)
    | .used _ _ => S

def nextFree (S : Store ι α) (i : Option ι) (q : Option ι) : Store ι α :=
  match i with
  | none => { S with head := q }
  | some i => match S.get i with
    | .free p _ => S.write i (.free p q)
    | .used _ _ => S

/-- Remove a free slot supplied by address. No search of the free list occurs. -/
def take (S : Store ι α) (i : ι) : Option (Store ι α) :=
  match S.get i with
  | .used _ _ => none
  | .free p q => some (prevFree (nextFree S p q) q p)

/-- Return a slot to the head of the free list. -/
def give (S : Store ι α) (i : ι) : Store ι α :=
  let S' := prevFree S S.head (some i)
  { S'.write i (.free none S.head) with head := some i }

theorem give_spec (S : Store ι α) (i : ι) :
    (give S i).head = some i ∧ (give S i).get i = .free none S.head := by
  simp [give, write_here]

theorem prevFree_preserves_used (S : Store ι α) (j : Option ι) (p : Option ι)
    (i : ι) (x : α) (q : Option ι) (h : S.get i = .used x q) :
    (prevFree S j p).get i = .used x q := by
  cases j with
  | none => exact h
  | some a =>
    by_cases e : i = a
    · subst a
      simp [prevFree, h]
    · cases E : S.get a <;> simp [prevFree, E, write_else S e, h]

theorem nextFree_preserves_used (S : Store ι α) (j : Option ι) (r : Option ι)
    (i : ι) (x : α) (q : Option ι) (h : S.get i = .used x q) :
    (nextFree S j r).get i = .used x q := by
  cases j with
  | none => exact h
  | some a =>
    by_cases e : i = a
    · subst a
      simp [nextFree, h]
    · cases E : S.get a <;> simp [nextFree, E, write_else S e, h]

theorem take_preserves_used {S R : Store ι α} {a : ι} (takeOk : take S a = some R)
    {i : ι} {x : α} {q : Option ι} (h : S.get i = .used x q) : R.get i = .used x q := by
  unfold take at takeOk
  split at takeOk
  · contradiction
  · injection takeOk with E
    subst R
    apply prevFree_preserves_used
    exact nextFree_preserves_used _ _ _ _ _ _ h

theorem take_free (S : Store ι α) (i : ι) (p q : Option ι) (h : S.get i = .free p q) :
    take S i = some (prevFree (nextFree S p q) q p) := by
  simp [take, h]

theorem take_head (S : Store ι α) (i : ι) (q : Option ι) (h : S.get i = .free none q) :
    ∃ R, take S i = some R ∧ R.head = q := by
  refine ⟨prevFree (nextFree S none q) q none, take_free S i none q h, ?_⟩
  cases q with
  | none => rfl
  | some j =>
    simp only [prevFree, nextFree]
    split <;> rfl

def FreeChain (S : Store ι α) (prior : Option ι) : List ι → Prop
  | [] => True
  | i::xs => S.get i = .free prior xs.head? ∧ FreeChain S (some i) xs

omit [DecidableEq ι] in
theorem FreeChain.mono {S R : Store ι α} {prior : Option ι} {xs : List ι}
    (chain : FreeChain S prior xs) (frame : ∀ i ∈ xs, R.get i = S.get i) :
    FreeChain R prior xs := by
  induction xs generalizing prior with
  | nil => trivial
  | cons i xs ih =>
    exact ⟨(frame i (by simp)).trans chain.1, ih chain.2 (fun j hj => frame j (by simp [hj]))⟩

theorem prevFree_frame (S : Store ι α) (a i : ι) (p : Option ι)
    (ne : i ≠ a) : (prevFree S (some a) p).get i = S.get i := by
  cases h : S.get a <;> simp [prevFree, h, write_else S ne]

theorem prevFree_head (S : Store ι α) (a : ι) (p q r : Option ι)
    (h : S.get a = .free p q) : (prevFree S (some a) r).get a = .free r q := by
  simp [prevFree, h, write_here]

theorem give_free_chain (S : Store ι α) (i : ι) (xs : List ι) (h : S.head = xs.head?)
    (chain : FreeChain S none xs) (unique : xs.Nodup) (fresh : i ∉ xs) :
    (give S i).head = (i::xs).head? ∧ FreeChain (give S i) none (i::xs) := by
  refine ⟨rfl, (give_spec S i).2.trans (by rw [h]), ?_⟩
  cases xs with
  | nil => trivial
  | cons a xs =>
    have ai : a ≠ i := fun E => fresh (E ▸ List.mem_cons_self)
    let R := prevFree S (some a) (some i)
    have H : give S i = { R.write i (.free none (some a)) with head := some i } := by
      simp [give, h, R]
    rw [H]
    refine ⟨?_, ?_⟩
    · change (R.write i (.free none (some a))).get a = .free (some i) xs.head?
      rw [write_else R ai]
      exact prevFree_head S a none xs.head? (some i) chain.1
    · apply chain.2.mono
      intro j hj
      have ne : j ≠ i := fun E => fresh (List.mem_cons_of_mem _ (E ▸ hj))
      have ja : j ≠ a := fun E => (List.nodup_cons.mp unique).1 (E ▸ hj)
      exact (write_else R ne (.free none (some a))).trans (prevFree_frame S a j (some i) ja)

theorem take_used (S : Store ι α) (i : ι) (x : α) (q : Option ι) (h : S.get i = .used x q) :
    take S i = none := by simp [take, h]

def Store.nextUsed (S : Store ι α) (i : ι) (q : Option ι) : Store ι α :=
  match S.get i with
  | .used x _ => S.write i (.used x q)
  | .free _ _ => S

def predecessorMeter (S : Store ι α) (target : ι) : ℕ → Option ι → Option ι × ℕ
  | 0, _ | _, none => (none, 0)
  | n+1, some i => match S.get i with
    | .free _ _ => (none, 1)
    | .used _ q =>
      if q = some target then (some i, 1)
      else
        let (p, work) := predecessorMeter S target n q
        (p, work + 1)

def predecessor (S : Store ι α) (target : ι) (fuel : ℕ) (start : Option ι) : Option ι :=
  (predecessorMeter S target fuel start).1

def chainHead (xs : List (ι × α)) : Option ι := xs.head?.map Prod.fst

def UsedChain (S : Store ι α) : List (ι × α) → Prop
  | [] => True
  | (i,x) :: ys => S.get i = .used x (chainHead ys) ∧ UsedChain S ys

omit [DecidableEq ι] in
theorem UsedChain.mono {S R : Store ι α} {xs : List (ι × α)} (h : UsedChain S xs)
    (same : ∀ i x q, i ∈ xs.map Prod.fst → S.get i = .used x q → R.get i = .used x q) :
    UsedChain R xs := by
  induction xs with
  | nil => trivial
  | cons hd tail ih =>
    obtain ⟨i,x⟩ := hd
    exact ⟨same i x _ (by simp) h.1, ih h.2 (fun j y q mem => same j y q (by simp [mem]))⟩

omit [DecidableEq ι] in
theorem UsedChain.mem_used {S : Store ι α} {xs : List (ι × α)} (h : UsedChain S xs)
    (i : ι) (mem : i ∈ xs.map Prod.fst) : ∃ x q, S.get i = .used x q := by
  induction xs with
  | nil => simp at mem
  | cons hd tail ih =>
    obtain ⟨j,y⟩ := hd
    rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨y, _, h.1⟩
    · exact ih h.2 m

theorem predecessor_scan {S : Store ι α} (before after : List (ι × α))
    (p target : ι) (xp xt : α) (spare : ℕ)
    (chain : UsedChain S (before ++ (p,xp) :: (target,xt) :: after))
    (distinct : target ∉ (before.map Prod.fst)) (ne : p ≠ target) :
    predecessorMeter S target (before.length+1+spare)
      (chainHead (before ++ (p,xp) :: (target,xt) :: after)) =
        (some p, before.length+1) := by
  induction before with
  | nil =>
    simp only [List.nil_append, UsedChain] at chain
    have H := chain.1
    change S.get p = .used xp (some target) at H
    simpa [chainHead, Nat.add_comm] using
      (show predecessorMeter S target (spare+1) (some p) = (some p,1) by simp [predecessorMeter,H])
  | cons head more ih =>
    obtain ⟨i,x⟩ := head
    simp only [List.cons_append, List.map_cons, List.mem_cons, not_or, UsedChain] at *
    have H : chainHead (more ++ (p,xp) :: (target,xt) :: after) ≠ some target := by
      cases more with
      | nil => simpa [chainHead] using ne
      | cons hd tail =>
        intro h
        have Eq : hd.1 = target := by simpa [chainHead] using h
        exact distinct.2 (List.mem_map.mpr ⟨hd,List.mem_cons_self,Eq⟩)
    simp only [List.length_cons]
    have ha : more.length + 1 + 1 + spare = (more.length + 1 + spare) + 1 := by omega
    rw [ha]
    change predecessorMeter S target ((more.length + 1 + spare) + 1) (some i) = _
    simp only [predecessorMeter, chain.1, if_neg H, ih chain.2 distinct.2]

def extractHead (S : Store ι α) : Option (ι × Store ι α) := do
  let i ← S.head
  let R ← take S i
  return (i, R)

/-- An occupied home address must hold the root of its own bucket.
An alien occupying a new key's home moves to a free record and its
predecessor is relinked. When a bucket already has a root, its old
root becomes the second element and the new key takes the root. -/
def insert (hash : α → ι) (S : Store ι α) (budget : ℕ) (x : α) :
    Option (Store ι α) :=
  let home := hash x
  match S.get home with
  | .free _ _ => (take S home).map fun R => R.write home (.used x none)
  | .used y q => do
    let (a,R) ← extractHead S
    let R' := R.write a (.used y q)
    if hash y = home then return R'.write home (.used x (some a))
    else
      let p ← predecessor S home budget (some (hash y))
      return (R'.nextUsed p (some a)).write home (.used x none)

def find (ok : α → Bool) (S : Store ι α) : ℕ → Option ι → Option ι
  | 0, _ | _, none => none
  | n+1, some i =>
    match S.get i with
    | .free _ _ => none
    | .used x q => if ok x then some i else find ok S n q

def search [DecidableEq α] (hash : α → ι) (S : Store ι α) (budget : ℕ) (x : α) :
    Option ι :=
  find (fun z => decide (x = z)) S budget (some (hash x))

/-- If the root is deleted, it is replaced by its successor. If an
interior node is deleted, its bucket's predecessor is found by a scan. -/
def delete (hash : α → ι) (S : Store ι α) (budget : ℕ) (i : ι) :
    Option (Store ι α) :=
  match S.get i with
  | .free _ _ => none
  | .used x q =>
    if hash x = i then
      match q with
      | none => some (give S i)
      | some a =>
        match S.get a with
        | .free _ _ => none
        | .used y r => some (give (S.write i (.used y r)) a)
    else do
      let p ← predecessor S i budget (some (hash x))
      return give (S.nextUsed p q) i

theorem insert_free_here (hash : α → ι) (S : Store ι α) (n : ℕ) (x : α) (p q : Option ι)
    (h : S.get (hash x) = .free p q) : ∃ R,
      insert hash S n x = some R ∧ R.get (hash x) = .used x none := by
  refine ⟨(prevFree (nextFree S p q) q p).write (hash x) (.used x none), ?_, write_here ..⟩
  simp [insert, h, take_free S (hash x) p q h]

theorem insert_own_chain (hash : α → ι) {S R : Store ι α} (n : ℕ) (x y : α)
    (home a : ι) (tail : List (ι × α))
    (hx : hash x = home) (hy : hash y = home)
    (old : UsedChain S ((home,y)::tail))
    (unique : home ∉ tail.map Prod.fst)
    (head : S.head = some a) (taken : take S a = some R)
    (free : ∃ p q, S.get a = .free p q) :
    ∃ B, insert hash S n x = some B ∧ UsedChain B ((home,x) :: (a,y) :: tail) := by
  have ha : a ∉ tail.map Prod.fst := by
    intro mem
    obtain ⟨u,v,eq⟩ := old.2.mem_used a mem
    obtain ⟨p,q,e⟩ := free
    rw [e] at eq
    contradiction
  have differ : a ≠ home := by
    intro eq
    obtain ⟨p,q,e⟩ := free
    have H := old.1
    change S.get home = .used y (chainHead tail) at H
    rw [eq, H] at e
    contradiction
  let R' := R.write a (.used y (chainHead tail))
  let B := R'.write home (.used x (some a))
  have HE : extractHead S = some (a,R) := by simp [extractHead, head, taken]
  refine ⟨B, ?_, ?_⟩
  · have H := old.1
    change S.get home = .used y (chainHead tail) at H
    simp [insert, hx, hy, H, HE, B, R']
  · refine ⟨write_here R' home _, ?_, ?_⟩
    · change B.get a = .used y (chainHead tail)
      rw [write_else R' differ, write_here]
    · apply old.2.mono
      intro i u q mem desc
      have n₁ : i ≠ home := fun E => unique (E ▸ mem)
      have n₂ : i ≠ a := fun E => ha (E ▸ mem)
      rw [write_else R' n₁, write_else R n₂]
      exact take_preserves_used taken desc

theorem delete_root_single (hash : α → ι) (S : Store ι α) (n : ℕ) (x : α)
    (h : S.get (hash x) = .used x none) :
    delete hash S n (hash x) = some (give S (hash x)) := by
  simp [delete, h]

/-- Fixed-cost free-slot operations require access to both free links.
With only a forward chain a predecessor search can traverse the entire list. -/
theorem predecessor_at_end (S : Store ι α) (target : ι) (i : ι) (x : α)
    (hx : S.get i = .used x (some target)) (budget : ℕ) :
    predecessor S target (budget+1) (some i) = some i := by
  simp [predecessor, predecessorMeter, hx]

def initialBytes : Store ℕ ℕ :=
  ⟨fun i => .free (if i = 0 then none else some (i-1)) (if i < 4 then some (i+1) else none),
    some 0⟩

/-- An insertion at address 0 first relocates the alien occupant 6,
which belongs to the chain rooted at address 1. -/
theorem relocation_trace :
    let run : Option (Store ℕ ℕ) := do
      let S ← insert (· % 5) initialBytes 5 1
      let S ← insert (· % 5) S 5 6
      let S ← insert (· % 5) S 5 0
      return S
    (run.map fun S => (search (· % 5) S 5 0, search (· % 5) S 5 1,
      search (· % 5) S 5 6, S.head)) = some (some 0, some 2, some 1, some 3) := by decide

end CLRS.HashTables.Chaining.Packed
