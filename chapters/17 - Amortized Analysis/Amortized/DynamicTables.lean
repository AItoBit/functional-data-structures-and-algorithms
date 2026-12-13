import Mathlib.Data.Int.Order.Basic
import Init.Data.Array.Lemmas

namespace CLRS.Amortized.DynamicTables

structure Size where
  num : ℕ
  cap : ℕ
  deriving DecidableEq, Repr

def Valid (s : Size) := s.num ≤ s.cap ∧ s.cap ≤ 4 * s.num

/-- Twice CLRS potential (17.6). This retains exact half-integral potentials
even in an odd-sized table. -/
def potential2 (s : Size) : ℕ := max (4*s.num-2*s.cap) (s.cap-2*s.num)

def add (s : Size) : Size × ℕ :=
  if s.cap = 0 then (⟨1,1⟩,1)
  else if s.num = s.cap then (⟨s.num+1, 2*s.cap⟩, s.num+1)
  else (⟨s.num+1,s.cap⟩,1)

def remove (s : Size) : Size × ℕ :=
  if s.num = 0 then (s,0)
  else if s.num = 1 then (⟨0,0⟩,1)
  else if 4*(s.num-1) < s.cap then (⟨s.num-1,s.cap/2⟩,s.num)
  else (⟨s.num-1,s.cap⟩,1)

theorem add_valid (s : Size) (h : Valid s) : Valid (add s).1 := by
  obtain ⟨n,c⟩ := s
  change n ≤ c ∧ c ≤ 4*n at h
  by_cases z : c = 0
  · simp [Valid, add, z]
  · by_cases e : n = c
    · simp [Valid, add, z, e] ; omega
    · simp [Valid, add, z, e] ; omega

theorem remove_valid (s : Size) (h : Valid s) : Valid (remove s).1 := by
  obtain ⟨n,c⟩ := s
  change n ≤ c ∧ c ≤ 4*n at h
  by_cases z : n = 0
  · simpa [Valid,remove,z] using h
  · by_cases o : n = 1
    · simp [Valid, remove,z,o]
    · by_cases low : 4*(n-1)<c
      · simp [Valid,remove,z,o,low] ; omega
      · simp [Valid,remove,z,o,low] ; omega

theorem add_charge (s : Size) (h : Valid s) :
    2*(add s).2 + potential2 (add s).1 ≤ potential2 s + 6 := by
  obtain ⟨n,c⟩ := s
  change n ≤ c ∧ c ≤ 4*n at h
  unfold add potential2
  dsimp only
  split <;> (try split) <;> dsimp only <;> omega

theorem remove_charge (s : Size) (h : Valid s) :
    2*(remove s).2 + potential2 (remove s).1 ≤ potential2 s + 4 := by
  obtain ⟨n,c⟩ := s
  change n ≤ c ∧ c ≤ 4*n at h
  unfold remove potential2
  dsimp only
  split <;> (try split) <;> (try split) <;> dsimp only <;> omega

/-- Exercise 17.4-2, specialized to a table originally at least half full. -/
theorem remove_high (s : Size) (h : Valid s) (high : s.cap ≤ 2*s.num) :
    2*(remove s).2 + potential2 (remove s).1 ≤ potential2 s + 4 := by
  obtain ⟨n,c⟩ := s
  change n ≤ c ∧ c ≤ 4*n at h
  change c ≤ 2*n at high
  unfold remove potential2
  dsimp only
  split <;> (try split) <;> (try split) <;> dsimp only <;> omega

inductive Op where
  | insert
  | delete
  deriving Repr

def move (s : Size) : Op → Size × ℕ
  | .insert => add s
  | .delete => remove s

def run (s : Size) : List Op → Size × ℕ
  | [] => (s,0)
  | op :: ops =>
    let (t,c) := move s op
    let (u,w) := run t ops
    (u,c+w)

theorem move_spec (s : Size) (h : Valid s) (op : Op) :
    Valid (move s op).1 ∧ 2*(move s op).2 + potential2 (move s op).1 ≤ potential2 s + 6 := by
  cases op with
  | insert => exact ⟨add_valid s h, add_charge s h⟩
  | delete => exact ⟨remove_valid s h, Nat.le_trans (remove_charge s h) (by omega)⟩

theorem total (ops : List Op) (s : Size) (h : Valid s) :
    Valid (run s ops).1 ∧ 2*(run s ops).2 + potential2 (run s ops).1 ≤
      potential2 s + 6*ops.length := by
  induction ops generalizing s with
  | nil => exact ⟨h,by simp [run]⟩
  | cons op ops ih =>
    obtain ⟨hv,hc⟩ := move_spec s h op
    obtain ⟨hv',hc'⟩ := ih _ hv
    refine ⟨hv',?_⟩
    simp only [run,List.length_cons]
    omega

theorem initially_empty (ops : List Op) : (run ⟨0,0⟩ ops).2 ≤ 3*ops.length := by
  have hv := (total ops ⟨0,0⟩ (by simp [Valid] : Valid ⟨0,0⟩)).2
  simp [potential2] at hv
  omega

/-- On an expansion/contraction, this allocates a fresh reserved buffer and
copies every retained element. Its active portion remains contiguous. -/
def copy (a : Array α) (cap : ℕ) : Array α :=
  (Array.emptyWithCapacity cap : Array α) ++ a

@[simp] theorem copy_eq (a : Array α) (cap : ℕ) : copy a cap = a := by
  simp [copy,Array.emptyWithCapacity_eq]

structure Table (α : Type*) where
  cells : Array α
  capacity : ℕ

def metadata (t : Table α) : Size := ⟨t.cells.size,t.capacity⟩

def insert (t : Table α) (x : α) : Table α × ℕ :=
  let (s,c) := add (metadata t)
  let a := if s.cap = t.capacity then t.cells else copy t.cells s.cap
  (⟨a.push x,s.cap⟩,c)

/-- As in a packed hash bucket store where order is immaterial, delete by
replacing the indexed element with the last element and popping once.
A failed index check does no writes. -/
def deleteAt (t : Table α) (i : ℕ) : Table α × ℕ :=
  if i < t.cells.size then
    let (s,c) := remove (metadata t)
    let a := match t.cells.back? with
      | none => t.cells
      | some x => (t.cells.setIfInBounds i x).pop
    let a' := if s.cap = t.capacity then a else copy a s.cap
    (⟨a',s.cap⟩,c)
  else (t,0)

theorem insert_meta (t : Table α) (x : α) (h : Valid (metadata t)) :
    (metadata (insert t x).1,(insert t x).2) = add (metadata t) := by
  unfold insert
  generalize he : add (metadata t) = q
  obtain ⟨u,w⟩ := q
  dsimp only
  have hn : u.num = t.cells.size + 1 := by
    have hn0 : t.cells.size ≤ t.capacity := h.1
    have hg := congrArg (fun p : Size × ℕ => p.1.num) he
    unfold add at hg
    dsimp [metadata] at hg
    split at hg <;> (try split at hg) <;> dsimp only at hg <;> omega
  cases u
  simp_all [copy_eq,metadata]

theorem delete_meta (t : Table α) (i : ℕ) (hi : i < t.cells.size) :
    (metadata (deleteAt t i).1,(deleteAt t i).2) = remove (metadata t) := by
  have hn : 0 < t.cells.size := by omega
  have hx : t.cells.back? = some (t.cells[t.cells.size-1]'(by omega)) := by
    rw [Array.back?_eq_getElem?]
    exact getElem?_pos _ _ (by omega)
  unfold deleteAt
  rw [if_pos hi]
  generalize he : remove (metadata t) = q
  obtain ⟨u,w⟩ := q
  dsimp only
  have hn' : u.num = t.cells.size - 1 := by
    have hg := congrArg (fun p : Size × ℕ => p.1.num) he
    unfold remove at hg
    dsimp [metadata] at hg
    split at hg <;> (try split at hg) <;> (try split at hg) <;> dsimp only at hg <;> omega
  cases u
  simp_all [copy_eq,metadata,hx]

/-- Exercise 17.4-3, with floor-rounded contraction and one slot of slack
in the lower-load invariant for integer capacities. -/
def ThirdValid (s : Size) := s.num ≤ s.cap ∧ s.cap ≤ 3*s.num+1

def absPotential (s : Size) := max (2*s.num-s.cap) (s.cap-2*s.num)

def removeThird (s : Size) : Size × ℕ :=
  if s.num = 0 then (s,0)
  else if s.num = 1 then (⟨0,0⟩,1)
  else if 3*(s.num-1) < s.cap then (⟨s.num-1,2*s.cap/3⟩,s.num)
  else (⟨s.num-1,s.cap⟩,1)

theorem removeThird_valid (s : Size) (h : ThirdValid s) : ThirdValid (removeThird s).1 := by
  obtain ⟨n,c⟩ := s
  change n ≤ c ∧ c ≤ 3*n+1 at h
  unfold removeThird ThirdValid
  dsimp only
  split <;> (try split) <;> (try split) <;> dsimp only <;> omega

theorem removeThird_charge (s : Size) (h : ThirdValid s) :
    (removeThird s).2 + absPotential (removeThird s).1 ≤ absPotential s + 4 := by
  obtain ⟨n,c⟩ := s
  change n ≤ c ∧ c ≤ 3*n+1 at h
  unfold removeThird absPotential
  dsimp only
  split <;> (try split) <;> (try split) <;> dsimp only <;> omega

end CLRS.Amortized.DynamicTables
