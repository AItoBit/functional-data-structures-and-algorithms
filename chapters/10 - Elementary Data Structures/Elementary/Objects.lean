import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Basic

namespace CLRS.Elementary.Objects

variable {α : Type*}

abbrev Address := Option ℕ

structure Fields (α : Type*) where
  key : α
  next : Address
  prev : Address
  deriving DecidableEq, Repr

/-- Each address indexes all three arrays. Logical addresses are zero-based. -/
structure Columns (α : Type*) where
  key : ℕ → α
  next : ℕ → Address
  prev : ℕ → Address

def Columns.read (m : Columns α) (p : ℕ) : Fields α :=
  ⟨m.key p, m.next p, m.prev p⟩

inductive Word (α : Type*) where
  | key (value : α)
  | link (value : ℕ)
  deriving DecidableEq, Repr

abbrev Memory (α : Type*) := ℕ → Word α

/-- Slot zero represents NIL. The three fields of object i start at word 3*i+1. -/
def base (i : ℕ) := 3 * i + 1

def packPointer : Address → ℕ
  | none => 0
  | some i => base i

def pack (m : Columns α) : Memory α := fun i =>
  if i = 0 then .link 0
  else
    let j := i - 1
    match j % 3 with
    | 0 => .key (m.key (j / 3))
    | 1 => .link (packPointer (m.next (j / 3)))
    | _ => .link (packPointer (m.prev (j / 3)))

@[simp] theorem pack_key (m : Columns α) (p : ℕ) :
    pack m (base p) = .key (m.key p) := by
  have h₀ : base p ≠ 0 := by unfold base; omega
  have h₁ : base p - 1 = 3 * p := by unfold base; omega
  have h₂ : (3 * p) % 3 = 0 := by omega
  have h₃ : (3 * p) / 3 = p := by omega
  simp [pack, h₀, h₁, h₂, h₃]

@[simp] theorem pack_next (m : Columns α) (p : ℕ) :
    pack m (base p + 1) = .link (packPointer (m.next p)) := by
  have h₀ : base p + 1 ≠ 0 := by unfold base; omega
  have h₁ : base p + 1 - 1 = 3 * p + 1 := by unfold base; omega
  have h₂ : (3 * p + 1) % 3 = 1 := by omega
  have h₃ : (3 * p + 1) / 3 = p := by omega
  simp [pack, h₀, h₁, h₂, h₃]

@[simp] theorem pack_prev (m : Columns α) (p : ℕ) :
    pack m (base p + 2) = .link (packPointer (m.prev p)) := by
  have h₀ : base p + 2 ≠ 0 := by unfold base; omega
  have h₁ : base p + 2 - 1 = 3 * p + 2 := by unfold base; omega
  have h₂ : (3 * p + 2) % 3 = 2 := by omega
  have h₃ : (3 * p + 2) / 3 = p := by omega
  simp [pack, h₀, h₁, h₂, h₃]

def readLink (m : Memory α) (i : ℕ) : ℕ :=
  match m i with
  | .key _ => 0
  | .link p => p

def writeNext (m : Columns α) (p : ℕ) (next : Address) : Columns α :=
  { m with next := fun j => if j = p then next else m.next j }

structure Pool (α : Type*) where
  memory : Columns α
  free : Address

/-- Allocate reads a next field and changes the free-list root. -/
def allocate (s : Pool α) : Option (ℕ × Pool α) :=
  s.free.map fun p => (p, { s with free := s.memory.next p })

/-- Free writes a next field and changes the free-list root. -/
def release (s : Pool α) (p : ℕ) : Pool α :=
  ⟨writeNext s.memory p s.free, some p⟩

structure PackedPool (α : Type*) where
  memory : Memory α
  free : ℕ

def packPool (s : Pool α) : PackedPool α := ⟨pack s.memory, packPointer s.free⟩

def allocatePacked (s : PackedPool α) : Option (ℕ × PackedPool α) :=
  if s.free = 0 then none
  else some (s.free, { s with free := readLink s.memory (s.free + 1) })

def releasePacked (s : PackedPool α) (p : ℕ) : PackedPool α :=
  ⟨fun i => if i = p + 1 then .link s.free else s.memory i, p⟩

theorem allocatePacked_refines (s : Pool α) :
    allocatePacked (packPool s) = (allocate s).map (fun (p, r) => (base p, packPool r)) := by
  cases s with
  | mk m free =>
    cases free with
    | none => rfl
    | some p =>
      have nonzero : base p ≠ 0 := by unfold base; omega
      simp [allocatePacked, packPool, allocate, readLink, packPointer, nonzero]

theorem releasePacked_refines (s : Pool α) (p : ℕ) :
    releasePacked (packPool s) (base p) = packPool (release s p) := by
  cases s with
  | mk m free =>
    unfold releasePacked packPool release
    congr 1
    funext j
    by_cases h : j = 0
    · subst j
      simp [base, pack]
    · let q := (j-1)/3
      have hh : j = base q ∨ j = base q + 1 ∨ j = base q + 2 := by
        dsimp [base, q]
        omega
      rcases hh with hh | hh | hh
      · rw [hh]
        have ne : base q ≠ base p + 1 := by unfold base; omega
        simp [ne, writeNext]
      · rw [hh]
        by_cases eq : q = p
        · simp [writeNext, eq]
        · have ne : base q ≠ base p := by unfold base; omega
          simp [ne, writeNext, eq]
      · rw [hh]
        have ne : base q + 2 ≠ base p + 1 := by unfold base; omega
        simp [ne, writeNext]

/-- The preceding field is irrelevant to free-chain traversal and allocation. -/
theorem allocate_preserves_fields {s r : Pool α} {p : ℕ}
    (h : allocate s = some (p,r)) : r.memory = s.memory := by
  cases s with
  | mk m free =>
    cases free <;> simp_all [allocate]
    exact congrArg Pool.memory h.2.symm

theorem release_prev (s : Pool α) (p : ℕ) : (release s p).memory.prev = s.memory.prev := rfl
theorem release_key (s : Pool α) (p : ℕ) : (release s p).memory.key = s.memory.key := rfl

def first : List ℕ → Address := List.head?

/-- A free chain has no need for backward pointers. -/
def FreeChain (next : ℕ → Address) : Address → List ℕ → Prop
  | root, [] => root = none
  | root, p :: ps => root = some p ∧ FreeChain next (next p) ps

theorem FreeChain.change {next next' : ℕ → Address} {h : Address} {ps : List ℕ}
    (old : FreeChain next h ps) (agree : ∀ i ∈ ps, next' i = next i) :
    FreeChain next' h ps := by
  induction ps generalizing h with
  | nil => exact old
  | cons p ps ih =>
    simp only [FreeChain] at old ⊢
    refine ⟨old.1, ?_⟩
    rw [agree p (by simp)]
    exact ih old.2 (fun i hi => agree i (by simp [hi]))

theorem allocate_chain (s : Pool α) {p : ℕ} {ps : List ℕ}
    (h : FreeChain s.memory.next s.free (p :: ps)) :
    ∃ r, allocate s = some (p,r) ∧ FreeChain r.memory.next r.free ps := by
  simp only [FreeChain] at h
  refine ⟨{s with free := s.memory.next p}, ?_, h.2⟩
  simp [allocate, h.1]

theorem release_chain (s : Pool α) {p : ℕ} {ps : List ℕ} (unused : p ∉ ps)
    (h : FreeChain s.memory.next s.free ps) :
    FreeChain (release s p).memory.next (release s p).free (p :: ps) := by
  simp only [release, writeNext, FreeChain, ↓reduceIte]
  refine ⟨trivial, h.change ?_⟩
  intro i hi
  simp [show i ≠ p from fun eq => unused (eq ▸ hi)]

/-- Concrete example for Exercise 10.3-1 in consecutive objects, in list order. -/
def exampleColumns : Columns ℕ :=
  ⟨fun p => [13,4,8,19,5,11][p]?.getD 0,
    fun p => if p < 5 then some (p+1) else none,
    fun p => if p = 0 then none else some (p-1)⟩

def traverse (m : Columns α) : ℕ → Address → List α
  | 0, _ | _, none => []
  | n+1, some i => m.key i :: traverse m n (m.next i)

theorem example_columns :
    traverse exampleColumns 6 (some 0) = [13,4,8,19,5,11] := by decide

theorem example_packed : (List.range 6).map (fun i => pack exampleColumns (base i)) =
    [.key 13,.key 4,.key 8,.key 19,.key 5,.key 11] := by decide

end CLRS.Elementary.Objects
