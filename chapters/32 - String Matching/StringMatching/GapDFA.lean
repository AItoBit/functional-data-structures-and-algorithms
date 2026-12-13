import StringMatching.Gap
import Mathlib.Data.List.OfFn

namespace CLRS.StringMatching.Gap

def State.encode : State p → ℕ
  | .nil => 0
  | .cons b rest => 2 * rest.encode + b.toNat

theorem State.encode_lt (s : State p) : s.encode < 2 ^ p.length := by
  induction s with
  | nil => simp [State.encode]
  | cons b rest ih =>
    cases b <;> simp only [State.encode,Bool.toNat_false,Bool.toNat_true,
      List.length_cons,Nat.pow_succ] <;> omega

def State.decode : (p : List (Token α)) → ℕ → State p
  | [], _ => .nil
  | _::p, n => .cons (n % 2 == 1) (State.decode p (n / 2))

@[simp] theorem State.decode_encode (s : State p) : State.decode p s.encode = s := by
  induction s with
  | nil => rfl
  | @cons p a b rest ih =>
    unfold State.encode State.decode
    have div : (2 * rest.encode + b.toNat) / 2 = rest.encode := by
      cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
    rw [div,ih]
    congr 1
    cases b <;> simp

def State.code (s : State p) : Fin (2 ^ p.length) := ⟨s.encode,s.encode_lt⟩

/-- A dense table uses one row per possible bit state and one column per
alphabet symbol. Acceptance flags are stored alongside the rows. -/
structure Table (m σ : ℕ) where
  rows : Array (Array (Fin m))
  rows_size : rows.size = m
  row_size : ∀ i : Fin m, (rows[i.val]'(by rw [rows_size]; exact i.isLt)).size = σ
  accepting : Array Bool
  accepting_size : accepting.size = m
  start : Fin m

def Table.next (t : Table m σ) (i : Fin m) (a : Fin σ) : Fin m :=
  let row := t.rows[i.val]'(by rw [t.rows_size]; exact i.isLt)
  row[a.val]'(by have h := t.row_size i; exact h.symm ▸ a.isLt)

def Table.accept (t : Table m σ) (i : Fin m) : Bool :=
  t.accepting[i.val]'(by rw [t.accepting_size]; exact i.isLt)

def compile {σ : ℕ} (p : List (Token (Fin σ))) : Table (2 ^ p.length) σ where
  rows := Array.ofFn fun i : Fin (2 ^ p.length) =>
    Array.ofFn fun a : Fin σ => (transition a (State.decode p i.val)).code
  rows_size := by simp
  row_size := by intro i; simp
  accepting := Array.ofFn fun i : Fin (2 ^ p.length) => (State.decode p i.val).top
  accepting_size := by simp
  start := (initial p).code

theorem compile_next {σ : ℕ} {p : List (Token (Fin σ))} (s : State p) (a : Fin σ) :
    (compile p).next s.code a = (transition a s).code := by
  simp [Table.next,compile,State.code]

theorem compile_accept {σ : ℕ} {p : List (Token (Fin σ))} (s : State p) :
    (compile p).accept s.code = s.top := by
  simp [Table.accept,compile,State.code]

def scanTable (table : Table m σ) (s : Fin m) : List (Fin σ) → Bool
  | [] => table.accept s
  | c::t => table.accept s || scanTable table (table.next s c) t

theorem scanTable_refines {σ : ℕ} {p : List (Token (Fin σ))}
    (s : State p) (t : List (Fin σ)) : scanTable (compile p) s.code t = scan s t := by
  induction t generalizing s with
  | nil => exact compile_accept s
  | cons c t ih => rw [scanTable,scan,compile_accept,compile_next,ih]

def occursDFA {σ : ℕ} (p : List (Token (Fin σ))) (t : List (Fin σ)) : Bool :=
  let table := compile p.reverse
  scanTable table table.start t

theorem occursDFA_correct {σ : ℕ} (p : List (Token (Fin σ))) (t : List (Fin σ)) :
    occursDFA p t = true ↔ ∃ before word after,
      t = before ++ word ++ after ∧ Expands p word := by
  unfold occursDFA
  change scanTable (compile p.reverse) (initial p.reverse).code t = true ↔ _
  rw [scanTable_refines]
  exact occurs_correct _ _

/-- Count modeled constant-time table operations, including the final acceptance test. -/
def lookupCost (table : Table m σ) (s : Fin m) : List (Fin σ) → ℕ
  | [] => 1
  | c::t => if table.accept s then 1 else 2 + lookupCost table (table.next s c) t

theorem lookupCost_le (table : Table m σ) (s : Fin m) (t : List (Fin σ)) :
    lookupCost table s t ≤ 2*t.length+1 := by
  induction t generalizing s with
  | nil => simp [lookupCost]
  | cons c t ih =>
    rw [lookupCost]
    split
    · simp
    · have h := ih (table.next s c)
      simp only [List.length_cons]
      omega

/-- The measured execution stops on the first accepting state. A
transition-table lookup and an acceptance lookup each count as one operation. -/
def scanTableWithCost (table : Table m σ) (s : Fin m) : List (Fin σ) → Bool × ℕ
  | [] => (table.accept s,1)
  | c::t =>
    if table.accept s then (true,1)
    else
      let out := scanTableWithCost table (table.next s c) t
      (out.1,2+out.2)

theorem scanTableWithCost_spec (table : Table m σ) (s : Fin m) (t : List (Fin σ)) :
    scanTableWithCost table s t = (scanTable table s t, lookupCost table s t) := by
  induction t generalizing s with
  | nil => rfl
  | cons c t ih =>
    rw [scanTableWithCost,scanTable,lookupCost,ih]
    by_cases h : table.accept s <;> simp [h]

/-- The compiler allocates precisely one next-state entry per pair of state
and symbol, plus an acceptance flag per state. -/
def Table.entries (table : Table m σ) : ℕ :=
  (table.rows.map Array.size).toList.sum + table.accepting.size

theorem compile_entries (p : List (Token (Fin σ))) :
    (compile p).entries = 2 ^ p.length * (σ+1) := by
  unfold Table.entries compile
  simp [Array.toList_ofFn,Function.comp_def,List.map_ofFn,List.ofFn_const,List.sum_replicate_nat,Nat.mul_add]

end CLRS.StringMatching.Gap
