import Mathlib.Data.List.Basic
import Mathlib.Algebra.Group.Nat.Defs

namespace CLRS.VEB.Preliminary

/-- Direct address cells hold payload lists. Boolean occupancy is the
nonemptiness of the cell, so both multiplicities and payloads are supported. -/
abbrev Table (α : Type) := Array (List α)

def empty (u : ℕ) : Table α := Array.replicate u []

def values (a : Table α) (x : ℕ) := a[x]?.getD []

def member (a : Table α) (x : ℕ) := !(values a x).isEmpty

def insert (a : Table α) (x : ℕ) (p : α) : Table α :=
  a.setIfInBounds x (p :: values a x)

def eraseOne (a : Table α) (x : ℕ) : Table α :=
  a.setIfInBounds x (values a x |>.drop 1)

theorem values_insert (a : Table α) (x : ℕ) (p : α) (h : x < a.size) :
    values (insert a x p) x = p :: values a x := by
  simp [values,insert,h]

theorem values_other (a : Table α) (x y : ℕ) (p : α) (h : x ≠ y) :
    values (insert a x p) y = values a y := by
  simp [values,insert,h,Ne.symm h]

theorem values_erase (a : Table α) (x : ℕ) (h : x < a.size) :
    values (eraseOne a x) x = (values a x).drop 1 := by
  simp [values,eraseOne,h]

/-- Search a contiguous interval, reporting the number of tested bits. -/
def scan (p : ℕ → Bool) (start : ℕ) : ℕ → Option ℕ × ℕ
  | 0 => (none,0)
  | n+1 =>
    if p start then (some start,1)
    else let (r,c) := scan p (start+1) n; (r,c+1)

theorem scan_bound (p : ℕ → Bool) (start n : ℕ) : (scan p start n).2 ≤ n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    simp only [scan]
    split
    · simp
    · exact Nat.succ_le_succ (ih (start+1))

theorem scan_spec (p : ℕ → Bool) (start n : ℕ) (x : ℕ) :
    (scan p start n).1 = some x ↔
      start ≤ x ∧ x < start+n ∧ p x = true ∧
        ∀ y, start ≤ y → y < x → p y = false := by
  induction n generalizing start with
  | zero =>
    simp only [scan, reduceCtorEq, Nat.add_zero, false_iff]
    omega
  | succ n ih =>
    by_cases h : p start = true
    · simp only [scan,h,if_true,Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨le_rfl,by omega,h,fun _ hb hc => by omega⟩
      · rintro ⟨l,r,hx,prior⟩
        by_contra hn
        have hf := prior start le_rfl (by omega)
        simp [h] at hf
    · have h' : p start = false := Bool.eq_false_iff.mpr h
      rw [scan,if_neg h]
      change (scan p (start+1) n).1 = some x ↔ _
      rw [ih]
      constructor
      · rintro ⟨l,r,hx,prior⟩
        refine ⟨by omega,by omega,hx,fun y yl yr => ?_⟩
        by_cases e : y = start
        · simpa [e] using h'
        · exact prior y (by omega) yr
      · rintro ⟨l,r,hx,prior⟩
        have lt : start < x := by
          by_contra! e
          have eq : x = start := by omega
          subst x
          exact h hx
        exact ⟨by omega,by omega,hx,fun y yl yr => prior y (by omega) yr⟩

theorem scan_empty (p : ℕ → Bool) (start n : ℕ)
    (h : ∀ i, start ≤ i → i < start+n → p i = false) :
    scan p start n = (none,n) := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    have e := h start le_rfl (by omega)
    simp only [scan,e,Bool.false_eq_true,if_false]
    rw [ih (start+1) (fun i a b => h i (by omega) (by omega))]

def successor (a : Table α) (x : ℕ) := scan (member a) (x+1) (a.size-(x+1))
def minimum (a : Table α) := scan (member a) 0 a.size
def maximum (a : Table α) : Option ℕ :=
  (scan (fun i => member a (a.size-1-i)) 0 a.size).1.map (fun i => a.size-1-i)
def predecessor (a : Table α) (x : ℕ) : Option ℕ :=
  let limit := min a.size x
  (scan (fun i => member a (limit-1-i)) 0 limit).1.map (fun i => limit-1-i)

/-- If only the last position in the interval matches, the scan incurs the
full interval length. -/
theorem scan_worst (p : ℕ → Bool) (start n : ℕ) (hit : p (start+n) = true)
    (miss : ∀ i, start ≤ i → i < start+n → p i = false) :
    scan p start (n+1) = (some (start+n), n+1) := by
  induction n generalizing start with
  | zero =>
    have hp : p start = true := by simpa using hit
    simp [scan,hp]
  | succ n ih =>
    have e := miss start le_rfl (by omega)
    rw [scan]
    simp only [e,Bool.false_eq_true,if_false]
    have eq : start+1+n = start+(n+1) := by omega
    rw [ih (start+1) (eq ▸ hit) (fun i a b => miss i (by omega) (by omega))]
    simp [eq]

/-- A fixed arity table over b^k keys has k levels, with at most b probes
per level on each of the upward and downward phases. -/
theorem fixed_arity_work (b k up down : ℕ) (hu : up ≤ k) (hd : down ≤ k) :
    b*up + b*down ≤ 2*b*k := by
  have a := Nat.mul_le_mul_left b hu
  have c := Nat.mul_le_mul_left b hd
  calc
    _ ≤ b*k + b*k := Nat.add_le_add a c
    _ = _ := by rw [← Nat.two_mul, Nat.mul_assoc]

end CLRS.VEB.Preliminary
