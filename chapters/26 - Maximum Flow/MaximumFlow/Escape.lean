import MaximumFlow.Ford

/-! A unit-capacity split-vertex network for CLRS problem 26-1. -/
namespace CLRS.MaximumFlow.Escape

abbrev Cell (n : ℕ) := Fin (n * n)
abbrev Vertex (n : ℕ) := Fin (2 * (n * n) + 2)

def source (n : ℕ) : Vertex n := ⟨0, by omega⟩
def sink (n : ℕ) : Vertex n := ⟨1, by omega⟩
def input {n : ℕ} (p : Cell n) : Vertex n :=
  ⟨2 * p.val + 2, by have := p.isLt; omega⟩
def output {n : ℕ} (p : Cell n) : Vertex n :=
  ⟨2 * p.val + 3, by have := p.isLt; omega⟩

def row {n : ℕ} (p : Cell n) : ℕ := p.val / n
def col {n : ℕ} (p : Cell n) : ℕ := p.val % n

def adjacent {n : ℕ} (p q : Cell n) : Bool :=
  decide ((row p = row q ∧ (col p + 1 = col q ∨ col q + 1 = col p)) ∨
    (col p = col q ∧ (row p + 1 = row q ∨ row q + 1 = row p)))

def boundary {n : ℕ} (p : Cell n) : Bool :=
  decide (row p = 0 ∨ col p = 0 ∨ row p + 1 = n ∨ col p + 1 = n)

def capacity {n : ℕ} (starts : Finset (Cell n)) (u v : Vertex n) : ℤ :=
  if ((List.finRange (n * n)).any fun p =>
    (u == source n && decide (p ∈ starts) && v == input p) ||
    (u == input p && v == output p) ||
    (u == output p && v == sink n && boundary p) ||
    (u == output p && (List.finRange (n * n)).any (fun q =>
      v == input q && adjacent p q))) then 1 else 0

theorem capacity_nonnegative {n : ℕ} (starts : Finset (Cell n)) (u v : Vertex n) :
    0 ≤ capacity starts u v := by
  unfold capacity
  split <;> decide

def solve {n : ℕ} (starts : Finset (Cell n)) : Matrix (Vertex n) ℤ :=
  Ford.run (capacity starts) (source n) (sink n)

theorem solve_maximum {n : ℕ} (starts : Finset (Cell n)) :
    Maximum (capacity starts) (solve starts) (source n) (sink n) := by
  have ne : source n ≠ sink n := by
    intro h
    have := congrArg Fin.val h
    simp [source, sink] at this
  obtain ⟨_, _, _, _, hmax, _⟩ := Ford.run_maximum (capacity starts)
    (source n) (sink n) ne (capacity_nonnegative starts)
  exact hmax

def escapes {n : ℕ} (starts : Finset (Cell n)) : Bool :=
  decide (value (solve starts) (source n) = (starts.card : ℤ))

end CLRS.MaximumFlow.Escape
