import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Sort

namespace CLRS.Greedy.CoinDP

structure Cell where
  coins : List ℕ
  count : ℕ
  deriving Repr

def zero : Cell := ⟨[],0⟩

def feasible (ds : List ℕ) (n : ℕ) (xs : List ℕ) := xs.sum = n ∧ ∀ x ∈ xs, x ∈ ds

def optimal (ds : List ℕ) (n : ℕ) (c : Cell) :=
  feasible ds n c.coins ∧ c.count = c.coins.length ∧
  ∀ xs, feasible ds n xs → c.count ≤ xs.length

def addCoin (d : ℕ) (c : Cell) : Cell := ⟨d::c.coins,c.count+1⟩

def read (r : Array Cell) (i : ℕ) := r[i]?.getD zero

def prefer (a b : Cell) : Cell := if a.count ≤ b.count then a else b

theorem prefer_mem (a b : Cell) : prefer a b = a ∨ prefer a b = b := by
  unfold prefer; split <;> simp

theorem prefer_le_left (a b : Cell) : (prefer a b).count ≤ a.count := by
  unfold prefer
  split
  · exact Nat.le_refl _
  · omega

theorem prefer_le_right (a b : Cell) : (prefer a b).count ≤ b.count := by
  unfold prefer; split <;> simp_all

def fold (xs : List Cell) (base : Cell) : Cell := xs.foldl prefer base

theorem fold_mem (xs : List Cell) (base : Cell) : fold xs base ∈ base::xs := by
  induction xs generalizing base with
  | nil => simp [fold]
  | cons a xs ih =>
    have h := ih (prefer base a)
    rcases List.mem_cons.mp h with e | e
    · change fold xs (prefer base a) ∈ base::a::xs
      rw [e]
      rcases prefer_mem base a with he | he <;> simp [he]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)

theorem fold_le (xs : List Cell) (base x : Cell) (h : x ∈ base::xs) :
    (fold xs base).count ≤ x.count := by
  induction xs generalizing base x with
  | nil =>
    have e : x = base := by simpa using h
    simp [fold,e]
  | cons a xs ih =>
    change (fold xs (prefer base a)).count ≤ x.count
    rcases List.mem_cons.mp h with rfl | hm
    · exact (ih (prefer x a) (prefer x a) (by simp)).trans (prefer_le_left _ _)
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact (ih (prefer base x) (prefer base x) (by simp)).trans (prefer_le_right _ _)
      · exact ih _ _ (List.mem_cons_of_mem _ hm)

def options (ds : List ℕ) (n : ℕ) (r : Array Cell) : List Cell :=
  (ds.filter fun d => decide (0 < d ∧ d ≤ n)).map fun d => addCoin d (read r (n-d))

def select (ds : List ℕ) (n : ℕ) (r : Array Cell) :=
  fold (options ds n r) (addCoin 1 (read r (n-1)))

def table (ds : List ℕ) : ℕ → Array Cell
  | 0 => #[zero]
  | n+1 =>
    let r := table ds n
    r.push (select ds (n+1) r)

def solve (ds : List ℕ) (n : ℕ) := read (table ds n) n

theorem table_size (ds : List ℕ) (n : ℕ) : (table ds n).size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table,ih]

theorem read_push (r : Array Cell) (v : Cell) (i : ℕ) (h : i < r.size) :
    read (r.push v) i = read r i := by
  simp [read, Array.getElem?_push, h, Nat.ne_of_lt h]

theorem read_end (r : Array Cell) (v : Cell) : read (r.push v) r.size = v := by
  simp [read,Array.getElem?_push]

theorem positive_head (ds : List ℕ) (pos : ∀ d ∈ ds, 0 < d)
    {n : ℕ} (hn : 0 < n) {xs : List ℕ} (f : feasible ds n xs) :
    ∃ d rest, xs = d::rest ∧ d ∈ ds ∧ 0 < d ∧ d ≤ n ∧ feasible ds (n-d) rest := by
  cases xs with
  | nil => simp [feasible] at f; omega
  | cons d rest =>
    have hd := f.2 d (by simp)
    have sum : d+rest.sum = n := f.1
    exact ⟨d,rest,rfl,hd,pos d hd,by omega,by
      refine ⟨by omega,fun x hx => f.2 x (List.mem_cons_of_mem _ hx)⟩⟩

theorem choice_optimal (ds : List ℕ) (penny : 1 ∈ ds) (pos : ∀ d ∈ ds, 0 < d)
    (n : ℕ) (hn : 0 < n) (r : Array Cell)
    (old : ∀ i < n, optimal ds i (read r i)) :
    optimal ds n (select ds n r) := by
  have candidate (d : ℕ) (hd : d ∈ ds) (dpos : 0 < d) (dle : d ≤ n) :
      feasible ds n (addCoin d (read r (n-d))).coins ∧
      (addCoin d (read r (n-d))).count = (addCoin d (read r (n-d))).coins.length := by
    obtain ⟨⟨hs,hm⟩,hc,_⟩ := old (n-d) (by omega)
    refine ⟨⟨?_,?_⟩, by simp [addCoin,hc]⟩
    · simp [addCoin,hs]; omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hd
      · exact hm x hx
  have every (c : Cell) (h : c ∈ addCoin 1 (read r (n-1)) :: options ds n r) :
      feasible ds n c.coins ∧ c.count = c.coins.length := by
    rcases List.mem_cons.mp h with rfl | h
    · exact candidate _ penny (by decide) (by omega)
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
      have ⟨hd,h⟩ := List.mem_filter.mp hd
      have ⟨hp,hl⟩ := of_decide_eq_true h
      exact candidate d hd hp hl
  obtain ⟨feas,cost⟩ := every _ (fold_mem _ _)
  refine ⟨feas,cost,?_⟩
  intro xs hxs
  obtain ⟨d,rest,rfl,hd,hp,hl,hr⟩ := positive_head ds pos hn hxs
  have hmem : addCoin d (read r (n-d)) ∈ addCoin 1 (read r (n-1)) :: options ds n r :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hd,decide_eq_true ⟨hp,hl⟩⟩,rfl⟩)
  exact (fold_le _ _ _ hmem).trans (Nat.succ_le_succ (old _ (by omega) |>.2.2 _ hr))

theorem table_optimal (ds : List ℕ) (penny : 1 ∈ ds) (pos : ∀ d ∈ ds, 0 < d)
    (n i : ℕ) (h : i ≤ n) : optimal ds i (read (table ds n) i) := by
  induction n generalizing i with
  | zero =>
    have e : i = 0 := by omega
    subst i
    refine ⟨⟨rfl,by simp [table,read,zero]⟩,rfl,?_⟩
    intro xs _
    exact Nat.zero_le _
  | succ n ih =>
    by_cases e : i = n+1
    · subst i
      rw [table, ← table_size ds n, read_end, table_size]
      exact choice_optimal ds penny pos _ (by omega) _ (fun j hj => ih j (by omega))
    · rw [table, read_push _ _ _ (by rw [table_size]; omega)]
      exact ih i (by omega)

theorem solve_spec (ds : List ℕ) (penny : 1 ∈ ds) (pos : ∀ d ∈ ds, 0 < d) (n : ℕ) :
    optimal ds n (solve ds n) :=
  table_optimal ds penny pos n n (Nat.le_refl _)

/-- Test each denomination once per amount. Successful candidates take a
constant number of array reads and one new witness list cell. -/
def tests (ds : List ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tests ds n + ds.length

theorem tests_exact (ds : List ℕ) (n : ℕ) : tests ds n = n*ds.length := by
  induction n with
  | zero => simp [tests]
  | succ n ih => simp [tests,ih,Nat.succ_mul]

theorem noncanonical : (solve [1,3,4] 6).count = 2 := by decide

end CLRS.Greedy.CoinDP
