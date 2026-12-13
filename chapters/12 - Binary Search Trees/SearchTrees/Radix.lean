import SearchTrees.Core
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace CLRS.SearchTrees.Radix

abbrev Bits := List Bool

def BitLT (a b : Bool) := a = false ∧ b = true

abbrev Lex := List.Lex BitLT

inductive Trie where
  | empty
  | node (terminal : Bool) (zero one : Trie)
  deriving Repr

def roots : Trie → Bool × Trie × Trie
  | .empty => (false,.empty,.empty)
  | .node e l r => (e,l,r)

def insert : Bits → Trie → Trie
  | [], t => .node true (roots t).2.1 (roots t).2.2
  | false :: xs, t => .node (roots t).1 (insert xs (roots t).2.1) (roots t).2.2
  | true :: xs, t => .node (roots t).1 (roots t).2.1 (insert xs (roots t).2.2)

def emit : Trie → List Bits
  | .empty => []
  | .node e l r => (if e then [[]] else []) ++
      ((emit l).map (false :: ·) ++ (emit r).map (true :: ·))

theorem emit_view (t : Trie) : emit t = (if (roots t).1 then [[]] else []) ++
      ((emit (roots t).2.1).map (false :: ·) ++ (emit (roots t).2.2).map (true :: ·)) := by
  cases t <;> rfl

theorem member_append (e : Bool) (us vs : List Bits) (x : Bits) :
    x ∈ (if e then [[]] else []) ++ (us.map (false :: ·) ++ vs.map (true :: ·)) ↔
      (x = [] ∧ e = true) ∨ (∃ p ∈ us, x = false :: p) ∨ (∃ p ∈ vs, x = true :: p) := by
  cases e <;> simp [List.mem_map, eq_comm, and_comm, or_comm]

def present : Bits → Trie → Prop
  | [], t => (roots t).1 = true
  | false :: xs, t => present xs (roots t).2.1
  | true :: xs, t => present xs (roots t).2.2

theorem mem_emit (x : Bits) (t : Trie) : x ∈ emit t ↔ present x t := by
  induction x generalizing t with
  | nil => rw [emit_view, member_append]; simp [present]
  | cons b x ih =>
    rw [emit_view, member_append]
    cases b <;> simp [present, ih]

theorem insert_present (x y : Bits) (t : Trie) : present y (insert x t) ↔ y = x ∨ present y t := by
  induction x generalizing y t with
  | nil => cases y with
    | nil => simp [present, insert, roots]
    | cons b ys => cases b <;> simp [present, insert, roots]
  | cons b x ih =>
    cases y with
    | nil => cases b <;> simp [present, insert, roots]
    | cons c ys =>
      cases b <;> cases c <;> simp [present, insert, roots, ih]

theorem insert_mem (x y : Bits) (t : Trie) :
    y ∈ emit (insert x t) ↔ y = x ∨ y ∈ emit t := by
  simp only [mem_emit, insert_present]

theorem emit_sorted (t : Trie) : (emit t).Pairwise Lex := by
  induction t with
  | empty => exact .nil
  | node e l r il ir =>
    rw [emit]
    have left : ((emit l).map (false :: ·)).Pairwise Lex :=
      List.pairwise_map.mpr (il.imp (fun h => .cons h))
    have right : ((emit r).map (true :: ·)).Pairwise Lex :=
      List.pairwise_map.mpr (ir.imp (fun h => .cons h))
    have both : (((emit l).map (false :: ·)) ++ ((emit r).map (true :: ·))).Pairwise Lex := by
      apply List.pairwise_append.mpr
      refine ⟨left, right, ?_⟩
      intro a ha b hb
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
      exact .rel ⟨rfl,rfl⟩
    cases e
    · exact both
    · change ([[]] ++ ((emit l).map (false :: ·) ++ (emit r).map (true :: ·))).Pairwise Lex
      rw [List.singleton_append]
      refine List.pairwise_cons.mpr ⟨?_, both⟩
      intro x hx
      rcases List.mem_append.mp hx with hx | hx <;>
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx <;> exact .nil

theorem lex_irrefl (x : Bits) : ¬ Lex x x := by
  induction x with
  | nil => intro e; cases e
  | cons b xs ih =>
    intro h
    cases h with
    | rel h => cases b <;> simp [BitLT] at h
    | cons h => exact ih h

theorem emit_nodup (t : Trie) : (emit t).Nodup := by
  change (emit t).Pairwise (· ≠ ·)
  apply (emit_sorted t).imp
  intro a b h e
  subst b
  exact lex_irrefl a h

def build (xs : List Bits) : Trie := xs.foldr insert .empty

theorem build_mem (xs : List Bits) (x : Bits) : x ∈ emit (build xs) ↔ x ∈ xs := by
  induction xs with
  | nil => simp [build, emit]
  | cons y ys ih => change x ∈ emit (insert y (build ys)) ↔ x ∈ y :: ys; simp [insert_mem, ih]

def sort (xs : List Bits) := emit (build xs)

theorem sort_correct (xs : List Bits) (h : xs.Nodup) :
    (sort xs).Pairwise Lex ∧ (sort xs).Perm xs :=
  ⟨emit_sorted _, List.perm_ext_iff_of_nodup (emit_nodup _) h |>.mpr (build_mem xs)⟩

def nodes : Trie → ℕ
  | .empty => 0
  | .node _ l r => 1 + nodes l + nodes r

def bits (xs : List Bits) := (xs.map List.length).sum

theorem insert_nodes (x : Bits) (t : Trie) : nodes (insert x t) ≤ nodes t + x.length + 1 := by
  induction x generalizing t with
  | nil => cases t <;> simp [nodes, insert, roots]
  | cons b x ih =>
    have hl := ih (roots t).2.1
    have hr := ih (roots t).2.2
    cases b <;> cases t <;> simp [insert, roots, nodes] at * <;> omega

theorem build_nodes (xs : List Bits) : nodes (build xs) ≤ bits xs + xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := insert_nodes x (build xs)
    change nodes (insert x (build xs)) ≤ _
    simp [bits]
    unfold bits at ih
    omega

theorem count_le_bits_succ (xs : List Bits) (h : xs.Nodup) : xs.length ≤ bits xs + 1 := by
  have nonempty (ys : List Bits) (hn : [] ∉ ys) : ys.length ≤ bits ys := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      have h := ih (fun h => hn (List.mem_cons_of_mem _ h))
      unfold bits at *
      cases y with
      | nil => exact (hn List.mem_cons_self).elim
      | cons b y => simp; omega
  induction xs with
  | nil => simp [bits]
  | cons x xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp h
    cases x with
    | nil =>
      have h := nonempty xs fresh
      simpa [bits] using Nat.succ_le_succ h
    | cons b x =>
      have h := ih rest
      simp [bits] at *
      omega

/-- Count one descent per bit, one end-marker operation per string,
one visit per materialized trie node and one write per output bit. -/
def work (xs : List Bits) := bits xs + xs.length + nodes (build xs) + bits (sort xs)

theorem work_linear (xs : List Bits) (nd : xs.Nodup) :
    bits xs ≤ work xs ∧ work xs ≤ 5 * bits xs + 2 := by
  have count := count_le_bits_succ xs nd
  have nodes := build_nodes xs
  have perm := (sort_correct xs nd).2
  have eq : bits (sort xs) = bits xs := (perm.map List.length).sum_eq
  unfold work
  omega

theorem figure :
    sort [[true,false,true,true],[true,false],[false,true,true],[true,false,false],[false]] =
      [[false],[false,true,true],[true,false],[true,false,false],[true,false,true,true]] := by decide

end CLRS.SearchTrees.Radix
