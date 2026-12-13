import DisjointSets.ForestRank

namespace CLRS.DisjointSets.Forest.Print

/-- Exercise 21.3-4. Each slot stores one extra successor address. This
permutation is independent of the forest's parent pointers. -/
def singleton (x : Fin n) : Fin n := x

def splice (next : Fin n → Fin n) (a b : Fin n) : Fin n → Fin n :=
  fun x => if x = a then next b else if x = b then next a else next x

theorem splice_at (next : Fin n → Fin n) (a b : Fin n) (ne : a ≠ b) :
    splice next a b a = next b ∧ splice next a b b = next a := by
  simp [splice,Ne.symm ne]

theorem splice_else (next : Fin n → Fin n) (a b x : Fin n) (ha : x ≠ a) (hb : x ≠ b) :
    splice next a b x = next x := by simp [splice,ha,hb]

/-- Sources of successive edges in a ring. The final destination is excluded. -/
inductive Trace (next : Fin n → Fin n) : Fin n → Fin n → List (Fin n) → Prop
  | nil : Trace next x x []
  | cons : Trace next (next x) y xs → Trace next x y (x::xs)

theorem Trace.concat {next : Fin n → Fin n} {a b c : Fin n} {xs ys : List (Fin n)}
    (p : Trace next a b xs) (q : Trace next b c ys) :
    Trace next a c (xs ++ ys) := by
  induction p with
  | nil => exact q
  | cons _ ih => exact .cons (ih q)

theorem Trace.relabel {next other : Fin n → Fin n} {a b : Fin n} {xs : List (Fin n)}
    (p : Trace next a b xs) (h : ∀ x ∈ xs, other x = next x) :
    Trace other a b xs := by
  induction p with
  | nil => exact .nil
  | @cons a b xs p ih =>
    refine .cons ?_
    rw [h a (by simp)]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem splice_trace {next : Fin n → Fin n} {a b : Fin n} {as bs : List (Fin n)}
    (ta : Trace next (next a) a as) (tb : Trace next (next b) b bs)
    (an : (a::as).Nodup) (bn : (b::bs).Nodup) (hd : (a::as).Disjoint (b::bs)) :
    Trace (splice next a b) a a (a :: (bs ++ b :: as)) ∧ (a :: (bs ++ b :: as)).Nodup := by
  have ha := (List.nodup_cons.mp an).1
  have hb := (List.nodup_cons.mp bn).1
  have ne : a ≠ b := by
    intro e
    exact hd (by simp : a ∈ a::as) (by simp [e])
  have asc : ∀ x ∈ as, splice next a b x = next x := by
    intro x h
    apply splice_else
    · exact fun eq => ha (eq ▸ h)
    · exact fun eq => hd (List.mem_cons_of_mem _ h) (by simp [eq])
  have bsc : ∀ x ∈ bs, splice next a b x = next x := by
    intro x h
    apply splice_else
    · exact fun eq => hd (by simp [eq]) (List.mem_cons_of_mem _ h)
    · exact fun eq => hb (eq ▸ h)
  have st := splice_at next a b ne
  refine ⟨.cons ?_, List.nodup_cons.mpr ⟨?_,?_⟩⟩
  · rw [st.1]
    exact (tb.relabel bsc).concat (.cons (st.2.symm ▸ ta.relabel asc))
  · intro hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hd (by simp : a ∈ a::as) (List.mem_cons_of_mem _ hm)
    · rcases List.mem_cons.mp hm with e | hm
      · exact ne e
      · exact ha hm
  · rw [List.nodup_append]
    refine ⟨(List.nodup_cons.mp bn).2,?_ ,?_⟩
    · refine List.nodup_cons.mpr ⟨?_,(List.nodup_cons.mp an).2⟩
      intro h
      exact hd (List.mem_cons_of_mem _ h) (by simp)
    · intro x hx hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hb hx
      · exact hd (List.mem_cons_of_mem _ hy) (List.mem_cons_of_mem _ hx)

/-- The fuel is only a safety bound. On a correct ring the loop stops when
it returns to the starting address. -/
def collect (next : Fin n → Fin n) (stop : Fin n) : ℕ → Fin n → List (Fin n)
  | 0, _ => []
  | fuel+1, x => if x = stop then [] else x :: collect next stop fuel (next x)

def printSet (next : Fin n → Fin n) (start : Fin n) : List (Fin n) :=
  start :: collect next start n (next start)

theorem collect_exact {next : Fin n → Fin n} {a b : Fin n} {xs : List (Fin n)}
    (w : Trace next a b xs) (no : b ∉ xs) (fuel : ℕ) (bound : xs.length ≤ fuel) :
    collect next b fuel a = xs := by
  induction w generalizing fuel with
  | nil => cases fuel <;> simp [collect]
  | @cons a b xs w ih =>
    cases fuel with
    | zero => simp at bound
    | succ k =>
      have ab : a ≠ b := fun e => no (by simp [e])
      have nxs : b ∉ xs := fun h => no (List.mem_cons_of_mem _ h)
      simpa only [collect,if_neg ab,List.cons.injEq,true_and] using
        ih nxs k (Nat.le_of_succ_le_succ bound)

theorem printSet_exact {next : Fin n → Fin n} {a : Fin n} {xs : List (Fin n)}
    (w : Trace next (next a) a xs) (nd : (a::xs).Nodup) :
    printSet next a = a :: xs := by
  have b := card_finset_fin_le (xs.toFinset)
  rw [List.toFinset_card_of_nodup (List.nodup_cons.mp nd).2] at b
  simp [printSet,collect_exact w (List.nodup_cons.mp nd).1 n b]

end CLRS.DisjointSets.Forest.Print
