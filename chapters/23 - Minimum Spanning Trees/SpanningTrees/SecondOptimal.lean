import SpanningTrees.Second
import SpanningTrees.SecondExchange
import SpanningTrees.CutOptimal

namespace CLRS.SpanningTrees

variable {E V : Type*} [DecidableEq E]

/-- Result of replacing a maximum-weight removable edge on the original
tree path by the designated non-tree edge. -/
theorem max_path_swap_runner_up {ends : E → V × V} {w : E → ℤ}
    {s t G : Finset E}
    (st : Tree ends s) (tt : Tree ends t) (sg : s ⊆ G) (tg : t ⊆ G)
    (minimum : ∀ a ⊆ G, Tree ends a → t.sum w ≤ a.sum w)
    (runnerUp : ∀ a ⊆ G, Tree ends a → a ≠ t → s.sum w ≤ a.sum w)
    (distinct : Function.Injective w) (ne : s ≠ t)
    (choose : ∀ e ∈ G, e ∉ t → ∃ f ∈ t, Tree ends (insert e (t.erase f)) ∧
      ∀ f' ∈ t, Tree ends (insert e (t.erase f')) → w f' ≤ w f) :
    ∃ e ∈ G, e ∉ t ∧ ∃ f ∈ t,
      Tree ends (insert e (t.erase f)) ∧ (insert e (t.erase f)).sum w = s.sum w := by
  obtain ⟨e,he,het,f,hf,eq⟩ := second_one_swap st tt sg tg minimum runnerUp distinct ne
  obtain ⟨g,hg,newT,best⟩ := choose e (sg he) het
  have newSub : insert e (t.erase g) ⊆ G :=
    Finset.insert_subset_iff.mpr ⟨sg he,(Finset.erase_subset _ _).trans tg⟩
  have newNe : insert e (t.erase g) ≠ t := fun h =>
    het (h ▸ Finset.mem_insert_self _ _)
  have ex₁ := exchange_weight het hf w
  have ex₂ := exchange_weight het hg w
  have better := best f hf (eq ▸ st)
  have lb := runnerUp _ newSub newT newNe
  rw [← eq] at ex₁
  exact ⟨e,sg he,het,g,hg,newT,by omega⟩

namespace Problems

theorem chooseLighter_smallest {s : Option (List Edge)} {t q : List Edge}
    (out : chooseLighter s t = some q) :
    (q = t ∨ s = some q) ∧ weight q ≤ weight t ∧
      ∀ a, s = some a → weight q ≤ weight a := by
  cases s with
  | none =>
    simp [chooseLighter] at out
    subst q
    simp
  | some a =>
    by_cases h : weight t ≤ weight a
    · simp [chooseLighter,h] at out
      subst q
      simp [h]
    · simp [chooseLighter,h] at out
      subst q
      exact ⟨.inr rfl,le_of_not_ge h,by simp⟩

theorem foldLighter_smallest (ts : List (List Edge)) (s : Option (List Edge))
    (q : List Edge) (out : ts.foldl chooseLighter s = some q) :
    (s = some q ∨ q ∈ ts) ∧ (∀ t ∈ ts, weight q ≤ weight t) ∧
      ∀ a, s = some a → weight q ≤ weight a := by
  induction ts generalizing s with
  | nil => simp at out; simp [out]
  | cons t ts ih =>
    cases c : chooseLighter s t with
    | none => cases s <;> simp [chooseLighter] at c
    | some a =>
      have next := ih (some a) (by simpa [c] using out)
      obtain ⟨mem,le,seed⟩ := next
      obtain ⟨came,small,prior⟩ := chooseLighter_smallest c
      have qa := seed a rfl
      refine ⟨?_,?_,fun b hb => qa.trans (prior b hb)⟩
      · rcases mem with h | h
        · have e := Option.some.inj h
          subst q
          exact came.elim (fun h => .inr (h.symm ▸ List.mem_cons_self)) .inl
        · exact .inr (List.mem_cons_of_mem _ h)
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact qa.trans small
        · exact le b hb

theorem secondBest_computed (n : ℕ) (g t q : List Edge) (out : secondBest n g t = some q) :
    q ∈ swaps n g t ∧ ∀ x ∈ swaps n g t, weight q ≤ weight x := by
  have h := foldLighter_smallest (swaps n g t) none q out
  exact ⟨h.1.resolve_left (by simp),h.2.1⟩

end Problems
end CLRS.SpanningTrees
