import Mathlib.Data.List.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Card

namespace CLRS.Augment.RectangleSweep

structure Rectangle (α : Type*) where
  xlo : α
  xhi : α
  ylo : α
  yhi : α

variable {α σ : Type*} [LinearOrder α] {n : ℕ}

def Rectangle.Proper (r : Rectangle α) : Prop := r.xlo ≤ r.xhi ∧ r.ylo ≤ r.yhi

def YOverlap (a b : Rectangle α) : Prop := a.ylo ≤ b.yhi ∧ b.ylo ≤ a.yhi

def Overlap (a b : Rectangle α) : Prop :=
  a.xlo ≤ b.xhi ∧ b.xlo ≤ a.xhi ∧ YOverlap a b

theorem overlap_symm {a b : Rectangle α} (e : Overlap a b) : Overlap b a :=
  ⟨e.2.1, e.1, e.2.2.2, e.2.2.1⟩

inductive Event (n : ℕ) where
  | start (i : Fin n)
  | finish (i : Fin n)
  deriving DecidableEq

def atX (rs : Fin n → Rectangle α) : Event n → α
  | .start i => (rs i).xlo
  | .finish i => (rs i).xhi

def IsFinish : Event n → Prop
  | .start _ => False
  | .finish _ => True

instance (e : Event n) : Decidable (IsFinish e) := by
  cases e <;> unfold IsFinish <;> infer_instance

/-- At the same x coordinate all starts precede finishes. This tests
closed overlap, including touching boundaries and containment. -/
def EventLE (rs : Fin n → Rectangle α) (e f : Event n) : Prop :=
  atX rs e ≤ atX rs f ∧ (atX rs e = atX rs f → IsFinish e → IsFinish f)

instance (rs : Fin n → Rectangle α) (e f : Event n) : Decidable (EventLE rs e f) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem eventLE_trans {rs : Fin n → Rectangle α} {a b c : Event n}
    (h : EventLE rs a b) (g : EventLE rs b c) : EventLE rs a c := by
  refine ⟨h.1.trans g.1, ?_⟩
  intro eq ea
  have ab := le_antisymm h.1 (g.1.trans eq.ge)
  exact g.2 (ab.symm.trans eq) (h.2 ab ea)

theorem eventLE_total (rs : Fin n → Rectangle α) (e f : Event n) :
    EventLE rs e f ∨ EventLE rs f e := by
  rcases lt_trichotomy (atX rs e) (atX rs f) with lt | eq | gt
  · exact Or.inl ⟨lt.le, fun eq => (lt.ne eq).elim⟩
  · by_cases ef : IsFinish e
    · exact Or.inr ⟨eq.ge, fun _ _ => ef⟩
    · exact Or.inl ⟨eq.le, fun _ h => (ef h).elim⟩
  · exact Or.inr ⟨gt.le, fun eq => (gt.ne eq).elim⟩

theorem finish_before_start {rs : Fin n → Rectangle α} {i j : Fin n}
    (h : EventLE rs (.finish i) (.start j)) : (rs i).xhi < (rs j).xlo :=
  lt_of_le_of_ne h.1 (fun eq => h.2 eq trivial)

/-- Exactly one entering and leaving event for every rectangle identity. -/
def rawEvents (n : ℕ) : List (Event n) :=
  (List.finRange n).map Event.start ++ (List.finRange n).map Event.finish

theorem rawEvents_nodup (n : ℕ) : (rawEvents n).Nodup := by
  rw [rawEvents, List.nodup_append]
  refine ⟨(List.nodup_finRange n).map (fun _ _ h => Event.start.inj h),
    (List.nodup_finRange n).map (fun _ _ h => Event.finish.inj h), ?_⟩
  intro e he hf
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
  simp at hf

theorem rawEvents_mem (e : Event n) : e ∈ rawEvents n := by
  cases e <;> simp [rawEvents]

def sortedEvents (rs : Fin n → Rectangle α) : List (Event n) :=
  (rawEvents n).mergeSort (fun a b => decide (EventLE rs a b))

theorem events_ordered (rs : Fin n → Rectangle α) :
    (sortedEvents rs).Pairwise (EventLE rs) := by
  simpa [sortedEvents] using (List.sorted_mergeSort
    (le := fun a b => decide (EventLE rs a b))
    (fun a b c h g => decide_eq_true (eventLE_trans (of_decide_eq_true h) (of_decide_eq_true g)))
    (fun a b => by simpa using eventLE_total rs a b) (rawEvents n))

theorem events_distinct (rs : Fin n → Rectangle α) : (sortedEvents rs).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (rawEvents_nodup n)

theorem events_mem (rs : Fin n → Rectangle α) (e : Event n) : e ∈ sortedEvents rs :=
  (List.mergeSort_perm _ _).mem_iff.mpr (rawEvents_mem e)

theorem events_length (rs : Fin n → Rectangle α) : (sortedEvents rs).length = 2*n := by
  rw [show (sortedEvents rs).length = (rawEvents n).length from (List.mergeSort_perm _ _).length_eq]
  simp [rawEvents, Nat.mul_comm]; omega

/-- Contract for the augmented interval index. These work counts include
one tree descent per operation, with a constant multiple for local repairs. -/
structure IntervalOps (rs : Fin n → Rectangle α) (σ : Type*) where
  empty : σ
  add : Fin n → σ → σ
  erase : Fin n → σ → σ
  query : Fin n → σ → Bool
  addWork : Fin n → σ → ℕ
  eraseWork : Fin n → σ → ℕ
  queryWork : Fin n → σ → ℕ
  holds : σ → Finset (Fin n) → Prop
  empty_ok : holds empty ∅
  add_ok : ∀ i s a, holds s a → i ∉ a → holds (add i s) (insert i a)
  erase_ok : ∀ i s a, holds s a → holds (erase i s) (a.erase i)
  query_ok : ∀ i s a, holds s a →
    (query i s = true ↔ ∃ j ∈ a, YOverlap (rs i) (rs j))
  add_bound : ∀ i s a, holds s a → i ∉ a →
    addWork i s ≤ 2 * Nat.log 2 (a.card + 1) + 2
  erase_bound : ∀ i s a, holds s a → eraseWork i s ≤ 2 * Nat.log 2 (a.card + 1) + 2
  query_bound : ∀ i s a, holds s a → queryWork i s ≤ 2 * Nat.log 2 (a.card + 1) + 2

def sweep {rs : Fin n → Rectangle α} (ops : IntervalOps rs σ) : σ → List (Event n) → Bool × ℕ
  | _, [] => (false,0)
  | s, .finish i :: es =>
    let r := sweep ops (ops.erase i s) es
    (r.1, ops.eraseWork i s + r.2)
  | s, .start i :: es =>
    if ops.query i s then (true, ops.queryWork i s)
    else
      let r := sweep ops (ops.add i s) es
      (r.1, ops.queryWork i s + ops.addWork i s + r.2)

def members (done : List (Event n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => Event.start i ∈ done ∧ Event.finish i ∉ done

@[simp] theorem members_mem (done : List (Event n)) (i : Fin n) :
    i ∈ members done ↔ Event.start i ∈ done ∧ Event.finish i ∉ done := by
  simp [members]

theorem members_start (rs : Fin n → Rectangle α) (proper : ∀ i, (rs i).Proper)
    (done es : List (Event n)) (i : Fin n)
    (sorted : (done ++ Event.start i :: es).Pairwise (EventLE rs)) :
    members (done ++ [Event.start i]) = insert i (members done) := by
  have hf : Event.finish i ∉ done := fun hm =>
    (not_lt_of_ge (proper i).1) (finish_before_start
      (sorted.rel_of_mem_append hm (by simp)))
  ext j
  by_cases e : j = i
  · subst j
    simp [hf]
  · have ne : i ≠ j := Ne.symm e
    simp [e,ne]

theorem members_finish (done : List (Event n)) (i : Fin n) :
    members (done ++ [Event.finish i]) = (members done).erase i := by
  ext j
  by_cases e : j = i
  · subst j
    simp
  · have ne : i ≠ j := Ne.symm e
    simp [e,ne]

theorem fresh_start (done es : List (Event n)) (i : Fin n)
    (nd : (done ++ Event.start i :: es).Nodup) : i ∉ members done := by
  intro h
  exact (List.nodup_append.mp nd).2.2 (members_mem _ _ |>.mp h |>.1) (by simp)

def Witness (rs : Fin n → Rectangle α) (done es : List (Event n)) : Prop :=
  ∃ pre i post j, es = pre ++ Event.start i :: post ∧
    j ∈ members (done ++ pre) ∧ YOverlap (rs i) (rs j)

theorem witness_start (rs : Fin n → Rectangle α) (done es : List (Event n)) (i : Fin n) :
    Witness rs done (Event.start i :: es) ↔
      (∃ j ∈ members done, YOverlap (rs i) (rs j)) ∨
      Witness rs (done ++ [Event.start i]) es := by
  constructor
  · rintro ⟨pre,k,post,j,eq,hj,hy⟩
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, Event.start.injEq] at eq
      obtain ⟨rfl,_⟩ := eq
      exact Or.inl ⟨j,by simpa using hj,hy⟩
    | cons h pre =>
      simp only [List.cons_append, List.cons.injEq] at eq
      obtain ⟨rfl,eq⟩ := eq
      exact Or.inr ⟨pre,k,post,j,eq,by simpa [List.append_assoc] using hj,hy⟩
  · intro h
    rcases h with ⟨j,hj,hy⟩ | ⟨pre,k,post,j,eq,hj,hy⟩
    · exact ⟨[],i,es,j,rfl,by simpa using hj,hy⟩
    · exact ⟨Event.start i :: pre,k,post,j,congrArg (Event.start i :: ·) eq,
        by simpa [List.append_assoc] using hj,hy⟩

theorem witness_finish (rs : Fin n → Rectangle α) (done es : List (Event n)) (i : Fin n) :
    Witness rs done (Event.finish i :: es) ↔ Witness rs (done ++ [Event.finish i]) es := by
  constructor
  · rintro ⟨pre,k,post,j,eq,hj,hy⟩
    cases pre with
    | nil => simp at eq
    | cons h pre =>
      simp only [List.cons_append, List.cons.injEq] at eq
      obtain ⟨rfl,eq⟩ := eq
      exact ⟨pre,k,post,j,eq,by simpa [List.append_assoc] using hj,hy⟩
  · rintro ⟨pre,k,post,j,eq,hj,hy⟩
    exact ⟨Event.finish i :: pre,k,post,j,congrArg (Event.finish i :: ·) eq,
      by simpa [List.append_assoc] using hj,hy⟩

theorem sweep_correct (rs : Fin n → Rectangle α) (proper : ∀ i, (rs i).Proper)
    (ops : IntervalOps rs σ) (done es : List (Event n)) (s : σ)
    (rep : ops.holds s (members done)) (ordered : (done ++ es).Pairwise (EventLE rs))
    (nd : (done ++ es).Nodup) :
    ((sweep ops s es).1 = true ↔ Witness rs done es) ∧
      (sweep ops s es).2 ≤ es.length * (4 * Nat.log 2 (n+1) + 4) := by
  have card : ∀ done : List (Event n), (members done).card ≤ n := by
    intro done
    have e := Finset.card_le_card ((Finset.subset_univ (members done)))
    simpa using e
  induction es generalizing done s with
  | nil => simp [sweep,Witness]
  | cons e es ih =>
    cases e with
    | finish i =>
      have hr : ops.holds (ops.erase i s) (members (done ++ [Event.finish i])) := by
        rw [members_finish]
        exact ops.erase_ok _ _ _ rep
      have hh := ih _ _ hr (by simpa [List.append_assoc] using ordered)
        (by simpa [List.append_assoc] using nd)
      refine ⟨hh.1.trans (witness_finish rs done es i).symm, ?_⟩
      have ew := ops.erase_bound i s _ rep
      have le : Nat.log 2 ((members done).card + 1) ≤ Nat.log 2 (n+1) :=
        Nat.log_mono_right (Nat.succ_le_succ (card done))
      simp only [sweep,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    | start i =>
      have q := ops.query_ok i s _ rep
      have wq := ops.query_bound i s _ rep
      have fresh := fresh_start done es i nd
      have wi := ops.add_bound i s _ rep fresh
      have hr : ops.holds (ops.add i s) (members (done ++ [Event.start i])) := by
        rw [members_start rs proper done es i ordered]
        exact ops.add_ok _ _ _ rep fresh
      have hh := ih _ _ hr (by simpa [List.append_assoc] using ordered)
        (by simpa [List.append_assoc] using nd)
      have le : Nat.log 2 ((members done).card + 1) ≤ Nat.log 2 (n+1) :=
        Nat.log_mono_right (Nat.succ_le_succ (card done))
      simp only [sweep,witness_start]
      by_cases h : ops.query i s = true
      · simp only [h, if_true, true_iff, List.length_cons,Nat.add_mul,Nat.one_mul]
        exact ⟨Or.inl (q.mp h), by omega⟩
      · rw [if_neg h]
        simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
        refine ⟨?_, by omega⟩
        exact hh.1.trans ⟨Or.inr, fun e => e.elim (fun p => (h (q.mpr p)).elim) id⟩

theorem split_pair {β : Type*} {a b : β} {es : List β} (ha : a ∈ es)
    (hb : b ∈ es) (ne : a ≠ b) :
    (∃ pre mid post, es = pre ++ a :: mid ++ b :: post) ∨
     (∃ pre mid post, es = pre ++ b :: mid ++ a :: post) := by
  induction es with
  | nil => contradiction
  | cons x es ih =>
    rcases List.mem_cons.mp ha with haeq | hat
    · subst x
      rcases List.mem_cons.mp hb with eq | hbt
      · exact (ne eq.symm).elim
      · obtain ⟨pre,post,eq⟩ := List.mem_iff_append.mp hbt
        exact Or.inl ⟨[],pre,post,congrArg (a :: ·) eq⟩
    · rcases List.mem_cons.mp hb with hbeq | hbt
      · subst x
        obtain ⟨pre,post,eq⟩ := List.mem_iff_append.mp hat
        exact Or.inr ⟨[],pre,post,congrArg (b :: ·) eq⟩
      · rcases ih hat hbt with ⟨pre,mid,post,e⟩ | ⟨pre,mid,post,e⟩
        · exact Or.inl ⟨x :: pre,mid,post,congrArg (x :: ·) e⟩
        · exact Or.inr ⟨x :: pre,mid,post,congrArg (x :: ·) e⟩

theorem witness_overlap (rs : Fin n → Rectangle α) (proper : ∀ i, (rs i).Proper)
    (es : List (Event n)) (order : es.Pairwise (EventLE rs)) (nd : es.Nodup)
    (coverage : ∀ e, e ∈ es) : Witness rs [] es ↔ ∃ i j, i ≠ j ∧ Overlap (rs i) (rs j) := by
  constructor
  · rintro ⟨pre,i,post,j,rfl,hj,hy⟩
    simp only [List.nil_append,members_mem] at hj
    have ne : i ≠ j := fun e => by
      subst j
      exact (List.nodup_append.mp nd).2.2 hj.1 (by simp)
    have earlier : EventLE rs (.start j) (.start i) :=
      order.rel_of_mem_append hj.1 (by simp)
    have finish : Event.finish j ∈ post := by
      rcases List.mem_append.mp (coverage (.finish j)) with h | h
      · exact (hj.2 h).elim
      · simpa using h
    have later : EventLE rs (.start i) (.finish j) :=
      (List.pairwise_cons.mp (List.pairwise_append.mp order).2.1).1 _ finish
    exact ⟨i,j,ne,later.1, earlier.1.trans (proper i).1,hy⟩
  · rintro ⟨i,j,ne,overlap⟩
    have directly {a b : Fin n} {pre mid post : List (Event n)}
        (eq : es = pre ++ Event.start a :: mid ++ Event.start b :: post)
        (h : Overlap (rs a) (rs b)) : Witness rs [] es := by
      let left := pre ++ Event.start a :: mid
      have es_eq : es = left ++ Event.start b :: post := by
        simpa [left,List.append_assoc] using eq
      have ha : Event.start a ∈ left := by simp [left]
      have hf : Event.finish a ∉ left := by
        intro hf
        rw [es_eq] at order
        exact (not_lt_of_ge h.2.1) (finish_before_start (order.rel_of_mem_append hf (by simp)))
      exact ⟨left,b,post,a,es_eq,by simpa using And.intro ha hf,h.2.2.2,h.2.2.1⟩
    rcases split_pair (coverage (.start i)) (coverage (.start j))
      (show Event.start i ≠ Event.start j from fun e => ne (Event.start.inj e)) with
        ⟨pre,mid,post,e⟩ | ⟨pre,mid,post,e⟩
    · exact directly e overlap
    · exact directly e (overlap_symm overlap)

/-- All event visits are logarithmically charged. Sorting the two events per
rectangle precedes this sweep. -/
theorem rectangles (rs : Fin n → Rectangle α) (proper : ∀ i, (rs i).Proper)
    (ops : IntervalOps rs σ) :
    ((sweep ops ops.empty (sortedEvents rs)).1 = true ↔ ∃ i j, i ≠ j ∧ Overlap (rs i) (rs j)) ∧
      (sweep ops ops.empty (sortedEvents rs)).2 ≤ 2*n * (4 * Nat.log 2 (n+1) + 4) := by
  have h := sweep_correct rs proper ops [] (sortedEvents rs) ops.empty
    (by simpa [members] using ops.empty_ok) (by simpa using events_ordered rs)
    (by simpa using events_distinct rs)
  exact ⟨h.1.trans (witness_overlap rs proper _ (events_ordered rs) (events_distinct rs) (events_mem rs)),
    by simpa [events_length] using h.2⟩

end CLRS.Augment.RectangleSweep
