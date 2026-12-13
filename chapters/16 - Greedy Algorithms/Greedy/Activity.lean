import Mathlib.Data.List.Sort
import Mathlib.Data.List.Nodup

namespace CLRS.Greedy.Activity

structure Job where
  start : ℕ
  finish : ℕ
  deriving DecidableEq, Repr

def Before (a b : Job) := a.finish ≤ b.start

def Compatible (xs : List Job) := xs.Pairwise Before

def Eligible (t : ℕ) (xs : List Job) := ∀ j ∈ xs, t ≤ j.start

def Proper (xs : List Job) := ∀ j ∈ xs, j.start < j.finish

def FinishSorted (xs : List Job) := xs.Pairwise (fun a b => a.finish ≤ b.finish)

def select (t : ℕ) : List Job → List Job
  | [] => []
  | x :: xs =>
    if t ≤ x.start then x :: select x.finish xs else select t xs

def loop (t : ℕ) (out : List Job) : List Job → List Job
  | [] => out.reverse
  | x :: xs =>
    if t ≤ x.start then loop x.finish (x :: out) xs else loop t out xs

theorem loop_eq (t : ℕ) (out xs : List Job) :
    loop t out xs = out.reverse ++ select t xs := by
  induction xs generalizing t out with
  | nil => simp [loop, select]
  | cons x xs ih =>
    by_cases h : t ≤ x.start <;> simp [loop, select, h, ih, List.append_assoc]

theorem select_spec (t : ℕ) (xs : List Job) (hp : Proper xs) :
    (select t xs).Sublist xs ∧ Compatible (select t xs) ∧ Eligible t (select t xs) := by
  induction xs generalizing t with
  | nil => simp [select, Compatible, Eligible]
  | cons x xs ih =>
    have proper : Proper xs := fun j hj => hp j (by simp [hj])
    by_cases h : t ≤ x.start
    · obtain ⟨sub,ok,elig⟩ := ih x.finish proper
      rw [select, if_pos h]
      refine ⟨sub.cons₂ x, List.pairwise_cons.mpr ⟨elig,ok⟩, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact h
      · exact (h.trans (Nat.le_of_lt (hp x (by simp)))).trans (elig j hj)
    · rw [select, if_neg h]
      obtain ⟨a,b,c⟩ := ih t proper
      exact ⟨a.cons x,b,c⟩

theorem opt (t : ℕ) (xs ys : List Job)
    (hs : FinishSorted xs) (hy : ys.Sublist xs) (hc : Compatible ys)
    (he : Eligible t ys) : ys.length ≤ (select t xs).length := by
  induction xs generalizing t ys with
  | nil => cases hy; simp [select]
  | cons x xs ih =>
    have htail := hs.tail
    by_cases hx : t ≤ x.start
    · rw [select, if_pos hx]
      cases hy with
      | cons _ sub =>
        cases ys with
        | nil => simp
        | cons y ys =>
          have ym := sub.subset (by simp : y ∈ y :: ys)
          have fin := (List.pairwise_cons.mp hs).1 _ ym
          have elig : Eligible x.finish ys :=
            fun j hj => fin.trans ((List.pairwise_cons.mp hc).1 j hj)
          have h := ih x.finish ys htail (List.Sublist.trans (List.sublist_cons_self y ys) sub) hc.tail elig
          simpa using Nat.succ_le_succ h
      | cons₂ _ sub =>
        have h := ih x.finish _ htail sub hc.tail (List.pairwise_cons.mp hc).1
        simpa using Nat.succ_le_succ h
    · rw [select, if_neg hx]
      cases hy with
      | cons _ sub => exact ih t ys htail sub hc he
      | cons₂ _ sub => exact (hx (he x (by simp))).elim

/-- Pairwise nonoverlap agrees with forward compatibility once jobs have
been put in order of finishing times. -/
theorem chronological (xs : List Job) (hs : FinishSorted xs) (hp : Proper xs)
    (hm : xs.Pairwise (fun a b => Before a b ∨ Before b a)) : Compatible xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    refine .cons (fun y hy => ?_) (ih hs.tail (fun a ha => hp a (by simp [ha])) hm.tail)
    rcases (List.pairwise_cons.mp hm).1 y hy with h | h
    · exact h
    · have hxy := (List.pairwise_cons.mp hs).1 y hy
      have hxp := hp x (by simp)
      unfold Before at h
      omega

def schedule (xs : List Job) : List Job :=
  select 0 (xs.mergeSort (fun a b => decide (a.finish ≤ b.finish)))

theorem sorted_finish (xs : List Job) :
    FinishSorted (xs.mergeSort (fun a b => decide (a.finish ≤ b.finish))) := by
  simpa [FinishSorted] using
    (List.sorted_mergeSort
      (le := fun (a b : Job) => decide (a.finish ≤ b.finish))
      (fun a b c e f => decide_eq_true ((of_decide_eq_true e).trans (of_decide_eq_true f)))
      (fun a b => by simpa using le_total a.finish b.finish) xs)

def sample : List Job :=
  [⟨1,4⟩,⟨3,5⟩,⟨0,6⟩,⟨5,7⟩,⟨3,9⟩,⟨5,9⟩,⟨6,10⟩,⟨8,11⟩,⟨8,12⟩,⟨2,14⟩,⟨12,16⟩]

theorem sample_answer : loop 0 [] sample = [⟨1,4⟩,⟨5,7⟩,⟨8,11⟩,⟨12,16⟩] := by decide

end CLRS.Greedy.Activity
