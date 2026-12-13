import Greedy.ActivityTable

namespace CLRS.Greedy.Activity

def boundsFrom (base : ℕ) (xs : List Job) (i : Fin (xs.length+1)) : ℕ :=
  if i.val = 0 then base else bounds xs i

def indexedFrom (base : ℕ) (xs : List Job) : List (Item (boundsFrom base xs)) :=
  List.ofFn fun i : Fin xs.length => ⟨xs[i], i.succ, by simp [boundsFrom,bounds]⟩

theorem indexedFrom_jobs (base : ℕ) (xs : List Job) :
    jobsOf (indexedFrom base xs) = xs := by
  simp only [indexedFrom,jobsOf,List.map_ofFn,Function.comp_apply]
  exact xs.ofFn_getElem

def window (w : Job → ℤ) (lo hi : ℕ) (xs : List Job) : Cell :=
  (row (boundsFrom lo xs) w hi (indexedFrom lo xs))[0]

theorem window_spec (w : Job → ℤ) (lo hi : ℕ) (xs : List Job) (h : Proper xs) :
    Optimal w lo hi xs (window w lo hi xs) := by
  have proof := row_optimal (boundsFrom lo xs) w hi (indexedFrom lo xs)
    (by rwa [indexedFrom_jobs]) 0
  simpa [boundsFrom,indexedFrom_jobs,window] using proof

theorem window_nonneg (w : Job → ℤ) (lo hi : ℕ) (xs : List Job) (h : Proper xs) :
    0 ≤ (window w lo hi xs).value :=
  (window_spec w lo hi xs h).2.2 [] ⟨List.nil_sublist _,.nil,by simp [Eligible],by simp [Within]⟩

theorem splice_feasible (lo hi : ℕ) (pre post a b : List Job) (x : Job)
    (proper : x.start < x.finish) (first : lo ≤ x.start) (last : x.finish ≤ hi)
    (L : Feasible lo x.start pre a) (R : Feasible x.finish hi post b) :
    Feasible lo hi (pre ++ x::post) (a ++ x::b) := by
  refine ⟨L.1.append (R.1.cons₂ x), ?_, ?_, ?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨L.2.1,List.pairwise_cons.mpr ⟨R.2.2.1,R.2.1⟩,?_⟩
    intro u hu v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact L.2.2.2 u hu
    · exact (L.2.2.2 u hu).trans (proper.le.trans (R.2.2.1 v hv))
  · intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · exact L.2.2.1 j hj
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact first
      · exact (first.trans proper.le).trans (R.2.2.1 j hj)
  · intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · exact (L.2.2.2 j hj).trans (proper.le.trans last)
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact last
      · exact R.2.2.2 j hj

theorem choice_score (w : Job → ℤ) (lo hi : ℕ) (pre post : List Job) (x : Job)
    (hp : Proper (pre ++ x::post)) (first : lo ≤ x.start) (last : x.finish ≤ hi) :
    (window w lo x.start pre).value + w x + (window w x.finish hi post).value ≤
      (window w lo hi (pre ++ x::post)).value := by
  have L := window_spec w lo x.start pre (fun j hj => hp j (List.mem_append_left _ hj))
  have R := window_spec w x.finish hi post
    (fun j hj => hp j (List.mem_append_right _ (List.mem_cons_of_mem _ hj)))
  have F := splice_feasible lo hi pre post _ _ x (hp x (by simp)) first last L.1 R.1
  have C := (window_spec w lo hi _ hp).2.2 _ F
  have a := L.2.1
  have b := R.2.1
  unfold score at C a b
  simp only [List.map_append, List.map_cons, List.sum_append,List.sum_cons] at C
  rw [a,b] at C
  omega

theorem first_split {xs ys : List Job} {x : Job} (sub : (x :: ys).Sublist xs) :
    ∃ pre post, xs = pre ++ x :: post ∧ ys.Sublist post := by
  generalize e : x :: ys = zs at sub
  induction sub with
  | slnil => simp at e
  | cons y h ih =>
    obtain ⟨pre,post,rfl,sub⟩ := ih e
    exact ⟨y :: pre,post,rfl,sub⟩
  | cons₂ y h ih =>
    simp only [List.cons.injEq] at e
    rcases e with ⟨rfl,rfl⟩
    exact ⟨[],_,rfl,h⟩

/-- The window optimum attains the textbook split recurrence, with a zero
candidate for the empty schedule. Every admissible split is bounded by the
optimum by `choice_score`. -/
theorem split_recurrence (w : Job → ℤ) (lo hi : ℕ) (xs : List Job) (hp : Proper xs) :
    (window w lo hi xs).value = 0 ∨
      ∃ pre x post, xs = pre ++ x::post ∧ lo ≤ x.start ∧ x.finish ≤ hi ∧
        (window w lo hi xs).value =
          (window w lo x.start pre).value + w x + (window w x.finish hi post).value := by
  have opt := window_spec w lo hi xs hp
  cases e : (window w lo hi xs).jobs with
  | nil =>
    left
    simpa [e,score] using opt.2.1.symm
  | cons x ys =>
    have F := opt.1
    rw [e] at F
    have e1 := F.2.2.1 x (by simp)
    have e2 := F.2.2.2 x (by simp)
    obtain ⟨pre,post,rfl,sub⟩ := first_split F.1
    right
    refine ⟨pre,x,post,rfl,e1,e2,?_⟩
    have loOpt := window_nonneg w lo x.start pre (fun a ha => hp a (List.mem_append_left _ ha))
    have R := window_spec w x.finish hi post
      (fun a ha => hp a (List.mem_append_right _ (List.mem_cons_of_mem _ ha)))
    have V : Feasible x.finish hi post ys :=
      ⟨sub,F.2.1.tail,(List.pairwise_cons.mp F.2.1).1,fun j hj => F.2.2.2 j (List.mem_cons_of_mem _ hj)⟩
    have tail := R.2.2 ys V
    have orig := opt.2.1
    rw [e] at orig
    change w x + score w ys = _ at orig
    have all := choice_score w lo hi pre post x hp e1 e2
    omega

end CLRS.Greedy.Activity
