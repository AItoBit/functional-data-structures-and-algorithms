import OrderStats.Adversary

namespace CLRS.OrderStats.Extrema
open Finset
variable {n : ℕ}

def playAdversary : Tree n → State n → State n × ℕ
  | .answer _ _, s => (s,0)
  | .ask i j l r, s =>
    let z := if i = j then playAdversary l s else
      if Allowed s i j then playAdversary l (advance s i j) else
        playAdversary r (advance s j i)
    (z.1,z.2+1)

structure RunCert (s : State n) (D : Tree n) (z : State n × ℕ) : Prop where
  valid : Valid z.1
  grows : Grows s z.1
  budget : 2*ruledOut z.1 + tags s ≤ 2*ruledOut s + tags z.1 + 2*z.2
  replay : ∀ t, Valid t → Grows z.1 t →
    (eval (key t) D).2.2 = z.2 ∧
      excludedMin (eval (key t) D).2.1 ⊆ t.minOut ∧
      excludedMax (eval (key t) D).2.1 ⊆ t.maxOut

theorem mem_excludedMin {i : Fin n} {es : List (Edge n)} :
    i ∈ excludedMin es ↔ ∃ j, (j,i) ∈ es := by
  simp only [excludedMin,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨⟨j,k⟩,h,rfl⟩
    exact ⟨j,h⟩
  · rintro ⟨j,h⟩
    exact ⟨(j,i),h,rfl⟩

theorem mem_excludedMax {i : Fin n} {es : List (Edge n)} :
    i ∈ excludedMax es ↔ ∃ j, (i,j) ∈ es := by
  simp only [excludedMax,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨⟨j,k⟩,h,rfl⟩
    exact ⟨k,h⟩
  · rintro ⟨j,h⟩
    exact ⟨(i,j),h,rfl⟩

theorem extra_edge {s t : State n} {i j : Fin n} {es : List (Edge n)}
    (g : Grows (advance s i j) t)
    (ls : excludedMin es ⊆ t.minOut) (hs : excludedMax es ⊆ t.maxOut) :
    excludedMin ((i,j)::es) ⊆ t.minOut ∧ excludedMax ((i,j)::es) ⊆ t.maxOut := by
  have I : i ∈ (advance s i j).maxOut := by unfold advance; split <;> simp
  have J : j ∈ (advance s i j).minOut := by unfold advance; split <;> simp
  constructor
  · intro a ha
    obtain ⟨b,hb⟩ := mem_excludedMin.mp ha
    rcases List.mem_cons.mp hb with eq|e
    · exact (Prod.mk.inj eq).2 ▸ g.2.2.1 J
    · exact ls (mem_excludedMin.mpr ⟨b,e⟩)
  · intro a ha
    obtain ⟨b,hb⟩ := mem_excludedMax.mp ha
    rcases List.mem_cons.mp hb with eq|e
    · exact (Prod.mk.inj eq).1 ▸ g.2.2.2 I
    · exact hs (mem_excludedMax.mpr ⟨b,e⟩)

theorem play_spec (D : Tree n) (s : State n) (v : Valid s) : RunCert s D (playAdversary D s) := by
  induction D generalizing s with
  | answer =>
    refine ⟨v,Grows.refl s,by simp [playAdversary],?_⟩
    intro t vt gt
    simp [playAdversary,eval,excludedMin,excludedMax]
  | ask i j l r il ir =>
    by_cases ne : i = j
    · subst j
      have ih := il s v
      rw [playAdversary,if_pos rfl]
      refine ⟨ih.valid,ih.grows,?_,?_⟩
      · have e := ih.budget
        simp only
        omega
      · intro t vt gt
        obtain ⟨h,a,b⟩ := ih.replay t vt gt
        simp only [playAdversary,if_pos rfl,eval,le_refl,if_true,edge,List.nil_append]
        exact ⟨congrArg (·+1) h,a,b⟩
    · by_cases rr : Allowed s i j
      · have ih := il _ (advance_valid v ne)
        rw [playAdversary,if_neg ne,if_pos rr]
        have g := advance_grows s i j
        have cost := advance_budget v rr
        refine ⟨ih.valid,g.trans ih.grows,?_,?_⟩
        · have e := ih.budget
          simp only
          omega
        · intro t vt gt
          have HH : Grows (playAdversary l (advance s i j)).1 t := gt
          have H := ih.grows.trans HH
          have ans := (advance_answer vt ne rr H).le
          obtain ⟨h,a,b⟩ := ih.replay t vt HH
          simp only [playAdversary,if_neg ne,if_pos rr,eval,if_pos ans,edge,List.singleton_append]
          exact ⟨congrArg (·+1) h,extra_edge H a b⟩
      · have rl := (allowed_total s v ne).resolve_left rr
        rw [playAdversary,if_neg ne,if_neg rr]
        have ih := ir _ (advance_valid v (Ne.symm ne))
        have g := advance_grows s j i
        have cost := advance_budget v rl
        refine ⟨ih.valid,g.trans ih.grows,?_,?_⟩
        · have e := ih.budget
          simp only
          omega
        · intro t vt gt
          have HH : Grows (playAdversary r (advance s j i)).1 t := gt
          have H := ih.grows.trans HH
          have ans := not_le.mpr (advance_answer vt (Ne.symm ne) rl H)
          obtain ⟨h,a,b⟩ := ih.replay t vt HH
          simp only [playAdversary,if_neg ne,if_neg rr,eval,if_neg ans,edge,
            if_neg (Ne.symm ne),List.singleton_append]
          exact ⟨congrArg (·+1) h,extra_edge H a b⟩

/-- Exercise 9.1-2. The adversary ends with an actual distinct-key
assignment that realizes its decisions. -/
theorem simultaneous_lower {D : Tree n} (lo : CorrectMin D) (hi : CorrectMax D) :
    ∃ A : Key n, Function.Injective A ∧ cost n ≤ (eval A D).2.2 := by
  let z := playAdversary D (initial n)
  have cert := play_spec D (initial n) (by simp [Valid,initial])
  let A := key z.1
  have inj := key_injective z.1
  obtain ⟨cost_eq,l,u⟩ := cert.replay z.1 cert.valid (Grows.refl _)
  have ml := (min_count lo (A:=A) inj).trans (card_le_card l)
  have mu := (max_count hi (A:=A) inj).trans (card_le_card u)
  have tags_bound : tags z.1 ≤ n := by
    have H := card_le_univ (z.1.low ∪ z.1.high)
    rw [card_union_of_disjoint cert.valid.1] at H
    simpa [tags] using H
  have work := cert.budget
  change 2*ruledOut z.1 + tags (initial n) ≤ 2*ruledOut (initial n) + tags z.1 + 2*z.2 at work
  change (eval A D).2.2 = z.2 at cost_eq
  refine ⟨A,inj,?_⟩
  unfold cost
  simp only [initial,ruledOut,tags,card_empty,Nat.add_zero,Nat.zero_add] at work
  unfold tags at tags_bound
  omega

end CLRS.OrderStats.Extrema
