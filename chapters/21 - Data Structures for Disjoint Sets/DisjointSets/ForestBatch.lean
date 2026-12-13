import DisjointSets.ForestRank

namespace CLRS.DisjointSets.Forest

theorem Walk.path_unique {p : Fin n → Fin n} {x r q : Fin n} {xs ys : List (Fin n)}
    (a : Walk p x r xs) (b : Walk p x q ys) : xs = ys := by
  induction a generalizing q ys with
  | root e => cases b with
    | root _ => rfl
    | step ne _ => exact (ne e).elim
  | step ne _ ih =>
    cases b with
    | root e => exact (ne e).elim
    | step _ w => exact congrArg (List.cons _) (ih w)

theorem Walk.memberSuffix {p : Fin n → Fin n} {x r y : Fin n} {xs : List (Fin n)}
    (h : Walk p x r xs) (hy : y ∈ xs) :
    ∃ ys, Walk p y r ys ∧ ys.length ≤ xs.length := by
  induction h with
  | root => simp at hy
  | @step x r xs ne w ih =>
    rcases List.mem_cons.mp hy with rfl | hm
    · exact ⟨_, .step ne w, le_rfl⟩
    · obtain ⟨ys,wy,le⟩ := ih hm
      exact ⟨ys,wy,le.trans (Nat.le_succ _)⟩

theorem Walk.nodup {p : Fin n → Fin n} {x r : Fin n} {xs : List (Fin n)}
    (w : Walk p x r xs) : xs.Nodup := by
  induction w with
  | root => simp
  | @step x r xs ne walk ih =>
    refine List.nodup_cons.mpr ⟨?_,ih⟩
    intro h
    obtain ⟨ys,wy,le⟩ := walk.memberSuffix h
    have e := (Walk.step ne walk).path_unique wy
    rw [← e,List.length_cons] at le
    omega

def deep (p : Fin n → Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x => p (p x) ≠ p x

@[simp] theorem mem_deep {p : Fin n → Fin n} {x : Fin n} :
    x ∈ deep p ↔ p (p x) ≠ p x := by simp [deep]

theorem Walk.dropLast_deep {p : Fin n → Fin n} {x r y : Fin n} {xs : List (Fin n)}
    (w : Walk p x r xs) (h : y ∈ xs.dropLast) : y ∈ deep p := by
  induction w with
  | root => simp at h
  | @step x r xs ne w ih =>
    cases xs with
    | nil => simp at h
    | cons z zs =>
      change y ∈ x :: (z::zs).dropLast at h
      rcases List.mem_cons.mp h with rfl | h
      · cases w with
        | step ne' _ => exact mem_deep.mpr ne'
      · exact ih h

theorem compress_deep {s : State n} {x r : Fin n} {xs : List (Fin n)}
    (w : Walk s.parent x r xs) :
    deep (compress s r xs).parent ⊆ deep s.parent ∧
      Disjoint (deep (compress s r xs).parent) xs.toFinset := by
  have nr : r ∉ xs := fun h => w.member_not_root h w.root_eq
  have changed : ∀ y ∈ xs, y ∉ deep (compress s r xs).parent := by
    intro y hy
    simp [compress, hy,nr,w.root_eq]
  refine ⟨?_,Finset.disjoint_left.mpr ?_⟩
  · intro y h
    have ny : y ∉ xs := fun hy => changed y hy h
    have e : (compress s r xs).parent y = s.parent y := by simp [compress,ny]
    apply mem_deep.mpr
    intro hroot
    simp only [mem_deep] at h
    rw [e] at h
    have nh : s.parent y ∉ xs := fun z => w.member_not_root z hroot
    exact h (by simp [compress,nh,hroot])
  · intro y h hy
    exact changed y (by simpa using hy) h

/-- After links stop, charge nonterminal traversals to nodes whose
parents cease being internal. This needs no rank assumption. -/
theorem compress_batch_charge {s : State n} {x r : Fin n} {xs : List (Fin n)}
    (w : Walk s.parent x r xs) :
    xs.length + 1 + (deep (compress s r xs).parent).card ≤ (deep s.parent).card + 2 := by
  let touched := xs.dropLast.toFinset
  have tcard : touched.card = xs.length-1 :=
    (List.toFinset_card_of_nodup (w.nodup.sublist (List.dropLast_sublist _))).trans
      List.length_dropLast
  obtain ⟨sub,dis⟩ := compress_deep w
  have touchSub : touched ⊆ deep s.parent := by
    intro y h
    exact w.dropLast_deep (by simpa [touched] using h)
  have incl : touched ⊆ xs.toFinset := by
    intro y h
    exact List.mem_toFinset.mpr ((List.dropLast_sublist _).subset (by simpa [touched] using h))
  have ds := dis.mono_right incl
  have b := Finset.card_le_card (Finset.union_subset sub touchSub)
  rw [Finset.card_union_of_disjoint ds,tcard] at b
  omega

theorem find_batch_charge {s s' : State n} {x r : Fin n} {c : ℕ}
    (h : s.find x = some (s',r,c)) :
    c + (deep s'.parent).card ≤ (deep s.parent).card + 2 := by
  cases e : follow s.parent (s.cap+1) x with
  | none => simp [State.find,e] at h
  | some out =>
    obtain ⟨r',xs⟩ := out
    simp [State.find,e] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact compress_batch_charge (follow_sound e)

/-- Batch semantics of successful finds, allowing arbitrary intermediate
forest shapes at entry. -/
inductive Batch : State n → List (Fin n) → State n → ℕ → Prop
  | nil : Batch s [] s 0
  | cons : s.find x = some (s₁,r,c) → Batch s₁ xs s₂ k →
      Batch s (x::xs) s₂ (c+k)

theorem batch_total {s s' : State n} {xs : List (Fin n)} {c : ℕ} (h : Batch s xs s' c) :
    c + (deep s'.parent).card ≤ (deep s.parent).card + 2*xs.length := by
  induction h with
  | nil => simp
  | cons h trail ih =>
    have step := find_batch_charge h
    simp only [List.length_cons]
    omega

theorem batch_linear {s s' : State n} {xs : List (Fin n)} {c : ℕ} (h : Batch s xs s' c) :
    c ≤ n + 2*xs.length := by
  have a := batch_total h
  have b := card_finset_fin_le (deep s.parent)
  omega

end CLRS.DisjointSets.Forest
