import RedBlack.ExamplesProperties
import RedBlack.InsertionExercises
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

namespace CLRS.RedBlack

def forgetKeys : Tree α → Tree Unit
  | .empty => .empty
  | .node c l _ r => .node c (forgetKeys l) () (forgetKeys r)

@[simp] theorem forget_color (t : Tree α) : color (forgetKeys t) = color t := by cases t <;> rfl
@[simp] theorem forget_size (t : Tree α) : size (forgetKeys t) = size t := by
  induction t with
  | empty => rfl
  | node c l x r il ir => simp [forgetKeys, size, il, ir]
@[simp] theorem forget_red (t : Tree α) : redCount (forgetKeys t) = redCount t := by
  induction t with
  | empty => rfl
  | node c l x r il ir => simp [forgetKeys, redCount, il, ir]
@[simp] theorem forget_black (t : Tree α) : blackCount (forgetKeys t) = blackCount t := by
  induction t with
  | empty => rfl
  | node c l x r il ir => simp [forgetKeys, blackCount, il, ir]

theorem forget_balanced {t : Tree α} {k : ℕ} (h : Balanced t k) : Balanced (forgetKeys t) k := by
  induction h with
  | empty => exact .empty
  | red _ _ lc rc il ir => exact .red il ir (by simpa using lc) (by simpa using rc)
  | black _ _ il ir => exact .black il ir

theorem red_black_total (t : Tree α) : redCount t + blackCount t = size t := by
  induction t with
  | empty => rfl
  | node c l x r il ir => cases c <;> simp [size, redCount, blackCount] <;> omega

/-- All colored shapes whose heights are at most the supplied bound. -/
def shapes : ℕ → List (Tree Unit)
  | 0 => [.empty]
  | k+1 =>
    let sub := shapes k
    .empty :: sub.flatMap (fun l => sub.flatMap (fun r => [.node .black l () r, .node .red l () r]))

theorem shapes_complete (k : ℕ) (t : Tree Unit) (h : height t ≤ k) : t ∈ shapes k := by
  induction k generalizing t with
  | zero =>
    cases t with
    | empty => simp [shapes]
    | node c l x r => simp [height] at h
  | succ k ih =>
    cases t with
    | empty => simp [shapes]
    | node c l x r =>
      cases x
      have m : max (height l) (height r) ≤ k := by simpa [height] using h
      rw [shapes]
      apply List.mem_cons_of_mem
      refine List.mem_flatMap.mpr ⟨l, ih l ((le_max_left ..).trans m), ?_⟩
      refine List.mem_flatMap.mpr ⟨r, ih r ((le_max_right ..).trans m), ?_⟩
      cases c <;> simp

theorem height_le_size (t : Tree α) : height t ≤ size t := by
  induction t with
  | empty => rfl
  | node c l x r il ir => simp only [height, size]; omega

def Admissible (n : ℕ) (t : Tree Unit) :=
  size t = n ∧ color t = .black ∧ ∃ k, Balanced t k

noncomputable def viable (n : ℕ) : Finset (Tree Unit) := by
  classical
  exact (shapes n).toFinset.filter (Admissible n)

theorem mem_viable {n : ℕ} {t : Tree Unit} : t ∈ viable n ↔ Admissible n t := by
  classical
  simp only [viable, Finset.mem_filter, List.mem_toFinset, and_iff_right_iff_imp]
  intro h
  exact shapes_complete n t ((height_le_size t).trans h.1.le)

theorem build_balanced (xs : List ℕ) : ∃ k, Balanced (Insertion.build xs) k := by
  have aux (t : Tree ℕ) (xs : List ℕ) (h : ∃ k, Balanced t k) :
      ∃ k, Balanced (xs.foldl (fun t x => Insertion.insert x t) t) k := by
    induction xs generalizing t with
    | nil => exact h
    | cons x xs ih =>
      obtain ⟨k,h⟩ := h
      exact ih _ (Insertion.insert_balanced x h)
  exact aux .empty xs ⟨0,.empty⟩

theorem viable_nonempty (n : ℕ) : (viable n).Nonempty := by
  let xs := List.replicate n (0 : ℕ)
  let t := Insertion.build xs
  obtain ⟨k,h⟩ := build_balanced xs
  have hc : color t = .black := by
    have aux (ys : List ℕ) (q : Tree ℕ) (b : color q = .black) :
        color (ys.foldl (fun t x => Insertion.insert x t) q) = .black := by
      induction ys generalizing q with
      | nil => exact b
      | cons y ys ih => exact ih _ (Insertion.paint _)
    exact aux xs .empty rfl
  refine ⟨forgetKeys t, mem_viable.mpr ⟨?_, by simpa using hc, k, forget_balanced h⟩⟩
  simp [t, xs, Insertion.build_size]

/-- At each size, choose the shapes with least and greatest red counts,
then label their inorder positions. For fixed size, these also minimize
and maximize the red-to-black ratio (cross multiplication). -/
theorem fixed_size_extremizers (n : ℕ) :
    ∃ a b : Tree ℕ, size a = n ∧ size b = n ∧ Valid a ∧ Valid b ∧
      ∀ t : Tree ℕ, size t = n → Valid t →
        redCount a * blackCount t ≤ redCount t * blackCount a ∧
        redCount t * blackCount b ≤ redCount b * blackCount t := by
  classical
  obtain ⟨u, hu, lo⟩ := Finset.exists_min_image (viable n) redCount (viable_nonempty n)
  obtain ⟨v, hv, hi⟩ := Finset.exists_max_image (viable n) redCount (viable_nonempty n)
  obtain ⟨us, uc, uk, ub⟩ := mem_viable.mp hu
  obtain ⟨vs, vc, vk, vb⟩ := mem_viable.mp hv
  refine ⟨label 1 u, label 1 v, by simpa using us, by simpa using vs,
    label_valid ub uc _, label_valid vb vc _, fun t ts tv => ?_⟩
  obtain ⟨tc, tk, tb⟩ := tv.2
  have ht : forgetKeys t ∈ viable n :=
    mem_viable.mpr ⟨by simpa using ts, by simpa using tc, tk, forget_balanced tb⟩
  have l := lo _ ht
  have r := hi _ ht
  simp only [forget_red] at l r
  have ut := red_black_total u
  have vt := red_black_total v
  have tt := red_black_total t
  rw [us] at ut
  rw [vs] at vt
  rw [ts] at tt
  simp only [label_red, label_black]
  constructor <;> nlinarith [Nat.mul_le_mul_right n l, Nat.mul_le_mul_right n r]

end CLRS.RedBlack
