import Linear.RadixExercises

namespace CLRS.Linear.Radix.Cards

abbrev Deck := List (List (Fin 10))

def childDeck (a : Fin 10) (xs : Deck) : Deck :=
  xs.filterMap fun w => match w with
  | [] => none
  | z::zs => if z = a then some zs else none

/-- Each pass is on exactly one pile. Empty and one-card piles need
no further sorting. -/
def shape : (d : ℕ) → Deck → Tree d
  | 0, _ => .done
  | d+1, xs =>
    if xs.length ≤ 1 then .done else .pass (fun a => shape d (childDeck a xs))

def exhaustive : ℕ → Deck
  | 0 => [[]]
  | d+1 => (List.finRange 10).flatMap fun a => (exhaustive d).map (List.cons a)

theorem exhaustive_size (d : ℕ) : (exhaustive d).length = 10^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [exhaustive,List.length_flatMap]
    simp [ih,Nat.pow_succ,Nat.mul_comm]
    omega

theorem children_exhaustive (d : ℕ) (a : Fin 10) :
    childDeck a (exhaustive (d+1)) = exhaustive d := by
  unfold childDeck
  rw [exhaustive,List.filterMap_flatMap]
  have h (z : Fin 10) :
      List.filterMap (fun w : List (Fin 10) => match w with
        | [] => none
        | y::ys => if y = a then some ys else none)
        ((exhaustive d).map (List.cons z)) = if z = a then exhaustive d else [] := by
    rw [List.filterMap_map]
    by_cases q : z = a
    · simp [q,Function.comp_def]
    · simp [q,Function.comp_def]
  simp_rw [h]
  have D (f : List (Fin 10)) (h : f.Nodup) :
      f.flatMap (fun z => if z = a then exhaustive d else []) =
        if a ∈ f then exhaustive d else [] := by
    induction f with
    | nil => simp
    | cons z zs it =>
      obtain ⟨nm,nd⟩ := List.nodup_cons.mp h
      by_cases q : z = a
      · subst z
        simp [nm,it nd]
      · simp [q,Ne.symm q,it nd]
  rw [D _ (List.nodup_finRange _),if_pos (List.mem_finRange _)]

theorem exhaustive_shape (d : ℕ) : shape d (exhaustive d) = full d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [shape,exhaustive_size]
    have h : ¬10^(d+1) ≤ 1 := by rw [Nat.pow_succ]; have := Nat.pow_pos (by decide : 0 < 10) (n:=d); omega
    rw [if_neg h,full]
    simp_rw [children_exhaustive,ih]

theorem exact_worst_schedule (d : ℕ) :
    9 * passes (shape d (exhaustive d)) + 1 = 10^d ∧
    piles (shape d (exhaustive d)) = 9*d+1 ∧ leaves (shape d (exhaustive d)) = 10^d ∧
    ∀ xs : Deck, passes (shape d xs) ≤ passes (shape d (exhaustive d)) := by
  rw [exhaustive_shape]
  exact ⟨passes_formula d,piles_full d,leaves_full d,fun _ => worst_passes _⟩

end CLRS.Linear.Radix.Cards
