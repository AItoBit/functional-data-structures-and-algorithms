import HashTables.ChainProbability
import HashTables.Chaining
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Positivity

open Finset
open scoped BigOperators

namespace CLRS.HashTables.Chaining

/-- Each attempt draws the slot and the potential index independently. -/
abbrev Attempt (m L : ℕ) := Fin m × Fin L

/-- Locations identify stored objects, even if some values are equal. -/
abbrev Location (T : Table (Fin m) α) := Σ j : Fin m, Fin (T j).length

def drawIndex {m L : ℕ} (T : Table (Fin m) α) (a : Attempt m L) :
    Option (Location T) :=
  if h : a.2.val < (T a.1).length then some ⟨a.1, ⟨a.2.val, h⟩⟩ else none

def drawValue {m L : ℕ} (T : Table (Fin m) α) (a : Attempt m L) : Option α :=
  (drawIndex T a).map fun x => (T x.1).get x.2

def accept {m L : ℕ} (T : Table (Fin m) α) : List (Attempt m L) → Option (Location T)
  | [] => none
  | a :: as => match drawIndex T a with
    | some j => some j
    | none => accept T as

def elements {m : ℕ} (T : Table (Fin m) α) : ℕ := ∑ j, (T j).length

theorem embed_map {m L : ℕ} (T : Table (Fin m) α) (hL : ∀ j, (T j).length ≤ L)
    (x : Location T) :
    drawIndex T ((x.1, ⟨x.2.val, lt_of_lt_of_le x.2.isLt (hL x.1)⟩) : Attempt m L) =
      some x := by
  obtain ⟨j, k⟩ := x
  simp [drawIndex, k.isLt]

theorem draw_injective {m L : ℕ} (T : Table (Fin m) α) {a b : Attempt m L}
    {x : Location T} (ha : drawIndex T a = some x) (hb : drawIndex T b = some x) : a = b := by
  obtain ⟨i, p⟩ := a
  obtain ⟨j, q⟩ := b
  simp only [drawIndex] at ha hb
  split at ha <;> try contradiction
  split at hb <;> try contradiction
  have E := Option.some.inj (ha.trans hb.symm)
  obtain ⟨rfl, E₂⟩ := Sigma.mk.inj_iff.mp E
  have hv := congrArg Fin.val (eq_of_heq E₂)
  exact congrArg (fun t => (i,t)) (Fin.ext hv)

theorem one_attempt_per_location {m L : ℕ} (T : Table (Fin m) α)
    (hL : ∀ j, (T j).length ≤ L) (x : Location T) :
    (univ.filter fun a : Attempt m L => drawIndex T a = some x).card = 1 := by
  let a : Attempt m L := (x.1, ⟨x.2.val, lt_of_lt_of_le x.2.isLt (hL x.1)⟩)
  have he : drawIndex T a = some x := embed_map T hL x
  have eq : (univ.filter fun a : Attempt m L => drawIndex T a = some x) = {a} := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun hb => draw_injective T hb he, fun hb => hb ▸ he⟩
  rw [eq, card_singleton]

noncomputable def acceptanceEquiv {m L : ℕ} (T : Table (Fin m) α)
    (hL : ∀ j, (T j).length ≤ L) :
    {a : Attempt m L // (drawIndex T a).isSome} ≃ Location T where
  toFun a := (drawIndex T a.val).get a.property
  invFun x := ⟨(x.1, ⟨x.2.val, lt_of_lt_of_le x.2.isLt (hL x.1)⟩), by
    rw [embed_map T hL x]
    rfl⟩
  left_inv a := by
    apply Subtype.ext
    have H := embed_map T hL ((drawIndex T a.val).get a.property)
    exact draw_injective T H (Option.some_get a.property).symm
  right_inv x := by
    apply Option.some.inj
    exact (Option.some_get _).trans (embed_map T hL x)

theorem accepted_count {m L : ℕ} (T : Table (Fin m) α)
    (hL : ∀ j, (T j).length ≤ L) :
    (univ.filter fun a : Attempt m L => (drawIndex T a).isSome).card = elements T := by
  rw [← Fintype.card_subtype, Fintype.card_congr (acceptanceEquiv T hL)]
  simp [elements, Location, Fintype.card_sigma]

/-- Unnormalised sums over every equally likely tape of the given length. -/
def tapeSum [Fintype γ] : ℕ → (List γ → ℕ) → ℕ
  | 0, f => f []
  | t+1, f => ∑ a, tapeSum t (fun tail => f (a :: tail))

theorem tapeSum_const [Fintype γ] (t c : ℕ) :
    tapeSum t (fun _ : List γ => c) = (Fintype.card γ)^t * c := by
  induction t with
  | zero => simp [tapeSum]
  | succ t ih =>
    simp [tapeSum, ih, pow_succ, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc]

def returnCount {m L : ℕ} (T : Table (Fin m) α) (x : Location T) (t : ℕ) : ℕ :=
  tapeSum t (fun tape : List (Attempt m L) => if accept T tape = some x then 1 else 0)

theorem returnCount_succ {m L : ℕ} (T : Table (Fin m) α)
    (hL : ∀ j, (T j).length ≤ L) (x : Location T) (t : ℕ) :
    returnCount (L:=L) T x (t+1) = (m*L)^t + (m*L-elements T)*returnCount (L:=L) T x t := by
  have eq (a : Attempt m L) :
      tapeSum t (fun tail => if accept T (a :: tail) = some x then 1 else 0) =
        (if drawIndex T a = some x then (m*L)^t else 0) +
        (if (drawIndex T a).isSome then 0 else returnCount (L:=L) T x t) := by
    cases h : drawIndex T a with
    | none => simp [accept, h, returnCount]
    | some y =>
      by_cases e : y = x <;> simp [accept, h, e, tapeSum_const]
  have comp : (univ.filter (fun a : Attempt m L => !(drawIndex T a).isSome)).card =
      m * L - elements T := by
    have H := Finset.filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Attempt m L)))
      (fun a => (drawIndex T a).isSome = true)
    simp only [accepted_count T hL, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at H
    have E : (univ.filter (fun a : Attempt m L => !(drawIndex T a).isSome)) =
        univ.filter (fun a : Attempt m L => ¬ (drawIndex T a).isSome = true) := by
      ext a
      cases h : (drawIndex T a).isSome <;> simp [h]
    rw [E]
    omega
  have failSum : (∑ a : Attempt m L,
      if (drawIndex T a).isSome then 0 else returnCount (L:=L) T x t) =
       (m*L-elements T)*returnCount (L:=L) T x t := by
    calc
      _ = ∑ a ∈ (univ.filter fun a : Attempt m L => !(drawIndex T a).isSome),
            returnCount (L:=L) T x t := by
        rw [sum_filter]
        apply sum_congr rfl
        intro a _
        cases h : (drawIndex T a).isSome <;> simp [h]
      _ = _ := by
        rw [sum_const, comp, nsmul_eq_mul]
        rfl
  change (∑ a : Attempt m L,
    tapeSum t (fun tail => if accept T (a :: tail) = some x then 1 else 0)) = _
  rw [Finset.sum_congr rfl (fun a _ => eq a), Finset.sum_add_distrib, failSum]
  rw [← Finset.sum_filter]
  simp [one_attempt_per_location T hL]

theorem uniform_tapes {m L : ℕ} (T : Table (Fin m) α)
    (hL : ∀ j, (T j).length ≤ L) (x y : Location T) (t : ℕ) :
    returnCount (L:=L) T x t = returnCount (L:=L) T y t := by
  induction t with
  | zero => simp [returnCount, tapeSum, accept]
  | succ t ih => rw [returnCount_succ T hL, returnCount_succ T hL, ih]

/-- Over any fixed number of independent attempts the probabilities of
returning particular locations agree. The factors are the probabilities
of rejection and of drawing a particular accepted location. -/
def locationMass (failure single : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => single + failure * locationMass failure single n

/-- Expected attempts when the sampler is truncated at a fixed budget. -/
def attemptsMean (failure : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => 1 + failure * attemptsMean failure n

theorem attemptsMean_bound {p : ℚ} (hp : 0 < p) (h1 : p ≤ 1) (t : ℕ) :
    attemptsMean (1 - p) t ≤ 1 / p := by
  induction t with
  | zero => simp [attemptsMean, le_of_lt hp]
  | succ t ih =>
    rw [attemptsMean]
    have h := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr h1)
    calc
      _ ≤ 1 + (1 - p) * (1 / p) := add_le_add_left h _
      _ = 1 / p := by field_simp [hp.ne']

theorem expected_work_bound {m L n : ℕ} (hm : 0 < m) (hL : 0 < L)
    (hn : 0 < n) (hle : n ≤ m * L) (t : ℕ) :
    attemptsMean (1 - (n : ℚ) / (m * L)) t + L ≤
      (L : ℚ) * (1 + (m : ℚ) / n) := by
  have den : (0 : ℚ) < (m : ℚ) * L := by positivity
  have nn : (0 : ℚ) < n := by positivity
  have num : (n : ℚ) ≤ (m : ℚ) * L := by exact_mod_cast hle
  have hp := div_pos nn den
  have h1 : (n : ℚ) / (m * L) ≤ 1 := (div_le_iff₀ den).mpr (by simpa using num)
  calc
    _ ≤ 1 / ((n : ℚ) / (m * L)) + L :=
      add_le_add_right (attemptsMean_bound hp h1 t) _
    _ = _ := by field_simp [nn.ne', den.ne']; ring

end CLRS.HashTables.Chaining
