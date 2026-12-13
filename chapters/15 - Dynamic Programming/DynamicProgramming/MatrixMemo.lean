import DynamicProgramming.MatrixChain
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

namespace CLRS.DynamicProgramming.MatrixMemo

open IntervalDP

abbrev Cache := Array (Option Cell)

/-- The memo table is a flat, preallocated array with one row per width. -/
def address (n i w : ℕ) := w * (n+1) + i

def lookup (n i w : ℕ) (T : Cache) : Option Cell := T[address n i w]?.join

def store (n i w : ℕ) (v : Cell) (T : Cache) :=
  T.setIfInBounds (address n i w) (some v)

theorem address_bound {n i w : ℕ} (h : i+w ≤ n) :
    address n i w < (n+1)*(n+1) := by
  unfold address
  have hh : w*(n+1) ≤ n*(n+1) := Nat.mul_le_mul_right _ (by omega)
  nlinarith

theorem address_inj {n i j w v : ℕ} (hi : i+w ≤ n) (hj : j+v ≤ n)
    (e : address n i w = address n j v) : i = j ∧ w = v := by
  unfold address at e
  have a : ∀ a b x y : ℕ, x < y → a ≤ n → x*(n+1)+a < y*(n+1)+b := by
    intro a b x y hx ha
    have := Nat.mul_le_mul_right (n+1) (show x+1 ≤ y by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have ww : w=v := by
    rcases lt_trichotomy w v with h | h | h
    · exact (ne_of_lt (a i j w v h (by omega)) e).elim
    · exact h
    · exact (ne_of_lt (a j i v w h (by omega)) e.symm).elim
  subst v
  exact ⟨by omega,rfl⟩

def Sound (large : Bool) (p : Penalty) (n : ℕ) (T : Cache) :=
  T.size = (n+1)*(n+1) ∧ ∀ i w c, 0 < w → i+w ≤ n → lookup n i w T = some c →
    Optimal large p i w c

theorem empty_sound (large : Bool) (p : Penalty) (n : ℕ) :
    Sound large p n (Array.replicate ((n+1)*(n+1)) none) := by
  refine ⟨by simp, ?_⟩
  intro i w c hw he
  unfold lookup
  rw [Array.getElem?_replicate, if_pos (address_bound he)]
  simp

theorem store_sound (large : Bool) (p : Penalty) (n i w : ℕ) (c : Cell) (T : Cache)
    (h : Sound large p n T) (hi : i+w ≤ n) (hc : Optimal large p i w c) :
    Sound large p n (store n i w c T) := by
  refine ⟨by simp [store,h.1], ?_⟩
  intro j u c' hu hj s
  unfold lookup store at s
  by_cases e : address n i w = address n j u
  · obtain ⟨rfl,rfl⟩ := address_inj hi hj e
    have b : address n i w < T.size := h.1.symm ▸ address_bound hi
    rw [Array.getElem?_setIfInBounds_self_of_lt b] at s
    cases s
    exact hc
  · rw [Array.getElem?_setIfInBounds_ne e] at s
    exact h.2 j u c' hu hj s

def combined (p : Penalty) (i w k : ℕ) (l r : Cell) : Cell :=
  ⟨l.value+r.value+p i k w, .split k l.plan r.plan⟩

def Qualified (large : Bool) (p : Penalty) (i w : ℕ) (k : Fin (w-1)) (c : Cell) :=
  ∃ l r, Optimal large p i (k+1) l ∧
    Optimal large p (i+k+1) (w-(k+1)) r ∧ c = combined p i w (k+1) l r

private theorem Forall₂.exists_left {α β : Type*} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (x : α) (hx : x ∈ xs) :
    ∃ y ∈ ys, R x y := by
  induction h with
  | nil => simp at hx
  | cons rel tl ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_,List.mem_cons_self,rel⟩
    · obtain ⟨y,hy,r⟩ := ih hx
      exact ⟨y,List.mem_cons_of_mem _ hy,r⟩

private theorem Forall₂.exists_right {α β : Type*} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (y : β) (hy : y ∈ ys) :
    ∃ x ∈ xs, R x y := by
  induction h with
  | nil => simp at hy
  | cons rel tl ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_,List.mem_cons_self,rel⟩
    · obtain ⟨x,hx,r⟩ := ih hy
      exact ⟨x,List.mem_cons_of_mem _ hx,r⟩

theorem finish_optimal (large : Bool) (p : Penalty) (i w : ℕ) (hw : 1 < w)
    (cs : List Cell) (hs : List.Forall₂ (Qualified large p i w) (List.finRange (w-1)) cs) :
    Optimal large p i w ((best large cs).getD base) := by
  let k₀ : Fin (w-1) := ⟨0,by omega⟩
  obtain ⟨a,ma,_⟩ := Forall₂.exists_left hs k₀ (by simp)
  have nonempty : cs ≠ [] := fun e => by simp [e] at ma
  obtain ⟨b,hb⟩ := best_some large cs nonempty
  have opt := best_spec large cs b hb
  obtain ⟨k,_,l,r,hl,hr,defb⟩ := Forall₂.exists_right hs b opt.1
  have kl : (k : ℕ)+1 < w := by have := k.isLt; omega
  rw [hb]
  refine ⟨?_,?_,?_⟩
  · rw [defb]
    exact ⟨by omega,kl,hl.1,by simpa [Nat.add_assoc] using hr.1⟩
  · rw [defb]
    simp only [Option.getD_some, combined, cost, hl.2.1, hr.2.1, Nat.add_assoc]
  · intro q hq
    cases q with
    | leaf => exact False.elim (by simp only [Shape] at hq; omega)
    | split d x y =>
      obtain ⟨hd,hlt,hx,hy⟩ := hq
      let z : Fin (w-1) := ⟨d-1,by omega⟩
      obtain ⟨c,mc,l,r,ol,or,ec⟩ := Forall₂.exists_left hs z (by simp)
      have ez : (z : ℕ)+1 = d := by dsimp [z]; omega
      have lh := ol.2.2 x (by rw [ez]; exact hx)
      have rh := or.2.2 y (by rw [ez]; exact hy)
      have d' := direction_combine large (p i (z+1) w) lh rh
      have a : Direction large c.value (cost p i w (.split d x y)) := by
        simpa [ec,combined,cost,Nat.add_assoc,ez] using d'
      exact direction_trans large (opt.2 c mc) a

/-- Top-down evaluation with genuine cache hits. On a miss, solve smaller
intervals first, accumulate candidate cells, and store the chosen cell once. -/
def run (large : Bool) (p : Penalty) (n i w : ℕ) (T : Cache) : Cell × Cache :=
  match lookup n i w T with
  | some c => (c,T)
  | none =>
    if w ≤ 1 then (base,store n i w base T)
    else
      let (cs,U) := (List.finRange (w-1)).foldr (fun (k : Fin (w-1)) a =>
        let l := run large p n i (k+1) a.2
        let r := run large p n (i+k+1) (w-(k+1)) l.2
        (combined p i w (k+1) l.1 r.1 :: a.1,r.2)) ([],T)
      let chosen := (best large cs).getD base
      (chosen,store n i w chosen U)
termination_by w
decreasing_by all_goals have := k.isLt; omega

theorem run_spec (large : Bool) (p : Penalty) (n i w : ℕ) (T : Cache)
    (hw : 0 < w) (hi : i+w ≤ n) (h : Sound large p n T) :
    Optimal large p i w (run large p n i w T).1 ∧ Sound large p n (run large p n i w T).2 := by
  induction w using Nat.strong_induction_on generalizing i T with
  | h w ih =>
    rw [run]
    cases e : lookup n i w T with
    | some c => exact ⟨h.2 i w c hw hi e,h⟩
    | none =>
      dsimp only
      split
      · have ew : w = 1 := by omega
        subst w
        have b : Optimal large p i 1 base := by
          refine ⟨rfl,rfl,?_⟩
          intro q hq
          cases q with
          | leaf => exact direction_refl ..
          | split k l r => simp only [Shape] at hq; omega
        exact ⟨b,store_sound large p n i 1 base T h hi b⟩
      · rename_i big
        let step (k : Fin (w-1)) (a : List Cell × Cache) : List Cell × Cache :=
          let l := run large p n i (k+1) a.2
          let r := run large p n (i+k+1) (w-(k+1)) l.2
          (combined p i w (k+1) l.1 r.1 :: a.1,r.2)
        have fold (ks : List (Fin (w-1))) :
            List.Forall₂ (Qualified large p i w) ks (ks.foldr step ([],T)).1 ∧
              Sound large p n (ks.foldr step ([],T)).2 := by
          induction ks with
          | nil => exact ⟨.nil,h⟩
          | cons k ks prev =>
            let tail := ks.foldr step ([],T)
            let l := run large p n i (k+1) tail.2
            let r := run large p n (i+k+1) (w-(k+1)) l.2
            have kk : (k : ℕ)+1 < w := by have := k.isLt; omega
            obtain ⟨hl,sl⟩ := ih ((k : ℕ)+1) kk i tail.2 (by omega) (by omega) prev.2
            obtain ⟨hr,sr⟩ := ih (w-((k : ℕ)+1)) (by omega) (i+k+1) l.2 (by omega) (by omega) sl
            exact ⟨.cons ⟨l.1,r.1,hl,hr,rfl⟩ prev.1,sr⟩
        let out := (List.finRange (w-1)).foldr step ([],T)
        let chosen := (best large out.1).getD base
        have f := fold (List.finRange (w-1))
        have opt := finish_optimal large p i w (by omega) out.1 f.1
        exact ⟨opt, store_sound large p n i w chosen out.2 f.2 hi opt⟩

def optimize (p : ℕ → ℕ) (n : ℕ) :=
  (run false (MatrixChain.penalty p) n 0 n (Array.replicate ((n+1)*(n+1)) none)).1

theorem optimize_spec (p : ℕ → ℕ) (n : ℕ) (hn : 0 < n) :
    Optimal false (MatrixChain.penalty p) 0 n (optimize p n) :=
  (run_spec false _ n 0 n _ hn (by omega) (empty_sound false _ n)).1

theorem optimize_value_eq (p : ℕ → ℕ) (n : ℕ) (hn : 0 < n) :
    (optimize p n).value = (MatrixChain.order p n).value := by
  have a := optimize_spec p n hn
  have b := MatrixChain.optimum p n hn
  have le : (optimize p n).value ≤ cost (MatrixChain.penalty p) 0 n (MatrixChain.order p n).plan :=
    a.2.2 _ b.1
  have ge := b.2.2 _ a.1
  exact le_antisymm (b.2.1.symm ▸ le) (a.2.1.symm ▸ ge)

theorem exercise_answer :
    (optimize (MatrixChain.dimensions [5,10,3,12,5,50,6]) 6).value = 2010 := by
  rw [optimize_value_eq _ _ (by decide)]
  exact MatrixChain.exercise_answer.1

end CLRS.DynamicProgramming.MatrixMemo
