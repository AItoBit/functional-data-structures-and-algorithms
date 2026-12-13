import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Basic

/-! # Hoare partition with two inward scans -/
namespace CLRS.Quick.Hoare

variable {α : Type*} [LinearOrder α]

/-- Search from the right, with an inclusive left bound. -/
def right (A : ℕ → α) (x : α) (l j : ℕ) : ℕ :=
  if j > l ∧ x < A j then right A x l (j-1) else j
termination_by j
decreasing_by omega

/-- Search from the left, with an inclusive right bound. -/
def left (A : ℕ → α) (x : α) (i r : ℕ) : ℕ :=
  if i < r ∧ A i < x then left A x (i+1) r else i
termination_by r-i
decreasing_by omega

theorem right_spec (A : ℕ → α) (x : α) (l j : ℕ) (h : l ≤ j)
    (w : ∃ k, l ≤ k ∧ k ≤ j ∧ A k ≤ x) :
    l ≤ right A x l j ∧ right A x l j ≤ j ∧ A (right A x l j) ≤ x ∧
      ∀ k, right A x l j < k → k ≤ j → x < A k := by
  rw [right]
  split
  · rename_i e
    obtain ⟨k,hl,hk,hx⟩ := w
    have ne : k ≠ j := by intro q; subst k; exact (not_lt_of_ge hx) e.2
    obtain ⟨a,b,c,d⟩ := right_spec A x l (j-1) (by omega) ⟨k,hl,by omega,hx⟩
    exact ⟨a,by omega,c,fun k h1 h2 => by
      by_cases q : k = j
      · simpa [q] using e.2
      · exact d k h1 (by omega)⟩
  · rename_i e
    obtain ⟨k,hl,hk,hx⟩ := w
    refine ⟨h,le_rfl,le_of_not_gt (fun z => ?_),fun k h1 h2 => False.elim (by omega)⟩
    have q : ¬ j > l := fun s => e ⟨s,z⟩
    have ke : k = j := by omega
    exact (not_lt_of_ge hx) (ke ▸ z)
termination_by j
decreasing_by omega

theorem left_spec (A : ℕ → α) (x : α) (i r : ℕ) (h : i ≤ r)
    (w : ∃ k, i ≤ k ∧ k ≤ r ∧ x ≤ A k) :
    i ≤ left A x i r ∧ left A x i r ≤ r ∧ x ≤ A (left A x i r) ∧
      ∀ k, i ≤ k → k < left A x i r → A k < x := by
  rw [left]
  split
  · rename_i e
    obtain ⟨k,hl,hk,hx⟩ := w
    have ne : k ≠ i := by intro q; subst k; exact (not_lt_of_ge hx) e.2
    obtain ⟨a,b,c,d⟩ := left_spec A x (i+1) r (by omega) ⟨k,by omega,hk,hx⟩
    exact ⟨by omega,b,c,fun k h1 h2 => by
      by_cases q : k = i
      · simpa [q] using e.2
      · exact d k (by omega) h2⟩
  · rename_i e
    obtain ⟨k,hl,hk,hx⟩ := w
    refine ⟨le_rfl,h,le_of_not_gt (fun z => ?_),fun k h1 h2 => False.elim (by omega)⟩
    have q : ¬ i < r := fun s => e ⟨s,z⟩
    have ke : k = i := by omega
    subst k
    exact (not_lt_of_ge hx) z
termination_by r-i
decreasing_by omega

def swap (A : ℕ → α) (i j : ℕ) : ℕ → α := fun k => A (Equiv.swap i j k)

def Permutes (p r : ℕ) (A B : ℕ → α) : Prop :=
  ∃ e : Equiv.Perm ℕ, (∀ k, B k = A (e k)) ∧ ∀ k, k < p ∨ r < k → e k = k

omit [LinearOrder α] in
theorem Permutes.trans {p r : ℕ} {A B C : ℕ → α}
    (h : Permutes p r A B) (g : Permutes p r B C) : Permutes p r A C := by
  obtain ⟨e,he,hf⟩ := h
  obtain ⟨d,hd,hg⟩ := g
  exact ⟨d.trans e,fun k => by rw [hd,he]; rfl,fun k h => by
    change e (d k) = k
    rw [hg k h,hf k h]⟩

omit [LinearOrder α] in
theorem swap_perm (A : ℕ → α) {p r i j : ℕ} (a : p ≤ i) (b : i ≤ r)
    (c : p ≤ j) (d : j ≤ r) : Permutes p r A (swap A i j) :=
  ⟨Equiv.swap i j,fun _ => rfl,fun k h =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩

/-- State at the start of a round. i and j are the first positions read by
the left and right scans, respectively. Fixed bounds enforce safe reads.
The invariant proves that neither scan needs its fallback at the bound. -/
def run (A : ℕ → α) (x : α) (p r i j : ℕ) : ℕ × (ℕ → α) :=
  let u := left A x i r
  let v := right A x p j
  if h : u < v ∧ i ≤ u ∧ v ≤ j then run (swap A u v) x p r (u+1) (v-1)
  else (v,A)
termination_by j
decreasing_by omega

def Ready (A : ℕ → α) (x : α) (p r i j : ℕ) : Prop :=
  p ≤ i ∧ i ≤ r ∧ p ≤ j ∧ j ≤ r ∧
  (∀ k, p ≤ k → k < i → A k ≤ x) ∧
  (∀ k, j < k → k ≤ r → x ≤ A k) ∧
  (∃ k, i ≤ k ∧ k ≤ r ∧ x ≤ A k) ∧
  (∃ k, p ≤ k ∧ k ≤ j ∧ A k ≤ x) ∧
  (j = r → i = p ∧ A p = x)

theorem run_spec {A : ℕ → α} {x : α} {p r i j : ℕ}
    (hpr : p < r) (h : Ready A x p r i j) :
    let (q,B) := run A x p r i j
    p ≤ q ∧ q < r ∧ Permutes p r A B ∧
      (∀ k, p ≤ k → k ≤ q → B k ≤ x) ∧
      (∀ k, q < k → k ≤ r → x ≤ B k) := by
  obtain ⟨a,b,c,d,lo,hi,wl,wr,first⟩ := h
  let u := left A x i r
  let v := right A x p j
  obtain ⟨ui,ur,ux,us⟩ := left_spec A x i r b wl
  obtain ⟨vp,vj,vx,vs⟩ := right_spec A x p j c wr
  change i ≤ u at ui
  change u ≤ r at ur
  change x ≤ A u at ux
  change (∀ k, i ≤ k → k < u → A k < x) at us
  change p ≤ v at vp
  change v ≤ j at vj
  change A v ≤ x at vx
  change (∀ k, v < k → k ≤ j → x < A k) at vs
  have lu (k : ℕ) (hk : p ≤ k) (hu : k < u) : A k ≤ x := by
    by_cases z : k < i
    · exact lo k hk z
    · exact (us k (by omega) hu).le
  have hv (k : ℕ) (hk : v < k) (hr : k ≤ r) : x ≤ A k := by
    by_cases z : k ≤ j
    · exact (vs k hk z).le
    · exact hi k (by omega) hr
  rw [run]
  change (let (q,B) := (if u < v ∧ i ≤ u ∧ v ≤ j then
    run (swap A u v) x p r (u+1) (v-1) else (v,A))
    ; p ≤ q ∧ q < r ∧ Permutes p r A B ∧
    (∀ k, p ≤ k → k ≤ q → B k ≤ x) ∧ (∀ k, q < k → k ≤ r → x ≤ B k))
  by_cases e : u < v
  · rw [if_pos ⟨e,ui,vj⟩]
    let B := swap A u v
    have ep : B u = A v := by simp [B,swap]
    have eq : B v = A u := by simp [B,swap]
    have hr : Ready B x p r (u+1) (v-1) := by
      refine ⟨by omega,by omega,by omega,by omega,?_,?_,
        ⟨v,by omega,by omega,eq ▸ ux⟩,⟨u,by omega,by omega,ep ▸ vx⟩,by omega⟩
      · intro k hk hu
        by_cases z : k = u
        · simpa only [z,ep] using vx
        · unfold B swap
          rw [Equiv.swap_apply_of_ne_of_ne z (by omega)]
          exact lu k hk (by omega)
      · intro k hk hr
        by_cases z : k = v
        · simpa only [z,eq] using ux
        · unfold B swap
          rw [Equiv.swap_apply_of_ne_of_ne (by omega) z]
          exact hv k (by omega) hr
    have t := run_spec hpr hr
    generalize hq : run B x p r (u+1) (v-1) = out at t
    change (let (q,C) := run B x p r (u+1) (v-1); _)
    rw [hq]
    obtain ⟨q,C⟩ := out
    obtain ⟨t1,t2,t3,t4,t5⟩ := t
    exact ⟨t1,t2,(swap_perm A (by omega) ur vp (by omega)).trans t3,t4,t5⟩
  · rw [if_neg (fun h => e h.1)]
    refine ⟨vp,?_,⟨Equiv.refl _,fun _ => rfl,fun _ _ => rfl⟩,?_,hv⟩
    · apply Classical.byContradiction
      intro hvr
      have jr : j = r := by omega
      obtain ⟨ip,px⟩ := first jr
      have up : u = p := by
        unfold u
        rw [ip,left,if_neg (by simp [px])]
      omega
    · intro k hk kv
      by_cases z : k = v
      · simpa only [z] using vx
      · exact lu k hk (by omega)
termination_by j
decreasing_by omega

def partition (A : ℕ → α) (p r : ℕ) := run A (A p) p r p r

theorem partition_spec (A : ℕ → α) {p r : ℕ} (h : p < r) :
    let (q,B) := partition A p r
    p ≤ q ∧ q < r ∧ Permutes p r A B ∧
      ∀ i j, p ≤ i → i ≤ q → q < j → j ≤ r → B i ≤ B j := by
  have s := run_spec (A:=A) (i:=p) (j:=r) (x:=A p) h
    ⟨le_rfl,h.le,h.le,le_rfl,by omega,by omega,
      ⟨p,le_rfl,h.le,le_rfl⟩,⟨p,le_rfl,h.le,le_rfl⟩,fun _ => ⟨rfl,rfl⟩⟩
  generalize e : partition A p r = out
  change p ≤ (partition A p r).1 ∧ (partition A p r).1 < r ∧
    Permutes p r A (partition A p r).2 ∧
    (∀ k, p ≤ k → k ≤ (partition A p r).1 → (partition A p r).2 k ≤ A p) ∧
    (∀ k, (partition A p r).1 < k → k ≤ r → A p ≤ (partition A p r).2 k) at s
  rw [e] at s
  rcases out with ⟨q,B⟩
  exact ⟨s.1,s.2.1,s.2.2.1,fun i j a b c d => (s.2.2.2.1 i a b).trans (s.2.2.2.2 j c d)⟩

end CLRS.Quick.Hoare
