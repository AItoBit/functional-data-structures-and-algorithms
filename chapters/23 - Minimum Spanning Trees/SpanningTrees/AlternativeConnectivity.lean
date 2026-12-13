import SpanningTrees.Alternative
import Mathlib.Data.List.Induction

namespace CLRS.SpanningTrees.Problems

inductive Walk (es : List Edge) : Fin n → Fin n → Prop
  | refl (a : Fin n) : Walk es a a
  | edge (e : Edge) : e ∈ es → e.src = a.val → e.dst = b.val → Walk es a b
  | symm : Walk es a b → Walk es b a
  | trans : Walk es a b → Walk es b c → Walk es a c

def Bounded (n : ℕ) (es : List Edge) : Prop :=
  ∀ e ∈ es, e.src < n ∧ e.dst < n

theorem Walk.mono {es fs : List Edge} {a b : Fin n}
    (h : Walk es a b) (sub : ∀ e ∈ es, e ∈ fs) : Walk fs a b := by
  induction h with
  | refl a => exact .refl a
  | edge e he hu hv => exact .edge e (sub e he) hu hv
  | symm _ h => exact .symm h
  | trans _ _ h₁ h₂ => exact .trans h₁ h₂

theorem label_union (a : Array ℕ) (u v x : ℕ) (h : x < a.size) :
    label (unionLabels a u v) x = if label a x = label a v then label a u else label a x := by
  by_cases e : label a v = label a u
  · simp [unionLabels,e]
    split <;> simp_all
  · rw [unionLabels,if_neg e]
    simp [label,Array.getElem?_eq_getElem h]

theorem components_size (n : ℕ) (es : List Edge) : (components n es).size = n := by
  have preserve (a : Array ℕ) (es : List Edge) :
      (es.foldl (fun labels e => unionLabels labels e.src e.dst) a).size = a.size := by
    induction es generalizing a with
    | nil => rfl
    | cons e es ih =>
      simp only [List.foldl_cons,ih]
      dsimp only [unionLabels]
      split <;> simp
  simp [components,preserve]

theorem initial_label (u : Fin n) : label (components n []) u.val = u.val := by
  unfold components label
  simp [List.getElem?_range u.isLt]

theorem components_snoc (n : ℕ) (es : List Edge) (e : Edge) :
    components n (es ++ [e]) = unionLabels (components n es) e.src e.dst := by
  simp [components,List.foldl_append]

theorem label_equiv_relation (n : ℕ) (es : List Edge) (hb : Bounded n es)
    (u v : Fin n) :
    label (components n es) u.val = label (components n es) v.val ↔ Walk es u v := by
  induction es using List.reverseRecOn generalizing u v with
  | nil =>
    rw [initial_label,initial_label]
    constructor
    · intro h
      rw [Fin.ext h]
      exact .refl _
    · intro h
      induction h with
      | refl => rfl
      | edge _ hm _ _ => simp at hm
      | symm _ h => exact h.symm
      | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | append_singleton es e ih =>
    have bounds : Bounded n es := fun f hf => hb f (List.mem_append_left _ hf)
    let a : Fin n := ⟨e.src,(hb e (by simp)).1⟩
    let b : Fin n := ⟨e.dst,(hb e (by simp)).2⟩
    have size := components_size n es
    let f : Fin n → ℕ := fun x => label (components n es) x.val
    let g : Fin n → ℕ := fun x => if f x = f b then f a else f x
    have rewrite (x : Fin n) : label (components n (es ++ [e])) x.val = g x := by
      rw [components_snoc,label_union]
      simpa [size] using x.isLt
    rw [rewrite,rewrite]
    have oldEquiv (x y : Fin n) := ih bounds x y
    clear ih
    have old {x y : Fin n} (h : f x = f y) : Walk (es ++ [e]) x y :=
      ((oldEquiv x y).mp h).mono (fun _ hm => List.mem_append_left _ hm)
    have edge : Walk (es ++ [e]) a b := .edge e (by simp) rfl rfl
    constructor
    · intro h
      by_cases h₁ : f u = f b <;> by_cases h₂ : f v = f b
      · exact old (h₁.trans h₂.symm)
      · have hv : f a = f v := by simpa [g,h₁,h₂] using h
        exact .trans (old h₁) (.trans (.symm edge) (old hv))
      · have hu : f u = f a := by simpa [g,h₁,h₂] using h
        exact .trans (old hu) (.trans edge (.symm (old h₂)))
      · exact old (by simpa [g,h₁,h₂] using h)
    · intro h
      induction h with
      | refl => rfl
      | @edge x y edge' hmem hx hy =>
        rcases List.mem_append.mp hmem with ho | he
        · have e := (oldEquiv x y).mpr (.edge edge' ho hx hy)
          simp [g,show f x = f y from e]
        · obtain rfl := List.mem_singleton.mp he
          have xa : x = a := Fin.ext hx.symm
          have yb : y = b := Fin.ext hy.symm
          subst x
          subst y
          simp [g]
      | symm _ h => exact h.symm
      | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem connected_spec (n : ℕ) (es : List Edge) (hb : Bounded n es) :
    connected n es = true ↔ ∀ u v : Fin n, Walk es u v := by
  cases n with
  | zero =>
    simp [connected]
  | succ n =>
    simp only [connected,Nat.succ_ne_zero,if_false,List.all_eq_true,List.mem_range]
    let r : Fin (n+1) := ⟨0,Nat.zero_lt_succ n⟩
    constructor
    · intro h u v
      have aux (a : Fin (n+1)) : Walk es a r := (label_equiv_relation _ es hb a r).mp
        (beq_iff_eq.mp (h a.val a.isLt))
      exact .trans (aux u) (.symm (aux v))
    · intro h u hu
      exact beq_iff_eq.mpr ((label_equiv_relation _ es hb ⟨u,hu⟩ r).mpr (h ⟨u,hu⟩ r))

end CLRS.SpanningTrees.Problems
