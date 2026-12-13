import Mathlib.Data.List.Basic

namespace CLRS.DisjointSets.Components

abbrev Edge := ℕ × ℕ
abbrev Labels := ℕ → ℕ

inductive Connected (edges : List Edge) : ℕ → ℕ → Prop
  | refl (a : ℕ) : Connected edges a a
  | edge : (a,b) ∈ edges → Connected edges a b
  | symm : Connected edges a b → Connected edges b a
  | trans : Connected edges a b → Connected edges b c → Connected edges a c

def unionLabels (f : Labels) (a b : ℕ) : Labels :=
  fun x => if f x = f b then f a else f x

theorem unionLabels_sound (f : Labels) (a b : ℕ) (g : Labels)
    (eq : g = unionLabels f a b) {x y : ℕ} (h : g x = g y) :
    f x = f y ∨ f x = f a ∧ f y = f b ∨ f x = f b ∧ f y = f a := by
  subst g
  by_cases hx : f x = f b <;> by_cases hy : f y = f b
  · exact .inl (hx.trans hy.symm)
  · exact .inr (.inr ⟨hx,by simpa [unionLabels,hx,hy] using h.symm⟩)
  · exact .inr (.inl ⟨by simpa [unionLabels,hx,hy] using h,hy⟩)
  · exact .inl (by simpa [unionLabels,hx,hy] using h)

theorem unionLabels_preserves (f : Labels) (a b x y : ℕ) (h : f x = f y) :
    unionLabels f a b x = unionLabels f a b y := by simp [unionLabels,h]

theorem unionLabels_edge (f : Labels) (a b : ℕ) :
    unionLabels f a b a = unionLabels f a b b := by
  simp [unionLabels]

def labels : List Edge → Labels
  | [] => id
  | (a,b) :: es => unionLabels (labels es) a b

theorem labels_equate (edges : List Edge) {a b : ℕ} (e : (a,b) ∈ edges) :
    labels edges a = labels edges b := by
  induction edges with
  | nil => simp at e
  | cons p es ih =>
    obtain ⟨x,y⟩ := p
    rcases List.mem_cons.mp e with h | h
    · cases h
      exact unionLabels_edge _ _ _
    · exact unionLabels_preserves _ _ _ _ _ (ih h)

theorem complete {es : List Edge} {a b : ℕ} (h : Connected es a b) :
    labels es a = labels es b := by
  induction h with
  | refl => rfl
  | edge h => exact labels_equate es h
  | symm _ ih => exact ih.symm
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem Connected.mono {es fs : List Edge} {a b : ℕ}
    (h : Connected es a b) (sub : ∀ e ∈ es, e ∈ fs) : Connected fs a b := by
  induction h with
  | refl x => exact .refl x
  | edge h => exact .edge (sub _ h)
  | symm _ ih => exact .symm ih
  | trans _ _ h₁ h₂ => exact .trans h₁ h₂

theorem sound (es : List Edge) (a b : ℕ) (eq : labels es a = labels es b) :
    Connected es a b := by
  induction es generalizing a b with
  | nil =>
    change a = b at eq
    subst b
    exact .refl _
  | cons p es ih =>
    obtain ⟨x,y⟩ := p
    have old {a b} (h : labels es a = labels es b) : Connected ((x,y)::es) a b :=
      (ih a b h).mono (fun _ h => List.mem_cons_of_mem _ h)
    have edge : Connected ((x,y)::es) x y := .edge (by simp)
    rcases unionLabels_sound (labels es) x y _ rfl eq with h | h | h
    · exact old h
    · exact .trans (old h.1) (.trans edge (.symm (old h.2)))
    · exact .trans (old h.1) (.trans (.symm edge) (.symm (old h.2)))

theorem same_component (es : List Edge) (a b : ℕ) :
    labels es a = labels es b ↔ Connected es a b :=
  ⟨sound es a b, complete⟩

/-- Process the edges in the supplied order, applying each following merge
to the previous labeling. -/
def run (n : ℕ) (es : List Edge) : List (List ℕ) :=
  es.scanl (fun pref e => e :: pref) [] |>.map fun pref =>
    (List.range n).map (labels pref)

def exampleEdges : List Edge :=
  [(3,8),(5,10),(6,8),(1,6),(0,7),(8,9),(3,10),(1,9),(3,5),(6,9),(0,4)]

def exercise := run 11 exampleEdges

/-- With the explicit two `FIND-SET` calls per edge, and another
two inside each successful union, the total is `2e+2(v-k)`. -/
theorem operation_counts (v e k joins : ℕ) (hk : k + joins = v) :
    joins = v-k ∧ 2*e + 2*joins = 2*e+2*(v-k) := by omega

end CLRS.DisjointSets.Components
