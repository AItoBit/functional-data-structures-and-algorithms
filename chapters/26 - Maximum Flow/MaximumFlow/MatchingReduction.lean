import MaximumFlow.Matching
import MaximumFlow.Network
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.Ring.Int

namespace CLRS.MaximumFlow.Matching

open scoped BigOperators

abbrev Vertex (L R : Type) := Unit ⊕ (L ⊕ (R ⊕ Unit))

def source : Vertex L R := .inl ()
def sink : Vertex L R := .inr (.inr (.inr ()))
def left (l : L) : Vertex L R := .inr (.inl l)
def right (r : R) : Vertex L R := .inr (.inr (.inl r))

/-- The layer function gives zero on every off-layer arc. -/
def layers (a : L → ℤ) (b : L → R → ℤ) (c : R → ℤ) :
    Matrix (Vertex L R) ℤ
  | .inl _, .inr (.inl l) => a l
  | .inr (.inl l), .inr (.inr (.inl r)) => b l r
  | .inr (.inr (.inl r)), .inr (.inr (.inr _)) => c r
  | _, _ => 0

def bit [DecidableEq L] [DecidableEq R] (m : Finset (L × R)) (l : L) (r : R) : ℤ :=
  if (l,r) ∈ m then 1 else 0

def capacity [DecidableEq L] [DecidableEq R] (g : Finset (L × R)) : Matrix (Vertex L R) ℤ :=
  layers (fun _ => 1) (bit g) (fun _ => 1)

section Finite
variable {L R : Type} [Fintype L] [Fintype R]

theorem net_left (a : L → ℤ) (b : L → R → ℤ) (c : R → ℤ) (l : L) :
    net (layers a b c) (left l) = (∑ r, b l r) - a l := by
  simp [net_eq_sub,Fintype.sum_sum_type,layers,left]

theorem net_right (a : L → ℤ) (b : L → R → ℤ) (c : R → ℤ) (r : R) :
    net (layers a b c) (right r) = c r - ∑ l, b l r := by
  simp [net_eq_sub,Fintype.sum_sum_type,layers,right]

theorem value_layers (a : L → ℤ) (b : L → R → ℤ) (c : R → ℤ) :
    value (layers a b c) source = ∑ l, a l := by
  simp [value,net_eq_sub,Fintype.sum_sum_type,layers,source]

variable [DecidableEq L] [DecidableEq R]

def lift (m : Finset (L × R)) : Matrix (Vertex L R) ℤ :=
  layers (fun l => ∑ r, bit m l r) (bit m) (fun r => ∑ l, bit m l r)

omit [Fintype L] in
theorem row_le_one (m : Finset (L × R)) (hm : IsMatching m) (l : L) :
    (∑ r, bit m l r) ≤ 1 := by
  by_cases h : ∃ r, (l,r) ∈ m
  · obtain ⟨r, hr⟩ := h
    rw [Finset.sum_eq_single r]
    · simp [bit, hr]
    · intro r' _ ne
      have off : (l,r') ∉ m := fun q =>
        ne (congrArg Prod.snd (hm _ q _ hr (.inl rfl)))
      simp [bit,off]
    · simp
  · push_neg at h
    simp [bit,h]

omit [Fintype R] in
theorem column_le_one (m : Finset (L × R)) (hm : IsMatching m) (r : R) :
    (∑ l, bit m l r) ≤ 1 := by
  by_cases h : ∃ l, (l,r) ∈ m
  · obtain ⟨l, hl⟩ := h
    rw [Finset.sum_eq_single l]
    · simp [bit, hl]
    · intro l' _ ne
      have off : (l',r) ∉ m := fun q =>
        ne (congrArg Prod.fst (hm _ q _ hl (.inr rfl)))
      simp [bit,off]
    · simp
  · push_neg at h
    simp [bit,h]

omit [Fintype L] [Fintype R] in
theorem bit_nonneg (m : Finset (L × R)) (l : L) (r : R) : 0 ≤ bit m l r := by
  by_cases h : (l,r) ∈ m <;> simp [bit,h]

theorem bit_mono {m g : Finset (L × R)} (sub : m ⊆ g) (l : L) (r : R) :
    bit m l r ≤ bit g l r := by
  by_cases h : (l,r) ∈ m
  · simp [bit,h,sub h]
  · simpa [bit,h] using bit_nonneg g l r


theorem lift_feasible {g m : Finset (L × R)} (sub : m ⊆ g) (hm : IsMatching m) :
    Feasible (capacity g) (lift m) source sink where
  nonneg u v := by
    rcases u with ⟨⟩ | l | r | ⟨⟩ <;> rcases v with ⟨⟩ | l | r | ⟨⟩ <;> simp only [lift,layers,le_refl]
    all_goals first | exact Finset.sum_nonneg (fun _ _ => bit_nonneg _ _ _ ) | exact bit_nonneg _ _ _
  capacity u v := by
    rcases u with ⟨⟩ | l | r | ⟨⟩ <;> rcases v with ⟨⟩ | l | r | ⟨⟩ <;> simp only [lift,capacity,layers,le_refl]
    all_goals first | exact row_le_one m hm _ | exact column_le_one m hm _ | exact bit_mono sub _ _
  conserve u hs ht := by
    rcases u with ⟨⟩ | l | r | ⟨⟩
    · exact (hs rfl).elim
    · change net (lift m) (left l) = 0
      rw [lift, net_left, sub_self]
    · change net (lift m) (right r) = 0
      rw [lift, net_right, sub_self]
    · exact (ht rfl).elim

theorem bit_total (m : Finset (L × R)) : (∑ l, ∑ r, bit m l r) = (m.card : ℤ) := by
  rw [← Fintype.sum_prod_type (fun p : L × R => bit m p.1 p.2)]
  change (∑ p : L × R, if p ∈ m then (1:ℤ) else 0) = _
  rw [← Finset.sum_filter]
  have eq : Finset.univ.filter (fun p => p ∈ m) = m := by ext x; simp
  rw [eq]
  simp

theorem lift_value (m : Finset (L × R)) : value (lift m) source = (m.card : ℤ) :=
  (value_layers _ _ _).trans (bit_total m)

def middle (f : Matrix (Vertex L R) ℤ) (l : L) (r : R) : ℤ := f (left l) (right r)

def extract (f : Matrix (Vertex L R) ℤ) : Finset (L × R) :=
  Finset.univ.filter fun p => middle f p.1 p.2 = 1

variable {g : Finset (L × R)} {f : Matrix (Vertex L R) ℤ}

private theorem layer_eta (h : Feasible (capacity g) f source sink) :
    f = layers (fun l => f source (left l)) (middle f) (fun r => f (right r) sink) := by
  funext u v
  rcases u with ⟨⟩ | l | r | ⟨⟩ <;> rcases v with ⟨⟩ | l | r | ⟨⟩ <;> try rfl
  all_goals exact h.zero_of_capacity_zero rfl

theorem row_conserve (h : Feasible (capacity g) f source sink) (l : L) :
    (∑ r, middle f l r) = f source (left l) := by
  have e := h.conserve (left l) (by simp [source,left]) (by simp [sink,left])
  conv_lhs at e => rw [layer_eta h,net_left]
  exact sub_eq_zero.mp e

theorem column_conserve (h : Feasible (capacity g) f source sink) (r : R) :
    (∑ l, middle f l r) = f (right r) sink := by
  have e := h.conserve (right r) (by simp [source,right]) (by simp [sink,right])
  conv_lhs at e => rw [layer_eta h,net_right]
  exact (sub_eq_zero.mp e).symm

theorem bit_extract (h : Feasible (capacity g) f source sink) (l : L) (r : R) :
    bit (extract f) l r = middle f l r := by
  have pos := h.nonneg (left l) (right r)
  have sup := h.capacity (left l) (right r)
  change 0 ≤ middle f l r at pos
  change middle f l r ≤ bit g l r at sup
  by_cases hg : (l,r) ∈ g
  · simp only [bit, hg, if_true] at sup
    by_cases v : middle f l r = 1
    · simp [bit, extract, v]
    · have z : middle f l r = 0 := by omega
      simp [bit,extract,z]
  · have z : middle f l r = 0 := by
      simp only [bit,hg,if_false] at sup
      omega
    simp [bit,extract,z]

private theorem at_most_one {α : Type} [Fintype α] [DecidableEq α] (w : α → ℤ)
    (pos : ∀ a, 0 ≤ w a) (bound : (∑ a, w a) ≤ 1) {x y : α}
    (hx : w x = 1) (hy : w y = 1) : x = y := by
  by_contra ne
  have e := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=w) (Finset.subset_univ ({x,y} : Finset α)) (fun a _ _ => pos a)
  have eq : (∑ a ∈ ({x,y} : Finset α), w a) = 2 := by simp [hx,hy,ne]
  rw [eq] at e
  omega

theorem extract_subset (h : Feasible (capacity g) f source sink) : extract f ⊆ g := by
  intro p hp
  obtain ⟨l,r⟩ := p
  have eq := (Finset.mem_filter.mp hp).2
  have sup := h.capacity (left l) (right r)
  change middle f l r ≤ bit g l r at sup
  by_contra hg
  simp [bit,hg,eq] at sup

theorem extract_matching (h : Feasible (capacity g) f source sink) : IsMatching (extract f) := by
  rintro ⟨l,r⟩ h₁ ⟨l',r'⟩ h₂ e
  have a : middle f l r = 1 := (Finset.mem_filter.mp h₁).2
  have b : middle f l' r' = 1 := (Finset.mem_filter.mp h₂).2
  rcases e with eq | eq
  · change l = l' at eq
    subst l'
    have limit : (∑ r, middle f l r) ≤ 1 := by
      rw [row_conserve h]
      exact h.capacity source (left l)
    have er := at_most_one (middle f l) (fun r => h.nonneg (left l) (right r)) limit a b
    subst r'
    rfl
  · change r = r' at eq
    subst r'
    have limit : (∑ l, middle f l r) ≤ 1 := by
      rw [column_conserve h]
      exact h.capacity (right r) sink
    have el := at_most_one (fun l => middle f l r) (fun l => h.nonneg (left l) (right r)) limit a b
    subst l'
    rfl

theorem reconstruct (h : Feasible (capacity g) f source sink) : lift (extract f) = f := by
  unfold lift
  have eq : bit (extract f) = middle f := funext (fun l => funext (bit_extract h l))
  rw [eq]
  simp_rw [row_conserve h, column_conserve h]
  exact (layer_eta h).symm

theorem extract_value (h : Feasible (capacity g) f source sink) :
    ((extract f).card : ℤ) = value f source := by
  rw [← lift_value, reconstruct h]

theorem max_flow_gives_matching (h : CLRS.MaximumFlow.Maximum (capacity g) f source sink) :
    Maximum g (extract f) := by
  refine ⟨extract_subset h.1, extract_matching h.1, ?_⟩
  intro m sub hm
  have optimum := h.2 (lift m) (lift_feasible sub hm)
  rw [lift_value, ← extract_value h.1] at optimum
  exact_mod_cast optimum

theorem max_matching_gives_flow {m : Finset (L × R)} (h : Maximum g m) :
    CLRS.MaximumFlow.Maximum (capacity g) (lift m) source sink := by
  refine ⟨lift_feasible h.1 h.2.1, ?_⟩
  intro f hf
  rw [← extract_value hf, lift_value]
  exact_mod_cast h.2.2 (extract f) (extract_subset hf) (extract_matching hf)

end Finite
end CLRS.MaximumFlow.Matching
