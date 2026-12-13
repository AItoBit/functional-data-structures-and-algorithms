import VEB.YFast
import Mathlib.Data.List.Sort

namespace CLRS.VEB.YFast

def strictPred (keys : List ℕ) (x : ℕ) : Option ℕ :=
  (keys.filter (fun k => decide (k < x))).max?

def strictSucc (keys : List ℕ) (x : ℕ) : Option ℕ :=
  (keys.filter (fun k => decide (x < k))).min?

def samePrefix (width depth x : ℕ) (keys : List ℕ) : List ℕ :=
  keys.filter (fun k => decide (wordPrefix width depth k = wordPrefix width depth x))

theorem prefix_convex (width depth a b c : ℕ) (ab : a ≤ b) (bc : b ≤ c)
    (e : wordPrefix width depth a = wordPrefix width depth c) :
    wordPrefix width depth b = wordPrefix width depth a := by
  have l : a / (2^(width-depth)) ≤ b / (2^(width-depth)) := Nat.div_le_div_right ab
  have r : b / (2^(width-depth)) ≤ c / (2^(width-depth)) := Nat.div_le_div_right bc
  change wordPrefix width depth a ≤ wordPrefix width depth b at l
  change wordPrefix width depth b ≤ wordPrefix width depth c at r
  omega

/-- Left missing branch: the smallest key of the matching parent is
the successor, and its linked-list predecessor is the predecessor of x. -/
theorem missingLeft (width depth x lo : ℕ) (keys : List ℕ)
    (min : (samePrefix width depth x keys).min? = some lo)
    (side : ∀ k ∈ samePrefix width depth x keys, x < k) :
    strictPred keys x = strictPred keys lo ∧ strictSucc keys x = some lo := by
  obtain ⟨hl, hm⟩ := List.min?_eq_some_iff'.mp min
  have ⟨hk,he⟩ := List.mem_filter.mp hl
  have e := of_decide_eq_true he
  have lx := side lo hl
  have no : ∀ k ∈ keys, x ≤ k → k < lo → False := by
    intro k h hx hlo
    have ep := prefix_convex width depth x k lo hx hlo.le e.symm
    exact (Nat.not_lt_of_ge (hm k (List.mem_filter.mpr ⟨h,decide_eq_true ep⟩))) hlo
  constructor
  · unfold strictPred
    congr 1
    apply List.filter_congr
    intro k h
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun hk => hk.trans lx, fun hkl => by
      by_contra! h
      exact no k ‹k ∈ keys› h hkl⟩
  · apply List.min?_eq_some_iff'.mpr
    refine ⟨List.mem_filter.mpr ⟨hk,decide_eq_true lx⟩, ?_⟩
    intro k hk'
    obtain ⟨km,gt⟩ := List.mem_filter.mp hk'
    exact Nat.le_of_not_gt (fun h => no k km (of_decide_eq_true gt).le h)

/-- Right missing branch is symmetric. -/
theorem missingRight (width depth x hi : ℕ) (keys : List ℕ)
    (max : (samePrefix width depth x keys).max? = some hi)
    (side : ∀ k ∈ samePrefix width depth x keys, k < x) :
    strictPred keys x = some hi ∧ strictSucc keys x = strictSucc keys hi := by
  obtain ⟨hl, hm⟩ := List.max?_eq_some_iff'.mp max
  have ⟨hk,he⟩ := List.mem_filter.mp hl
  have e := of_decide_eq_true he
  have lx := side hi hl
  have no : ∀ k ∈ keys, hi < k → k ≤ x → False := by
    intro k h hhi hx
    have ep := (prefix_convex width depth hi k x hhi.le hx e).trans e
    exact (Nat.not_lt_of_ge (hm k (List.mem_filter.mpr ⟨h,decide_eq_true ep⟩))) hhi
  constructor
  · apply List.max?_eq_some_iff'.mpr
    refine ⟨List.mem_filter.mpr ⟨hk,decide_eq_true lx⟩, ?_⟩
    intro k hk'
    obtain ⟨km,lt⟩ := List.mem_filter.mp hk'
    exact Nat.le_of_not_gt (fun h => no k km h (of_decide_eq_true lt).le)
  · unfold strictSucc
    congr 1
    apply List.filter_congr
    intro k h
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun hk => lx.trans hk, fun hkl => by
      by_contra! h
      exact no k ‹k ∈ keys› hkl h⟩

/-- Reference version of x-fast predecessor/successor. A dictionary node
caches the extrema of its prefix set and leaves cache adjacent pointers.
The present implementation recomputes these fields from the key list. -/
def neighbors (width x : ℕ) (keys : List ℕ) : Option ℕ × Option ℕ :=
  let d := (prefixBoundary width x keys).1
  if d = 0 then (none,none)
  else if width < d then (strictPred keys x, strictSucc keys x)
  else
    let group := samePrefix width (d-1) x keys
    if wordPrefix width d x % 2 = 0 then
      match group.min? with
      | none => (none,none)
      | some k => (strictPred keys k, some k)
    else
      match group.max? with
      | none => (none,none)
      | some k => (some k, strictSucc keys k)

theorem neighbors_correct (width x : ℕ) (keys : List ℕ)
    (xb : x < 2^width) (kb : ∀ k ∈ keys, k < 2^width) :
    neighbors width x keys = (strictPred keys x, strictSucc keys x) := by
  let d := (prefixBoundary width x keys).1
  have ⟨_,bound,yes,no⟩ := prefixBoundary_spec width x keys
  change d ≤ 0+(width+1) at bound
  change ∀ i, 0 ≤ i → i < d → present width x keys i = true at yes
  change ∀ i, d ≤ i → i < 0+(width+1) → present width x keys i = false at no
  change (if d = 0 then (none,none)
    else if width < d then (strictPred keys x, strictSucc keys x)
    else if wordPrefix width d x % 2 = 0 then
      match (samePrefix width (d-1) x keys).min? with
      | none => (none,none)
      | some k => (strictPred keys k, some k)
    else
      match (samePrefix width (d-1) x keys).max? with
      | none => (none,none)
      | some k => (some k, strictSucc keys k)) = _

  by_cases z : d = 0
  · rw [if_pos z]
    have empty : keys = [] := by
      cases keys with
      | nil => rfl
      | cons k ks =>
        have p := no 0 (by omega) (by omega)
        have w : wordPrefix width 0 k = wordPrefix width 0 x := by
          simp [wordPrefix, Nat.div_eq_of_lt (kb k (by simp)), Nat.div_eq_of_lt xb]
        have := (present_spec width x (k::ks) 0 (by omega)).mpr ⟨k,by simp,w⟩
        simp_all
    simp [empty,strictPred,strictSucc]
  · rw [if_neg z]
    by_cases tx : width < d
    · rw [if_pos tx]
    · simp only [if_neg tx]
      have presentParent := yes (d-1) (Nat.zero_le _) (by omega)
      have missing := no d (Nat.le_refl _) (by omega)
      obtain ⟨k,hk,eq⟩ := (present_spec width x keys (d-1) (by omega)).mp presentParent
      have mem : k ∈ samePrefix width (d-1) x keys := List.mem_filter.mpr ⟨hk,decide_eq_true eq⟩
      have step : d-1+1 = d := by omega
      have side := missing_branch_side width x keys (d-1) (by omega) (by rwa [step])
      rw [step] at side
      by_cases even : wordPrefix width d x % 2 = 0
      · simp only [if_pos even]
        cases em : (samePrefix width (d-1) x keys).min? with
        | none =>
          have := List.min?_eq_none_iff.mp em
          simp [this] at mem
        | some lo =>
          have h := missingLeft width (d-1) x lo keys em (fun k hm => by
            obtain ⟨h,e⟩ := List.mem_filter.mp hm
            simpa [even] using side k h (of_decide_eq_true e))
          rw [h.1,h.2]
      · simp only [if_neg even]
        cases em : (samePrefix width (d-1) x keys).max? with
        | none =>
          have := List.max?_eq_none_iff.mp em
          simp [this] at mem
        | some hi =>
          have h := missingRight width (d-1) x hi keys em (fun k hm => by
            obtain ⟨h,e⟩ := List.mem_filter.mp hm
            simpa [even] using side k h (of_decide_eq_true e))
          rw [h.1,h.2]

end CLRS.VEB.YFast
