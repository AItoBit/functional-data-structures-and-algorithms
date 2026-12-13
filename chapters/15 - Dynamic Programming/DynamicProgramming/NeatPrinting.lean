import DynamicProgramming.Bellman

namespace CLRS.DynamicProgramming.NeatPrinting

open Bellman

def prefixValue (words : Array ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => prefixValue words n + words[n]?.getD 0

def prefixTable (words : Array ℕ) : ℕ → Array ℕ
  | 0 => #[0]
  | n+1 => let t := prefixTable words n; t.push (t[n]?.getD 0 + words[n]?.getD 0)

@[simp] theorem prefix_size (words : Array ℕ) (n) : (prefixTable words n).size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixTable,ih]

theorem prefix_get (words : Array ℕ) (n i : ℕ) (h : i ≤ n) :
    (prefixTable words n)[i]? = some (prefixValue words i) := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ n ih =>
    rw [prefixTable, Array.getElem?_push, prefix_size]
    by_cases hn : i = n+1
    · subst i
      rw [if_pos rfl, ih n (le_refl _)]
      rfl
    · rw [if_neg hn, ih i (by omega)]

def characters (words : Array ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => characters words start n + words[start+n]?.getD 0

theorem prefix_add (words : Array ℕ) (start count : ℕ) :
    prefixValue words (start + count) = prefixValue words start + characters words start count := by
  induction count with
  | zero => simp [characters]
  | succ n ih =>
    change prefixValue words (start+n) + words[start+n]?.getD 0 = _
    rw [ih,characters,Nat.add_assoc]

/-- Word characters plus one space per adjacent word pair. -/
def lineWidth (words : Array ℕ) (start count : ℕ) : ℕ :=
  characters words start count + (count - 1)

/-- The table evaluates a segment sum using two indexed pref reads. -/
def cachedWidth (pref : Array ℕ) (start count : ℕ) : ℕ :=
  pref[start+count]?.getD 0 - pref[start]?.getD 0 + (count - 1)

theorem cachedWidth_correct (words : Array ℕ) (start count : ℕ)
    (h : start + count ≤ words.size) :
    cachedWidth (prefixTable words words.size) start count = lineWidth words start count := by
  have hs : start ≤ words.size := by omega
  rw [cachedWidth, prefix_get words words.size _ h, prefix_get words words.size _ hs]
  simp [prefix_add,lineWidth]

def penalty (limit width : ℕ) (last : Bool) : ℤ :=
  if last then 0 else (↑(limit - width) : ℤ)^3

def candidates (pref : Array ℕ) (n limit r : ℕ) : List (Edge ℕ) :=
  if r = 0 then [.stop 0] else
    (List.range' 1 r).filterMap fun k =>
      let width := cachedWidth pref (n-r) k
      if width ≤ limit then some (.step (r-k) (penalty limit width (k == r)) k) else none

def graph (words : Array ℕ) (limit : ℕ) : Graph ℕ :=
  candidates (prefixTable words words.size) words.size limit

theorem range_member {k r : ℕ} : k ∈ List.range' 1 r ↔ 0 < k ∧ k ≤ r := by
  rw [List.mem_range'_1]
  omega

theorem graph_stop (words : Array ℕ) (limit r : ℕ) (w : ℤ) (a : Option ℕ) :
    Edge.stop w a ∈ graph words limit r ↔ r = 0 ∧ w = 0 ∧ a = none := by
  by_cases hr : r = 0
  · simp [graph,candidates,hr]
  · simp [graph,candidates,hr,List.mem_filterMap]

theorem graph_step (words : Array ℕ) (limit r j k : ℕ) (w : ℤ) :
    Edge.step j w k ∈ graph words limit r ↔
      0 < k ∧ k ≤ r ∧ cachedWidth (prefixTable words words.size) (words.size-r) k ≤ limit ∧
        j = r-k ∧ w = penalty limit (cachedWidth (prefixTable words words.size) (words.size-r) k) (k == r) := by
  by_cases hr : r = 0
  · subst r
    simp [graph,candidates]
    omega
  · rw [graph,candidates,if_neg hr,List.mem_filterMap]
    constructor
    · rintro ⟨x,hx,he⟩
      dsimp only at he
      split at he
      · rename_i h
        simp at he
        obtain ⟨rfl,rfl,rfl⟩ := he
        have hmem := range_member.mp hx
        exact ⟨hmem.1,hmem.2,h,rfl,rfl⟩
      · contradiction
    · rintro ⟨hk,kr,ok,rfl,rfl⟩
      exact ⟨k,range_member.mpr ⟨hk,kr⟩,by simp [ok]⟩

theorem graph_descending (words : Array ℕ) (limit : ℕ) : Descending (graph words limit) := by
  intro i j w a h
  obtain ⟨ha, hi, _, rfl, _⟩ := (graph_step words limit i j a w).mp h
  omega

/-- An independent layout specification, using the physical widths of its lines.
A script stores how many consecutive words to print on each line. -/
inductive Layout (words : Array ℕ) (limit : ℕ) : ℕ → Answer ℕ → Prop
  | empty : Layout words limit 0 ⟨0, []⟩
  | line {r k p} :
      0 < k → k ≤ r →
      lineWidth words (words.size-r) k ≤ limit →
      Layout words limit (r-k) p →
      Layout words limit r
        (prepend (penalty limit (lineWidth words (words.size-r) k) (k == r)) k p)

theorem plan_sound (words : Array ℕ) (limit : ℕ) {r : ℕ} {p : Answer ℕ}
    (plan : Plan (graph words limit) r p) :
    r ≤ words.size → Layout words limit r p := by
  induction plan with
  | stop h =>
    obtain ⟨rfl,rfl,rfl⟩ := (graph_stop ..).mp h
    intro _
    exact .empty
  | @step i j w k p he hp ih =>
    intro hr
    obtain ⟨hk, hkr, hf, rfl, rfl⟩ := (graph_step ..).mp he
    have eq := cachedWidth_correct words (words.size-i) k (by omega)
    rw [eq] at hf ⊢
    exact .line hk hkr hf (ih (by omega))

theorem plan_complete (words : Array ℕ) (limit : ℕ) {r : ℕ} {p : Answer ℕ}
    (layout : Layout words limit r p) :
    r ≤ words.size → Plan (graph words limit) r p := by
  induction layout with
  | empty =>
    intro _
    exact .stop ((graph_stop ..).mpr ⟨rfl,rfl,rfl⟩)
  | @line r k p hk hkr hf lp ih =>
    intro hr
    have eq := cachedWidth_correct words (words.size-r) k (by omega)
    apply Plan.step (j := r-k) (r := p)
    · apply (graph_step ..).mpr
      exact ⟨hk,hkr,eq.symm ▸ hf,rfl,by rw [eq]⟩
    · exact ih (by omega)

theorem layout_consumes (words : Array ℕ) (limit : ℕ) {r : ℕ} {p : Answer ℕ}
    (h : Layout words limit r p) : p.script.sum = r := by
  induction h with
  | empty => rfl
  | line hk hkr hf hp ih =>
    simp [prepend,ih]
    omega

def format (words : Array ℕ) (limit : ℕ) : Option (Answer ℕ) :=
  solve (graph words limit) words.size

theorem format_correct (words : Array ℕ) (limit : ℕ) :
    Best (Layout words limit words.size) (format words limit) := by
  have h := solve_best (graph words limit) (graph_descending words limit) words.size
  exact ⟨fun p hp => plan_sound words limit (h.1 p hp) (le_refl _),
    fun p hp => h.2 p (plan_complete words limit hp (le_refl _))⟩

theorem graph_width (words : Array ℕ) (limit r : ℕ) :
    (graph words limit r).length ≤ r+1 := by
  rw [graph,candidates]
  split
  · simp
  · exact (List.length_filterMap_le ..).trans (by simp)

theorem format_work (words : Array ℕ) (limit : ℕ) :
    fillCharge (graph words limit) (words.size+1) ≤ (words.size+1)*(words.size+2) := by
  apply fillCharge_le
  intro i hi
  exact (graph_width words limit i).trans (by omega)

/-- Realize the chosen line widths as a partition of the input words. -/
def render (counts : List ℕ) (words : List α) : List (List α) :=
  match counts with
  | [] => []
  | k::ks => words.take k :: render ks (words.drop k)

theorem render_spec (counts : List ℕ) (words : List α) (h : counts.sum = words.length) :
    (render counts words).flatten = words ∧ (render counts words).map List.length = counts := by
  induction counts generalizing words with
  | nil =>
    have h' : words = [] := List.length_eq_zero_iff.mp h.symm
    subst words
    simp [render]
  | cons k ks ih =>
    have hk : k ≤ words.length := by simp at h; omega
    have hr : ks.sum = (words.drop k).length := by simp at h ⊢; omega
    obtain ⟨flatten,lens⟩ := ih (words.drop k) hr
    simp [render,flatten,lens,Nat.min_eq_left hk]

theorem format_render (words : Array ℕ) (limit : ℕ) (r : Answer ℕ)
    (h : format words limit = some r) (tokens : List α) (hlen : tokens.length = words.size) :
    (render r.script tokens).flatten = tokens ∧ (render r.script tokens).map List.length = r.script :=
  render_spec r.script tokens ((layout_consumes words limit ((format_correct words limit).1 r h)).trans hlen.symm)

theorem example_cost : (format #[3,2,2,5] 6).map Answer.cost = some 28 := by decide

end CLRS.DynamicProgramming.NeatPrinting
