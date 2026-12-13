import FibHeap.BinomialHeap

/-! Selection and extraction for binomial heaps. -/
namespace CLRS.FibHeap.Binomial

inductive Ordered [LE α] : Tree α → Prop
  | node : (∀ t ∈ ts, Ordered t) → (∀ t ∈ ts, k ≤ t.key) → Ordered (.node k ts)

theorem ordered_root [Preorder α] {t : Tree α} (ord : Ordered t) :
    ∀ x ∈ keys t, t.key ≤ x := by
  induction ord with
  | @node ts k sub all ih =>
    intro x h
    change x ∈ k :: keys.gather ts at h
    rcases List.mem_cons.mp h with rfl | h
    · exact le_rfl
    · rw [gather_eq] at h
      obtain ⟨xs,hs,h⟩ := List.mem_flatten.mp h
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hs
      exact (all z hz).trans (ih z hz x h)

theorem ordered_linkLeft [Preorder α] {a b : Tree α} (oa : Ordered a) (ob : Ordered b)
    (key_le : a.key ≤ b.key) : Ordered (linkLeft a b) := by
  cases oa with
  | @node ts k sub all =>
    apply Ordered.node
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ob
      · exact sub t ht
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact key_le
      · exact all t ht

theorem ordered_link [LinearOrder α] {a b : Tree α} (oa : Ordered a) (ob : Ordered b) :
    Ordered (link a b) := by
  unfold link
  split
  · exact ordered_linkLeft oa ob (by assumption)
  · exact ordered_linkLeft ob oa (le_of_not_ge (by assumption))

def HeapOrdered [LE α] : Digits α → Prop
  | [] => True
  | s::ss => (∀ t, s = some t → Ordered t) ∧ HeapOrdered ss

def rootKeys : Digits α → List α
  | [] => []
  | none::ss => rootKeys ss
  | (some t)::ss => t.key :: rootKeys ss

theorem minimum_from_roots [Preorder α] (d : Digits α) (h : HeapOrdered d)
    (bound : ∀ x ∈ rootKeys d, k ≤ x) :
    ∀ x ∈ contents d, k ≤ x := by
  induction d with
  | nil => simp [contents]
  | cons s ss ih =>
    cases s with
    | none => exact ih h.2 bound
    | some t =>
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact (bound _ (by simp [rootKeys])).trans (ordered_root (h.1 _ rfl) _ hx)
      · exact ih h.2 (fun z hz => bound z (by simp [rootKeys,hz])) x hx

/-- Select the minimum root by one right-to-left scan. Leave a vacant
rank slot in its place. Ties are resolved by the lower rank. -/
def popRoot [LinearOrder α] : Digits α → Option (Tree α) × Digits α
  | [] => (none,[])
  | none::ss => let (best,rest) := popRoot ss; (best,none::rest)
  | some t::ss =>
    match popRoot ss with
    | (none,_) => (some t,none::ss)
    | (some u,rest) =>
      if t.key ≤ u.key then (some t,none::ss)
      else (some u,some t::rest)

structure RootSpec [LE α] (i : ℕ) (s : Digits α) (r : Option (Tree α) × Digits α) : Prop where
  shape : Good i r.2
  selected :
    match r.1 with
    | none => contents s = [] ∧ rootKeys s = []
    | some t => (∃ j, Rank j t) ∧
        (keys t ++ contents r.2).Perm (contents s) ∧
        t.key ∈ rootKeys s ∧ ∀ x ∈ rootKeys s, t.key ≤ x

theorem pop_spec [LinearOrder α] (d : Digits α) (i : ℕ) (shape : Good i d) :
    RootSpec i d (popRoot d) := by
  induction d generalizing i with
  | nil => exact ⟨trivial,rfl,rfl⟩
  | cons s ss ih =>
    have tip := ih (i+1) shape.2
    cases pair : popRoot ss with
    | mk r rest =>
      rw [pair] at tip
      obtain ⟨ok,spec⟩ := tip
      cases s with
      | none =>
        refine ⟨by simpa [popRoot,pair,Good] using ok,?_⟩
        cases r <;> simpa [popRoot,pair,contents,slotKeys,rootKeys] using spec
      | some t =>
        have tr : Rank i t := shape.1 _ rfl
        cases r with
        | none =>
          refine ⟨by simpa [popRoot,pair,Good] using shape.2,?_⟩
          change contents ss = [] ∧ rootKeys ss = [] at spec
          simp [popRoot,pair,contents,slotKeys,rootKeys,spec.2]
          exact ⟨i,tr⟩
        | some u =>
          change (∃ j, Rank j u) ∧ (keys u ++ contents rest).Perm (contents ss) ∧
            u.key ∈ rootKeys ss ∧ (∀ x ∈ rootKeys ss, u.key ≤ x) at spec
          by_cases cmp : t.key ≤ u.key
          · refine ⟨by simpa [popRoot,pair,cmp,Good] using shape.2,?_⟩
            simp only [popRoot,pair,cmp,if_true,Prod.fst,Prod.snd,contents,slotKeys,List.nil_append,rootKeys]
            exact ⟨⟨i,tr⟩,List.Perm.refl _,List.mem_cons_self,
              fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ le_rfl)
                (fun hx => cmp.trans (spec.2.2.2 x hx))⟩
          · refine ⟨?_,?_⟩
            · simp only [popRoot,pair,cmp,if_false,Good]
              exact ⟨shape.1,ok⟩
            · simp only [popRoot,pair,cmp,if_false,Prod.fst,Prod.snd,contents,slotKeys,rootKeys]
              refine ⟨spec.1,?_,List.mem_cons_of_mem _ spec.2.2.1,?_⟩
              · have q := (List.perm_append_comm (l₁:=keys u) (l₂:=keys t)).append_right (contents rest)
                rw [List.append_assoc, List.append_assoc] at q
                exact q.trans (spec.2.1.append_left (keys t))
              · intro x hx
                exact (List.mem_cons.mp hx).elim (fun h => h ▸ le_of_not_ge cmp) (spec.2.2.2 _)

def minimum [LinearOrder α] (d : Digits α) : Option α := (popRoot d).1.map Tree.key

theorem minimum_correct [LinearOrder α] {d : Digits α} (hd : Good 0 d)
    (ord : HeapOrdered d) : match minimum d with
    | none => contents d = []
    | some k => k ∈ contents d ∧ ∀ x ∈ contents d, k ≤ x := by
  have sp := (pop_spec d 0 hd).selected
  cases h : (popRoot d).1 with
  | none => simpa [minimum,h] using (show contents d = [] ∧ rootKeys d = [] from by simpa [h] using sp).1
  | some t =>
    rw [h] at sp
    obtain ⟨_,perm,_,bound⟩ := sp
    simp only [minimum,h,Option.map_some]
    constructor
    · apply perm.mem_iff.mp
      apply List.mem_append_left
      cases t
      simp [keys,Tree.key]
    · exact minimum_from_roots d ord bound

def childDigits (t : Tree α) : Digits α :=
  t.children.reverse.map some

private theorem good_by_ranks (cs : List (Tree α)) (i : ℕ)
    (ranks : cs.map Tree.degree = List.range' i cs.length)
    (ht : ∀ t ∈ cs, Rank t.degree t) : Good i (cs.map some) := by
  induction cs generalizing i with
  | nil => trivial
  | cons t ts ih =>
    simp only [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at ranks
    refine ⟨(good_some i t).2 ?_, ih (i+1) ranks.2 ?_⟩
    · simpa [ranks.1] using ht t (by simp)
    · intro u hm
      exact ht u (by simp [hm])

theorem children_good {t : Tree α} {i : ℕ} (ht : Rank i t) : Good 0 (childDigits t) := by
  apply good_by_ranks
  · have rankList := (rank_children ht).1
    rw [List.map_reverse, rankList,List.reverse_reverse]
    have len : t.children.length = i := rank_degree ht
    simp [len,List.range_eq_range']
  · simpa using (rank_children ht).2

private theorem option_contents (ts : List (Tree α)) :
    contents (ts.map some) = keys.gather ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [contents,slotKeys,keys.gather,ih]

theorem children_contents (t : Tree α) :
    (t.key :: contents (childDigits t)).Perm (keys t) := by
  cases t with
  | node k ts =>
    change (k :: contents (ts.reverse.map some)).Perm (k :: keys.gather ts)
    rw [option_contents, gather_eq, gather_eq, List.map_reverse]
    apply List.Perm.cons
    exact List.Perm.flatten (List.reverse_perm _)

def extract [LinearOrder α] (d : Digits α) : Option α × Digits α :=
  match popRoot d with
  | (none,d') => (none,d')
  | (some t,d') => (some t.key,merge d' (childDigits t))

theorem extract_correct [LinearOrder α] {d : Digits α} (hd : Good 0 d)
    (ord : HeapOrdered d) :
    Good 0 (extract d).2 ∧
      match (extract d).1 with
      | none => contents d = []
      | some k => (k :: contents (extract d).2).Perm (contents d) ∧
          ∀ x ∈ contents d, k ≤ x := by
  have p := pop_spec d 0 hd
  cases eq : popRoot d with
  | mk s rest =>
    rw [eq] at p
    have r := p.shape
    have sp := p.selected
    cases s with
    | none => exact ⟨by simpa [extract,eq] using r, by simpa [extract,eq] using sp.1⟩
    | some t =>
      obtain ⟨⟨i,hr⟩,perm,_,bound⟩ := sp
      simp only [extract,eq,Prod.fst,Prod.snd]
      refine ⟨merge_good r (children_good hr),?_, minimum_from_roots d ord bound⟩
      have h := (merge_contents rest (childDigits t)).trans List.perm_append_comm
      have h' := (children_contents t).append_right (contents rest)
      exact ((h.cons t.key).trans (by simpa only [List.cons_append] using h')).trans perm



def SlotOrdered [LE α] (s : Option (Tree α)) : Prop :=
  ∀ t, s = some t → Ordered t

private theorem slot_none [LE α] : SlotOrdered (none : Option (Tree α)) := by
  intro t h
  contradiction

private theorem slot_some [LE α] (t : Tree α) : SlotOrdered (some t) ↔ Ordered t := by
  simp [SlotOrdered]

private theorem tick_ordered [LinearOrder α] {c a b : Option (Tree α)}
    (hc : SlotOrdered c) (ha : SlotOrdered a) (hb : SlotOrdered b) :
    SlotOrdered (tick c a b).1 ∧ SlotOrdered (tick c a b).2 := by
  cases c <;> cases a <;> cases b <;> simp [tick,slot_none,slot_some] at *
  all_goals first
    | assumption
    | exact ordered_link (by assumption) (by assumption)
    | exact ⟨by assumption, ordered_link (by assumption) (by assumption)⟩

theorem add_ordered [LinearOrder α] (a b : Digits α) (c : Option (Tree α))
    (ha : HeapOrdered a) (hb : HeapOrdered b) (hc : SlotOrdered c) :
    HeapOrdered (add c a b) := by
  match a,b with
  | [],[] =>
    cases c with
    | none => simp [add,HeapOrdered]
    | some t => simpa [add,HeapOrdered,SlotOrdered] using hc
  | x::xs,[] =>
    have h := tick_ordered hc (show SlotOrdered x from ha.1) slot_none
    rw [add]
    exact ⟨h.1,add_ordered xs [] _ ha.2 trivial h.2⟩
  | [],y::ys =>
    have h := tick_ordered hc slot_none (show SlotOrdered y from hb.1)
    rw [add]
    exact ⟨h.1,add_ordered [] ys _ trivial hb.2 h.2⟩
  | x::xs,y::ys =>
    have h := tick_ordered hc (show SlotOrdered x from ha.1) (show SlotOrdered y from hb.1)
    rw [add]
    exact ⟨h.1,add_ordered xs ys _ ha.2 hb.2 h.2⟩
termination_by a.length+b.length

theorem merge_ordered [LinearOrder α] {a b : Digits α} (ha : HeapOrdered a)
    (hb : HeapOrdered b) : HeapOrdered (merge a b) :=
  add_ordered a b none ha hb slot_none

theorem insert_ordered [LinearOrder α] (x : α) {d : Digits α} (h : HeapOrdered d) :
    HeapOrdered (insert x d) := by
  apply merge_ordered _ h
  refine ⟨(slot_some _).2 (.node ?_ ?_),trivial⟩ <;> simp

theorem pop_ordered [LinearOrder α] (d : Digits α) (h : HeapOrdered d) :
    SlotOrdered (popRoot d).1 ∧ HeapOrdered (popRoot d).2 := by
  induction d with
  | nil => exact ⟨slot_none,trivial⟩
  | cons s ss ih =>
    have ih := ih h.2
    cases eq : popRoot ss with
    | mk r rest =>
      rw [eq] at ih
      cases s with
      | none => exact ⟨by simpa [popRoot,eq] using ih.1,
          by simpa [popRoot,eq,HeapOrdered] using ih.2⟩
      | some t =>
        cases r with
        | none =>
          exact ⟨by simpa only [popRoot,eq,Prod.fst] using h.1, by simpa [popRoot,eq,HeapOrdered] using h.2⟩
        | some u =>
          by_cases cmp : t.key ≤ u.key
          · exact ⟨by simpa only [popRoot,eq,cmp,if_true,Prod.fst] using h.1, by simpa [popRoot,eq,cmp,HeapOrdered] using h.2⟩
          · exact ⟨by simpa only [popRoot,eq,cmp,if_false,Prod.fst] using ih.1, by simp only [popRoot,eq,cmp,if_false,Prod.snd]; exact ⟨h.1,ih.2⟩⟩

private theorem list_ordered [LE α] (ts : List (Tree α)) (h : ∀ t ∈ ts, Ordered t) :
    HeapOrdered (ts.map some) := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
    exact ⟨(slot_some _).2 (h _ (by simp)), ih (fun u hu => h _ (by simp [hu]))⟩

theorem child_ordered [LE α] {t : Tree α} (h : Ordered t) : HeapOrdered (childDigits t) := by
  cases h with
  | node sub _ =>
    apply list_ordered
    simpa [Tree.children] using sub

theorem extract_ordered [LinearOrder α] {d : Digits α} (h : HeapOrdered d) :
    HeapOrdered (extract d).2 := by
  have p := pop_ordered d h
  cases eq : popRoot d with
  | mk s rest =>
    rw [eq] at p
    cases s with
    | none => simpa [extract,eq] using p.2
    | some t =>
      simp only [extract,eq,Prod.snd]
      exact merge_ordered p.2 (child_ordered (p.1 _ rfl))

end CLRS.FibHeap.Binomial
