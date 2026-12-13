import FibHeap.CoreExamples

namespace CLRS.FibHeap.ArrayConsolidation

abbrev Slots (α : Type) := Array (Option (Tree α))

def entries (a : Slots α) : List (Tree α) := a.toList.filterMap id

def Coherent (a : Slots α) := ∀ (i : ℕ) (p : Tree α), a[i]? = some (some p) → p.degree = i

def empty (D : ℕ) : Slots α := Array.replicate (D+1) none

theorem empty_entries (D : ℕ) : entries (empty (α:=α) D) = [] := by
  unfold entries empty
  rw [Array.toList_replicate]
  induction D+1 with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem empty_coherent (D : ℕ) : Coherent (empty (α:=α) D) := by
  intro i p h
  simp [empty,Array.getElem?_replicate] at h

theorem set_coherent (a : Slots α) (ha : Coherent a) (i : ℕ) (p : Option (Tree α))
    (h : ∀ t, p = some t → t.degree = i) : Coherent (a.setIfInBounds i p) := by
  intro j t hj
  by_cases eq : i = j
  · subst j
    rw [Array.getElem?_setIfInBounds_self] at hj
    split at hj
    · exact h t (Option.some.inj hj)
    · contradiction
  · rw [Array.getElem?_setIfInBounds_ne eq] at hj
    exact ha j t hj

private theorem slot_factors (as : List (Option (Tree α))) (i : ℕ)
    (old new : Option (Tree α)) (h : as[i]? = some old) :
    ∃ rest : List (Tree α),
      (as.filterMap id).Perm (old.toList ++ rest) ∧
      ((as.set i new).filterMap id).Perm (new.toList ++ rest) := by
  induction i generalizing as with
  | zero =>
    cases as with
    | nil => simp at h
    | cons a as =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst a
      refine ⟨as.filterMap id,?_,?_⟩ <;> cases old <;> cases new <;> simp
  | succ i ih =>
    cases as with
    | nil => simp at h
    | cons a as =>
      obtain ⟨rest,oldSpec,newSpec⟩ := ih as (by simpa using h)
      refine ⟨a.toList ++ rest,?_,?_⟩
      · have ho := (oldSpec.append_left a.toList).trans
          (by simpa only [List.append_assoc] using
            (List.perm_append_comm (l₁:=a.toList) (l₂:=old.toList)).append_right rest)
        cases a <;> simpa [List.append_assoc] using ho
      · have hn := (newSpec.append_left a.toList).trans
          (by simpa only [List.append_assoc] using
            (List.perm_append_comm (l₁:=a.toList) (l₂:=new.toList)).append_right rest)
        cases a <;> simpa [List.append_assoc] using hn

theorem insertSlot (a : Slots α) (p : Tree α) (h : a[p.degree]? = some none) :
    (entries (a.setIfInBounds p.degree (some p))).Perm (p :: entries a) := by
  have he : a.toList[p.degree]? = some none := by simpa using h
  obtain ⟨rest,h₁,h₂⟩ := slot_factors a.toList p.degree none (some p) he
  simp only [Option.toList_none,List.nil_append,Option.toList_some,List.singleton_append] at h₁ h₂
  simpa [entries] using h₂.trans (h₁.symm.cons p)

theorem clearSlot (a : Slots α) (i : ℕ) (p : Tree α) (h : a[i]? = some (some p)) :
    (entries a).Perm (p :: entries (a.setIfInBounds i none)) := by
  have he : a.toList[i]? = some (some p) := by simpa using h
  obtain ⟨rest,h₁,h₂⟩ := slot_factors a.toList i (some p) none he
  simp only [Option.toList_none,List.nil_append,Option.toList_some,List.singleton_append] at h₁ h₂
  simpa [entries] using h₁.trans (h₂.symm.cons p)

/-- A placement performs addressable reads and writes at the current
degree. An out-of-bounds read reports that the supplied cap was too small.
The fuel limits the number of probes and is set to the table capacity
by the public consolidation operation. -/
def place [LinearOrder α] : ℕ → Tree α → Slots α → Option (Slots α × ℕ)
  | 0, _, _ => none
  | n+1, p, a =>
    match a[p.degree]? with
    | none => none
    | some none => some (a.setIfInBounds p.degree (some p), 0)
    | some (some q) =>
      (place n (p.link q) (a.setIfInBounds p.degree none)).map fun (a',links) => (a',links+1)

theorem place_specs [LinearOrder α] (n : ℕ) (p : Tree α) (a b : Slots α) (links : ℕ)
    (ha : Coherent a) (e : place n p a = some (b,links)) :
    Coherent b ∧ b.size = a.size ∧
    (Tree.forestKeys (entries b)).Perm (Tree.forestKeys (p :: entries a)) ∧
    Tree.forestMarks (entries b) ≤ Tree.forestMarks (p :: entries a) ∧
    (entries b).length + links = (entries a).length + 1 := by
  induction n generalizing p a b links with
  | zero => simp [place] at e
  | succ n ih =>
    cases hs : a[p.degree]? with
    | none => simp [place,hs] at e
    | some slot =>
      cases slot with
      | none =>
        simp only [place,hs,Option.some.injEq,Prod.mk.injEq] at e
        rcases e with ⟨rfl,rfl⟩
        have h := insertSlot a p hs
        refine ⟨set_coherent _ ha _ _ (by intro t ht; cases ht; rfl),
          Array.size_setIfInBounds,?_,?_,by simpa using h.length_eq⟩
        · simpa only [Tree.forestKeys_eq] using List.Perm.flatMap_right Tree.keys h
        · simpa only [Tree.forestMarks_eq] using (h.map Tree.marks).sum_eq.le
      | some q =>
        let cleared := a.setIfInBounds p.degree none
        cases he : place n (p.link q) cleared with
        | none =>
          simp [place,hs,show a.setIfInBounds p.degree none = cleared from rfl,he] at e
        | some out =>
          rcases out with ⟨slots,count⟩
          simp only [place,hs,show a.setIfInBounds p.degree none = cleared from rfl,
            he,Option.map_some,Option.some.injEq,Prod.mk.injEq] at e
          rcases e with ⟨rfl,rfl⟩
          have hc : Coherent cleared := set_coherent a ha _ none (by simp)
          obtain ⟨hb,hsize,hkey,hm,hl⟩ := ih _ _ _ _ hc he
          have hsplit : (entries a).Perm (q :: entries cleared) := clearSlot a p.degree q hs
          refine ⟨hb,hsize.trans Array.size_setIfInBounds,?_,?_,?_⟩
          · refine hkey.trans ?_
            simp only [Tree.forestKeys]
            refine ((Tree.link_keys p q).append_right _).trans ?_
            simp only [List.append_assoc]
            have hx := List.Perm.flatMap_right Tree.keys hsplit.symm
            simpa only [Tree.forestKeys_eq,List.flatMap_cons] using hx.append_left p.keys
          · have hs := (hsplit.map Tree.marks).sum_eq
            have hk := Tree.link_marks p q
            simp only [Tree.forestMarks,Tree.forestMarks_eq,List.map_cons,List.sum_cons] at hm ⊢
            simp only [List.map_cons,List.sum_cons] at hs
            omega
          · have hlen := hsplit.length_eq
            simp only [List.length_cons,Prod.fst] at hlen hl ⊢
            omega

theorem place_preserves [LinearOrder α] (P : Tree α → Prop)
    (link : ∀ p q : Tree α, P p → P q → p.degree = q.degree → P (p.link q))
    (n : ℕ) (p : Tree α) (a b : Slots α) (links : ℕ) (ha : Coherent a)
    (hp : P p) (hpa : ∀ t ∈ entries a, P t) (e : place n p a = some (b,links)) :
    ∀ t ∈ entries b, P t := by
  induction n generalizing p a b links with
  | zero => simp [place] at e
  | succ n ih =>
    cases hs : a[p.degree]? with
    | none => simp [place,hs] at e
    | some slot =>
      cases slot with
      | none =>
        simp only [place,hs,Option.some.injEq,Prod.mk.injEq] at e
        rcases e with ⟨rfl,rfl⟩
        intro t ht
        rcases List.mem_cons.mp ((insertSlot a p hs).mem_iff.mp ht) with rfl | ht
        · exact hp
        · exact hpa t ht
      | some q =>
        let cleared := a.setIfInBounds p.degree none
        cases he : place n (p.link q) cleared with
        | none =>
          simp [place,hs,show a.setIfInBounds p.degree none = cleared from rfl,he] at e
        | some out =>
          rcases out with ⟨slots,count⟩
          simp only [place,hs,show a.setIfInBounds p.degree none = cleared from rfl,
            he,Option.map_some,Option.some.injEq,Prod.mk.injEq] at e
          rcases e with ⟨rfl,rfl⟩
          have hc : Coherent cleared := set_coherent a ha _ none (by simp)
          have hsplit : (entries a).Perm (q :: entries cleared) := clearSlot a p.degree q hs
          have hq : P q := hpa q (hsplit.mem_iff.mpr List.mem_cons_self)
          exact ih _ _ _ _ hc (link p q hp hq (ha _ _ hs).symm)
            (fun t ht => hpa t (hsplit.mem_iff.mpr (List.mem_cons_of_mem _ ht))) he

def run [LinearOrder α] : List (Tree α) → Slots α → Option (Slots α × ℕ)
  | [], a => some (a,0)
  | p :: ps, a =>
    (place a.size p a).bind fun (a',links) =>
      (run ps a').map fun (a'',links') => (a'',links + links')

theorem run_specs [LinearOrder α] (ps : List (Tree α)) (a b : Slots α) (links : ℕ)
    (ha : Coherent a) (e : run ps a = some (b,links)) :
    Coherent b ∧ b.size = a.size ∧
    (Tree.forestKeys (entries b)).Perm (Tree.forestKeys (ps ++ entries a)) ∧
    Tree.forestMarks (entries b) ≤ Tree.forestMarks (ps ++ entries a) ∧
    (entries b).length + links = (entries a).length + ps.length := by
  induction ps generalizing a b links with
  | nil =>
    simp only [run,Option.some.injEq,Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl⟩
    exact ⟨ha,rfl,.refl _,Nat.le_refl _,rfl⟩
  | cons p ps ih =>
    cases e1 : place a.size p a with
    | none => simp [run,e1] at e
    | some out =>
      rcases out with ⟨a',links1⟩
      cases e2 : run ps a' with
      | none => simp [run,e1,e2] at e
      | some out =>
        rcases out with ⟨b',links2⟩
        simp only [run,e1,e2,Option.some_bind,Option.map_some,Option.some.injEq,Prod.mk.injEq] at e
        rcases e with ⟨rfl,rfl⟩
        obtain ⟨ha',sz1,key1,marks1,len1⟩ := place_specs _ _ _ _ _ ha e1
        obtain ⟨hb,sz2,key2,marks2,len2⟩ := ih _ _ _ ha' e2
        refine ⟨hb,sz2.trans sz1,key2.trans ?_,?_,?_⟩
        · simp only [Tree.forestKeys_eq,List.flatMap_append,List.flatMap_cons] at key1 ⊢
          refine (key1.append_left (ps.flatMap Tree.keys)).trans ?_
          simpa only [List.append_assoc] using
            (List.perm_append_comm (l₁:=ps.flatMap Tree.keys) (l₂:=p.keys)).append_right
              ((entries a).flatMap Tree.keys)
        · simp only [Tree.forestMarks_eq,List.map_append,List.sum_append,
            List.map_cons,List.sum_cons] at marks1 marks2 ⊢
          omega
        · simp only [List.length_cons]
          omega

/-- Consolidate using a random-access degree table of capacity D+1.
A successful result charges one visit per root, one extra visit per link,
and one sweep of the initialized degree table. -/
def consolidate [LinearOrder α] (D : ℕ) (ps : List (Tree α)) :
    Option (List (Tree α) × ℕ) :=
  (run ps (empty D)).map fun (table,links) => (entries table, ps.length + links + D+1)

theorem consolidate_work [LinearOrder α] (D : ℕ) (ps qs : List (Tree α)) (work : ℕ)
    (h : consolidate D ps = some (qs,work)) :
    qs.length ≤ D+1 ∧ work + qs.length = 2*ps.length + D+1 ∧
    (Tree.forestKeys qs).Perm (Tree.forestKeys ps) ∧
    Tree.forestMarks qs ≤ Tree.forestMarks ps := by
  cases e : run ps (empty D) with
  | none => simp [consolidate,e] at h
  | some out =>
    rcases out with ⟨table,links⟩
    simp only [consolidate,e,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    obtain ⟨hc,hs,hk,hm,hl⟩ := run_specs _ _ _ _ (empty_coherent D) e
    rw [empty_entries,List.append_nil] at hk hm
    simp only [empty_entries,List.length_nil,Nat.zero_add] at hl
    have q : (entries table).length ≤ table.size := by
      unfold entries
      simpa using List.length_filterMap_le (f := id) (l := table.toList)
    simp only [empty,Array.size_replicate] at hs
    exact ⟨hs ▸ q, by change ps.length + links + D+1 + (entries table).length = 2*ps.length + D+1; omega, hk,hm⟩


theorem run_preserves [LinearOrder α] (P : Tree α → Prop)
    (link : ∀ p q : Tree α, P p → P q → p.degree = q.degree → P (p.link q))
    (ps : List (Tree α)) (a b : Slots α) (links : ℕ) (ha : Coherent a)
    (hp : ∀ t ∈ ps, P t) (hpa : ∀ t ∈ entries a, P t) (e : run ps a = some (b,links)) :
    ∀ t ∈ entries b, P t := by
  induction ps generalizing a b links with
  | nil =>
    simp only [run,Option.some.injEq,Prod.mk.injEq] at e
    simpa [e.1] using hpa
  | cons p ps ih =>
    cases e1 : place a.size p a with
    | none => simp [run,e1] at e
    | some out =>
      rcases out with ⟨a',links1⟩
      cases e2 : run ps a' with
      | none => simp [run,e1,e2] at e
      | some out =>
        rcases out with ⟨b',links2⟩
        simp only [run,e1,e2,Option.some_bind,Option.map_some,Option.some.injEq,Prod.mk.injEq] at e
        rcases e with ⟨rfl,rfl⟩
        exact ih _ _ _ (place_specs _ _ _ _ _ ha e1).1
          (fun t ht => hp t (List.mem_cons_of_mem _ ht))
          (place_preserves P link _ _ _ _ _ ha (hp p List.mem_cons_self) hpa e1) e2

def extractWithWork [LinearOrder α] (D : ℕ) : Heap α → Option (Tree α × Heap α × ℕ)
  | none => none
  | some (z,r) =>
    (consolidate D (r.prepend z.children)).map fun (qs,work) =>
      (z,Heap.pack qs,work+qs.length+z.degree+1)

theorem extract_amortized [LinearOrder α] (D : ℕ) (h h' : Heap α) (z : Tree α) (work : ℕ)
    (hz : z.degree ≤ D) (e : extractWithWork D h = some (z,h',work)) :
    work + 2*h'.potential ≤ 2*h.potential + (6*D+2) := by
  cases h with
  | none => simp [extractWithWork] at e
  | some h =>
    rcases h with ⟨p,r⟩
    cases ex : consolidate D (r.prepend p.children) with
    | none => simp [extractWithWork,ex] at e
    | some out =>
      rcases out with ⟨qs,w⟩
      simp only [extractWithWork,ex,Option.map_some,Option.some.injEq,Prod.mk.injEq] at e
      rcases e with ⟨rfl,rfl,rfl⟩
      obtain ⟨b,wEq,_,m⟩ := consolidate_work D _ _ _ ex
      have pk := Heap.pack_roots qs
      have pl := pk.length_eq
      have pm := (pk.map Tree.marks).sum_eq
      cases z with
      | node i k mark cs =>
        simp only [Heap.potential,Heap.marks,Heap.roots,Tree.children,Tree.degree,
          Tree.marks,Prod.fst,Prod.snd,Roots.prepend_eq,Tree.forestMarks_eq,List.map_append,List.sum_append,
          List.length_append,List.length_cons,List.map_cons,List.sum_cons] at *
        omega

end CLRS.FibHeap.ArrayConsolidation
