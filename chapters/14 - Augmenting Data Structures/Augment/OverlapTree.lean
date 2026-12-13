import Augment.MaximumOverlap
import Augment.Insert
import Augment.Erase

namespace CLRS.Augment.MaximumOverlap

def cacheSpec : Spec Event (Summary Event) :=
  ⟨none, fun l e r => combine (combine l (one weight e)) r⟩

abbrev Store := Tree Event (Summary Event)

theorem fold_summarize (t : RedBlack.Tree Event) :
    fold cacheSpec t = summarize weight (RedBlack.inorder t) := by
  induction t with
  | empty => rfl
  | node c l x r il ir =>
    change combine (combine (fold cacheSpec l) (one weight x)) (fold cacheSpec r) = _
    rw [il, ir]
    simp [RedBlack.inorder, summarize_append, summarize, combine_assoc]

def Represents (t : Store) (xs : List Tagged) : Prop :=
  Consistent cacheSpec t ∧ RedBlack.Valid (forget t) ∧
    (RedBlack.inorder (forget t)).Perm (events xs)

theorem empty_represents : Represents .empty [] :=
  ⟨trivial, ⟨.nil, rfl, ⟨0, .empty⟩⟩, .nil⟩

def insertInterval (s : Tagged) (t : Store) : Store :=
  insert cacheSpec (finish s) (insert cacheSpec (start s) t)

def deleteInterval (s : Tagged) (t : Store) : Store :=
  erase cacheSpec (finish s) (erase cacheSpec (start s) t)

def findPOM (t : Store) : Option ℤ :=
  (summary cacheSpec t).map fun s => time s.peak.atKey / 2

theorem event_origin {xs : List Tagged} {e : Event} (h : e ∈ events xs) :
    ∃ s ∈ xs, (ofLex e).2 = s.1 := by
  induction xs with
  | nil => simp [events] at h
  | cons a xs ih =>
    simp only [events, List.mem_cons] at h
    rcases h with rfl | rfl | hh
    · exact ⟨a, by simp, rfl⟩
    · exact ⟨a, by simp, rfl⟩
    · obtain ⟨s,hs,hid⟩ := ih hh
      exact ⟨s, by simp [hs], hid⟩

theorem distinct_ends (s : Tagged) : start s ≠ finish s := by
  intro h
  have eq := congrArg time h
  change 2*s.2.lo = 2*s.2.hi+1 at eq
  omega

theorem insert_represents (t : Store) (s : Tagged) (xs : List Tagged)
    (ht : Represents t xs) (fresh : ∀ a ∈ xs, a.1 ≠ s.1) :
    Represents (insertInterval s t) (s :: xs) := by
  obtain ⟨hc, hv, hp⟩ := ht
  have hstart : start s ∉ RedBlack.inorder (forget t) := by
    intro hm
    obtain ⟨a,ha,eq⟩ := event_origin (hp.mem_iff.mp hm)
    exact fresh a ha eq.symm
  have hend : finish s ∉ events xs := by
    intro hm
    obtain ⟨a,ha,eq⟩ := event_origin hm
    exact fresh a ha eq.symm
  let u := insert cacheSpec (start s) t
  have a := insert_refines cacheSpec (start s) t hc
  have uv : RedBlack.Valid (forget u) := by
    change RedBlack.Valid (forget (insert cacheSpec (start s) t))
    rw [a.2]
    exact RedBlack.Insertion.insert_valid (start s) (forget t) hv hstart
  have up : (RedBlack.inorder (forget u)).Perm (start s :: events xs) := by
    change (RedBlack.inorder (forget (insert cacheSpec (start s) t))).Perm _
    rw [a.2]
    exact (RedBlack.Insertion.insert_perm _ _).trans (hp.cons _)
  have uf : finish s ∉ RedBlack.inorder (forget u) := fun h =>
    (List.mem_cons.mp (up.mem_iff.mp h)).elim (fun h => distinct_ends s h.symm) hend
  have b := insert_refines cacheSpec (finish s) u a.1
  refine ⟨b.1, ?_, ?_⟩
  · change RedBlack.Valid (forget (insert cacheSpec (finish s) u))
    rw [b.2]
    exact RedBlack.Insertion.insert_valid _ _ uv uf
  · change (RedBlack.inorder (forget (insert cacheSpec (finish s) u))).Perm _
    rw [b.2, events]
    exact (RedBlack.Insertion.insert_perm _ _).trans ((up.cons _).trans (List.Perm.swap _ _ _))

theorem delete_represents (t : Store) (s : Tagged) (xs : List Tagged)
    (ht : Represents t (s :: xs)) :
    Represents (deleteInterval s t) xs := by
  obtain ⟨hc,hv,hp⟩ := ht
  let u := erase cacheSpec (start s) t
  have a := erase_refines cacheSpec (start s) t hc
  have uv : RedBlack.Valid (forget u) := by
    change RedBlack.Valid (forget (erase cacheSpec (start s) t))
    rw [a.2]
    exact RedBlack.Delete.erase_valid _ hv
  have up : (RedBlack.inorder (forget u)).Perm (finish s :: events xs) := by
    change (RedBlack.inorder (forget (erase cacheSpec (start s) t))).Perm _
    rw [a.2, RedBlack.Delete.erase_keys _ _ hv.1]
    have h := hp.erase (start s)
    simpa only [events, List.erase_cons_head] using h
  have b := erase_refines cacheSpec (finish s) u a.1
  refine ⟨b.1, ?_, ?_⟩
  · change RedBlack.Valid (forget (erase cacheSpec (finish s) u))
    rw [b.2]
    exact RedBlack.Delete.erase_valid _ uv
  · change (RedBlack.inorder (forget (erase cacheSpec (finish s) u))).Perm _
    rw [b.2, RedBlack.Delete.erase_keys _ _ uv.1]
    simpa only [List.erase_cons_head] using up.erase (finish s)

theorem findPOM_spec {t : Store} {xs : List Tagged} (ht : Represents t xs) :
    (findPOM t = none ↔ xs = []) ∧
    ∀ x, findPOM t = some x → IsEndpoint xs x ∧ ∀ y, coverage xs y ≤ coverage xs x := by
  obtain ⟨hc,hv,perm⟩ := ht
  unfold findPOM
  rw [summary_fold hc, fold_summarize]
  have ord := hv.1.imp (fun h => time_mono h.le)
  cases eq : summarize weight (RedBlack.inorder (forget t)) with
  | none =>
    have h := (summarize_none _ _).mp eq
    have h' := (h ▸ perm).symm.eq_nil
    cases xs with
    | nil => simp
    | cons s xs => simp [events] at h'
  | some s =>
    refine ⟨?_, ?_⟩
    · have h : xs ≠ [] := fun hnil => by
        subst xs
        have hn := perm.eq_nil
        simp [hn, summarize] at eq
      simp [h]
    · intro x h
      change some (time s.peak.atKey / 2) = some x at h
      have eqx := Option.some.inj h
      subst x
      exact peak_endpoint perm ord eq

theorem events_append (xs ys : List Tagged) : events (xs ++ ys) = events xs ++ events ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append, events, ih]

theorem delete_represents_at (t : Store) (s : Tagged) (pre post : List Tagged)
    (ht : Represents t (pre ++ s :: post)) :
    Represents (deleteInterval s t) (pre ++ post) := by
  apply delete_represents
  refine ⟨ht.1, ht.2.1, ht.2.2.trans ?_⟩
  rw [events_append, events, events, events_append]
  exact List.perm_middle.trans (List.perm_middle.cons _)

def insertionVisits (s : Tagged) (t : Store) : ℕ :=
  (Insert.run cacheSpec (start s) t).visits +
    (Insert.run cacheSpec (finish s) (insert cacheSpec (start s) t)).visits

def deletionVisits (s : Tagged) (t : Store) : ℕ :=
  (Erase.run cacheSpec (start s) t).visits +
    (Erase.run cacheSpec (finish s) (erase cacheSpec (start s) t)).visits

/-- Each of the two endpoint updates visits a logarithmic number of nodes. -/
theorem insertion_log_visits (t : Store) (s : Tagged) (xs : List Tagged)
    (ht : Represents t xs) (fresh : ∀ a ∈ xs, a.1 ≠ s.1) :
    insertionVisits s t ≤ 4 * Nat.log 2 (RedBlack.size (forget t)+2) := by
  obtain ⟨hc,hv,hp⟩ := ht
  have hstart : start s ∉ RedBlack.inorder (forget t) := by
    intro hm
    obtain ⟨a,ha,eq⟩ := event_origin (hp.mem_iff.mp hm)
    exact fresh a ha eq.symm
  let u := insert cacheSpec (start s) t
  have a := insert_refines cacheSpec (start s) t hc
  have uv : RedBlack.Valid (forget u) := a.2.symm ▸ RedBlack.Insertion.insert_valid (start s) _ hv hstart
  have sz : RedBlack.size (forget u) = RedBlack.size (forget t)+1 := by
    have H := (RedBlack.Insertion.insert_perm (start s) (forget t)).length_eq
    rw [← a.2] at H
    simpa only [List.length_cons, RedBlack.size_inorder] using H
  have e1 := congrArg RedBlack.Insertion.Result.visits (Insert.run_spec cacheSpec (start s) t hc).2
  have e2 := congrArg RedBlack.Insertion.Result.visits (Insert.run_spec cacheSpec (finish s) u a.1).2
  have i1 := e1.trans_le (RedBlack.Insertion.visits_logarithmic (start s) _ hv)
  have i2 := e2.trans_le (RedBlack.Insertion.visits_logarithmic (finish s) _ uv)
  have less : Nat.log 2 (RedBlack.size (forget t)+1) ≤ Nat.log 2 (RedBlack.size (forget t)+2) :=
    Nat.log_mono_right (by omega)
  change (Insert.run cacheSpec (start s) t).visits ≤ 2 * Nat.log 2 (RedBlack.size (forget t)+1) at i1
  change (Insert.run cacheSpec (finish s) u).visits ≤ 2 * Nat.log 2 (RedBlack.size (forget u)+1) at i2
  rw [sz] at i2
  change _ ≤ 2 * Nat.log 2 (RedBlack.size (forget t)+2) at i2
  change (Insert.run cacheSpec (start s) t).visits + (Insert.run cacheSpec (finish s) u).visits ≤ _
  omega

theorem deletion_log_visits (t : Store) (s : Tagged) (xs : List Tagged)
    (ht : Represents t xs) :
    deletionVisits s t ≤ 4 * Nat.log 2 (RedBlack.size (forget t)+1) := by
  obtain ⟨hc,hv,hp⟩ := ht
  let u := erase cacheSpec (start s) t
  have a := erase_refines cacheSpec (start s) t hc
  have uv : RedBlack.Valid (forget u) := a.2.symm ▸ RedBlack.Delete.erase_valid (start s) hv
  have sz : RedBlack.size (forget u) ≤ RedBlack.size (forget t) := by
    have H := RedBlack.Delete.erase_keys (start s) (forget t) hv.1
    rw [← a.2] at H
    rw [← RedBlack.size_inorder (forget u), H, ← RedBlack.size_inorder (forget t)]
    exact @List.length_erase_le Event instBEqOfDecidableEq (start s) (RedBlack.inorder (forget t))
  have e1 := congrArg RedBlack.Delete.Run.visits (Erase.run_spec cacheSpec (start s) t hc).2
  have e2 := congrArg RedBlack.Delete.Run.visits (Erase.run_spec cacheSpec (finish s) u a.1).2
  have i1 := e1.trans_le (RedBlack.Delete.erase_log_visits (start s) hv)
  have i2 := e2.trans_le (RedBlack.Delete.erase_log_visits (finish s) uv)
  have less : Nat.log 2 (RedBlack.size (forget u)+1) ≤ Nat.log 2 (RedBlack.size (forget t)+1) :=
    Nat.log_mono_right (by omega)
  change (Erase.run cacheSpec (start s) t).visits ≤ 2 * Nat.log 2 (RedBlack.size (forget t)+1) at i1
  change (Erase.run cacheSpec (finish s) u).visits ≤ 2 * Nat.log 2 (RedBlack.size (forget u)+1) at i2
  change (Erase.run cacheSpec (start s) t).visits + (Erase.run cacheSpec (finish s) u).visits ≤ _
  omega

/-- The shared endpoint is contained in both adjoining intervals and the
zero-length interval. At coincident coordinates starts are processed first. -/
theorem shared_endpoint_example :
    let a : Tagged := (0, ⟨0,2,by decide⟩)
    let b : Tagged := (1, ⟨2,4,by decide⟩)
    let c : Tagged := (2, ⟨2,2,by decide⟩)
    let t := insertInterval c (insertInterval b (insertInterval a .empty))
    findPOM t = some 2 ∧ findPOM (deleteInterval c t) = some 2 ∧ coverage [a,b,c] 2 = 3 := by
  decide

end CLRS.Augment.MaximumOverlap
