import ShortestPaths.DijkstraCertificate

namespace CLRS.ShortestPaths.Dijkstra

def blank (s : Fin n) : Certificate n :=
  ⟨initDist s, fun _ => none, fun _ => n⟩

def setRank (p : Certificate n) (u : Fin n) (r : ℕ) : Certificate n :=
  {p with rank := fun x => if x = u then r else p.rank x}

def markParent (p : Certificate n) (u : Fin n) (a : WithTop ℤ)
    (edge : Fin n × ℤ) : Certificate n :=
  ⟨relax p.dist a edge,
    fun x => if x = edge.1 ∧ a + (edge.2 : WithTop ℤ) < p.dist x
      then some u else p.parent x,
    p.rank⟩

def markedRow (g : Adj n) (p : Certificate n) (u : Fin n) : Certificate n :=
  (g u).foldl (fun ds edge => markParent ds u (p.dist u) edge) p

def runTracked (g : Adj n) : ℕ → List (Fin n) → Certificate n → Certificate n
  | 0, _, p => p
  | k+1,q,p =>
    match pop p.dist q with
    | none => p
    | some (u,us) =>
      runTracked g k us (markedRow g (setRank p u (n-q.length)) u)

def dijkstraTree (g : Adj n) (s : Fin n) : Certificate n :=
  runTracked g n (List.finRange n) (blank s)

theorem markedFold_refines (es : List (Fin n × ℤ)) (u : Fin n) (a : WithTop ℤ) (p : Certificate n) :
    (es.foldl (fun ds edge => markParent ds u a edge) p).dist =
      es.foldl (fun ds edge => relax ds a edge) p.dist := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih => rw [List.foldl_cons,ih,List.foldl_cons]; rfl

theorem markedRow_refines (g : Adj n) (p : Certificate n) (u : Fin n) :
    (markedRow g p u).dist = relaxRow g p.dist u :=
  markedFold_refines (g u) u (p.dist u) p

theorem runTracked_refines (g : Adj n) (k : ℕ) (q : List (Fin n)) (p : Certificate n) :
    (runTracked g k q p).dist = run g k q p.dist := by
  induction k generalizing q p with
  | zero => rfl
  | succ k ih =>
    cases e : pop p.dist q with
    | none => simp [runTracked,run,e]
    | some pair =>
      obtain ⟨u,us⟩ := pair
      simp only [runTracked,run,e,ih,markedRow_refines,setRank]

theorem dijkstraTree_refines (g : Adj n) (s : Fin n) :
    (dijkstraTree g s).dist = dijkstra g s := by
  simp [dijkstraTree,dijkstra,runTracked_refines,blank]

theorem walk_nonneg {g : Adj n} (nn : Nonnegative g) {s v : Fin n} {c : ℤ}
    (w : Walk g s v c) : 0 ≤ c := by
  induction w with
  | start => omega
  | step p h ih => have l := nn _ _ _ h; omega

def Ranked (q : List (Fin n)) (p : Certificate n) : Prop :=
  (∀ x ∈ q, p.rank x = n) ∧ (∀ x ∉ q, p.rank x < n-q.length)

structure Parents (g : Adj n) (s : Fin n) (q : List (Fin n)) (p : Certificate n) : Prop where
  root : p.parent s = none
  infinity : ∀ v, p.dist v = ⊤ → p.parent v = none
  witness : ∀ v, v ≠ s → p.dist v ≠ ⊤ → ∃ x ∉ q, ∃ w, (v,w) ∈ g x ∧ Tight p x v w

theorem rank_settle {q rest : List (Fin n)} {p : Certificate n} {u : Fin n}
    (hr : Ranked q p) (nd : q.Nodup) (len : q.length ≤ n)
    (perm : q.Perm (u::rest)) :
    Ranked rest (setRank p u (n-q.length)) := by
  have fresh := (List.nodup_cons.mp (perm.nodup_iff.mp nd)).1
  have plen := perm.length_eq
  simp only [List.length_cons] at plen
  constructor
  · intro x hx
    have ne : x ≠ u := fun h => fresh (h ▸ hx)
    simp [setRank,ne,hr.1 _ (perm.mem_iff.mpr (List.mem_cons_of_mem _ hx))]
  · intro x hx
    by_cases e : x=u
    · subst x
      simp [setRank]
      omega
    · have h := hr.2 x (fun he => hx ((List.mem_cons.mp (perm.mem_iff.mp he)).resolve_left e))
      simp only [setRank,if_neg e]
      omega

theorem parents_settle {g : Adj n} {s u : Fin n} {p : Certificate n} {q rest : List (Fin n)}
    (hp : Parents g s q p) (hr : Ranked q p) (perm : q.Perm (u::rest)) :
    Parents g s rest (setRank p u (n-q.length)) := by
  refine ⟨hp.root,hp.infinity,?_⟩
  intro v ne top
  obtain ⟨x,unsettled,w,mem,⟨parent,rank,dist⟩⟩ := hp.witness v ne top
  have ur : u ∈ q := perm.mem_iff.mpr List.mem_cons_self
  have xu : x ≠ u := fun e => unsettled (e ▸ ur)
  refine ⟨x,fun xr => unsettled (perm.mem_iff.mpr (List.mem_cons_of_mem _ xr)),w,mem,parent,?_,dist⟩
  by_cases vu : v=u
  · subst v
    simpa [setRank,xu] using hr.2 x unsettled
  · simpa [setRank,xu,vu] using rank

theorem parents_mark {g : Adj n} {s u : Fin n} {q : List (Fin n)} {p : Certificate n} {e : Fin n × ℤ}
    (nn : Nonnegative g) (src : p.dist s = 0)
    (so : Sound g s p.dist) (lo : ∀ v ∉ q, Lower g s p.dist v)
    (eu : e ∈ g u) (uq : u ∉ q) (hp : Parents g s q p) (hr : Ranked q p) (len : q.length ≤ n) :
    let a := markParent p u (p.dist u) e
    Parents g s q a ∧ Sound g s a.dist ∧ a.dist s = 0 ∧
      ∀ v ∉ q, a.dist v = p.dist v := by
  let a := markParent p u (p.dist u) e
  have sd : Sound g s a.dist := sound_relax (so u) eu so
  have fix : ∀ v ∉ q, a.dist v = p.dist v :=
    fun v hv => stable_lower sd (lo v hv) (relax_le _ _ _ _)
  have ss : a.dist s = 0 := by
    have orig : Lower g s p.dist s := by
      intro c pc
      rw [src]
      exact_mod_cast walk_nonneg nn pc
    exact (stable_lower sd orig (relax_le _ _ _ _)).trans src
  have remains {x : Fin n} : x ∉ q → a.dist x = p.dist x := fix x
  by_cases improve : p.dist u + (e.2 : WithTop ℤ) < p.dist e.1
  · have eq : a.dist e.1 = p.dist u + (e.2 : WithTop ℤ) := by
      simp [a,markParent,relax,min_eq_right (le_of_lt improve)]
    have active : e.1 ∈ q := by
      by_contra x
      exact (ne_of_lt improve) (eq.symm.trans (remains x))
    have xu : e.1 ≠ u := fun h => uq (h ▸ active)
    have xs : e.1 ≠ s := by
      intro h
      have es : p.dist e.1 = 0 := by simpa [h] using src
      rw [← h] at ss
      exact (ne_of_lt improve) (eq.symm.trans (ss.trans es.symm))
    refine ⟨⟨?_,?_,?_⟩,sd,ss,fix⟩
    · simpa [a,markParent,Ne.symm xs] using hp.root
    · intro v inf
      have no : v ≠ e.1 := by
        intro e'
        subst v
        rw [eq] at inf
        rw [inf] at improve
        exact (not_top_lt improve).elim
      exact hp.infinity v (by simpa [a,markParent,relax,no] using inf) |> fun h => by
        simpa [a,markParent,no] using h
    · intro v ne top
      by_cases vv : v=e.1
      · subst v
        refine ⟨u,uq,e.2,eu,?_,?_,?_⟩
        · simp [a,markParent,improve]
        · change p.rank u < p.rank e.1
          rw [hr.1 _ active]
          have b := hr.2 _ uq
          omega
        · change a.dist e.1 = a.dist u + (e.2 : WithTop ℤ)
          rw [remains uq]
          exact eq
      · obtain ⟨x,hx,w,he,⟨pp,rr,dd⟩⟩ := hp.witness v ne (by simpa [a,markParent,relax,vv] using top)
        exact ⟨x,hx,w,he, by simpa [a,markParent,vv] using pp, rr, by
          change a.dist v = a.dist x + (w : WithTop ℤ)
          rw [remains hx]
          simpa [a,markParent,relax,vv] using dd⟩
  · have da : a.dist = p.dist := by
      funext v
      by_cases e' : v=e.1
      · subst v
        simp [a,markParent,relax,min_eq_left (le_of_not_gt improve)]
      · simp [a,markParent,relax,e']
    have pa : a.parent = p.parent := by
      funext v
      by_cases e' : v=e.1
      · subst v; simp [a,markParent,improve]
      · simp [a,markParent,e']
    refine ⟨⟨pa ▸ hp.root,?_ ,?_⟩,sd,ss,fix⟩
    · intro v inf
      rw [pa]
      exact hp.infinity v (da ▸ inf)
    · intro v ve vt
      obtain ⟨x,hx,w,he,pp,rr,dd⟩ := hp.witness v ve (da ▸ vt)
      refine ⟨x,hx,w,he,pa ▸ pp,rr,?_⟩
      change a.dist v = a.dist x + (w : WithTop ℤ)
      rw [da,dd]

theorem markFold_rank (es : List (Fin n × ℤ)) (u : Fin n) (a : WithTop ℤ) (p : Certificate n) :
    (es.foldl (fun ds edge => markParent ds u a edge) p).rank = p.rank := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih => rw [List.foldl_cons,ih]; rfl

theorem parents_markFold {g : Adj n} {s u : Fin n} {q : List (Fin n)}
    (nn : Nonnegative g) (es : List (Fin n × ℤ)) (sub : ∀ e ∈ es, e ∈ g u)
    (p : Certificate n) (src : p.dist s = 0)
    (so : Sound g s p.dist) (lo : ∀ v ∉ q, Lower g s p.dist v)
    (uq : u ∉ q) (hp : Parents g s q p) (hr : Ranked q p) (len : q.length ≤ n) :
    let a := es.foldl (fun ds edge => markParent ds u (p.dist u) edge) p
    Parents g s q a ∧ a.dist s = 0 := by
  induction es generalizing p with
  | nil => exact ⟨hp,src⟩
  | cons e es ih =>
    let next := markParent p u (p.dist u) e
    obtain ⟨parents,sound,exactSource,settled⟩ :=
      parents_mark nn src so lo (sub e (by simp)) uq hp hr len
    have low' : ∀ v ∉ q, Lower g s next.dist v := by
      intro v nv c path
      rw [settled v nv]
      exact lo v nv c path
    have fold := ih (fun x hx => sub x (by simp [hx])) next exactSource sound low' parents hr
    change Parents g s q (es.foldl (fun ds edge => markParent ds u (next.dist u) edge) next) ∧ _ at fold
    rw [settled u uq] at fold
    exact fold

theorem runTracked_parents {g : Adj n} {s : Fin n} (nn : Nonnegative g)
    (k : ℕ) (q : List (Fin n)) (p : Certificate n)
    (inv : Invariant g s q p.dist) (src : p.dist s = 0)
    (hp : Parents g s q p) (hr : Ranked q p) (nd : q.Nodup)
    (len : q.length ≤ k) (sz : q.length ≤ n) :
    Parents g s [] (runTracked g k q p) ∧ (runTracked g k q p).dist s = 0 := by
  induction k generalizing q p with
  | zero =>
    have e : q = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    subst q
    exact ⟨hp,src⟩
  | succ k ih =>
    cases e : pop p.dist q with
    | none =>
      have q0 := (pop_none _ _).mp e
      simp only [runTracked,e]
      simpa only [q0] using And.intro hp src
    | some popResult =>
      obtain ⟨u,rest⟩ := popResult
      obtain ⟨perm,least⟩ := pop_spec _ _ _ _ e
      have ndRest := (List.nodup_cons.mp (perm.nodup_iff.mp nd)).2
      have fresh := (List.nodup_cons.mp (perm.nodup_iff.mp nd)).1
      have plen := perm.length_eq
      simp only [List.length_cons] at plen
      have us : u ∈ q := perm.mem_iff.mpr List.mem_cons_self
      have low : Lower g s p.dist u := fun _ h => frontier inv (fun x _ => nn x) least h us
      have lo : ∀ v ∉ rest, Lower g s p.dist v := by
        intro v hv c path
        by_cases vu : v=u
        · subst v; exact low c path
        · have vq : v ∉ q := fun b => hv ((List.mem_cons.mp (perm.mem_iff.mp b)).resolve_left vu)
          exact inv.settled v vq c path
      let p' := setRank p u (n-q.length)
      have hr' : Ranked rest p' := rank_settle hr nd sz perm
      have hp' : Parents g s rest p' := parents_settle hp hr perm
      have prop := parents_markFold nn (g u) (fun _ h => h) p' src inv.sound lo fresh hp' hr' (by omega)
      let after := markedRow g p' u
      have ii : Invariant g s rest after.dist := by
        rw [markedRow_refines]
        exact invariant_update inv e low
      have ranks : Ranked rest after := by
        change Ranked rest (markedRow g p' u)
        have eq := markFold_rank (g u) u (p'.dist u) p'
        unfold Ranked
        change
          (∀ x ∈ rest, (markedRow g p' u).rank x = n) ∧
            (∀ x ∉ rest, (markedRow g p' u).rank x < n - rest.length)
        have eq' : (markedRow g p' u).rank = p'.rank := eq
        rwa [eq']
      have rec := ih rest after ii prop.2 prop.1 ranks ndRest (by omega) (by omega)
      simpa only [runTracked,e] using rec

theorem dijkstraTree_certified (g : Adj n) (s : Fin n) (nn : Nonnegative g) :
    ValidCertificate g s (dijkstraTree g s) := by
  have bi : Parents g s (List.finRange n) (blank s) := by
    refine ⟨rfl,fun _ _ => rfl,?_⟩
    intro v ne top
    exact (top (by simp [blank,initDist,ne])).elim
  have br : Ranked (List.finRange n) (blank s) := by
    refine ⟨fun _ _ => rfl,?_⟩
    intro v no
    exact (no (List.mem_finRange v)).elim
  obtain ⟨parents,zero⟩ :=
    runTracked_parents nn n (List.finRange n) (blank s) (initial_invariant g s)
      (by simp [blank,initDist]) bi br (List.nodup_finRange _) (by simp) (by simp)
  have ⟨sound,low⟩ := dijkstra_correct g s nn
  rw [← dijkstraTree_refines] at sound low
  refine ⟨zero,parents.root,parents.infinity,?_ ,?_⟩
  · intro x y w he
    cases e : (dijkstraTree g s).dist x using WithTop.recTopCoe with
    | top => simp
    | coe k =>
      rw [← WithTop.coe_add]
      exact low y (k+w) (.step (sound x k e) he)
  · intro v ne ntop
    obtain ⟨x,_,w,he,ht⟩ := parents.witness v ne ntop
    exact ⟨x,w,he,ht⟩

theorem dijkstraTree_parentWalk (g : Adj n) (s v : Fin n) (nn : Nonnegative g)
    (c : ℤ) (h : (dijkstraTree g s).dist v = (c : WithTop ℤ)) :
    ParentWalk g s (dijkstraTree g s) v c :=
  certified_parent_walk (dijkstraTree_certified g s nn) v c h

end CLRS.ShortestPaths.Dijkstra
