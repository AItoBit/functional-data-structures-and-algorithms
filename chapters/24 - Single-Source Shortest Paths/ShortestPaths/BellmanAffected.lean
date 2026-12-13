import ShortestPaths.BellmanCycles

namespace CLRS.ShortestPaths.Bellman

def Reach (es : List (Arc n)) (x y : Fin n) : Prop := ∃ c k, Walk es x y c k

theorem reach_refl (es : List (Arc n)) (x : Fin n) : Reach es x x := ⟨0,0,.zero⟩

theorem Reach.trans {es : List (Arc n)} {x y z : Fin n}
    (xy : Reach es x y) (yz : Reach es y z) : Reach es x z := by
  obtain ⟨a,i,p⟩ := xy
  obtain ⟨b,j,q⟩ := yz
  exact ⟨_,_,p.append q⟩

def Affected (es : List (Arc n)) (s v : Fin n) : Prop :=
  ∃ x, Reach es s x ∧ (∃ c k, Walk es x x c k ∧ c < 0) ∧ Reach es x v

def BadSeed (es : List (Arc n)) (s v : Fin n) : Prop :=
  ∃ e ∈ es, improves (labels es s (n-1)) e = true ∧ Reach es e.dst v

theorem stable_edge {d : Labels n} {e : Arc n} (ne : improves d e = false) {a : ℤ}
    (src : Upper (d e.src) a) : Upper (d e.dst) (a+e.weight) := by
  have eq : relax d e e.dst = d e.dst := by simpa [improves] using ne
  rw [← eq,relax,if_pos rfl]
  exact (upper_best _ _ _).mpr (.inr ((upper_extend _ _ _).mpr src))

theorem improve_witness {d : Labels n} {e : Arc n} (h : improves d e = true) :
    ∃ a, d e.src = some a ∧ ¬ Upper (d e.dst) (a+e.weight) := by
  have neq : relax d e e.dst ≠ d e.dst := by simpa [improves] using h
  simp only [relax,if_pos rfl] at neq
  cases hs : d e.src with
  | none =>
    rw [hs] at neq
    cases t : d e.dst <;> simp [extend,best,t] at neq
  | some a =>
    refine ⟨a,rfl,?_⟩
    rintro ⟨b,eq,le⟩
    exact neq (by simp [hs,eq,extend,best,min_eq_left le])

theorem Trail.shorten_local {es : List (Arc n)} {s x y v : Fin n} {vs : List (Fin n)} {c : ℤ}
    (h : ¬Affected es s v) (t : Trail es x y vs c) (reach : Reach es s x)
    (after : Reach es y v) :
    ∃ zs d, Trail es x y zs d ∧ zs.Nodup ∧ d ≤ c := by
  induction t with
  | zero x => exact ⟨[x],0,.zero _,by simp,le_rfl⟩
  | @step e y vs c mem tail ih =>
    have reachesDst : Reach es s e.dst := by
      obtain ⟨a,k,w⟩ := reach
      exact ⟨_,_,.step mem w⟩
    obtain ⟨zs,d,q,nd,dc⟩ := ih reachesDst after
    by_cases inZ : e.src ∈ zs
    · obtain ⟨pre,suf,a,b,ids,cost,left,right⟩ := q.split inZ
      have cyc := (Trail.step mem left).walk
      have nonnegative : 0 ≤ e.weight+a := by
        by_contra! neg
        exact h ⟨e.src,reach,⟨_,_,cyc,neg⟩,(show Reach es e.src y from ⟨_,_,(.step mem tail : Trail es e.src y (e.src::vs) (e.weight+c)).walk⟩).trans after⟩
      rw [ids] at nd
      exact ⟨suf,b,right,(List.nodup_append.mp nd).2.1,by omega⟩
    · exact ⟨e.src::zs,e.weight+d,.step mem q,List.nodup_cons.mpr ⟨inZ,nd⟩,by omega⟩

theorem badSeed_affected (es : List (Arc n)) (s v : Fin n) :
    BadSeed es s v → Affected es s v := by
  classical
  rintro ⟨e,em,bad,after⟩
  by_contra h
  obtain ⟨a,exactD,noUpper⟩ := improve_witness bad
  obtain ⟨k,p⟩ := labels_sound es s (n-1) _ _ exactD
  obtain ⟨vs,t⟩ := (Walk.step em p).trail
  obtain ⟨zs,d,q,nd,le⟩ := t.shorten_local h (reach_refl es s) after
  have len := simple_bound zs nd
  obtain ⟨b,eq,low⟩ := bounded_walk_upper q.walk (n-1) (by omega)
  exact noUpper ⟨b,eq,low.trans le⟩

theorem stable_to {es : List (Arc n)} {d : Labels n} {x y v : Fin n} {c : ℤ} {k : ℕ}
    (stable : ∀ e ∈ es, Reach es e.dst v → improves d e = false)
    (p : Walk es x y c k) (after : Reach es y v) {a : ℤ} (ha : Upper (d x) a) :
    Upper (d y) (a+c) := by
  induction p with
  | zero => simpa using ha
  | @step e c k mem q ih =>
    have one : Reach es e.src e.dst := ⟨_,_,Walk.step mem (Walk.zero (es:=es) (s:=e.src))⟩
    have low := ih (one.trans after)
    simpa [Int.add_assoc] using stable_edge (stable e mem after) low

theorem affected_badSeed (es : List (Arc n)) (s v : Fin n) :
    Affected es s v → BadSeed es s v := by
  classical
  rintro ⟨x,⟨a,i,p⟩,⟨c,k,cycle,neg⟩,after⟩
  by_contra h
  let d := labels es s (n-1)
  have st : ∀ e ∈ es, Reach es e.dst v → improves d e = false := by
    intro e mem eafter
    apply Bool.eq_false_iff.mpr
    intro yes
    exact h ⟨e,mem,yes,eafter⟩
  obtain ⟨best,bd,_⟩ := stable_to st p after (source_upper es s (n-1))
  have hh := stable_to st cycle after (a:=best) (by simp [bd])
  have le : best ≤ best+c := by simpa [bd] using hh
  omega

theorem badSeed_iff (es : List (Arc n)) (s v : Fin n) :
    BadSeed es s v ↔ Affected es s v :=
  ⟨badSeed_affected es s v,affected_badSeed es s v⟩

def Marks (n : ℕ) := Fin n → Bool

def seeds (es : List (Arc n)) (s : Fin n) : Marks n :=
  fun v => es.any (fun e => e.dst == v && improves (labels es s (n-1)) e)

def spread (d : Marks n) (e : Arc n) : Marks n :=
  fun v => if v = e.dst then d v || d e.src else d v

def spreadPass (es : List (Arc n)) (a : Marks n) := es.foldl spread a

def negativeMarks (es : List (Arc n)) (s : Fin n) : ℕ → Marks n
  | 0 => seeds es s
  | k+1 => spreadPass es (negativeMarks es s k)

theorem seeds_spec (es : List (Arc n)) (s v : Fin n) :
    seeds es s v = true ↔ ∃ e ∈ es, e.dst = v ∧ improves (labels es s (n-1)) e = true := by
  simp [seeds,List.any_eq_true,Bool.and_eq_true]

theorem spread_sound {es xs : List (Arc n)} {s : Fin n} {d : Marks n}
    (sub : ∀ e ∈ xs, e ∈ es)
    (h : ∀ v, d v = true → BadSeed es s v) :
    ∀ v, spreadPass xs d v = true → BadSeed es s v := by
  induction xs generalizing d with
  | nil => exact h
  | cons e xs ih =>
    apply ih (fun a z => sub a (by simp [z]))
    intro v hv
    by_cases k : v = e.dst
    · subst v
      change spread d e e.dst = true at hv
      simp only [spread,if_pos rfl] at hv
      rcases Bool.or_eq_true_iff.mp hv with a | b
      · exact h _ a
      · obtain ⟨f,mem,bb,q⟩ := h _ b
        have last : Reach es e.src e.dst := ⟨_,_,Walk.step (sub e (by simp)) (Walk.zero (es:=es) (s:=e.src))⟩
        exact ⟨f,mem,bb,q.trans last⟩
    · exact h _ (by simpa [spread,k] using hv)

theorem spread_persist (es : List (Arc n)) (d : Marks n) (v : Fin n) (h : d v = true) :
    spreadPass es d v = true := by
  induction es generalizing d with
  | nil => exact h
  | cons e es ih =>
    apply ih (spread d e)
    by_cases q : v = e.dst
    · subst v; simp [spread,h]
    · simp [spread,q,h]

theorem spread_edge (es : List (Arc n)) (d : Marks n) (e : Arc n) (m : e ∈ es)
    (h : d e.src = true) : spreadPass es d e.dst = true := by
  induction es generalizing d with
  | nil => simp at m
  | cons a xs ih =>
    rcases List.mem_cons.mp m with rfl | m
    · refine spread_persist xs (spread d e) _ ?_
      simp [spread,h]
    · apply ih _ m
      by_cases q : e.src = a.dst
      · rw [spread,if_pos q]; exact Bool.or_eq_true_iff.mpr (.inl h)
      · simpa [spread,q] using h

theorem mark_walk {es : List (Arc n)} {s x y : Fin n} {a : ℤ} {k : ℕ}
    (h : seeds es s x = true) (p : Walk es x y a k) (b : ℕ) (kb : k ≤ b) :
    negativeMarks es s b y = true := by
  induction p generalizing b with
  | zero =>
    induction b with
    | zero => exact h
    | succ b ih => exact spread_persist es _ _ (ih (by omega))
  | @step e a k mem q ih =>
    cases b with
    | zero => omega
    | succ b => exact spread_edge es _ _ mem (ih b (by omega))

theorem Trail.simple_reach {es : List (Arc n)} {x y : Fin n} {vs : List (Fin n)} {c : ℤ}
    (t : Trail es x y vs c) : ∃ zs d, Trail es x y zs d ∧ zs.Nodup := by
  induction t with
  | zero x => exact ⟨[x],0,.zero _,by simp⟩
  | @step e y vs c mem tail ih =>
    obtain ⟨zs,d,q,nd⟩ := ih
    by_cases inZ : e.src ∈ zs
    · obtain ⟨pre,suf,a,b,ids,_,_,right⟩ := q.split inZ
      rw [ids] at nd
      exact ⟨suf,b,right,(List.nodup_append.mp nd).2.1⟩
    · exact ⟨e.src::zs,e.weight+d,.step mem q,List.nodup_cons.mpr ⟨inZ,nd⟩⟩

/-- After seeding relaxable edges, propagate their flags for at most n−1
passes. Exactly the vertices with unbounded distances receive the flag. -/
theorem negativeMarks_correct (es : List (Arc n)) (s v : Fin n) :
    negativeMarks es s (n-1) v = true ↔ Affected es s v := by
  rw [← badSeed_iff]
  constructor
  · have sound (k : ℕ) : ∀ v, negativeMarks es s k v = true → BadSeed es s v := by
      induction k with
      | zero =>
        intro v hv
        obtain ⟨e,em,eq,yes⟩ := (seeds_spec es s v).mp hv
        exact ⟨e,em,yes,eq ▸ reach_refl es e.dst⟩
      | succ k ih => exact spread_sound (fun _ x => x) ih
    exact sound _ _
  · rintro ⟨e,mem,yes,⟨a,k,p⟩⟩
    have seed : seeds es s e.dst = true := (seeds_spec es s _).mpr ⟨e,mem,rfl,yes⟩
    obtain ⟨vs,t⟩ := p.trail
    obtain ⟨zs,d,q,nd⟩ := t.simple_reach
    have small := simple_bound zs nd
    exact mark_walk seed q.walk _ (by omega)

inductive Distance where
  | unreachable
  | finite (d : ℤ)
  | negativeInfinity
  deriving DecidableEq, Repr

def markedDistances (es : List (Arc n)) (s : Fin n) (v : Fin n) : Distance :=
  if negativeMarks es s (n-1) v then .negativeInfinity
  else match labels es s (n-1) v with
    | none => .unreachable
    | some a => .finite a

theorem negativeInfinity_iff (es : List (Arc n)) (s v : Fin n) :
    markedDistances es s v = .negativeInfinity ↔ Affected es s v := by
  rw [← negativeMarks_correct]
  unfold markedDistances
  split
  · simp [*]
  · split <;> simp [*]

theorem unaffected_lower (es : List (Arc n)) (s v : Fin n) (h : ¬Affected es s v)
    {c : ℤ} {k : ℕ} (p : Walk es s v c k) : Upper (labels es s (n-1) v) c := by
  obtain ⟨vs,t⟩ := p.trail
  obtain ⟨zs,d,q,nd,dc⟩ := t.shorten_local h (reach_refl es s) (reach_refl es v)
  have short := simple_bound zs nd
  obtain ⟨x,xe,xd⟩ := bounded_walk_upper q.walk (n-1) (by omega)
  exact ⟨x,xe,xd.trans dc⟩

theorem finite_exact (es : List (Arc n)) (s v : Fin n) (a : ℤ) :
    markedDistances es s v = .finite a ↔
      (∃ k, Walk es s v a k) ∧ (∀ b k, Walk es s v b k → a ≤ b) ∧ ¬Affected es s v := by
  unfold markedDistances
  by_cases mark : negativeMarks es s (n-1) v = true
  · have aff := (negativeMarks_correct es s v).mp mark
    simp [mark,aff]
  · have no : ¬ Affected es s v := fun q => mark ((negativeMarks_correct es s v).mpr q)
    simp only [if_neg mark]
    cases eq : labels es s (n-1) v with
    | none =>
      constructor
      · intro absurd; contradiction
      · rintro ⟨⟨k,p⟩,_,_⟩
        have h := unaffected_lower es s v no p
        simpa [eq] using h
    | some u =>
      simp only [Distance.finite.injEq]
      constructor
      · rintro rfl
        exact ⟨labels_sound es s (n-1) _ _ eq,fun b k p => by
          simpa [eq] using unaffected_lower es s v no p,no⟩
      · rintro ⟨⟨k,p⟩,minimal,_⟩
        have ub : u ≤ a := by simpa [eq] using unaffected_lower es s v no p
        obtain ⟨j,q⟩ := labels_sound es s (n-1) _ _ eq
        exact Int.le_antisymm ub (minimal u j q)

theorem unreachable_exact (es : List (Arc n)) (s v : Fin n) :
    markedDistances es s v = .unreachable ↔ ¬Reach es s v := by
  unfold markedDistances
  by_cases mark : negativeMarks es s (n-1) v = true
  · simp only [if_pos mark]
    have aff := (negativeMarks_correct es s v).mp mark
    obtain ⟨x,p,_,q⟩ := aff
    simp [p.trans q]
  · have no : ¬Affected es s v := fun q => mark ((negativeMarks_correct es s v).mpr q)
    simp only [if_neg mark]
    cases eq : labels es s (n-1) v with
    | none =>
      refine ⟨fun _ => ?_,fun _ => rfl⟩
      rintro ⟨a,k,p⟩
      simpa [eq] using unaffected_lower es s v no p
    | some a =>
      simp [show Reach es s v from by
        obtain ⟨k,p⟩ := labels_sound es s (n-1) _ _ eq
        exact ⟨a,k,p⟩]

end CLRS.ShortestPaths.Bellman
