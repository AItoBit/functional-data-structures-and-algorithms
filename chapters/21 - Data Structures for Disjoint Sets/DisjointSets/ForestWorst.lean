import DisjointSets.ForestBatch

namespace CLRS.DisjointSets.Forest

/-- A rank-only find returns its representative and visit count. -/
def State.findRank (s : State n) (x : Fin n) : Option (Fin n × ℕ) :=
  (follow s.parent (s.cap+1) x).map fun (r,xs) => (r,xs.length+1)

theorem State.findRank_root {s : State n} {x : Fin n} (h : s.parent x = x) :
    s.findRank x = some (x,1) := by simp [State.findRank,follow,h]

theorem Walk.follow_exact {p : Fin n → Fin n} {x r : Fin n} {xs : List (Fin n)}
    (w : Walk p x r xs) (fuel : ℕ) (h : xs.length < fuel) :
    follow p fuel x = some (r,xs) := by
  induction w generalizing fuel with
  | root e => cases fuel with
    | zero => simp at h
    | succ k => simp [follow,e]
  | step ne sub ih =>
    cases fuel with
    | zero => simp at h
    | succ k =>
      have lt : _ := ih k (Nat.lt_of_succ_lt_succ h)
      simp [follow,ne,lt]

theorem findRank_log {s : State n} {x r : Fin n} {c : ℕ}
    (hs : s.Valid) (mass : RankMass s) (h : s.findRank x = some (r,c)) :
    c ≤ Nat.log 2 n + 1 := by
  cases e : follow s.parent (s.cap+1) x with
  | none => simp [State.findRank,e] at h
  | some out =>
    obtain ⟨r',xs⟩ := out
    simp [State.findRank,e] at h
    obtain ⟨rfl,rfl⟩ := h
    have w := follow_sound e
    have len := w.rank_le hs
    have log := root_rank_log mass w.root_eq
    omega

/-- A disjoint union of address spaces. The sum of the two fuel bounds
is a valid common bound, and linking within a summand commutes with joining
the disjoint address spaces. -/
def State.join (s : State n) (t : State m) : State (n+m) :=
  ⟨Fin.addCases (fun x => (s.parent x).castAdd m) (fun y => (t.parent y).natAdd n),
   Fin.addCases s.rank t.rank, s.cap+t.cap⟩

@[simp] theorem join_parent_left (s : State n) (t : State m) (x : Fin n) :
    (s.join t).parent (x.castAdd m) = (s.parent x).castAdd m := by simp [State.join]
@[simp] theorem join_parent_right (s : State n) (t : State m) (y : Fin m) :
    (s.join t).parent (y.natAdd n) = (t.parent y).natAdd n := by simp [State.join, Fin.addCases_right]
@[simp] theorem join_rank_left (s : State n) (t : State m) (x : Fin n) :
    (s.join t).rank (x.castAdd m) = s.rank x := by simp [State.join]
@[simp] theorem join_rank_right (s : State n) (t : State m) (y : Fin m) :
    (s.join t).rank (y.natAdd n) = t.rank y := by simp [State.join,Fin.addCases_right]

theorem state_ext {s t : State n} (p : ∀ x, s.parent x = t.parent x)
    (r : ∀ x, s.rank x = t.rank x) (c : s.cap = t.cap) : s = t := by
  cases s; cases t
  exact congrArg₂ (fun x y => State.mk x y _) (funext p) (funext r) |>.trans
    (congrArg (State.mk _ _) c)

@[simp] theorem join_make (n m : ℕ) : (make n).join (make m) = make (n+m) := by
  apply state_ext
  · intro x
    refine Fin.addCases (fun a => ?_) (fun b => ?_) x <;> simp [make]
  · intro x
    refine Fin.addCases (fun a => ?_) (fun b => ?_) x <;> simp [make]
  · rfl

theorem castAdd_ne_natAdd (x : Fin n) (y : Fin m) : x.castAdd m ≠ y.natAdd n := by
  intro eq
  have v := congrArg Fin.val eq
  simp at v
  have lt := x.isLt
  omega

@[simp] theorem castAdd_eq_iff (x y : Fin n) (m : ℕ) :
    x.castAdd m = y.castAdd m ↔ x = y := by
  constructor
  · intro e; exact Fin.ext (congrArg (fun z : Fin (n+m) => z.val) e)
  · intro e; rw [e]

@[simp] theorem natAdd_eq_iff (x y : Fin m) (n : ℕ) :
    x.natAdd n = y.natAdd n ↔ x = y := by
  constructor
  · intro e
    apply Fin.ext
    have e' := congrArg Fin.val e
    simpa using e'
  · intro e; rw [e]

theorem linkTo_join_left (s : State n) (t : State m) (a b : Fin n) (bump : Bool) :
    linkTo (s.join t) (a.castAdd m) (b.castAdd m) bump = (linkTo s a b bump).join t := by
  apply state_ext
  · intro x
    refine Fin.addCases (fun u => ?_) (fun v => ?_) x
    · by_cases eq : u = a <;> simp [linkTo,eq]
    · simp [linkTo, Ne.symm (castAdd_ne_natAdd a v)]
  · intro x
    refine Fin.addCases (fun u => ?_) (fun v => ?_) x
    · simp [linkTo]
    · simp [linkTo, Ne.symm (castAdd_ne_natAdd b v)]
  · simp [linkTo,State.join]
    omega

theorem linkTo_join_right (s : State n) (t : State m) (a b : Fin m) (bump : Bool) :
    linkTo (s.join t) (a.natAdd n) (b.natAdd n) bump = s.join (linkTo t a b bump) := by
  apply state_ext
  · intro x
    refine Fin.addCases (fun u => ?_) (fun v => ?_) x
    · simp [linkTo, castAdd_ne_natAdd u a]
    · by_cases eq : v = a <;> simp [linkTo,eq]
  · intro x
    refine Fin.addCases (fun u => ?_) (fun v => ?_) x
    · simp [linkTo, castAdd_ne_natAdd u b]
    · simp [linkTo]
  · simp [linkTo,State.join]
    omega

theorem link_join_left (s : State n) (t : State m) (a b : Fin n) :
    (s.join t).link (a.castAdd m) (b.castAdd m) = (s.link a b).join t := by
  by_cases e : a = b
  · simp [State.link,e]
  · by_cases r : s.rank b < s.rank a <;>
      simp [State.link,e,r,linkTo_join_left]

theorem link_join_right (s : State n) (t : State m) (a b : Fin m) :
    (s.join t).link (a.natAdd n) (b.natAdd n) = s.join (t.link a b) := by
  by_cases e : a = b
  · simp [State.link,e]
  · by_cases r : t.rank b < t.rank a <;>
      simp [State.link,e,r,linkTo_join_right]

/-- Every counted step is a distinct-root union, so running FIND twice on
the two supplied root addresses would leave the parent maps unchanged. -/
inductive LinkRun : State n → State n → ℕ → Prop
  | nil : LinkRun s s 0
  | snoc : LinkRun s t k → t.parent a = a → t.parent b = b → a ≠ b →
      LinkRun s (t.link a b) (k+1)

theorem LinkRun.trans {s t u : State n} {a b : ℕ}
    (p : LinkRun s t a) (q : LinkRun t u b) : LinkRun s u (a+b) := by
  induction q with
  | nil => simpa
  | snoc _ h j e ih => simpa [Nat.add_assoc] using LinkRun.snoc ih h j e

theorem LinkRun.left {s t : State n} {k : ℕ} (p : LinkRun s t k) (v : State m) :
    LinkRun (s.join v) (t.join v) k := by
  induction p with
  | nil => exact .nil
  | @snoc t k a b h ha hb ab ih =>
    rw [← link_join_left]
    exact .snoc ih (by simp [ha]) (by simp [hb]) (by simpa using ab)

theorem LinkRun.right {s t : State m} {k : ℕ} (p : LinkRun s t k) (v : State n) :
    LinkRun (v.join s) (v.join t) k := by
  induction p with
  | nil => exact .nil
  | @snoc t k a b h ha hb ab ih =>
    rw [← link_join_right]
    exact .snoc ih (by simp [ha]) (by simp [hb]) (by simpa using ab)

theorem LinkRun.valid {s t : State n} {k : ℕ} (p : LinkRun s t k) (h : s.Valid) : t.Valid := by
  induction p with
  | nil => exact h
  | snoc h ha hb _ ih => exact link_valid ih ha hb

/-- A finite parent path to a named vertex, where that vertex need not itself
be a root. -/
inductive Prefix (p : Fin n → Fin n) : Fin n → Fin n → List (Fin n) → Prop
  | nil : Prefix p x x []
  | cons : p x ≠ x → Prefix p (p x) y xs → Prefix p x y (x::xs)

theorem Walk.toPrefix {p : Fin n → Fin n} {a b : Fin n} {xs : List (Fin n)}
    (w : Walk p a b xs) : Prefix p a b xs := by
  induction w with
  | root => exact .nil
  | step ne _ ih => exact .cons ne ih

theorem Prefix.map {p : Fin n → Fin n} {q : Fin m → Fin m} {a b : Fin n} {xs : List (Fin n)}
    (pr : Prefix p a b xs) (g : Fin n → Fin m)
    (inj : Function.Injective g) (e : ∀ x ∈ xs, q (g x) = g (p x)) :
    Prefix q (g a) (g b) (xs.map g) := by
  induction pr with
  | nil => exact .nil
  | @cons a b xs ne pr ih =>
    have ep := e a (by simp)
    exact .cons (fun h => ne (inj (ep ▸ h)))
      (ep.symm ▸ ih (fun x hx => e x (List.mem_cons_of_mem _ hx)))

theorem Prefix.appendWalk {p : Fin n → Fin n} {a b c : Fin n} {xs ys : List (Fin n)}
    (pr : Prefix p a b xs) (w : Walk p b c ys) : Walk p a c (xs ++ ys) := by
  induction pr with
  | nil => exact w
  | cons ne pr ih => exact .step ne (ih w)

/-- Exercise 21.3-3. Equal-rank unions of two copies of the previous tree
realize a rank-`k` representative and a node at depth `k`. -/
theorem rankOnly_family (k : ℕ) :
    ∃ (s : State (2^k)) (x r : Fin (2^k)) (xs : List (Fin (2^k))),
      LinkRun (make (2^k)) s (2^k-1) ∧ s.rank r = k ∧
        Walk s.parent x r xs ∧ xs.length = k := by
  induction k with
  | zero =>
    exact ⟨make 1,0,0,[],.nil,rfl,.root rfl,rfl⟩
  | succ k ih =>
    obtain ⟨s,x,r,xs,run,rk,walk,len⟩ := ih
    rw [Nat.pow_succ,Nat.mul_two]
    let left := r.castAdd (2^k)
    let right := r.natAdd (2^k)
    let t := s.join s
    let u := t.link left right
    have ha : t.parent left = left := by simp [t,left,walk.root_eq]
    have hb : t.parent right = right := by
      change (s.join s).parent (r.natAdd _) = r.natAdd _
      rw [join_parent_right,walk.root_eq]
    have ab : left ≠ right := castAdd_ne_natAdd _ _
    have run' := (run.left (make (2^k))).trans (run.right s)
    rw [join_make] at run'
    have run'' := LinkRun.snoc run' ha hb ab
    have num : (2^k-1)+(2^k-1)+1 = 2^k+2^k-1 := by
      have pos : 0 < 2^k := Nat.pow_pos (by decide)
      omega
    rw [num] at run''
    have rightRank : t.rank right = s.rank r := join_rank_right s s r
    have leftRank : t.rank left = s.rank r := join_rank_left s s r
    have udef : u = linkTo t left right true := by
      simp [u,State.link,ab,leftRank,rightRank]
    have ur : u.parent right = right := by rw [udef]; simp [linkTo,Ne.symm ab,hb]
    have ul : u.parent left = right := by rw [udef]; simp [linkTo]
    refine ⟨u,x.castAdd (2^k),right,xs.map (fun v => v.castAdd (2^k)) ++ [left],run'',?_,?_,by simp [len]⟩
    · rw [udef]; simp [linkTo,rightRank,rk]
    · have stay : ∀ v ∈ xs, u.parent (v.castAdd (2^k)) = (s.parent v).castAdd (2^k) := by
        intro v hv
        have vr : v ≠ r := fun e => walk.member_not_root (e ▸ hv) walk.root_eq
        rw [udef]
        simp [linkTo,t,left,vr]
      have p := walk.toPrefix.map (fun v => v.castAdd (2^k))
        (fun _ _ h => (castAdd_eq_iff _ _ _).mp h) stay
      refine p.appendWalk (.step (by rw [ul]; exact Ne.symm ab) ?_)
      rw [ul]
      exact .root ur

theorem rankOnly_repeated_find (k f : ℕ) :
    ∃ (s : State (2^k)) (x r : Fin (2^k)),
      LinkRun (make (2^k)) s (2^k-1) ∧ s.findRank x = some (r,k+1) ∧
        ((List.replicate f x).map (fun q => (s.findRank q).map Prod.snd)).length = f ∧
        (((List.replicate f x).filterMap fun q => (s.findRank q).map Prod.snd).sum = f*(k+1)) := by
  obtain ⟨s,x,r,xs,run,rk,walk,len⟩ := rankOnly_family k
  have valid := run.valid (make_valid _)
  have cap := valid.1 r
  have e : s.findRank x = some (r,k+1) := by
    have enough : xs.length < s.cap+1 := by omega
    simp [State.findRank,walk.follow_exact _ enough,len]
  refine ⟨s,x,r,run,e,by simp,?_⟩
  induction f with
  | zero => simp
  | succ f ih => simp [List.replicate_succ,e,ih,Nat.succ_mul,Nat.add_comm]

end CLRS.DisjointSets.Forest
