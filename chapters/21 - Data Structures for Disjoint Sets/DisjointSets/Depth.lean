import DisjointSets.Forest
import Mathlib.Algebra.Order.Ring.Int

namespace CLRS.DisjointSets.Depth

open Forest (Walk Reach)

structure Weighted (n : ℕ) where
  forest : Forest.State n
  delta : Fin n → ℤ

/-- All addresses begin as independent singleton trees. -/
def make (n : ℕ) : Weighted n := ⟨Forest.make n, fun _ => 0⟩

/-- The offsets telescope to the represented depth, including the offset
stored at the representative. Offsets can be negative. -/
def Weighted.Realizes (s : Weighted n) (depth : Fin n → ℤ) : Prop :=
  ∀ x, s.delta x =
    if s.forest.parent x = x then depth x else depth x - depth (s.forest.parent x)

theorem make_realizes (n : ℕ) : Weighted.Realizes (make n) (fun _ => 0) := by
  intro x
  simp [make,Forest.make]

def labels (d : Fin n → ℤ) : List (Fin n) → ℤ × List (Fin n × ℤ)
  | [] => (0,[])
  | x::xs =>
    let tail := labels d xs
    (d x + tail.1,(x,d x+tail.1)::tail.2)

theorem labels_spec {s : Weighted n} {D : Fin n → ℤ} (inv : s.Realizes D)
    {x r : Fin n} {path : List (Fin n)} (p : Walk s.forest.parent x r path) :
    (labels s.delta path).1 = D x-D r ∧
      ∀ y w, (y,w) ∈ (labels s.delta path).2 → w = D y-D r := by
  induction p with
  | root => simp [labels]
  | @step x r xs ne _ ih =>
    have e := inv x
    rw [if_neg ne] at e
    have d : s.delta x + (labels s.delta xs).1 = D x-D r := by
      rw [ih.1,e]
      omega
    refine ⟨d, ?_⟩
    intro y w h
    simp only [labels,List.mem_cons] at h
    rcases h with h | h
    · obtain ⟨q,q'⟩ := Prod.mk.inj h
      rw [q, q']
      exact d
    · exact ih.2 y w h

theorem labels_keys (d : Fin n → ℤ) (path : List (Fin n)) :
    ((labels d path).2.map Prod.fst) = path := by
  induction path with
  | nil => rfl
  | cons x xs ih => simp [labels,ih]

def lookup (x : Fin n) : List (Fin n × ℤ) → Option ℤ
  | [] => none
  | (y,w)::ls => if x = y then some w else lookup x ls

theorem lookup_sound (x : Fin n) (w : ℤ) (es : List (Fin n × ℤ))
    (h : lookup x es = some w) : (x,w) ∈ es := by
  induction es with
  | nil => simp [lookup] at h
  | cons e es ih =>
    obtain ⟨y,v⟩ := e
    by_cases xy : x = y
    · simp [lookup,xy] at h
      simp [xy,h]
    · exact List.mem_cons_of_mem _ (ih (by simpa [lookup,xy] using h))

theorem lookup_total (x : Fin n) (es : List (Fin n × ℤ)) (h : x ∈ es.map Prod.fst) :
    ∃ w, lookup x es = some w := by
  induction es with
  | nil => simp at h
  | cons e es ih =>
    obtain ⟨y,v⟩ := e
    simp only [List.map_cons,List.mem_cons] at h
    by_cases xy : x = y
    · exact ⟨v,by simp [lookup,xy]⟩
    · obtain ⟨w,e⟩ := ih (h.resolve_left xy)
      exact ⟨w,by simpa [lookup,xy] using e⟩

def compress (s : Weighted n) (r : Fin n) (path : List (Fin n)) : Weighted n :=
  ⟨Forest.compress s.forest r path, fun x => (lookup x (labels s.delta path).2).getD (s.delta x)⟩

theorem compress_realizes {s : Weighted n} {D : Fin n → ℤ} (inv : s.Realizes D)
    {x r : Fin n} {path : List (Fin n)} (p : Walk s.forest.parent x r path) :
    (compress s r path).Realizes D := by
  intro y
  by_cases mem : y ∈ path
  · have ne : r ≠ y := fun e => p.member_not_root mem (e ▸ p.root_eq)
    obtain ⟨w,e⟩ := lookup_total y (labels s.delta path).2 (by simpa [labels_keys] using mem)
    have h := (labels_spec inv p).2 _ _ (lookup_sound y w _ e)
    simp [compress,Forest.compress,mem,ne,e,h]
  · have e : lookup y (labels s.delta path).2 = none := by
      cases h : lookup y (labels s.delta path).2 with
      | none => rfl
      | some w =>
        have k : y ∈ (labels s.delta path).2.map Prod.fst :=
          List.mem_map.mpr ⟨(y,w),lookup_sound y w _ h,rfl⟩
        exact (mem (by simpa [labels_keys] using k)).elim
    simpa [compress,Forest.compress,mem,e] using inv y

/-- A find performs one downward fold over the saved path and a weighted
compression back to its representative. The cost field counts node
visits in the abstract mutable-field model. -/
def findDepth (s : Weighted n) (x : Fin n) : Option (Weighted n × Fin n × ℤ × ℕ) :=
  (Forest.follow s.forest.parent (s.forest.cap+1) x).map fun (r,path) =>
    (compress s r path,r,(labels s.delta path).1+s.delta r,path.length+1)

theorem find_depth_total {s : Weighted n} (hs : s.forest.Valid) (x : Fin n) :
    ∃ s' r d c, findDepth s x = some (s',r,d,c) := by
  obtain ⟨r,path,e⟩ := Forest.follow_total hs x (s.forest.cap+1) (by omega)
  simp [findDepth,e]

theorem find_depth_spec {s u : Weighted n} {D : Fin n → ℤ} (inv : s.Realizes D)
    (hs : s.forest.Valid) {x r : Fin n} {d : ℤ} {cost : ℕ}
    (h : findDepth s x = some (u,r,d,cost)) :
    d = D x ∧ u.Realizes D ∧ u.forest.Valid ∧
      Reach s.forest.parent x r ∧ u.forest.parent r = r ∧
      (∀ y q, Reach u.forest.parent y q ↔ Reach s.forest.parent y q) ∧
      ∃ path, Walk s.forest.parent x r path ∧ cost = path.length+1 := by
  cases e : Forest.follow s.forest.parent (s.forest.cap+1) x with
  | none => simp [findDepth,e] at h
  | some out =>
    obtain ⟨root,path⟩ := out
    simp [findDepth,e] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    have p := Forest.follow_sound e
    have eq := inv root
    rw [if_pos p.root_eq] at eq
    have z := (labels_spec inv p).1
    have base := Forest.find_spec hs
      (x := x) (s':= Forest.compress s.forest root path) (r:=root) (c:=path.length+1)
      (by simp [Forest.State.find,e])
    have nr : root ∉ path := fun hr => p.member_not_root hr p.root_eq
    refine ⟨by omega,compress_realizes inv p,base.1,⟨path,p⟩,?_,base.2.2.2.2,⟨path,p,rfl⟩⟩
    simp [compress,Forest.compress,nr,p.root_eq]


/-- The semantic effect of attaching a component. All its members gain
the same depth, while other components keep their old depth. -/
noncomputable def shifted (s : Weighted n) (source : Fin n) (extra : ℤ)
    (D : Fin n → ℤ) (x : Fin n) : ℤ :=
  by classical exact if Reach s.forest.parent x source then D x+extra else D x

theorem reach_edge {p : Fin n → Fin n} {x a : Fin n} (nx : p x ≠ x) :
    Reach p x a ↔ Reach p (p x) a := by
  constructor
  · rintro ⟨path,w⟩
    cases w with
    | root e => exact (nx e).elim
    | step _ tail => exact ⟨_,tail⟩
  · rintro ⟨path,w⟩
    exact ⟨x::path,.step nx w⟩

theorem shifted_source {s : Weighted n} {a : Fin n} (ha : s.forest.parent a = a)
    (extra : ℤ) (D : Fin n → ℤ) : shifted s a extra D a = D a+extra := by
  classical
  have r : Reach s.forest.parent a a := ⟨[],.root ha⟩
  simp [shifted,r]

theorem shifted_other_root {s : Weighted n} {a b : Fin n} (ne : b ≠ a)
    (hb : s.forest.parent b = b) (extra : ℤ) (D : Fin n → ℤ) :
    shifted s a extra D b = D b := by
  classical
  have no : ¬ Reach s.forest.parent b a := by
    rintro ⟨path,w⟩
    exact ne (Walk.unique (.root hb) w)
  simp [shifted,no]

theorem shifted_edge {s : Weighted n} {a x : Fin n} (hx : s.forest.parent x ≠ x)
    (extra : ℤ) (D : Fin n → ℤ) :
    shifted s a extra D x - shifted s a extra D (s.forest.parent x) =
      D x - D (s.forest.parent x) := by
  classical
  have eq := reach_edge (a:=a) hx
  by_cases e : Reach s.forest.parent x a
  · simp [shifted,e,eq.mp e]
  · simp [shifted,e,not_congr eq |>.mp e]

/-- Link one representative under the other and set their offsets using
their absolute depths after grafting. All other fields are unchanged. -/
def linkDepth (s : Weighted n) (los win : Fin n) (bump : Bool)
    (loseDepth winDepth : ℤ) : Weighted n :=
  ⟨Forest.linkTo s.forest los win bump,
   fun x => if x = los then loseDepth-winDepth else if x = win then winDepth else s.delta x⟩

theorem linkDepth_realizes {s : Weighted n} {los win src : Fin n} {D : Fin n → ℤ}
    (inv : s.Realizes D) (ne : los ≠ win)
    (hw : s.forest.parent win = win) (srcs : src = los ∨ src = win)
    (extra da db : ℤ)
    (el : shifted s src extra D los = da) (ew : shifted s src extra D win = db) :
    (linkDepth s los win bump da db).Realizes (shifted s src extra D) := by
  intro x
  by_cases xl : x = los
  · subst x
    simp [linkDepth,Forest.linkTo,Ne.symm ne,el,ew]
  by_cases xw : x = win
  · subst x
    simp [linkDepth,Forest.linkTo,xl,hw,ew]
  have xsrc : x ≠ src := by rcases srcs with rfl | rfl <;> assumption
  by_cases hr : s.forest.parent x = x
  · have eq := shifted_other_root xsrc hr extra D
    simpa [linkDepth,Forest.linkTo,xl,xw,hr,eq] using inv x
  · have eq := shifted_edge (a:=src) hr extra D
    simpa [linkDepth,Forest.linkTo,xl,xw,hr,eq] using inv x

def link (s : Weighted n) (source target : Fin n) (extra : ℤ) : Weighted n :=
  if s.forest.rank target < s.forest.rank source then
    linkDepth s target source false (s.delta target) (s.delta source+extra)
  else
    linkDepth s source target (s.forest.rank source == s.forest.rank target)
      (s.delta source+extra) (s.delta target)

theorem link_forest (s : Weighted n) (a b : Fin n) (extra : ℤ) (ne : a ≠ b) :
    (link s a b extra).forest = s.forest.link a b := by
  simp only [Forest.State.link,if_neg ne,link]
  split <;> rfl

theorem link_realizes {s : Weighted n} {D : Fin n → ℤ} {a b : Fin n} (inv : s.Realizes D)
    (ne : a ≠ b) (ha : s.forest.parent a = a) (hb : s.forest.parent b = b) (extra : ℤ) :
    (link s a b extra).Realizes (shifted s a extra D) := by
  have olda : s.delta a = D a := by simpa [ha] using inv a
  have oldb : s.delta b = D b := by simpa [hb] using inv b
  have da := (shifted_source ha extra D).trans (congrArg (· + extra) olda.symm)
  have db := (shifted_other_root (Ne.symm ne) hb extra D).trans oldb.symm
  unfold link
  split
  · exact linkDepth_realizes inv (Ne.symm ne) ha (.inr rfl) _ _ _ db da
  · exact linkDepth_realizes inv ne hb (.inl rfl) _ _ _ da db

/-- The source must have logical depth zero and the target must lie in a
different component. The physical representative need not be the logical
root. Two weighted finds are followed by one rank-directed link. -/
def graft (s : Weighted n) (root target : Fin n) : Option (Weighted n × ℕ) := do
  let (s₁,a,da,ca) ← findDepth s root
  let (s₂,b,db,cb) ← findDepth s₁ target
  if a = b ∨ da ≠ 0 then none
  else some (link s₂ a b (db+1), ca+cb+1)

theorem shifted_congr {s t : Weighted n} {a : Fin n}
    (e : ∀ y, Reach s.forest.parent y a ↔ Reach t.forest.parent y a)
    (extra : ℤ) (D : Fin n → ℤ) : shifted s a extra D = shifted t a extra D := by
  classical
  funext x
  simp [shifted,e x]

theorem graft_spec {s u : Weighted n} {D : Fin n → ℤ}
    (inv : s.Realizes D) (hs : s.forest.Valid) {r v : Fin n} {cost : ℕ}
    (h : graft s r v = some (u,cost)) :
    u.forest.Valid ∧
    ∃ (a b : Fin n) (left right : List (Fin n)) (s₁ : Weighted n),
      Walk s.forest.parent r a left ∧ Walk s₁.forest.parent v b right ∧
      a ≠ b ∧ D r = 0 ∧ u.Realizes (shifted s a (D v+1) D) ∧
      cost = left.length + right.length + 3 := by
  cases e₁ : findDepth s r with
  | none => simp [graft,e₁] at h
  | some out =>
    obtain ⟨s₁,a,da,ca⟩ := out
    cases e₂ : findDepth s₁ v with
    | none => simp [graft,e₁,e₂] at h
    | some out =>
      obtain ⟨s₂,b,db,cb⟩ := out
      by_cases good : a = b ∨ da ≠ 0
      · simp [graft,e₁,e₂,good] at h
      · simp [graft,e₁,e₂,good] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨dA,ia,va,ra,roota,la,pa,wa,rfl⟩ := find_depth_spec inv hs e₁
        obtain ⟨dB,ib,vb,rb,rootb,lb,pb,wb,rfl⟩ := find_depth_spec ia va e₂
        have ne : a ≠ b := fun e => good (.inl e)
        have hda : da = 0 := Classical.byContradiction (fun e => good (.inr e))
        have aa : s₂.forest.parent a = a := by
          obtain ⟨xs,w⟩ := (lb a a).mpr ⟨[],.root roota⟩
          exact w.root_eq
        have real := link_realizes ib ne aa rootb (db+1)
        have shiftEq := shifted_congr (fun y => (lb y a).trans (la y a)) (db+1) D
        rw [shiftEq] at real
        have real' : (link s₂ a b (db+1)).Realizes (shifted s a (D v+1) D) := by simpa only [dB] using real
        refine ⟨?_,a,b,pa,pb,s₁,wa,wb,ne,dA ▸ hda,real',by omega⟩
        rw [link_forest _ _ _ _ ne]
        exact Forest.link_valid vb aa rootb

end CLRS.DisjointSets.Depth
