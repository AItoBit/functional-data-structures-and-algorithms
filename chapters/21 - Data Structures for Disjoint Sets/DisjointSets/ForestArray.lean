import DisjointSets.ForestWorst
import Init.Data.Vector.Lemmas

namespace CLRS.DisjointSets.Forest

/-- Fixed, bounded parent and rank arrays. Cost is measured in indexed
cell operations, with in-place updates when the arrays are unshared. -/
structure ArrayState (n : ℕ) where
  parents : Vector (Fin n) n
  ranks : Vector ℕ n
  cap : ℕ

namespace ArrayState

def view (s : ArrayState n) : State n :=
  ⟨fun x => s.parents[x.val], fun x => s.ranks[x.val], s.cap⟩

def make (n : ℕ) : ArrayState n :=
  ⟨Vector.ofFn id, Vector.replicate n 0, 0⟩

theorem make_view (n : ℕ) : (make n).view = Forest.make n := by
  apply state_ext
  · intro x; simp [view,make,Forest.make]
  · intro x; simp [view,make,Forest.make]
  · rfl

/-- Each visited vertex receives a single indexed write. -/
def rewrites (ps : Vector (Fin n) n) (r : Fin n) (path : List (Fin n)) :
    Vector (Fin n) n :=
  path.foldl (fun ar x => ar.set x.val r) ps

theorem rewrites_get (ps : Vector (Fin n) n) (r : Fin n) (path : List (Fin n)) (x : Fin n) :
    (rewrites ps r path)[x.val] = if x ∈ path then r else ps[x.val] := by
  induction path generalizing ps with
  | nil => simp [rewrites]
  | cons a path ih =>
    change (rewrites (ps.set a.val r) r path)[x.val] = _
    rw [ih,Vector.getElem_set]
    by_cases h : x ∈ path
    · simp [h]
    · by_cases eq : x = a
      · simp [eq]
      · have num : a.val ≠ x.val := fun h => eq (Fin.ext h.symm)
        simp [h,eq,num,Ne.symm num]

def compress (s : ArrayState n) (r : Fin n) (path : List (Fin n)) : ArrayState n :=
  {s with parents := rewrites s.parents r path}

theorem compress_view (s : ArrayState n) (r : Fin n) (path : List (Fin n)) :
    (s.compress r path).view = Forest.compress s.view r path := by
  apply state_ext
  · intro x; exact rewrites_get _ _ _ _
  · intro _; rfl
  · rfl

def find (s : ArrayState n) (x : Fin n) : Option (ArrayState n × Fin n × ℕ) :=
  (followIter (fun x => s.parents[x.val]) (s.cap+1) x []).map fun (r,path) =>
    (s.compress r path,r,path.length+1)

theorem find_view (s : ArrayState n) (x : Fin n) :
    (s.find x).map (fun (t,r,c) => (t.view,r,c)) = s.view.find x := by
  simp only [find, State.find, view, followIter_spec]
  cases follow (fun x => s.parents[x.val]) (s.cap+1) x with
  | none => rfl
  | some out =>
    obtain ⟨r,xs⟩ := out
    have e := compress_view s r xs
    simpa [view] using congrArg (fun t => some (t,r,xs.length+1)) e

def linkTo (s : ArrayState n) (a b : Fin n) (bump : Bool) : ArrayState n :=
  ⟨s.parents.set a.val b,
   if bump then s.ranks.set b.val (s.ranks[b.val]+1) else s.ranks,
   s.cap + if bump then 1 else 0⟩

theorem linkTo_view (s : ArrayState n) (a b : Fin n) (bump : Bool) :
    (s.linkTo a b bump).view = Forest.linkTo s.view a b bump := by
  apply state_ext
  · intro x
    by_cases h : x = a
    · subst x; simp [view,linkTo,Forest.linkTo]
    · have h' : a.val ≠ x.val := fun he => h (Fin.ext he.symm)
      simp [view,linkTo,Forest.linkTo,h,h']
  · intro x
    cases bump with
    | false => simp [view,linkTo,Forest.linkTo]
    | true =>
      by_cases h : x = b
      · subst x; simp [view,linkTo,Forest.linkTo]
      · have h' : b.val ≠ x.val := fun he => h (Fin.ext he.symm)
        simp [view,linkTo,Forest.linkTo,h,h']
  · rfl

def link (s : ArrayState n) (a b : Fin n) : ArrayState n :=
  if a = b then s
  else if s.ranks[b.val] < s.ranks[a.val] then s.linkTo b a false
  else s.linkTo a b (s.ranks[a.val] == s.ranks[b.val])

theorem link_view (s : ArrayState n) (a b : Fin n) : (s.link a b).view = s.view.link a b := by
  by_cases e : a = b
  · simp [link,State.link,e]
  · by_cases h : s.ranks[b.val] < s.ranks[a.val]
    · simp [link,State.link,e,show s.view.rank b < s.view.rank a from h,h,linkTo_view]
    · simp only [link,State.link,if_neg e,if_neg h,
        if_neg (show ¬ s.view.rank b < s.view.rank a from h)]
      exact linkTo_view s a b _

def union (s : ArrayState n) (x y : Fin n) : Option (ArrayState n × ℕ) := do
  let (t,a,c₁) ← s.find x
  let (u,b,c₂) ← t.find y
  some (u.link a b,c₁+c₂+1)

theorem union_view (s : ArrayState n) (x y : Fin n) :
    (s.union x y).map (fun (t,c) => (t.view,c)) = s.view.union x y := by
  have v := find_view s x
  cases h : s.find x with
  | none => simp [h] at v; simp [union,State.union,h,← v,Option.bind]
  | some o =>
    obtain ⟨t,a,c₁⟩ := o
    rw [h] at v
    have w := find_view t y
    cases e : t.find y with
    | none => simp [e] at w; simp [union,State.union,h,e,← v,← w,Option.bind]
    | some out =>
      obtain ⟨u,b,c₂⟩ := out
      rw [e] at w
      simp [union,State.union,h,e,← v,← w,Option.bind,link_view]

end ArrayState
end CLRS.DisjointSets.Forest
