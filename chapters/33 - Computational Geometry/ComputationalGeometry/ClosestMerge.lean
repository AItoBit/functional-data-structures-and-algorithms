import ComputationalGeometry.ClosestSeven
import Mathlib.Data.Real.Sqrt

namespace CLRS.ComputationalGeometry.Closest

variable {α β : Type}

theorem mem_pairs_map {xs : List α} {a b : α} (f : α → β) (h : (a,b) ∈ pairs xs) :
    (f a,f b) ∈ pairs (xs.map f) :=
  pairs_sublist.mpr ((pairs_sublist.mp h).map f)

theorem unordered_of_two_mem {xs : List α} {a b : α} (ha : a ∈ xs) (hb : b ∈ xs)
    (ne : a ≠ b) : UnorderedIn xs (a,b) := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl|a
    · have h : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm ne)
      exact Or.inl (mem_pairs_cons.mpr (Or.inl ⟨rfl,h⟩))
    · rcases List.mem_cons.mp hb with rfl|b
      · exact Or.inr (mem_pairs_cons.mpr (Or.inl ⟨rfl,a⟩))
      · rcases ih a b with h|h
        · exact Or.inl (mem_pairs_cons.mpr (Or.inr h))
        · exact Or.inr (mem_pairs_cons.mpr (Or.inr h))

theorem unordered_from_split {l r : List α} {c : α × α}
    (h : UnorderedIn (l++r) c) :
    UnorderedIn l c ∨ UnorderedIn r c ∨ c ∈ across l r ∨ c.swap ∈ across l r := by
  rcases h with h|h
  · rcases mem_pairs_split.mp h with l|r|cross
    · exact Or.inl (Or.inl l)
    · exact Or.inr (Or.inl (Or.inl r))
    · exact Or.inr (Or.inr (Or.inl cross))
  · rcases mem_pairs_split.mp h with l|r|cross
    · exact Or.inl (Or.inr l)
    · exact Or.inr (Or.inl (Or.inr r))
    · exact Or.inr (Or.inr (Or.inr cross))

theorem unordered_in_left {l r : List α} {c : α × α} (h : UnorderedIn l c) :
    UnorderedIn (l++r) c :=
  h.elim (fun l => Or.inl (mem_pairs_split.mpr (Or.inl l)))
    (fun l => Or.inr (mem_pairs_split.mpr (Or.inl l)))

theorem unordered_in_right {l r : List α} {c : α × α} (h : UnorderedIn r c) :
    UnorderedIn (l++r) c :=
  h.elim (fun r => Or.inl (mem_pairs_split.mpr (Or.inr (Or.inl r))))
    (fun r => Or.inr (mem_pairs_split.mpr (Or.inr (Or.inl r))))

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def yOrder (a b : Point K) : Bool := decide (a.2 ≤ b.2)

def tagOrder (a b : TaggedPoint K) : Bool := yOrder a.2 b.2

def mergedTags (yl yr : List (Point K)) : List (TaggedPoint K) :=
  (yl.map (false,·)).merge (yr.map (true,·)) tagOrder

theorem mergeTags_perm (yl yr : List (Point K)) :
    (mergedTags yl yr).Perm ((yl.map (false,·)) ++ (yr.map (true,·))) :=
  List.merge_perm_append tagOrder

theorem mergedTags_sorted {yl yr : List (Point K)}
    (hl : yl.Pairwise (fun a b => a.2≤b.2)) (hr : yr.Pairwise (fun a b => a.2≤b.2)) :
    (mergedTags yl yr).Pairwise (fun a b => a.2.2≤b.2.2) := by
  have hl' : ((yl.map (false,·))).Pairwise (fun a b : TaggedPoint K => tagOrder a b = true) := by
    rw [List.pairwise_map]
    simpa only [tagOrder,yOrder,decide_eq_true_eq] using hl
  have hr' : ((yr.map (true,·))).Pairwise (fun a b : TaggedPoint K => tagOrder a b = true) := by
    rw [List.pairwise_map]
    simpa only [tagOrder,yOrder,decide_eq_true_eq] using hr
  have h := List.sorted_merge (le:=fun (a b : TaggedPoint K) => tagOrder a b) 
    (fun a b c ab bc => decide_eq_true (of_decide_eq_true ab |>.trans (of_decide_eq_true bc)))
    (fun a b => by simpa [tagOrder,yOrder] using le_total a.2.2 b.2.2) _ _ hl' hr'
  simpa only [tagOrder,yOrder,decide_eq_true_eq] using h

theorem mergedTags_points (yl yr : List (Point K)) :
    ((mergedTags yl yr).map Prod.snd).Perm (yl++yr) := by
  simpa [List.map_append,List.map_map,Function.comp_def] using (mergeTags_perm yl yr).map Prod.snd

def taggedStrip (cut d : K) (yl yr : List (Point K)) : List (TaggedPoint K) :=
  (mergedTags yl yr).filter (fun a => decide ((a.2.1-cut)^2 < d))

def candidatesSeven (cut d : K) (yl yr : List (Point K)) : List (Candidate K) :=
  (followingSeven (taggedStrip cut d yl yr)).map (fun c => (c.1.2,c.2.2))

theorem mem_candidates_valid (cut d : K) (yl yr : List (Point K)) (c : Candidate K)
    (hc : c ∈ candidatesSeven cut d yl yr) : UnorderedIn (yl++yr) c := by
  obtain ⟨⟨a,b⟩,hp,rfl⟩ := List.mem_map.mp hc
  have pair := followingSeven_subset hp
  have sub : List.Sublist (taggedStrip cut d yl yr) (mergedTags yl yr) :=
    List.filter_sublist ..
  have mapped := ((pairs_sublist.mp pair).trans sub).map Prod.snd
  exact (unordered_perm (mergedTags_points yl yr) _).mp (Or.inl (pairs_sublist.mpr mapped))

theorem candidatesSeven_count (cut d : K) (yl yr : List (Point K)) :
    (candidatesSeven cut d yl yr).length ≤ 7*(yl.length+yr.length) := by
  unfold candidatesSeven
  rw [List.length_map]
  apply (following_length _).trans
  apply Nat.mul_le_mul_left
  apply (List.length_filter_le _ _).trans
  have h := (mergeTags_perm yl yr).length_eq
  simpa using h.le

def combineSeven (cut : K) (best : Option (Candidate K)) (yl yr : List (Point K)) :
    Option (Candidate K) :=
  match best with
  | none => select euclidean.cost (pairs (yl++yr))
  | some v => minimum euclidean.cost (some v)
      (select euclidean.cost (candidatesSeven cut (euclidean.cost v) yl yr))

theorem strip_intersects (a b : Point K) (δ cut : K) (hd : 0 < δ)
    (ha : a.1 ≤ cut) (hb : cut ≤ b.1) (close : distanceSq a b < δ^2) :
    (a.1-cut)^2 < δ^2 ∧ (b.1-cut)^2 < δ^2 := euclidean.strip ha hb close

theorem box_of_strip {cut δ : K} (hd : 0 < δ) {a : TaggedPoint K}
    (horiz : if a.1 then cut ≤ a.2.1 else a.2.1 ≤ cut)
    (near : (a.2.1-cut)^2 < δ^2) : InStrip cut δ a := by
  have abs := (sq_le_sq.mp near.le)
  rw [abs_of_pos hd] at abs
  obtain ⟨l,r⟩ := abs_le.mp abs
  obtain ⟨side,p⟩ := a
  cases side <;> simp [InStrip,leftEdge] at horiz ⊢
  · constructor <;> linarith
  · constructor <;> linarith

private theorem separation (yl yr : List (Point K)) (δ : K) (out : Candidate K)
    (hδ : distanceSq out.1 out.2 = δ^2)
    (h : Selects euclidean.cost (some out) (fun c => UnorderedIn yl c ∨ UnorderedIn yr c)) :
    (mergedTags yl yr).Pairwise (fun a b => a.1=b.1 → δ^2 ≤ distanceSq a.2 b.2) := by
  have inSide (c : Candidate K) (hc : UnorderedIn yl c ∨ UnorderedIn yr c) :
      δ^2 ≤ distanceSq c.1 c.2 := by
    obtain ⟨v,e,le⟩ := h.2 c hc
    cases e
    simpa [euclidean,hδ] using le
  have app :
      ((yl.map (false,·)) ++ yr.map (true,·)).Pairwise
        (fun a b : TaggedPoint K => a.1=b.1 → δ^2 ≤ distanceSq a.2 b.2) := by
    refine List.pairwise_append.mpr ⟨?_,?_,?_⟩
    · rw [List.pairwise_map,List.pairwise_iff_forall_sublist]
      intro a b sub _
      exact inSide (a,b) (Or.inl (Or.inl (pairs_sublist.mpr sub)))
    · rw [List.pairwise_map,List.pairwise_iff_forall_sublist]
      intro a b sub _
      exact inSide (a,b) (Or.inr (Or.inl (pairs_sublist.mpr sub)))
    · intro a ha b hb
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
      simp
  exact app.perm (mergeTags_perm yl yr).symm (fun {a b} h e => by
    rw [distanceSq_swap]
    exact h e.symm)

theorem combineSeven_correct (cut : K) (yl yr : List (Point K)) (best : Option (Candidate K))
    (hbest : Selects euclidean.cost best (fun c => UnorderedIn yl c ∨ UnorderedIn yr c))
    (hl : ∀ a ∈ yl, a.1 ≤ cut) (hr : ∀ a ∈ yr, cut ≤ a.1)
    (sl : yl.Pairwise (fun a b => a.2 ≤ b.2)) (sr : yr.Pairwise (fun a b => a.2 ≤ b.2))
    (root : ∀ v : Candidate K, ∃ d : K, 0 ≤ d ∧ euclidean.cost v = d^2) :
    Selects euclidean.cost (combineSeven cut best yl yr) (UnorderedIn (yl++yr)) := by
  cases best with
  | none => exact selects_unordered euclidean_symmetric (select_correct _ _)
  | some v =>
    obtain ⟨δ,hn,hv⟩ := root v
    let d := euclidean.cost v
    let xs := taggedStrip cut d yl yr
    let cs := candidatesSeven cut d yl yr
    have H := minimum_selects euclidean.cost hbest (select_correct euclidean.cost cs)
    constructor
    · intro c hc
      have hh := H.1 c hc
      rcases hh with (a|b)|cross
      · exact unordered_in_left a
      · exact unordered_in_right b
      · exact mem_candidates_valid cut d yl yr c cross
    · intro c hc
      have transfer (out : Candidate K) (e : out ∈ cs) (le : euclidean.cost out ≤ euclidean.cost c) :
          ∃ a, combineSeven cut (some v) yl yr = some a ∧ euclidean.cost a ≤ euclidean.cost c := by
        obtain ⟨a,ea,ab⟩ := H.2 out (Or.inr e)
        exact ⟨a,ea,ab.trans le⟩
      rcases unordered_from_split hc with left | right | cross
      · exact H.2 c (Or.inl (Or.inl left))
      · exact H.2 c (Or.inl (Or.inr right))
      · by_cases close : euclidean.cost c < d
        · have eq : d=δ^2 := hv
          have hp : 0 < δ := by
            have nn : 0 ≤ euclidean.cost c := add_nonneg (sq_nonneg _) (sq_nonneg _)
            by_cases h : 0 < δ
            · exact h
            · have e : δ=0 := le_antisymm (le_of_not_gt h) hn
              exfalso
              simp [eq,e] at close
              exact (not_lt_of_ge nn) close
          have lower : (∀ a ∈ xs, InStrip cut δ a) := by
            intro a ha
            have af := List.mem_filter.mp ha
            have app := (mergeTags_perm yl yr).mem_iff.mp af.1
            apply box_of_strip hp
            · rcases List.mem_append.mp app with left|right
              · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp left
                exact hl p hp
              · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp right
                exact hr p hp
            · simpa only [decide_eq_true_eq,eq] using af.2
          have sep := (separation yl yr δ v hv hbest).filter
            (fun a => decide ((a.2.1-cut)^2 < d))
          have sorted := (mergedTags_sorted sl sr).filter
            (fun a => decide ((a.2.1-cut)^2 < d))
          have select_cross (z : Candidate K) (hcross : z ∈ across yl yr)
              (closer : euclidean.cost z < d) :
              ∃ w ∈ cs, euclidean.cost w = euclidean.cost z := by
            obtain ⟨a,b⟩ := z
            obtain ⟨ha,hb⟩ := mem_across.mp hcross
            have nearer := euclidean.strip (hl a ha) (hr b hb) closer
            let L : TaggedPoint K := (false,a)
            let R : TaggedPoint K := (true,b)
            have Li : L ∈ xs := by
              apply List.mem_filter.mpr
              refine ⟨(mergeTags_perm yl yr).mem_iff.mpr (List.mem_append_left _
                  (List.mem_map.mpr ⟨a,ha,rfl⟩)),decide_eq_true nearer.1⟩
            have Ri : R ∈ xs := by
              apply List.mem_filter.mpr
              refine ⟨(mergeTags_perm yl yr).mem_iff.mpr (List.mem_append_right _
                  (List.mem_map.mpr ⟨b,hb,rfl⟩)),decide_eq_true nearer.2⟩
            have hclose : distanceSq a b < δ^2 := by simpa [euclidean,eq] using closer
            rcases unordered_of_two_mem Li Ri (fun e => Bool.false_ne_true (congrArg Prod.fst e)) with ab|ba
            · refine ⟨(a,b),List.mem_map.mpr ⟨(L,R),?_,rfl⟩,rfl⟩
              exact followingSeven_complete hp sorted lower sep ab hclose
            · refine ⟨(b,a),List.mem_map.mpr ⟨(R,L),?_,rfl⟩,euclidean_symmetric (a,b)⟩
              exact followingSeven_complete hp sorted lower sep ba (by change distanceSq b a < δ^2; rwa [distanceSq_swap b a])
          rcases cross with cross|cross
          · obtain ⟨w,hw,eqw⟩ := select_cross c cross close
            exact transfer w hw eqw.le
          · obtain ⟨w,hw,eqw⟩ := select_cross c.swap cross (by simpa only [euclidean_symmetric] using close)
            exact transfer w hw (eqw.trans (euclidean_symmetric c)).le
        · obtain ⟨w,ew,ww⟩ := H.2 v (Or.inl (hbest.1 v rfl))
          exact ⟨w,ew,ww.trans (le_of_not_gt close)⟩

end CLRS.ComputationalGeometry.Closest
