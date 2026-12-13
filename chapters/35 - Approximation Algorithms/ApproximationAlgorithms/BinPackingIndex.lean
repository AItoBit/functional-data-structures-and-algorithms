import ApproximationAlgorithms.BinPacking
import Mathlib.Data.Nat.Log

namespace CLRS.ApproximationAlgorithms.BinPacking

variable {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Search only the existing bins; report failure when they are all too full. -/
def boundedPlace (x : R) : List (List R) → Option (List (List R))
  | [] => none
  | b::bs =>
    if x+b.sum ≤ 1 then some ((x::b)::bs)
    else (boundedPlace x bs).map (b::·)

theorem boundedPlace_none (x : R) (bs : List (List R)) :
    boundedPlace x bs = none ↔ ∀ b ∈ bs, ¬x+b.sum ≤ 1 := by
  induction bs with
  | nil => simp [boundedPlace]
  | cons b bs ih =>
    by_cases h : x+b.sum ≤ 1
    · simp [boundedPlace,h,ih,List.forall_mem_cons]
    · have h' := lt_of_not_ge h
      simp [boundedPlace,h,h',ih,List.forall_mem_cons]

theorem boundedPlace_append (x : R) (a b : List (List R)) :
    boundedPlace x (a++b) =
      match boundedPlace x a with
      | none => (boundedPlace x b).map (a++·)
      | some ap => some (ap++b) := by
  induction a with
  | nil => simp [boundedPlace]
  | cons h t ih =>
    simp only [List.cons_append,boundedPlace]
    split
    · rfl
    · rw [ih]
      cases boundedPlace x t <;> cases boundedPlace x b <;> rfl

/-- Order-preserving tree of bins with the minimum load cached at each node. -/
inductive Index (R : Type)
  | leaf (bin : List R) (load : R)
  | node (l r : Index R) (load : R)

def Index.minLoad : Index R → R
  | .leaf _ w | .node _ _ w => w

def Index.bins : Index R → List (List R)
  | .leaf b _ => [b]
  | .node l r _ => l.bins++r.bins

/-- Linear readout of nonempty bins in their original order. -/
def Index.read (p : Index R) (rest : List (List R)) : List (List R) :=
  match p with
  | .leaf b _ => if b.isEmpty then rest else b::rest
  | .node l r _ => l.read (r.read rest)

theorem Index.read_eq (p : Index R) (rest : List (List R)) :
    p.read rest = p.bins.filter (!·.isEmpty) ++ rest := by
  induction p generalizing rest with
  | leaf b w => cases b <;> simp [Index.read,Index.bins]
  | node l r w il ir => simp [Index.read,Index.bins,il,ir,List.filter_append,List.append_assoc]

def Index.height : Index R → ℕ
  | .leaf _ _ => 1
  | .node l r _ => max l.height r.height+1

def Index.Valid : Index R → Prop
  | .leaf b w => w=b.sum
  | .node l r w => w=min l.minLoad r.minLoad ∧ l.Valid ∧ r.Valid

def Index.join (l r : Index R) : Index R := .node l r (min l.minLoad r.minLoad)

theorem Index.searchable (x : R) {p : Index R} (h : p.Valid) :
    x+p.minLoad ≤ 1 ↔ ∃ b ∈ p.bins, x+b.sum ≤ 1 := by
  induction p with
  | leaf b w =>
    have eq : w=b.sum := h
    simp [Index.minLoad,Index.bins,eq]
  | node l r w il ir =>
    obtain ⟨eq,hl,hr⟩ := h
    change x+w ≤ 1 ↔ ∃ b ∈ l.bins++r.bins, x+b.sum ≤ 1
    simp only [eq,List.mem_append]
    by_cases le : l.minLoad ≤ r.minLoad
    · rw [min_eq_left le]
      constructor
      · intro hx
        obtain ⟨b,hb,fit⟩ := (il hl).mp hx
        exact ⟨b,Or.inl hb,fit⟩
      · rintro ⟨b,hb,fit⟩
        rcases hb with hb | hb
        · exact (il hl).mpr ⟨b,hb,fit⟩
        · exact (add_le_add_left le x).trans ((ir hr).mpr ⟨b,hb,fit⟩)
    · rw [min_eq_right (le_of_not_ge le)]
      constructor
      · intro hx
        obtain ⟨b,hb,fit⟩ := (ir hr).mp hx
        exact ⟨b,Or.inr hb,fit⟩
      · rintro ⟨b,hb,fit⟩
        rcases hb with hb | hb
        · exact (add_le_add_left (le_of_not_ge le) x).trans ((il hl).mpr ⟨b,hb,fit⟩)
        · exact (ir hr).mpr ⟨b,hb,fit⟩

/-- Visit a single path, always preferring the leftmost admissible bin. -/
def Index.store (x : R) : Index R → Option (Index R) × ℕ
  | .leaf b w =>
      (if x+w ≤ 1 then some (.leaf (x::b) (x+w)) else none,1)
  | .node l r _ =>
      if x+l.minLoad ≤ 1 then
        let result := l.store x
        (result.1.map (·.join r),result.2+1)
      else
        let result := r.store x
        (result.1.map (l.join ·),result.2+1)

theorem Index.store_refines (x : R) {p : Index R} (h : p.Valid) :
    (p.store x).1.map Index.bins = boundedPlace x p.bins := by
  induction p with
  | leaf b w =>
    have eq : w=b.sum := h
    simp only [Index.store,Index.bins,boundedPlace,eq]
    split <;> rfl
  | node l r w il ir =>
    obtain ⟨_,hl,hr⟩ := h
    have lf := il hl
    have rf := ir hr
    simp only [Index.store,Index.bins,boundedPlace_append]
    by_cases fit : x+l.minLoad ≤ 1
    · rw [if_pos fit]
      cases caseL : (l.store x).1 with
      | none =>
        have : boundedPlace x l.bins = none := by simpa [caseL] using lf.symm
        obtain ⟨b,hb,small⟩ := (Index.searchable x hl).mp fit
        exact ((boundedPlace_none x _).mp this b hb small).elim
      | some z =>
        rw [caseL] at lf
        change some z.bins = boundedPlace x l.bins at lf
        rw [← lf]
        rfl
    · rw [if_neg fit]
      have ln : boundedPlace x l.bins = none := (boundedPlace_none x _).mpr
        (fun a ha fits => fit ((Index.searchable x hl).mpr ⟨a,ha,fits⟩))
      rw [ln,← rf]
      cases (r.store x).1 <;> rfl

theorem Index.store_valid (x : R) {p q : Index R} (h : p.Valid) (result : (p.store x).1=some q) :
    q.Valid ∧ q.height=p.height := by
  induction p generalizing q with
  | leaf b w =>
    have eq : w=b.sum := h
    simp only [Index.store] at result
    split at result
    · cases result
      exact ⟨by simp [Index.Valid,eq],rfl⟩
    · contradiction
  | node l r w il ir =>
    obtain ⟨_,hl,hr⟩ := h
    simp only [Index.store] at result
    split at result
    · cases er : (l.store x).1 with
      | none => simp [er] at result
      | some p =>
        rw [er] at result
        change some (p.join r) = some q at result
        cases result
        obtain ⟨valid,height⟩ := il hl er
        exact ⟨⟨rfl,valid,hr⟩,by simp [Index.join,Index.height,height]⟩
    · cases er : (r.store x).1 with
      | none => simp [er] at result
      | some p =>
        rw [er] at result
        change some (l.join p) = some q at result
        cases result
        obtain ⟨valid,height⟩ := ir hr er
        exact ⟨⟨rfl,hl,valid⟩,by simp [Index.join,Index.height,height]⟩

theorem Index.store_cost (x : R) (p : Index R) : (p.store x).2 ≤ p.height := by
  induction p with
  | leaf => exact le_rfl
  | node l r w il ir =>
    simp only [Index.store,Index.height]
    split
    · exact Nat.succ_le_succ (il.trans (le_max_left _ _))
    · exact Nat.succ_le_succ (ir.trans (le_max_right _ _))

/-- Initial power-of-two capacity, so each successful indexed insertion
uses at most one node per level. -/
def Index.blank : ℕ → Index R
  | 0 => .leaf [] 0
  | k+1 => let t := blank k; t.join t

theorem Index.blank_valid (k : ℕ) : (Index.blank (R:=R) k).Valid := by
  induction k with
  | zero => rfl
  | succ k ih => exact ⟨rfl,ih,ih⟩

theorem Index.blank_height (k : ℕ) : (Index.blank (R:=R) k).height=k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Index.blank,Index.join,Index.height,ih]

theorem Index.blank_bins (k : ℕ) :
    (Index.blank (R:=R) k).bins = List.replicate (2^k) [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Index.blank,Index.join,Index.bins,ih,List.replicate_append_replicate]
    rw [pow_succ,Nat.mul_two]

theorem place_bounded (x : R) (bs : List (List R)) :
    place x bs =
      match boundedPlace x bs with
      | none => bs++[[x]]
      | some placed => placed := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [place,boundedPlace]
    split
    · rfl
    · rw [ih]
      cases boundedPlace x bs <;> rfl

theorem bounded_reserve (x : R) (hx : x ≤ 1) (bs : List (List R)) (k : ℕ) :
    ∃ r, k ≤ r ∧ boundedPlace x (bs++List.replicate (k+1) []) =
      some (place x bs ++ List.replicate r []) := by
  rw [place_bounded,boundedPlace_append]
  cases h : boundedPlace x bs with
  | none =>
    refine ⟨k,by omega,?_⟩
    simp [List.replicate_succ,boundedPlace,hx,List.append_assoc]
  | some qs => exact ⟨k+1,by omega,rfl⟩

theorem Index.store_reserve (x : R) (hx : x ≤ 1) {p : Index R} (h : p.Valid)
    (bs : List (List R)) (k : ℕ) (layout : p.bins=bs++List.replicate (k+1) []) :
    ∃ q r, (p.store x).1 = some q ∧ q.Valid ∧ q.height=p.height ∧
        q.bins = place x bs ++ List.replicate r [] ∧ k ≤ r := by
  obtain ⟨r,room,br⟩ := bounded_reserve x hx bs k
  have refines := Index.store_refines x h
  rw [layout,br] at refines
  cases eq : (p.store x).1 with
  | none => simp [eq] at refines
  | some q =>
    obtain ⟨valid,height⟩ := Index.store_valid x h eq
    exact ⟨q,r,rfl,valid,height,by simpa [eq] using refines,room⟩

/-- Return the updated index and the exact charged number of visited nodes. -/
def Index.run (items : List R) (p : Index R) : Option (Index R) × ℕ :=
  match items with
  | [] => (some p,0)
  | x::xs =>
    let step := p.store x
    match step.1 with
    | none => (none,step.2)
    | some q =>
      let rest := run xs q
      (rest.1,step.2+rest.2)

theorem Index.run_refines (items : List R) (p : Index R) (bs : List (List R)) (reserve : ℕ)
    (valid : p.Valid) (layout : p.bins=bs++List.replicate reserve [])
    (room : items.length ≤ reserve) (sizes : ∀ x ∈ items, x ≤ 1) :
    ∃ q remaining, (p.run items).1 = some q ∧
      q.bins = (items.foldl (fun bins x => place x bins) bs) ++ List.replicate remaining [] ∧
      (p.run items).2 ≤ items.length*p.height := by
  induction items generalizing p bs reserve with
  | nil => exact ⟨p,reserve,rfl,layout,by simp [Index.run]⟩
  | cons x xs ih =>
    cases reserve with
    | zero => simp at room
    | succ r =>
      obtain ⟨q,t,found,qvalid,hq,qbins,space⟩ :=
        Index.store_reserve x (sizes x (by simp)) valid bs r layout
      have enough : xs.length ≤ t := (Nat.le_of_succ_le_succ room).trans space
      obtain ⟨u,v,rest,final,cost⟩ :=
        ih q (place x bs) t qvalid qbins enough (fun a ha => sizes a (List.mem_cons_of_mem _ ha))
      refine ⟨u,v,?_,final,?_⟩
      · simpa [Index.run,found] using rest
      · simp only [Index.run,found,List.length_cons,Nat.succ_mul,Prod.snd]
        have c := Index.store_cost x p
        rw [hq] at cost
        omega

/-- Preallocate a balanced index just large enough for the input length;
unused empty bins are discarded after the search phase. -/
def indexedFirstFit (items : List R) : Option (List (List R)) × ℕ :=
  let p := Index.blank (R:=R) (Nat.clog 2 items.length)
  let result := p.run items
  (result.1.map (fun q => q.read []),result.2)

theorem indexed_firstFit_correct (items : List R) (sizes : ∀ x ∈ items, 0 < x ∧ x ≤ 1) :
    (indexedFirstFit items).1 = some (firstFit items) ∧
      (indexedFirstFit items).2 ≤ items.length*(Nat.clog 2 items.length+1) := by
  let k := Nat.clog 2 items.length
  let p := Index.blank (R:=R) k
  have layout : p.bins = [] ++ List.replicate (2^k) [] := by
    simpa [p] using (Index.blank_bins (R:=R) k)
  obtain ⟨q,remaining,done,bins,count⟩ := Index.run_refines items p [] (2^k)
    (Index.blank_valid k) layout (Nat.le_pow_clog (by decide) _) (fun x hx => (sizes x hx).2)
  have nonempty : ∀ b ∈ firstFit items, (!b.isEmpty) = true := by
    intro b hb
    have pos := (firstFit_correct items sizes).2.1 b hb
    cases b with
    | nil => simp at pos
    | cons => rfl
  have keep : (firstFit items).filter (!·.isEmpty) = firstFit items :=
    List.filter_eq_self.mpr nonempty
  have empties : (List.replicate remaining ([] : List R)).filter (!·.isEmpty) = [] := by
    induction remaining <;> simp [List.replicate_succ, *]
  change ((p.run items).1.map (fun q => q.read []) = some (firstFit items)) ∧
    (p.run items).2 ≤ items.length*(k+1)
  constructor
  · rw [done]
    change some (q.read []) = _
    rw [Index.read_eq,List.append_nil,bins,List.filter_append,empties]
    change some ((firstFit items).filter (!·.isEmpty) ++ []) = _
    rw [keep,List.append_nil]
  · exact count.trans_eq (by rw [show p.height=k+1 from Index.blank_height k])

/-- The allocated power-of-two index uses fewer than twice as many leaves as
needed when the input is nonempty. -/
theorem index_leaves_bound {n : ℕ} (hn : 0 < n) :
    2 ^ Nat.clog 2 n < 2*n := by
  by_cases small : n ≤ 1
  · have eq : n=1 := by omega
    subst n
    rw [Nat.clog_of_right_le_one (by decide : 1 ≤ 1) 2]
    decide
  · have hn' : 1 < n := by omega
    have d := Nat.clog_pos (b := 2) (by decide) (by omega : 2 ≤ n)
    have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn'
    change 2 ^ (Nat.clog 2 n - 1) < n at h
    have eq : Nat.clog 2 n = Nat.clog 2 n - 1 + 1 := by omega
    calc
      2 ^ Nat.clog 2 n = 2 ^ (Nat.clog 2 n - 1) * 2 := by
        conv_lhs => rw [eq]
        rw [pow_succ]
      _ < 2*n := by omega

end CLRS.ApproximationAlgorithms.BinPacking
