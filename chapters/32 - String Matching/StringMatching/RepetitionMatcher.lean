import StringMatching.Core
import StringMatching.Repetition

namespace CLRS.StringMatching.Repetition

variable {α : Type}

def commonPrefix [DecidableEq α] : List α → List α → ℕ
  | x::xs,y::ys => if x=y then 1+commonPrefix xs ys else 0
  | _,_ => 0

theorem commonPrefix_bounds [DecidableEq α] (p t : List α) :
    commonPrefix p t ≤ p.length ∧ commonPrefix p t ≤ t.length := by
  induction p generalizing t with
  | nil => simp [commonPrefix]
  | cons x xs ih =>
    cases t with
    | nil => simp [commonPrefix]
    | cons y ys =>
      by_cases h : x=y
      · have b := ih ys
        simp only [commonPrefix,h,if_true,List.length_cons]
        omega
      · simp [commonPrefix,h]

theorem commonPrefix_eq [DecidableEq α] (p t : List α) :
    t.take (commonPrefix p t) = p.take (commonPrefix p t) := by
  induction p generalizing t with
  | nil => simp [commonPrefix]
  | cons x xs ih =>
    cases t with
    | nil => simp [commonPrefix]
    | cons y ys =>
      by_cases h : x=y
      · subst y
        change (x::ys).take (commonPrefix (x::xs) (x::ys)) = _
        rw [show commonPrefix (x::xs) (x::ys) = commonPrefix xs ys+1 by simp [commonPrefix,Nat.add_comm]]
        simp [ih ys]
      · simp [commonPrefix,h]

theorem commonPrefix_full [DecidableEq α] (p t : List α) :
    commonPrefix p t = p.length ↔ t.take p.length = p := by
  constructor
  · intro h
    simpa [h] using commonPrefix_eq p t
  · intro h
    induction p generalizing t with
    | nil => simp [commonPrefix]
    | cons x xs ih =>
      cases t with
      | nil => simp at h
      | cons y ys =>
        simp only [List.length_cons,List.take_succ_cons,List.cons.injEq] at h
        obtain ⟨rfl,h⟩ := h
        simp [commonPrefix,ih _ h,Nat.add_comm]

/-- At least one character is skipped, including when a mismatch happens at q=0. -/
def jump (q k : ℕ) : ℕ := max 1 ((q+k-1)/k)

theorem jump_positive (q k : ℕ) : 0 < jump q k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem jump_inside {q k d : ℕ} (hk : 0 < k) (hd : 0 < d) (lt : d < jump q k) :
    k*d ≤ q := by
  have b : d < (q+k-1)/k := (lt_max_iff.mp lt).resolve_left (by omega)
  have := (Nat.le_div_iff_mul_le hk).mp (Nat.succ_le_of_lt b)
  rw [Nat.succ_mul,Nat.mul_comm d k] at this
  omega

theorem jump_covers {q k : ℕ} (hk : 0 < k) : q ≤ k*jump q k := by
  have h := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self ((q+k-1)/k))
  rw [Nat.succ_mul] at h
  have e := Nat.mul_le_mul_right k (le_max_right 1 ((q+k-1)/k))
  have eq : k*jump q k = jump q k*k := Nat.mul_comm _ _
  rw [eq]
  change ((q+k-1)/k)*k ≤ jump q k*k at e
  omega

theorem jump_fits {q k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hq : q ≤ n) :
    jump q k ≤ n := by
  apply max_le (by omega)
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hk).mpr
  rw [Nat.succ_mul]
  have nk : n ≤ n*k := Nat.le_mul_of_pos_right _ hk
  omega

/-- Return the matching shifts and an upper count of symbol comparisons.
Pattern preprocessing is shared by the call to `matcher`. -/
def scan [DecidableEq α] (p : List α) (k : ℕ) (t : List α) : List ℕ × ℕ :=
  if h : p.length ≤ t.length ∧ 0 < t.length then
    let q := commonPrefix p t
    let d := jump q k
    let rest := scan p k (t.drop d)
    let shifted := rest.1.map (d+·)
    if q = p.length then (0::shifted,q+1+rest.2) else (shifted,q+1+rest.2)
  else if t.isEmpty && p.isEmpty then ([0],0) else ([],0)
termination_by t.length
decreasing_by
  simp only [List.length_drop]
  apply Nat.sub_lt
  · omega
  · exact jump_positive _ _

def matcher [DecidableEq α] (p t : List α) : List ℕ :=
  (scan p (maximumFactor p+1) t).1

private theorem match_drop {p t : List α} {s d : ℕ} (hd : d ≤ t.length) :
    MatchAt p (t.drop d) s ↔ MatchAt p t (d+s) := by
  simp only [MatchAt,List.length_drop,List.drop_drop]
  exact ⟨fun ⟨hs,he⟩ => ⟨by omega,he⟩,fun ⟨hs,he⟩ => ⟨by omega,he⟩⟩

theorem matcher_correct [DecidableEq α] (p t : List α) (s : ℕ) :
    s ∈ matcher p t ↔ MatchAt p t s := by
  rw [matcher,scan]
  split
  · rename_i h
    let k := maximumFactor p+1
    let q := commonPrefix p t
    let d := jump q k
    have hk : 0 < k := by dsimp [k]; omega
    have qbounds := commonPrefix_bounds p t
    have dpos := jump_positive q k
    have dlen := jump_fits hk h.2 qbounds.2
    have tail (u : ℕ) : u ∈ matcher p (t.drop d) ↔ MatchAt p (t.drop d) u :=
      matcher_correct p (t.drop d) u
    have shifted : s ∈ ((matcher p (t.drop d)).map (d+·)) ↔ d ≤ s ∧ MatchAt p t s := by
      simp only [List.mem_map,tail]
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact ⟨by omega,(match_drop dlen).mp hu⟩
      · rintro ⟨hs,hm⟩
        have eq : d+(s-d) = s := by omega
        refine ⟨s-d,(match_drop dlen).mpr ?_,eq⟩
        rwa [eq]
    have impossible (hs : 0 < s) (es : s < d) : ¬ MatchAt p t s := by
      intro hm
      have c := jump_inside hk hs es
      have seen : (t.drop 0).take q = p.take q := by simpa [q] using commonPrefix_eq p t
      exact skip_sound p t seen qbounds.1 hs c (by simpa using hm.2)
    change s ∈ (if q = p.length then
      (0::(matcher p (t.drop d)).map (d+·), q+1+(scan p k (t.drop d)).2)
      else ((matcher p (t.drop d)).map (d+·), q+1+(scan p k (t.drop d)).2)).1 ↔ _
    by_cases exactness : q=p.length
    · simp only [exactness,if_true,List.mem_cons,shifted]
      constructor
      · rintro (rfl | ⟨_,hm⟩)
        · exact ⟨Nat.zero_le _,by simpa using (commonPrefix_full p t).mp exactness⟩
        · exact hm
      · intro hm
        by_cases z : s=0
        · exact Or.inl z
        · exact Or.inr ⟨by by_contra! h'; exact impossible (by omega) h' hm,hm⟩
    · simp only [exactness,if_false,shifted]
      refine ⟨fun h => h.2,fun hm => ⟨?_,hm⟩⟩
      by_contra! below
      have pos : 0 < s := by
        by_contra! zero
        have eq : s=0 := by omega
        exact exactness ((commonPrefix_full p t).mpr (by simpa [eq] using hm.2))
      exact impossible pos below hm
  · rename_i h
    cases t with
    | nil =>
      cases p with
      | nil => simp [MatchAt]
      | cons x xs => simp [MatchAt]
    | cons x xs =>
      simp only [List.length_cons] at h
      have tooLong : xs.length+1 < p.length := by omega
      simp only [List.isEmpty_cons,Bool.false_and,Bool.false_eq_true,if_false,Prod.fst,List.not_mem_nil,false_iff]
      intro hm
      have b := hm.fits
      simp only [List.length_cons] at b
      omega
termination_by t.length
decreasing_by
  simp only [List.length_drop]
  apply Nat.sub_lt
  · omega
  · exact jump_positive _ _

theorem scan_cost [DecidableEq α] (p t : List α) {k : ℕ} (hk : 0 < k) :
    (scan p k t).2 ≤ (k+1)*t.length := by
  rw [scan]
  split
  · rename_i h
    let q := commonPrefix p t
    let d := jump q k
    have dpos := jump_positive q k
    have dlen := jump_fits hk h.2 (commonPrefix_bounds p t).2
    have covered := jump_covers (q:=q) hk
    have tail := scan_cost p (t.drop d) hk
    rw [List.length_drop] at tail
    have ring : (k+1)*(t.length-d) + (k+1)*d = (k+1)*t.length := by
      rw [← Nat.mul_add,Nat.sub_add_cancel dlen]
    change q ≤ k*d at covered
    change 0 < d at dpos
    have cost : q+1 ≤ (k+1)*d := by rw [Nat.add_mul,Nat.one_mul]; omega
    have addbound := Nat.add_le_add cost tail
    rw [Nat.add_comm ((k+1)*d),ring] at addbound
    dsimp only
    split <;> exact addbound
  · split <;> simp
termination_by t.length
decreasing_by
  simp only [List.length_drop]
  apply Nat.sub_lt
  · omega
  · exact jump_positive _ _

/-- The same scan with an absolute shift, so every reported match is consed once. -/
def scanFrom [DecidableEq α] (p : List α) (k offset : ℕ) (t : List α) : List ℕ × ℕ :=
  if h : p.length ≤ t.length ∧ 0 < t.length then
    let q := commonPrefix p t
    let d := jump q k
    let rest := scanFrom p k (offset+d) (t.drop d)
    if q=p.length then (offset::rest.1,q+1+rest.2) else (rest.1,q+1+rest.2)
  else if t.isEmpty && p.isEmpty then ([offset],0) else ([],0)
termination_by t.length
decreasing_by
  simp only [List.length_drop]
  exact Nat.sub_lt h.2 (jump_positive _ _)

theorem scanFrom_eq [DecidableEq α] (p t : List α) (k offset : ℕ) :
    scanFrom p k offset t = (((scan p k t).1.map (offset+·)),(scan p k t).2) := by
  rw [scanFrom,scan]
  split
  · rename_i h
    dsimp only
    rw [scanFrom_eq p (t.drop (jump (commonPrefix p t) k)) k (offset+jump (commonPrefix p t) k)]
    split
    · simp [List.map_map,Function.comp_def,Nat.add_assoc]
    · simp [List.map_map,Function.comp_def,Nat.add_assoc]
  · split <;> simp
termination_by t.length
decreasing_by
  simp only [List.length_drop]
  apply Nat.sub_lt
  · omega
  · exact jump_positive _ _

def matcherLinearOutput [DecidableEq α] (p t : List α) : List ℕ :=
  (scanFrom p (maximumFactor p + 1) 0 t).1

theorem matcherLinearOutput_eq [DecidableEq α] (p t : List α) :
    matcherLinearOutput p t = matcher p t := by
  simp [matcherLinearOutput,matcher,scanFrom_eq]

theorem matcherLinearOutput_correct [DecidableEq α] (p t : List α) (s : ℕ) :
    s ∈ matcherLinearOutput p t ↔ MatchAt p t s := by
  rw [matcherLinearOutput_eq,matcher_correct]

theorem matcherLinearOutput_cost [DecidableEq α] (p t : List α) :
    (scanFrom p (maximumFactor p+1) 0 t).2 ≤ (maximumFactor p+2)*t.length := by
  rw [scanFrom_eq]
  exact scan_cost p t (by omega)

end CLRS.StringMatching.Repetition
