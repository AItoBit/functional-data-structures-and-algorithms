import ShortestPaths.ArbitrageDetect

namespace CLRS.ShortestPaths.Arbitrage

def finish (u : V) : List V → V
  | [] => u
  | v::vs => finish v vs

def gain (r : V → V → ℚ) (u : V) : List V → ℚ
  | [] => 1
  | v::vs => r u v * gain r v vs

theorem finish_append (u : V) (xs ys : List V) :
    finish u (xs++ys) = finish (finish u xs) ys := by
  induction xs generalizing u with
  | nil => rfl
  | cons a as ih => exact ih a

theorem gain_append (r : V → V → ℚ) (u : V) (xs ys : List V) :
    gain r u (xs++ys) = gain r u xs * gain r (finish u xs) ys := by
  induction xs generalizing u with
  | nil => simp [gain,finish]
  | cons x xs ih => simp [gain,finish,ih,mul_assoc]

theorem walk_gain (r : V → V → ℚ) (u : V) (xs : List V) :
    Walk r u (finish u xs) xs (gain r u xs) := by
  induction xs generalizing u with
  | nil => exact .nil _
  | cons x xs ih => exact .cons (ih x)

theorem walk_read {r : V → V → ℚ} {u v vs p} (w : Walk r u v vs p) :
    finish u vs = v ∧ gain r u vs = p := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ ih => exact ⟨ih.1,by simp [gain,ih.2]⟩

def cutAt [DecidableEq V] (a u : V) : List V → Option (List V × List V)
  | [] => if a = u then some ([],[]) else none
  | v::vs =>
    if a = u then some ([],v::vs)
    else (cutAt a v vs).map fun (ps,qs) => (v::ps,qs)

theorem cutAt_spec [DecidableEq V] {a u : V} {xs ps qs : List V}
    (h : cutAt a u xs = some (ps,qs)) :
    xs = ps++qs ∧ finish u ps = a := by
  induction xs generalizing u ps qs with
  | nil =>
    simp [cutAt] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    simp [finish]
  | cons v vs ih =>
    by_cases au : a = u
    · simp [cutAt,au] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [finish,au]
    · cases e : cutAt a v vs with
      | none => simp [cutAt,au,e] at h
      | some o =>
        obtain ⟨p,q⟩ := o
        simp [cutAt,au,e] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨eq,hf⟩ := ih e
        exact ⟨by simp [eq],hf⟩

theorem cutAt_none [DecidableEq V] {a u : V} {xs : List V}
    (h : cutAt a u xs = none) : a ∉ u::xs := by
  induction xs generalizing u with
  | nil => simpa [cutAt] using h
  | cons v vs ih =>
    by_cases au : a = u
    · simp [cutAt,au] at h
    · have h' : cutAt a v vs = none := by simpa [cutAt,au] using h
      simp [au,ih h']

/-- Remove nonprofitable loops or return the first profitable loop found
during shortening. Each search only scans the current path's vertices. -/
def normalize [DecidableEq V] (r : V → V → ℚ) (u : V) :
    List V → Sum (V × List V) (List V)
  | [] => .inr []
  | v::vs =>
    match normalize r v vs with
    | .inl out => .inl out
    | .inr path =>
      match cutAt u v path with
      | none => .inr (v::path)
      | some (ps,qs) => if 1 < gain r u (v::ps) then .inl (u,v::ps) else .inr qs

theorem normalize_spec [DecidableEq V] (r : V → V → ℚ) (pos : ∀ u v, 0 < r u v)
    (u : V) (xs : List V) :
    match normalize r u xs with
    | .inl (s,p) => finish s p = s ∧ 1 < gain r s p
    | .inr p => (u::p).Nodup ∧ finish u p = finish u xs ∧ gain r u xs ≤ gain r u p := by
  induction xs generalizing u with
  | nil => simp [normalize]
  | cons v vs ih =>
    cases er : normalize r v vs with
    | inl out => simpa [normalize,er] using ih v
    | inr path =>
      have hr := ih v
      rw [er] at hr
      obtain ⟨nd,last,ge⟩ := hr
      cases ec : cutAt u v path with
      | none =>
        simp only [normalize,er,ec]
        exact ⟨List.nodup_cons.mpr ⟨cutAt_none ec,nd⟩,last,
          mul_le_mul_of_nonneg_left ge (pos _ _).le⟩
      | some pair =>
        obtain ⟨ps,qs⟩ := pair
        obtain ⟨eq,hf⟩ := cutAt_spec ec
        by_cases profit : 1 < gain r u (v::ps)
        · simp only [normalize,er,ec,if_pos profit]
          exact ⟨hf,profit⟩
        · simp only [normalize,er,ec,if_neg profit]
          have fresh : (u::qs).Nodup := by
            cases ps with
            | nil =>
              change v = u at hf
              simpa [eq,hf] using nd
            | cons a ps =>
              have append : (v::a::ps ++ qs).Nodup := by
                simpa only [eq,List.cons_append] using nd
              have included : u ∈ a::ps := by
                change finish a ps = u at hf
                rw [←hf]
                exact (walk_gain r a ps).endpoint
              have pref := List.nodup_append.mp append
              exact List.nodup_cons.mpr ⟨fun hm =>
                (List.disjoint_left.mp pref.2.2 (List.mem_cons_of_mem _ included) hm),pref.2.1⟩
          refine ⟨fresh,?_,?_⟩
          · change finish u qs = finish v vs
            rw [← last,eq,finish_append,hf]
          · calc
              gain r u (v::vs) ≤ gain r u (v::path) := mul_le_mul_of_nonneg_left ge (pos _ _).le
              _ = gain r u (v::ps)*gain r u qs := by
                conv_lhs => rw [eq,← List.cons_append,gain_append]
                simp only [finish, hf]
              _ ≤ 1*gain r u qs := mul_le_mul_of_nonneg_right (le_of_not_gt profit)
                ((walk_gain r u qs).positive pos).le
              _ = _ := one_mul _


def scoreAt (row : Vector (Option (Candidate n)) n) (u : Fin n) : ℚ :=
  ((row.get u).map Prod.fst).getD 1

def badStep (r : Fin n → Fin n → ℚ) (row : Vector (Option (Candidate n)) n) (u v : Fin n) :
    Option (Fin n × List (Fin n)) :=
  ((row.get v).filter (fun p => decide (scoreAt row u < r u v*p.1))).map
    (fun p => (u,v::p.2))

def firstBad (r : Fin n → Fin n → ℚ) : Option (Fin n × List (Fin n)) :=
  let row := allTable r n
  (List.finRange n).findSome? (fun u => (List.finRange n).findSome? (badStep r row u))

theorem firstBad_sound (r : Fin n → Fin n → ℚ) {u : Fin n} {vs : List (Fin n)}
    (h : firstBad r = some (u,vs)) : score r u < gain r u vs := by
  obtain ⟨a,_,ha⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨b,_,hb⟩ := List.exists_of_findSome?_eq_some ha
  unfold badStep at hb
  obtain ⟨p,hfilter,eq⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have ⟨hit,lt⟩ := Option.filter_eq_some.mp hfilter
  have ⟨t,wt⟩ := allTable_sound r n b p hit
  have gt := (walk_read wt).2
  change decide (score r a < r a b*p.1) = true at lt
  simpa only [gain,gt] using of_decide_eq_true lt

theorem firstBad_complete (r : Fin n → Fin n → ℚ) (pos : ∀ u v, 0 < r u v)
    (yes : detect r = true) : ∃ u vs, firstBad r = some (u,vs) := by
  obtain ⟨a,b,lt⟩ : ∃ u v, score r u < r u v*score r v := by
    simpa [detect,score,List.any_eq_true] using yes
  obtain ⟨p,hp,_⟩ := allTable_complete r pos (Walk.nil (r:=r) b) n (Nat.zero_le _)
  have exactB : score r b = p.1 := by simp [score,hp]
  rw [exactB] at lt
  have out : badStep r (allTable r n) a b = some (a,b::p.2) := by
    have e : scoreAt (allTable r n) a = score r a := rfl
    simp [badStep,hp,e,lt]
    exact ⟨p.1,rfl,lt⟩
  have present : (firstBad r).isSome = true := by
    unfold firstBad
    apply List.findSome?_isSome_iff.mpr
    refine ⟨a,List.mem_finRange a,?_⟩
    exact List.findSome?_isSome_iff.mpr ⟨b,List.mem_finRange b,by simp [out]⟩
  cases eq : firstBad r with
  | none => simp [eq] at present
  | some p => exact ⟨p.1,p.2,rfl⟩

/-- Single-table witness extractor. On a profitable input, the improving
walk contains a loop with product above one. -/
def fastFind (r : Fin n → Fin n → ℚ) : Option (Fin n × List (Fin n)) := do
  let (u,path) ← firstBad r
  match normalize r u path with
  | .inl out => some out
  | .inr _ => none

theorem fastFind_sound (r : Fin n → Fin n → ℚ) (pos : ∀ u v, 0 < r u v)
    {u : Fin n} {path : List (Fin n)} (h : fastFind r = some (u,path)) :
    Walk r u u path (gain r u path) ∧ 1 < gain r u path := by
  cases e : firstBad r with
  | none => simp [fastFind,e] at h
  | some pair =>
    obtain ⟨a,ps⟩ := pair
    cases norm : normalize r a ps with
    | inr _ => simp [fastFind,e,norm] at h
    | inl out =>
      obtain ⟨b,qs⟩ := out
      simp [fastFind,e,norm] at h
      obtain ⟨rfl,rfl⟩ := h
      have spec := normalize_spec r pos a ps
      rw [norm] at spec
      obtain ⟨closes,profitable⟩ := spec
      have w := walk_gain r b qs
      rw [closes] at w
      exact ⟨w,profitable⟩

theorem fastFind_complete (r : Fin n → Fin n → ℚ) (pos : ∀ u v, 0 < r u v)
    (h : ∃ v vs q, Walk r v v vs q ∧ 1 < q) :
    ∃ v path, fastFind r = some (v,path) := by
  obtain ⟨u,vs,e⟩ := firstBad_complete r pos ((detect_exact r pos).mpr h)
  have lt := firstBad_sound r e
  cases norm : normalize r u vs with
  | inl out => exact ⟨out.1,out.2,by simp [fastFind,e,norm]⟩
  | inr out =>
    have spec := normalize_spec r pos u vs
    rw [norm] at spec
    obtain ⟨nd,last,ge⟩ := spec
    have bound : out.length ≤ n := by
      have ub := Finset.card_le_univ (u::out).toFinset
      rw [List.toFinset_card_of_nodup nd] at ub
      simp at ub
      omega
    have le := score_bound r (allTable_complete r pos (walk_gain r u out) n bound)
    exact (not_lt_of_ge (ge.trans le) lt).elim

#eval fastFind bookRates

end CLRS.ShortestPaths.Arbitrage
