import RedBlack.Core

namespace CLRS.Augment.Threads

variable {α : Type*}

abbrev Address (α : Type*) := Option α
abbrev Arc (α : Type*) := Address α × Address α

/-- The absent address is a dedicated sentinel. Its outgoing link is the
minimum and its incoming link is the maximum. -/
structure Store (α : Type*) where
  next : Address α → Address α
  prev : Address α → Address α

def minimum (s : Store α) := s.next none
def maximum (s : Store α) := s.prev none
def successor (s : Store α) (x : α) := s.next (some x)
def predecessor (s : Store α) (x : α) := s.prev (some x)

def edges (p : Address α) : List α → Address α → List (Arc α)
  | [], q => [(p,q)]
  | x :: xs, q => (p,some x) :: edges (some x) xs q

def leading (p : Address α) : List α → List (Arc α)
  | [] => []
  | x :: xs => (p,some x) :: leading (some x) xs

def lastFrom (p : Address α) : List α → Address α
  | [] => p
  | x :: xs => lastFrom (some x) xs

def firstFrom (q : Address α) : List α → Address α
  | [] => q
  | x :: _ => some x

def trailing (ys : List α) (q : Address α) : List (Arc α) :=
  match ys with
  | [] => []
  | x :: xs => edges (some x) xs q

theorem edges_cut (p q : Address α) (pre post : List α) :
    edges p (pre ++ post) q =
      leading p pre ++ (lastFrom p pre,firstFrom q post) :: trailing post q := by
  induction pre generalizing p with
  | nil => cases post <;> rfl
  | cons x pre ih => simp [edges, leading, lastFrom, ih]

theorem edges_insert_cut (p q : Address α) (pre post : List α) (x : α) :
    edges p (pre ++ x :: post) q =
      leading p pre ++ (lastFrom p pre,some x) :: (some x,firstFrom q post) :: trailing post q := by
  rw [edges_cut]
  simp only [firstFrom, trailing]
  cases post <;> rfl

theorem sources (p q : Address α) (xs : List α) :
    (edges p xs q).map Prod.fst = p :: xs.map some := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => simp [edges, ih]

theorem targets (p q : Address α) (xs : List α) :
    (edges p xs q).map Prod.snd = xs.map some ++ [q] := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => simp [edges, ih]

theorem sources_unique {xs : List α} (nd : xs.Nodup) :
    ((edges none xs none).map Prod.fst).Nodup := by
  rw [sources]
  exact List.nodup_cons.mpr ⟨by simp, nd.map (Option.some_injective α)⟩

theorem targets_unique {xs : List α} (nd : xs.Nodup) :
    ((edges none xs none).map Prod.snd).Nodup := by
  rw [targets]
  refine List.nodup_append.mpr ⟨nd.map (Option.some_injective α), by simp, ?_⟩
  intro o h1 h2
  simp at h2
  subst o
  simp at h1

def Encoding (s : Store α) (xs : List α) : Prop :=
  ∀ (a : Arc α), a ∈ edges none xs none → s.next a.1 = a.2 ∧ s.prev a.2 = a.1

def empty : Store α := ⟨fun _ => none, fun _ => none⟩

theorem empty_encoding : Encoding (empty : Store α) [] := by
  intro a ha
  have E : a = (none,none) := by simpa [edges] using ha
  subst a
  exact ⟨rfl,rfl⟩

theorem lastFrom_eq (p : Address α) (xs : List α) : lastFrom p xs = xs.getLast?.or p := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [lastFrom, ih, List.getLast?_cons]
    cases h : xs.getLast? <;> rfl

theorem firstFrom_eq (p : Address α) (xs : List α) : firstFrom p xs = xs.head?.or p := by
  cases xs <;> rfl

theorem endpoints {s : Store α} {xs : List α} (h : Encoding s xs) :
    minimum s = xs.head? ∧ maximum s = xs.getLast? := by
  have E := h (none, firstFrom none xs) (by
    rw [← List.nil_append xs, edges_cut]
    simp [leading,lastFrom])
  have F := h (lastFrom none xs,none) (by
    rw [← List.append_nil xs, edges_cut]
    simp [firstFrom, trailing])
  simpa [firstFrom_eq,lastFrom_eq,minimum,maximum] using And.intro E.1 F.2

theorem neighbors {s : Store α} {pre post : List α} {x : α}
    (h : Encoding s (pre ++ x::post)) :
    successor s x = post.head? ∧ predecessor s x = pre.getLast? := by
  have E := h (lastFrom none pre, some x) (by rw [edges_insert_cut]; simp)
  have F := h (some x, firstFrom none post) (by rw [edges_insert_cut]; simp)
  simpa [successor,predecessor,firstFrom_eq,lastFrom_eq] using And.intro F.1 E.2

private theorem avoid {κ : Type*} (f : Arc α → κ) (l r : List (Arc α)) (a b : Arc α)
    (nd : ((l ++ a :: r).map f).Nodup) (h : b ∈ l ++ r) : f b ≠ f a := by
  simp only [List.map_append, List.map_cons] at nd
  obtain ⟨_, nd, dis⟩ := List.nodup_append.mp nd
  intro eq
  rcases List.mem_append.mp h with hl | hr
  · have H := List.mem_map.mpr ⟨b,hl,eq⟩
    exact dis H (by simp)
  · exact (List.nodup_cons.mp nd).1 (List.mem_map.mpr ⟨b,hr,eq⟩)

section
variable [DecidableEq α]

/-- Splice a new node into a thread, updating only its two neighbors and the
new record. Each of the four map writes is a single pointer-field update. -/
def insert (s : Store α) (p : Address α) (x : α) (q : Address α) : Store α :=
  ⟨Function.update (Function.update s.next p (some x)) (some x) q,
    Function.update (Function.update s.prev q (some x)) (some x) p⟩

/-- Bypass the removed node using just its two stored links. -/
def erase (s : Store α) (x : α) : Store α :=
  let p := predecessor s x
  let q := successor s x
  ⟨Function.update s.next p q, Function.update s.prev q p⟩

theorem insert_encoding (s : Store α) (pre post : List α) (x : α)
    (old : Encoding s (pre ++ post)) (nd : (pre ++ x::post).Nodup) :
    Encoding (insert s pre.getLast? x post.head?) (pre ++ x::post) := by
  let p := lastFrom none pre
  let q := firstFrom none post
  let l := leading none pre
  let r := trailing post none
  let a : Arc α := (p,some x)
  let b : Arc α := (some x,q)
  have En : edges none (pre ++ x::post) none = l ++ a :: b :: r := edges_insert_cut ..
  have Eo : edges none (pre ++ post) none = l ++ (p,q) :: r := edges_cut ..
  have dis1 : ((l ++ a :: b :: r).map Prod.fst).Nodup := En ▸ sources_unique nd
  have dis2 : ((l ++ a :: b :: r).map Prod.snd).Nodup := En ▸ targets_unique nd
  have xp : some x ≠ p := avoid Prod.fst l (b::r) a b dis1 (by simp)
  have qx : q ≠ some x := avoid Prod.snd l (b::r) a b dis2 (by simp)
  have hP : pre.getLast? = p := by simp [p,lastFrom_eq]
  have hQ : post.head? = q := by simp [q,firstFrom_eq]
  rw [hP,hQ]
  intro w hw
  rw [En] at hw
  have keep (hm : w ∈ l ++ r) :
      (insert s p x q).next w.1 = w.2 ∧ (insert s p x q).prev w.2 = w.1 := by
    have H1 : w.1 ≠ p := avoid Prod.fst l (b::r) a w dis1 (by
      rcases List.mem_append.mp hm with hm|hm
      · exact List.mem_append_left _ hm
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm))
    have H2 : w.2 ≠ some x := avoid Prod.snd l (b::r) a w dis2 (by
      rcases List.mem_append.mp hm with hm|hm
      · exact List.mem_append_left _ hm
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm))
    have Hm : w ∈ (l ++ [a]) ++ r := by
      rcases List.mem_append.mp hm with hm|hm
      · exact List.mem_append_left _ (List.mem_append_left _ hm)
      · exact List.mem_append_right _ hm
    have H3 : w.1 ≠ some x := avoid Prod.fst (l++[a]) r b w (by simpa [List.append_assoc] using dis1) Hm
    have H4 : w.2 ≠ q := avoid Prod.snd (l++[a]) r b w (by simpa [List.append_assoc] using dis2) Hm
    have H := old w (by
      rw [Eo]
      rcases List.mem_append.mp hm with hm|hm
      · exact List.mem_append_left _ hm
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm))
    simpa [insert,Function.update_of_ne H1,Function.update_of_ne H2,
      Function.update_of_ne H3,Function.update_of_ne H4] using H
  rcases List.mem_append.mp hw with hm|hm
  · exact keep (List.mem_append_left _ hm)
  · rcases List.mem_cons.mp hm with h|hm
    · subst w
      simp [insert,a,Function.update_of_ne (Ne.symm xp)]
    · rcases List.mem_cons.mp hm with h|hm
      · subst w
        simp [insert,b,Function.update_of_ne qx]
      · exact keep (List.mem_append_right _ hm)

theorem erase_encoding (s : Store α) (pre post : List α) (x : α)
    (old : Encoding s (pre ++ x::post)) (nd : (pre ++ x::post).Nodup) :
    Encoding (erase s x) (pre ++ post) := by
  let p := lastFrom none pre
  let q := firstFrom none post
  let l := leading none pre
  let r := trailing post none
  let a : Arc α := (p,some x)
  let b : Arc α := (some x,q)
  have En : edges none (pre ++ x::post) none = l ++ a :: b :: r := edges_insert_cut ..
  have Eo : edges none (pre ++ post) none = l ++ (p,q) :: r := edges_cut ..
  have dis1 : ((l ++ a :: b :: r).map Prod.fst).Nodup := En ▸ sources_unique nd
  have dis2 : ((l ++ a :: b :: r).map Prod.snd).Nodup := En ▸ targets_unique nd
  obtain ⟨hs,hp⟩ := neighbors old
  have hP : pre.getLast? = p := by simp [p,lastFrom_eq]
  have hQ : post.head? = q := by simp [q,firstFrom_eq]
  rw [hP] at hp
  rw [hQ] at hs
  unfold erase
  rw [hp,hs]
  intro w hw
  rw [Eo] at hw
  have keep (hm : w ∈ l ++ r) :
      Function.update s.next p q w.1 = w.2 ∧ Function.update s.prev q p w.2 = w.1 := by
    have H1 : w.1 ≠ p := avoid Prod.fst l (b::r) a w dis1 (by
      rcases List.mem_append.mp hm with hm|hm
      · exact List.mem_append_left _ hm
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm))
    have Hm : w ∈ (l ++ [a]) ++ r := by
      rcases List.mem_append.mp hm with hm|hm
      · exact List.mem_append_left _ (List.mem_append_left _ hm)
      · exact List.mem_append_right _ hm
    have H2 : w.2 ≠ q := avoid Prod.snd (l++[a]) r b w (by simpa [List.append_assoc] using dis2) Hm
    have H := old w (by
      rw [En]
      rcases List.mem_append.mp hm with hm|hm
      · exact List.mem_append_left _ hm
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
    simpa [Function.update_of_ne H1,Function.update_of_ne H2] using H
  rcases List.mem_append.mp hw with hm|hm
  · exact keep (List.mem_append_left _ hm)
  · rcases List.mem_cons.mp hm with h|hm
    · subst w
      simp
    · exact keep (List.mem_append_right _ hm)

end

/-- Each query reads one link, and the splices make two or four writes.
This additive overhead is independent of the number of keys. -/
theorem logarithmic_with_threads [LT α] {t : CLRS.RedBlack.Tree α}
    (valid : CLRS.RedBlack.Valid t) {visits : ℕ} (h : visits ≤ CLRS.RedBlack.height t) :
    visits + 4 ≤ 2 * Nat.log 2 (CLRS.RedBlack.size t + 1) + 4 :=
  Nat.add_le_add_right (h.trans (CLRS.RedBlack.height_bound valid)) _

end CLRS.Augment.Threads
