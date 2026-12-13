import Linear.CountPrefix

/-! # The right-to-left countdown in textbook counting sort -/
namespace CLRS.Linear.Count
variable {α : Type*} {k : ℕ}

def initEnds (key : α → Fin k) (xs : List α) : Vector ℕ k :=
  let c := prefixTable key xs
  Vector.ofFn fun i => c[i.val + 1]?.getD 0

def dec (C : Vector ℕ k) (i : Fin k) :=
  C.set i (C[i.val] - 1) i.isLt

def writes (key : α → Fin k) (C : Vector ℕ k) : List α → List (ℕ × α)
  | [] => []
  | x :: xs =>
    let i := key x
    (C[i.val] - 1,x) :: writes key (dec C i) xs

def positions (key : α → Fin k) (xs : List α) :=
  writes key (initEnds key xs) xs.reverse

def forwardPositions (key : α → Fin k) (xs : List α) :=
  writes key (initEnds key xs) xs

/-- At each step, the end pointer is the start of the key block plus
the number of remaining records of that key. -/
def Counters (key : α → Fin k) (lo : Fin k → ℕ) (C : Vector ℕ k) (xs : List α) : Prop :=
  ∀ i : Fin k, C[i.val] = lo i + (xs.filter fun x => decide (key x = i)).length

theorem dec_counters (key : α → Fin k) (lo : Fin k → ℕ) (C : Vector ℕ k) (x : α)
    (xs : List α) (h : Counters key lo C (x::xs)) :
    Counters key lo (dec C (key x)) xs := by
  intro i
  have hc := h i
  by_cases e : key x = i
  · simp [dec,e] at hc ⊢
    omega
  · have ne : (key x).val ≠ i.val := fun ev => e (Fin.ext ev)
    simpa [dec,Vector.getElem_set_ne _ _ ne,e] using hc

private theorem prefix_split (key : α → Fin k) (xs : List α) (i : Fin k) :
    (xs.filter fun x => decide ((key x).val < i.val+1)).length =
    (xs.filter fun x => decide ((key x).val < i.val)).length +
      (xs.filter fun x => decide (key x = i)).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : key x = i
    · simp [h,ih,Nat.add_assoc]
    · have h' : (key x).val ≠ i.val := fun ev => h (Fin.ext ev)
      have e : (key x).val < i.val+1 ↔ (key x).val < i.val := by omega
      by_cases t : (key x).val < i.val <;> simp only [List.filter_cons,decide_eq_true_eq,h,if_false,e,t,if_true,List.length_cons,ih]; omega

def starts (key : α → Fin k) (xs : List α) (i : Fin k) :=
  ((prefixTable key xs)[i.val]?).getD 0

theorem start_counts (key : α → Fin k) (xs : List α) :
    Counters key (starts key xs) (initEnds key xs) xs := by
  intro i
  simp only [initEnds,Vector.getElem_ofFn,starts]
  rw [prefix_spec key xs (show i.val+1 ≤ k by omega),prefix_spec key xs (by omega)]
  exact prefix_split key xs i

theorem reverse_counts (key : α → Fin k) (lo : Fin k → ℕ) (C : Vector ℕ k) (xs : List α)
    (h : Counters key lo C xs) : Counters key lo C xs.reverse := by
  intro i
  simpa [List.filter_reverse] using h i


/-- Within one key, recorded writes visit descending addresses, with
exactly that key's input subsequence as the payload. -/
theorem subtrace (key : α → Fin k) (lo : Fin k → ℕ) (C : Vector ℕ k) (xs : List α)
    (h : Counters key lo C xs) (i : Fin k) :
    ((writes key C xs).filter fun p => decide (key p.2 = i)) =
      ((xs.filter fun x => decide (key x = i)).zipIdx).map
        (fun p => (lo i + (xs.filter fun x => decide (key x = i)).length - 1 - p.2,p.1)) := by
  induction xs generalizing C with
  | nil => simp [writes]
  | cons x xs ih =>
    have H := dec_counters key lo C x xs h
    have hc := h i
    by_cases e : key x = i
    · simp only [writes,List.filter_cons,e,decide_true,if_true,List.zipIdx_cons,List.map_cons]
      rw [ih _ (e ▸ H)]
      congr 1
      · simp [e] at hc
        congr 1
        simp only [List.length_cons]; omega
      · rw [Nat.zero_add,List.zipIdx_succ]
        simp only [List.map_map,Function.comp_def,List.length_cons]
        congr 1
        funext q
        congr 1
        omega
    · simp [writes,e,ih _ H]

end CLRS.Linear.Count
