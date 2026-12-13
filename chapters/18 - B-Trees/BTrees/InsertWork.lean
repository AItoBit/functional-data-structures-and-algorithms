import BTrees.Insert

namespace CLRS.BTrees.Insertion

variable [LinearOrder α]

/-- Cost of one logical B-tree page traversal. The CPU charge counts local
key-slot work; the page-I/O charge counts disk reads and writes. -/
structure Work where
  cpu : ℕ
  io : ℕ
  deriving Repr

def Work.plus (a b : Work) : Work := ⟨a.cpu+b.cpu,a.io+b.io⟩

/-- Determine the same next recursive page as `descend`, recording whether
three split pages must be written in addition to the child read. -/
def descentWork (t : ℕ) (x : α) (child : Page α h) : Page α h × Work :=
  match splitFull t child with
  | none => (child, ⟨1,1⟩)
  | some (l,m,r) =>
    (if m < x then r else l, ⟨4*count child+4,4⟩)

/-- Scan separators as in `route`. The extra CPU unit on each scanned
separator accounts for the comparison and rebuilding the scanned prefix. -/
def routeWork (t : ℕ) (x : α) (first : Page α h) :
    List (α × Page α h) → Page α h × Work
  | [] => descentWork t x first
  | (key,child)::rest =>
    let (page,w) := if x < key then descentWork t x first else routeWork t x child rest
    (page, w.plus ⟨2,0⟩)

def nonfullWork (t : ℕ) (x : α) : {h : ℕ} → Page α h → Work
  | 0, xs => ⟨2*xs.length+2,1⟩
  | h+1, (first,rest) =>
    let (next,w) := routeWork t x first rest
    w.plus (nonfullWork t x (h:=h) next)

def insertionWork (t : ℕ) (x : α) (p : Tree α) : Work :=
  match splitFull t p.2 with
  | none => nonfullWork t x p.2
  | some (l,m,r) => (⟨4*count p.2+4,3⟩ : Work).plus (nonfullWork t x (.branch l [(m,r)]))

theorem descend_only_selected (t : ℕ) (x : α) (p : Page α h)
    (ps : List (α × Page α h)) (f g : Page α h → Page α h)
    (eq : f (descentWork t x p).1 = g (descentWork t x p).1) :
    descend t x f p ps = descend t x g p ps := by
  unfold descentWork at eq
  unfold descend
  cases hs : splitFull t p with
  | none => rw [hs] at eq; exact congrArg (fun r => (r,ps)) eq
  | some triple =>
    rcases triple with ⟨l,m,r⟩
    rw [hs] at eq
    by_cases q : m < x
    · simp [if_pos q] at eq ⊢
      exact eq
    · simp [if_neg q] at eq ⊢
      exact eq

/-- Only the child tracked by the cost recurrence is passed to the recursive
insertion; changing the update elsewhere has no effect on the page returned. -/
theorem route_only_selected (t : ℕ) (x : α) (p : Page α h)
    (ps : List (α × Page α h)) (f g : Page α h → Page α h)
    (eq : f (routeWork t x p ps).1 = g (routeWork t x p ps).1) :
    route t x f p ps = route t x g p ps := by
  induction ps generalizing p with
  | nil => exact descend_only_selected t x p [] f g eq
  | cons pair rest ih =>
    rcases pair with ⟨k,c⟩
    by_cases q : x < k
    · rw [show (routeWork t x p ((k,c)::rest)).1 = (descentWork t x p).1 by
        simp [routeWork,q]] at eq
      simpa only [route,if_pos q] using descend_only_selected t x p ((k,c)::rest) f g eq
    · rw [show (routeWork t x p ((k,c)::rest)).1 = (routeWork t x c rest).1 by
        simp [routeWork,q]] at eq
      simp only [route,if_neg q,ih c eq]

theorem descent_work_bound (t : ℕ) (ht : 2 ≤ t) (x : α) (p : Page α h)
    (hp : Sized t (t-1) p) :
    let a := descentWork t x p
    Sized t (t-1) a.1 ∧ count a.1 < capacity t ∧
      a.2.cpu ≤ 4*capacity t+4 ∧ a.2.io ≤ 4 := by
  have hpmax := (sized_bounds hp).2
  unfold descentWork
  cases e : splitFull t p with
  | none =>
    change Sized t (t-1) p ∧ count p < capacity t ∧ 1 ≤ 4*capacity t+4 ∧ 1 ≤ 4
    exact ⟨hp,splitFull_none ht hpmax e,by omega,by decide⟩
  | some triple =>
    rcases triple with ⟨l,m,r⟩
    obtain ⟨hl,hr⟩ := splitFull_sized ht hp e
    obtain ⟨el,er,bd⟩ := splitFull_sizes ht e
    by_cases q : m < x
    · simp only [if_pos q,Prod.fst,Prod.snd]
      exact ⟨hr,by omega,by omega,le_rfl⟩
    · simp only [if_neg q,Prod.fst,Prod.snd]
      exact ⟨hl,by omega,by omega,le_rfl⟩

theorem route_work_bound (t : ℕ) (ht : 2 ≤ t) (x : α)
    (p : Page α h) (ps : List (α × Page α h))
    (hp : Sized t (t-1) p) (hps : ∀ a ∈ ps, Sized t (t-1) a.2) :
    let a := routeWork t x p ps
    Sized t (t-1) a.1 ∧ count a.1 < capacity t ∧
      a.2.cpu ≤ 2*ps.length+4*capacity t+4 ∧ a.2.io ≤ 4 := by
  induction ps generalizing p with
  | nil => simpa [routeWork] using descent_work_bound t ht x p hp
  | cons pair rest ih =>
    rcases pair with ⟨key,child⟩
    by_cases hx : x < key
    · simp only [routeWork,if_pos hx,Work.plus,List.length_cons]
      obtain ⟨a,b,c,d⟩ := descent_work_bound t ht x p hp
      exact ⟨a,b,by omega,d⟩
    · simp only [routeWork,if_neg hx,Work.plus,List.length_cons]
      obtain ⟨a,b,c,d⟩ := ih child (hps (key,child) (by simp))
        (fun z hz => hps z (List.mem_cons_of_mem _ hz))
      exact ⟨a,b,by omega,d⟩

theorem nonfull_work_bound (t : ℕ) (ht : 2 ≤ t) (x : α) (p : Page α h) (lo : ℕ)
    (valid : Sized t lo p) :
    (nonfullWork t x p).cpu ≤ (6*capacity t+4)*(h+1) ∧
      (nonfullWork t x p).io ≤ 4*h+1 := by
  induction h generalizing lo with
  | zero =>
    have bound := (sized_bounds valid).2
    change p.length ≤ capacity t at bound
    change 2*p.length+2 ≤ (6*capacity t+4)*(0+1) ∧ 1 ≤ 4*0+1
    constructor <;> omega
  | succ h ih =>
    change Page α h × List (α × Page α h) at p
    obtain ⟨first,rest⟩ := p
    have cap : rest.length ≤ capacity t := valid.2.1
    obtain ⟨a,_,localCPU,localIO⟩ := route_work_bound t ht x first rest valid.2.2.1 valid.2.2.2
    obtain ⟨restCPU,restIO⟩ := ih (routeWork t x first rest).1 (t-1) a
    refine ⟨?_,?_⟩
    · change (routeWork t x first rest).2.cpu +
        (nonfullWork t x (routeWork t x first rest).1).cpu ≤ _
      rw [show h+1+1 = (h+1)+1 by rfl,Nat.mul_succ]
      omega
    · change (routeWork t x first rest).2.io +
        (nonfullWork t x (routeWork t x first rest).1).io ≤ _
      omega

theorem insertion_work_bound (t : ℕ) (ht : 2 ≤ t) (x : α) (p : Tree α)
    (valid : ValidSize t p) :
    (insertionWork t x p).cpu ≤ (6*capacity t+4)*(p.1+3) ∧
      (insertionWork t x p).io ≤ 4*p.1+8 := by
  unfold insertionWork
  cases e : splitFull t p.2 with
  | none =>
    obtain ⟨a,b⟩ := nonfull_work_bound t ht x p.2 _ valid
    change (nonfullWork t x p.2).cpu ≤ _ ∧ (nonfullWork t x p.2).io ≤ _
    refine ⟨a.trans (Nat.mul_le_mul_left _ (by omega)),by omega⟩
  | some triple =>
    rcases triple with ⟨l,m,r⟩
    obtain ⟨hl,hr⟩ := splitFull_sized ht valid e
    have cap : 1 ≤ capacity t := by unfold capacity; omega
    have proper : Sized t 1 (.branch l [(m,r)]) := by
      exact ⟨le_rfl,cap,hl,fun z hz => List.mem_singleton.mp hz ▸ hr⟩
    obtain ⟨a,b⟩ := nonfull_work_bound t ht x (.branch l [(m,r)]) 1 proper
    change (nonfullWork t x (.branch l [(m,r)])).cpu ≤ (6*capacity t+4)*(p.1+2) at a
    have rn := (sized_bounds valid).2
    refine ⟨?_,?_⟩
    · change 4*count p.2+4+(nonfullWork t x (.branch l [(m,r)])).cpu ≤ _
      rw [show p.1+3 = (p.1+2)+1 by omega,Nat.mul_succ]
      omega
    · change 3+(nonfullWork t x (.branch l [(m,r)])).io ≤ _
      omega

end CLRS.BTrees.Insertion
