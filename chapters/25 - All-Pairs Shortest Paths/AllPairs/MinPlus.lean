import Mathlib.Algebra.Order.AddGroupWithTop
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.FinRange

namespace CLRS.AllPairs.MinPlus

abbrev Dist := WithTop ℤ
abbrev Matrix (n : ℕ) := Fin n → Fin n → Dist

def best (f : α → Dist) : List α → Dist
  | [] => ⊤
  | x :: xs => min (f x) (best f xs)

theorem best_bound (f : α → Dist) (xs : List α) (w : ℤ) :
    best f xs ≤ (w : Dist) ↔ ∃ x ∈ xs, f x ≤ (w : Dist) := by
  induction xs with
  | nil => simp [best]
  | cons x xs ih => simp only [best,min_le_iff,ih,List.mem_cons]; aesop

theorem dist_ext {a b : Dist} (h : ∀ w : ℤ, a ≤ (w : Dist) ↔ b ≤ (w : Dist)) : a = b := by
  apply le_antisymm
  · by_cases hb : b = ⊤
    · simp [hb]
    · obtain ⟨z,rfl⟩ := WithTop.ne_top_iff_exists.mp hb
      exact (h z).mpr le_rfl
  · by_cases ha : a = ⊤
    · simp [ha]
    · obtain ⟨z,rfl⟩ := WithTop.ne_top_iff_exists.mp ha
      exact (h z).mp le_rfl

theorem add_bound {a b : Dist} {w : ℤ} :
    a + b ≤ (w : Dist) ↔
      ∃ x y : ℤ, a ≤ (x : Dist) ∧ b ≤ (y : Dist) ∧ x+y ≤ w := by
  constructor
  · intro h
    have na : a ≠ ⊤ := by intro e; simp [e] at h
    have nb : b ≠ ⊤ := by intro e; simp [e] at h
    obtain ⟨x,rfl⟩ := WithTop.ne_top_iff_exists.mp na
    obtain ⟨y,rfl⟩ := WithTop.ne_top_iff_exists.mp nb
    exact ⟨x,y,le_rfl,le_rfl,by exact_mod_cast h⟩
  · rintro ⟨x,y,ha,hb,h⟩
    have na : a ≠ ⊤ := by intro e; simp [e] at ha
    have nb : b ≠ ⊤ := by intro e; simp [e] at hb
    obtain ⟨u,rfl⟩ := WithTop.ne_top_iff_exists.mp na
    obtain ⟨v,rfl⟩ := WithTop.ne_top_iff_exists.mp nb
    exact_mod_cast (show u+v ≤ w by
      have ha' := WithTop.coe_le_coe.mp ha
      have hb' := WithTop.coe_le_coe.mp hb
      omega)

def product (a b : Matrix n) : Matrix n :=
  fun i j => best (fun k => a i k + b k j) (List.finRange n)

theorem product_bound (a b : Matrix n) (i j : Fin n) (w : ℤ) :
    product a b i j ≤ (w : Dist) ↔
      ∃ k, ∃ x y : ℤ, a i k ≤ (x : Dist) ∧ b k j ≤ (y : Dist) ∧ x+y ≤ w := by
  simp [product,best_bound,add_bound]

theorem product_assoc (a b c : Matrix n) : product (product a b) c = product a (product b c) := by
  funext i j
  apply dist_ext
  intro w
  constructor
  · intro h
    obtain ⟨v,p,z,hp,hz,pz⟩ := (product_bound _ _ _ _ _).mp h
    obtain ⟨u,x,y,hx,hy,xy⟩ := (product_bound _ _ _ _ _).mp hp
    exact (product_bound _ _ _ _ _).mpr ⟨u,x,y+z,hx,
      (product_bound _ _ _ _ _).mpr ⟨v,y,z,hy,hz,le_rfl⟩,by omega⟩
  · intro h
    obtain ⟨u,x,p,hx,hp,xp⟩ := (product_bound _ _ _ _ _).mp h
    obtain ⟨v,y,z,hy,hz,yz⟩ := (product_bound _ _ _ _ _).mp hp
    exact (product_bound _ _ _ _ _).mpr ⟨v,x+y,z,
      (product_bound _ _ _ _ _).mpr ⟨u,x,y,hx,hy,le_rfl⟩,hz,by omega⟩

def identity : Matrix n := fun i j => if i = j then 0 else ⊤

theorem product_identity (a : Matrix n) : product a identity = a := by
  funext i j
  apply dist_ext
  intro w
  rw [product_bound]
  constructor
  · rintro ⟨k,x,y,hx,hy,bound⟩
    have e : k = j := by
      by_contra hn
      simp [identity,hn] at hy
    subst k
    simp [identity] at hy
    exact hx.trans (WithTop.coe_le_coe.mpr (by omega))
  · intro h
    exact ⟨j,w,0,h,by simp [identity],by omega⟩

theorem identity_product (a : Matrix n) : product identity a = a := by
  funext i j
  apply dist_ext
  intro w
  rw [product_bound]
  constructor
  · rintro ⟨k,x,y,hx,hy,bound⟩
    have e : i = k := by
      by_contra hn
      simp [identity,hn] at hx
    subst k
    simp [identity] at hx
    exact hy.trans (WithTop.coe_le_coe.mpr (by omega))
  · intro h
    exact ⟨i,0,w,by simp [identity],h,by omega⟩

/-- A weight-labelled walk with exactly the specified number of edges. -/
inductive Walk (a : Matrix n) : ℕ → Fin n → Fin n → ℤ → Prop
  | nil (i : Fin n) : Walk a 0 i i 0
  | snoc {k : ℕ} {i j l : Fin n} {x y : ℤ} : Walk a k i j x → a j l = (y : Dist) → Walk a (k+1) i l (x+y)

theorem Walk.append {a : Matrix n} {p q : ℕ} {i j k : Fin n} {x y : ℤ}
    (l : Walk a p i j x) (r : Walk a q j k y) :
    Walk a (p+q) i k (x+y) := by
  induction r with
  | nil => simpa using l
  | snoc _ weight ih => simpa [Nat.add_assoc,Int.add_assoc] using Walk.snoc (ih l) weight

theorem Walk.split {a : Matrix n} {p q : ℕ} {i j : Fin n} {w : ℤ}
    (walk : Walk a (p+q) i j w) :
    ∃ k x y, Walk a p i k x ∧ Walk a q k j y ∧ x+y = w := by
  induction q generalizing j w with
  | zero => exact ⟨j,w,0,walk,.nil _,by simp⟩
  | succ q ih =>
    cases walk with
    | snoc h e =>
      obtain ⟨k,x,y,one,two,eq⟩ := ih h
      exact ⟨k,x,_,one,.snoc two e,by omega⟩

def Bounded (a d : Matrix n) (edges : ℕ) : Prop :=
  ∀ i j (w : ℤ), d i j ≤ (w : Dist) ↔ ∃ cost ≤ w, Walk a edges i j cost

theorem identity_bounded (a : Matrix n) : Bounded a identity 0 := by
  intro i j w
  simp only [identity]
  constructor
  · intro h
    by_cases e : i = j
    · subst j
      exact ⟨0,by simpa using h,.nil _⟩
    · simp [e] at h
  · rintro ⟨cost,le,proof⟩
    cases proof
    simpa using WithTop.coe_le_coe.mpr le

theorem matrix_bounded (a : Matrix n) : Bounded a a 1 := by
  intro i j w
  constructor
  · intro h
    have nt : a i j ≠ ⊤ := fun e => by simp [e] at h
    obtain ⟨cost,hc⟩ := WithTop.ne_top_iff_exists.mp nt
    rw [← hc] at h
    exact ⟨cost,WithTop.coe_le_coe.mp h,by simpa using Walk.snoc (.nil i) hc.symm⟩
  · rintro ⟨cost,b,p⟩
    cases p with
    | snoc prev e =>
      cases prev
      simpa [e] using WithTop.coe_le_coe.mpr b

theorem product_bounded {a b c : Matrix n} {p q : ℕ}
    (h : Bounded a b p) (e : Bounded a c q) : Bounded a (product b c) (p+q) := by
  intro i j w
  rw [product_bound]
  constructor
  · rintro ⟨k,x,y,hx,hy,le⟩
    obtain ⟨u,ux,path⟩ := (h i k x).mp hx
    obtain ⟨v,vy,tail⟩ := (e k j y).mp hy
    exact ⟨u+v,by omega,path.append tail⟩
  · rintro ⟨cost,le,walk⟩
    obtain ⟨k,x,y,left,right,equal⟩ := walk.split
    exact ⟨k,x,y,(h i k x).mpr ⟨x,le_rfl,left⟩,(e k j y).mpr ⟨y,le_rfl,right⟩,by omega⟩

def slow (a : Matrix n) : ℕ → Matrix n
  | 0 => identity
  | k+1 => product (slow a k) a

def squares (a : Matrix n) : ℕ → Matrix n
  | 0 => a
  | k+1 => let d := squares a k; product d d

theorem slow_spec (a : Matrix n) (k : ℕ) : Bounded a (slow a k) k := by
  induction k with
  | zero => exact identity_bounded _
  | succ k ih => exact product_bounded ih (matrix_bounded _)

theorem square_spec (a : Matrix n) (k : ℕ) : Bounded a (squares a k) (2^k) := by
  induction k with
  | zero => exact matrix_bounded _
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_two]
    exact product_bounded ih ih

theorem Walk.pad {a : Matrix n} {m : ℕ} {i j : Fin n} {w : ℤ}
    (zero : ∀ v, a v v = 0) (p : Walk a m i j w) (extra : ℕ) :
    Walk a (m+extra) i j w := by
  induction extra with
  | zero => exact p
  | succ k ih => simpa using Walk.snoc ih (show a j j = (0 : ℤ) from zero j)

theorem bounded_means_atMost {a b : Matrix n} {k : ℕ} (zero : ∀ v, a v v = 0)
    (h : Bounded a b k) (i j : Fin n) (w : ℤ) :
    b i j ≤ (w : Dist) ↔ ∃ m ≤ k, ∃ cost ≤ w, Walk a m i j cost := by
  constructor
  · intro le
    obtain ⟨cost,cs,p⟩ := (h i j w).mp le
    exact ⟨k,le_rfl,cost,cs,p⟩
  · rintro ⟨m,le,cost,cs,p⟩
    have pad := p.pad zero (k-m)
    have eq : m+(k-m) = k := by omega
    exact (h i j w).mpr ⟨cost,cs,eq ▸ pad⟩

end CLRS.AllPairs.MinPlus
