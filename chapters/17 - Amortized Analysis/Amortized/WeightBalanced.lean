import SearchTrees.Query
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CLRS.Amortized.WeightBalanced

open CLRS.SearchTrees (Tree size height inorder)

def Half : SearchTrees.Tree α → Prop
  | .empty => True
  | .node l _ r => (2*size l ≤ size l+size r+1 ∧ 2*size r ≤ size l+size r+1)
      ∧ Half l ∧ Half r

/-- Consume exactly the requested prefix using structural halves, without
repeated slicing of the inorder list. The third component counts calls. -/
def plant : ℕ → List α → SearchTrees.Tree α × List α × ℕ
  | 0, xs => (.empty,xs,1)
  | n+1, xs =>
    let (a,ys,c) := plant (n/2) xs
    match ys with
    | [] => (a,[],c+1)
    | x::zs =>
      let (b,rest,d) := plant (n-n/2) zs
      (.node a x b,rest,c+d+1)
termination_by n _ => n
decreasing_by all_goals omega

theorem plant_spec (n : ℕ) (xs : List α) (h : n ≤ xs.length) :
    size (plant n xs).1 = n ∧
    inorder (plant n xs).1 ++ (plant n xs).2.1 = xs ∧
    Half (plant n xs).1 ∧ (plant n xs).2.2 = 2*n+1 := by
  induction n using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    cases n with
    | zero => simp [plant,size,inorder,Half]
    | succ n =>
      have hl := ih (n/2) (by omega) xs (by omega)
      rcases e : plant (n/2) xs with ⟨l,ys,c⟩
      simp only [e] at hl
      obtain ⟨hs,hi,hb,hc⟩ := hl
      have hy : (inorder l).length + ys.length = xs.length := by
        simpa using congrArg List.length hi
      rw [CLRS.SearchTrees.size_inorder,hs] at hy
      cases ys with
      | nil => simp at hy; omega
      | cons x zs =>
        have hr := ih (n-n/2) (by omega) zs (by simp at hy; omega)
        rcases er : plant (n-n/2) zs with ⟨r,rs,d⟩
        simp only [er] at hr
        obtain ⟨hrs,hri,hrb,hrc⟩ := hr
        rw [plant,e]
        dsimp only
        rw [er]
        refine ⟨by simp [size,hs,hrs]; omega,?_,?_,by simp [hc,hrc]; omega⟩
        · change (inorder l ++ x :: inorder r) ++ rs = _
          rw [List.append_assoc,List.cons_append,hri,hi]
        · simp only [Half, size,hs,hrs]
          exact ⟨⟨by omega,by omega⟩,hb,hrb⟩

/-- Collect the keys in order while constructing each list cell once. -/
def collect : SearchTrees.Tree α → List α → List α × ℕ
  | .empty, tail => (tail,1)
  | .node l x r, tail =>
    let (rs,cr) := collect r tail
    let (ls,cl) := collect l (x::rs)
    (ls,cl+cr+1)

theorem collect_spec (t : SearchTrees.Tree α) (tail : List α) :
    collect t tail = (inorder t ++ tail, 2*size t+1) := by
  induction t generalizing tail with
  | empty => rfl
  | node l x r il ir =>
      simp [collect,il,ir,inorder,size,List.append_assoc]
      omega

def rebuild (t : SearchTrees.Tree α) := (plant (size t) (collect t []).1).1

private theorem rebuild_eq (t : SearchTrees.Tree α) :
    rebuild t = (plant (size t) (inorder t)).1 := by
  simp [rebuild,collect_spec]

theorem rebuild_spec (t : SearchTrees.Tree α) :
    size (rebuild t) = size t ∧ inorder (rebuild t) = inorder t ∧ Half (rebuild t) := by
  obtain ⟨s,e,h,_⟩ := plant_spec (size t) (inorder t) (by simp [CLRS.SearchTrees.size_inorder])
  have er := congrArg List.length e
  simp only [List.length_append,CLRS.SearchTrees.size_inorder,s] at er
  have hn : (plant (size t) (inorder t)).2.1 = [] :=
    List.length_eq_zero_iff.mp (by omega)
  simp [rebuild_eq,s,hn] at e ⊢
  exact ⟨e,h⟩

theorem rebuild_valid [LT α] (t : SearchTrees.Tree α) (h : SearchTrees.Valid t) :
    SearchTrees.Valid (rebuild t) := by
  simpa only [SearchTrees.Valid,(rebuild_spec t).2.1] using h

theorem rebuild_work (t : SearchTrees.Tree α) : (plant (size t) (inorder t)).2.2 = 2*size t+1 :=
  (plant_spec (size t) (inorder t) (by simp [CLRS.SearchTrees.size_inorder])).2.2.2

theorem rebuild_linear_work (t : SearchTrees.Tree α) :
    (collect t []).2 + (plant (size t) (collect t []).1).2.2 = 4*size t+2 := by
  simp [collect_spec,rebuild_work]
  omega

def At (a : ℝ) : SearchTrees.Tree α → Prop
  | .empty => True
  | .node l _ r => (size l : ℝ) ≤ a*(size l+size r+1 : ℝ) ∧
      (size r : ℝ) ≤ a*(size l+size r+1 : ℝ)

def Balanced (a : ℝ) : SearchTrees.Tree α → Prop
  | .empty => True
  | .node l x r => At a (.node l x r) ∧ Balanced a l ∧ Balanced a r

theorem half_balanced (t : SearchTrees.Tree α) (a : ℝ) (ha : (1:ℝ)/2 ≤ a) (h : Half t) :
    Balanced a t := by
  induction t with
  | empty => trivial
  | node l x r il ir =>
    obtain ⟨⟨hl,hr⟩,hc,hd⟩ := h
    have H₁ : 2*(size l:ℝ) ≤ size l+size r+1 := by exact_mod_cast hl
    have H₂ : 2*(size r:ℝ) ≤ size l+size r+1 := by exact_mod_cast hr
    have H₃ := mul_le_mul_of_nonneg_right ha (show 0 ≤ (size l+size r+1:ℝ) by positivity)
    exact ⟨⟨by linarith, by linarith⟩,il hc,ir hd⟩

theorem height_power (t : SearchTrees.Tree α) (a : ℝ) (ha : 0 < a) (h : Balanced a t) (hn : 0 < size t) :
    1 ≤ a^(height t-1) * size t := by
  induction t with
  | empty => simp [size] at hn
  | node l x r il ir =>
    obtain ⟨⟨hl,hr⟩,hc,hd⟩ := h
    simp only [height, Nat.add_sub_cancel,size]
    rw [max_def]
    split
    · by_cases rr : r = .empty
      · subst r
        simp [height,size]
      · cases r with
        | empty => contradiction
        | node p y q =>
          have he := ir hd (show 0 < size (.node p y q) from Nat.succ_pos _)
          have hs := mul_le_mul_of_nonneg_left hr (show 0 ≤ a^(height (.node p y q)-1) by positivity)
          rw [← mul_assoc, ← pow_succ,
            Nat.sub_add_cancel (show 1 ≤ height (.node p y q) from Nat.succ_le_succ (Nat.zero_le _))] at hs
          simpa only [Nat.cast_add,Nat.cast_one] using le_trans he hs
    · by_cases ll : l = .empty
      · subst l
        simp [height,size]
      · cases l with
        | empty => contradiction
        | node p y q =>
          have he := il hc (show 0 < size (.node p y q) from Nat.succ_pos _)
          have hs := mul_le_mul_of_nonneg_left hl (show 0 ≤ a^(height (.node p y q)-1) by positivity)
          rw [← mul_assoc, ← pow_succ,
            Nat.sub_add_cancel (show 1 ≤ height (.node p y q) from Nat.succ_le_succ (Nat.zero_le _))] at hs
          simpa only [Nat.cast_add,Nat.cast_one] using le_trans he hs

theorem height_logarithmic (t : SearchTrees.Tree α) (a : ℝ) (ha : 0 < a) (a1 : a < 1)
    (h : Balanced a t) (hn : 0 < size t) :
    ((height t-1 : ℕ) : ℝ) ≤ Real.log (size t) / (-Real.log a) := by
  apply (le_div_iff₀ (neg_pos.mpr (Real.log_neg ha a1))).mpr
  have hp := Real.log_le_log (by norm_num : (0:ℝ)<1) (height_power t a ha h hn)
  rw [Real.log_one, Real.log_mul (pow_ne_zero _ ha.ne') (by exact_mod_cast hn.ne'),
    Real.log_pow] at hp
  linarith

theorem search_logarithmic [LinearOrder α] (key : α) (t : SearchTrees.Tree α)
    (a : ℝ) (ha : 0 < a) (a1 : a < 1) (h : Balanced a t) (hn : 0 < size t) :
    ((SearchTrees.Query.search key t []).2:ℝ) ≤ Real.log (size t) / (-Real.log a) + 1 := by
  have hc := SearchTrees.Query.search_cost key t []
  have hq : (SearchTrees.Query.search key t []).2 ≤ (height t-1)+1 := by omega
  have hr : ((SearchTrees.Query.search key t []).2:ℝ) ≤ ((height t-1:ℕ):ℝ)+1 := by
    exact_mod_cast hq
  linarith [height_logarithmic t a ha a1 h hn]

end CLRS.Amortized.WeightBalanced
