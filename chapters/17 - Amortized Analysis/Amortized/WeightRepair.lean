import Amortized.WeightBalanced
import SearchTrees.Update
import Mathlib.Tactic.Ring

namespace CLRS.Amortized.WeightBalanced

open CLRS.SearchTrees (size height inorder)
local notation "Tree" => SearchTrees.Tree

def gap (l r : ℕ) := max (l-r) (r-l)

def localCredit (l r : ℕ) : ℕ := if 2 ≤ gap l r then gap l r else 0

def rawCredit : Tree α → ℕ
  | .empty => 0
  | .node l _ r => localCredit (size l) (size r) + rawCredit l + rawCredit r

noncomputable def potential (a : ℝ) (t : Tree α) : ℝ := rawCredit t / (2*a-1)

theorem potential_nonnegative (a : ℝ) (ha : (1:ℝ)/2 < a) (t : Tree α) :
    0 ≤ potential a t := by
  have hd : 0 < 2*a-1 := by linarith
  unfold potential
  positivity

theorem half_zero (t : Tree α) (h : Half t) : rawCredit t = 0 := by
  induction t with
  | empty => rfl
  | node l x r il ir =>
      obtain ⟨⟨hl,hr⟩,bl,br⟩ := h
      have hh : ¬ 2 ≤ gap (size l) (size r) := by unfold gap; omega
      simp [rawCredit,localCredit,hh,il bl,ir br]

private theorem largeChild (a : ℝ) (ha : (1:ℝ)/2 < a) (l r : ℕ)
    (h : a*(l+r+1:ℝ) < l) : (2*a-1)*(l+r+1:ℝ) ≤ localCredit l r := by
  have hp := mul_le_mul_of_nonneg_right ha.le (show 0 ≤ (l+r+1:ℝ) by positivity)
  have hl : (r:ℝ)+1 < l := by linarith
  have hn : r+2 ≤ l := by
    have q : r+1 < l := by exact_mod_cast hl
    omega
  have eg : gap l r = l-r := by unfold gap; omega
  have hg : 2 ≤ gap l r := by omega
  rw [localCredit, if_pos hg, eg, Nat.cast_sub (by omega)]
  nlinarith

theorem rebuild_paid (a : ℝ) (ha : (1:ℝ)/2 < a) (t : Tree α) (h : ¬At a t) :
    (size t:ℝ) ≤ potential a t := by
  have hd : 0 < 2*a-1 := by linarith
  apply (le_div_iff₀ hd).mpr
  cases t with
  | empty => exact (h trivial).elim
  | node l x r =>
      change ¬(_ ∧ _) at h
      push_neg at h
      simp only [size, rawCredit, Nat.cast_add, Nat.cast_one]
      by_cases hl : a*(size l+size r+1:ℝ) < size l
      · have hb := largeChild a ha (size l) (size r) hl
        have nn₁ : 0 ≤ (rawCredit l:ℝ) := by positivity
        have nn₂ : 0 ≤ (rawCredit r:ℝ) := by positivity
        nlinarith
      · have hr := h (le_of_not_gt hl)
        have hr' : a*(size r+size l+1:ℝ) < size r := by linarith
        have hb := largeChild a ha (size r) (size l) hr'
        have e : localCredit (size r) (size l) = localCredit (size l) (size r) := by
          simp [localCredit,gap,max_comm]
        rw [e] at hb
        have nn₁ : 0 ≤ (rawCredit l:ℝ) := by positivity
        have nn₂ : 0 ≤ (rawCredit r:ℝ) := by positivity
        nlinarith

theorem localCredit_step (l l' r : ℕ) (h₁ : l ≤ l'+1) (h₂ : l' ≤ l+1) :
    localCredit l' r ≤ localCredit l r + 2 := by
  unfold localCredit
  have e : gap l' r ≤ gap l r + 1 := by unfold gap; omega
  split <;> split <;> omega

/-- Single search-path edit, allowing relabeling on the path for successor
transplants. The cost counts the visited vertices, including insertion at a leaf. -/
inductive Edit : Tree α → Tree α → ℕ → Prop
  | miss : Edit (.empty : Tree α) .empty 0
  | insert {x} : Edit .empty (.node .empty x .empty) 1
  | dropL {l x} : Edit (.node l x .empty) l 1
  | dropR {x r} : Edit (.node .empty x r) r 1
  | left {l l' r x y k} :
      Edit l l' k → Edit (.node l x r) (.node l' y r) (k+1)
  | right {l r r' x y k} :
      Edit r r' k → Edit (.node l x r) (.node l y r') (k+1)

theorem edit_bounds {t u : Tree α} {k} (h : Edit t u k) :
    size t ≤ size u+1 ∧ size u ≤ size t+1 ∧
    k ≤ height t+1 ∧ rawCredit u ≤ rawCredit t+2*k := by
  induction h with
  | miss => simp [size,height,rawCredit]
  | insert => simp [size,height,rawCredit,localCredit,gap]
  | dropL => simp [size,height,rawCredit]; omega
  | dropR => simp [size,height,rawCredit]; omega
  | @left l l' r x y k h ih =>
      obtain ⟨a,b,c,d⟩ := ih
      have he := localCredit_step _ _ (size r) a b
      simp only [size,height,rawCredit]
      omega
  | @right l r r' x y k h ih =>
      obtain ⟨a,b,c,d⟩ := ih
      have he := localCredit_step _ _ (size l) a b
      simp only [localCredit,gap,max_comm] at he ⊢
      simp only [size,height,rawCredit,localCredit,gap,max_comm]
      omega

open CLRS.SearchTrees.Update in
theorem insert_edit [LinearOrder α] (x : α) (t : Tree α) :
    Edit t (insert x t) (insertCost x t+1) := by
  induction t with
  | empty => exact Edit.insert
  | node l y r il ir =>
      by_cases h : x < y
      · simpa only [SearchTrees.Update.insert,insertCost,if_pos h, Nat.add_comm 1] using
          (Edit.left (r:=r) (x:=y) (y:=y) il)
      · simpa only [SearchTrees.Update.insert,insertCost,if_neg h, Nat.add_comm 1] using
          (Edit.right (l:=l) (x:=y) (y:=y) ir)

open CLRS.SearchTrees.Update in
theorem min_edit (t : Tree α) : ∀ {x u}, extractMin t = some (x,u) → Edit t u (minCost t) := by
  induction t with
  | empty => simp [extractMin]
  | node l y r il ir =>
      cases l with
      | empty =>
          intro x u he
          simp [extractMin] at he
          obtain ⟨rfl,rfl⟩ := he
          exact Edit.dropR
      | node a z b =>
          intro x u he
          cases e : extractMin (.node a z b) with
          | none => simp [extractMin,e] at he
          | some p =>
            obtain ⟨m,l'⟩ := p
            simp [extractMin,e] at he
            obtain ⟨rfl,rfl⟩ := he
            simpa only [minCost,Nat.add_comm] using
              (Edit.left (r:=r) (x:=y) (y:=y) (il e))

open CLRS.SearchTrees.Update in
theorem max_edit (t : Tree α) : ∀ {x u}, extractMax t = some (x,u) → Edit t u (maxCost t) := by
  induction t with
  | empty => simp [extractMax]
  | node l y r il ir =>
      cases r with
      | empty =>
          intro x u he
          simp [extractMax] at he
          obtain ⟨rfl,rfl⟩ := he
          exact Edit.dropL
      | node a z b =>
          intro x u he
          cases e : extractMax (.node a z b) with
          | none => simp [extractMax,e] at he
          | some p =>
            obtain ⟨m,r'⟩ := p
            simp [extractMax,e] at he
            obtain ⟨rfl,rfl⟩ := he
            simpa only [maxCost,Nat.add_comm] using
              (Edit.right (l:=l) (x:=y) (y:=y) (ir e))

open CLRS.SearchTrees.Update in
theorem join_edit (side : Replacement) (l : Tree α) (y : α) (r : Tree α) :
    Edit (.node l y r) (join side l r) (1+joinCost side l r) := by
  cases l with
  | empty => cases r <;> exact Edit.dropR
  | node a x b =>
      cases r with
      | empty => exact Edit.dropL
      | node c z d =>
        cases side with
        | successor =>
            cases e : extractMin (.node c z d) with
            | none => simpa [e] using extractMin_spec (.node c z d)
            | some p =>
                obtain ⟨m,r'⟩ := p
                simpa only [join,joinCost,e,Option.elim_some,Nat.add_comm] using
                  (Edit.right (l:=.node a x b) (x:=y) (y:=m) (min_edit _ e))
        | predecessor =>
            cases e : extractMax (.node a x b) with
            | none => simpa [e] using extractMax_spec (.node a x b)
            | some p =>
                obtain ⟨m,l'⟩ := p
                simpa only [join,joinCost,e,Option.elim_some,Nat.add_comm] using
                  (Edit.left (r:=.node c z d) (x:=y) (y:=m) (max_edit _ e))

open CLRS.SearchTrees.Update in
theorem delete_edit [LinearOrder α] (side : Replacement) (x : α) (t : Tree α) :
    Edit t (delete side x t) (deleteCost side x t) := by
  induction t with
  | empty => exact Edit.miss
  | node l y r il ir =>
      by_cases hl : x < y
      · simpa only [delete,deleteCost,if_pos hl,Nat.add_comm] using
          (Edit.left (r:=r) (x:=y) (y:=y) il)
      by_cases hr : y < x
      · simpa only [delete,deleteCost,if_neg hl,if_pos hr,Nat.add_comm] using
          (Edit.right (l:=l) (x:=y) (y:=y) ir)
      · simpa only [delete,deleteCost,if_neg hl,if_neg hr] using join_edit side l y r

/-- Rebuild the highest violated node along the edited path. The unit rebuild
charge is the size of the rebuilt subtree. -/
inductive Repair (a : ℝ) : Tree α → Tree α → ℕ → Prop
  | stay {t} : Balanced a t → Repair a t t 0
  | root {t} : ¬At a t → Repair a t (rebuild t) (size t)
  | left {l l' r x k} : Repair a l l' k → At a (.node l x r) → Balanced a r →
      Repair a (.node l x r) (.node l' x r) k
  | right {l r r' x k} : Repair a r r' k → At a (.node l x r) → Balanced a l →
      Repair a (.node l x r) (.node l x r') k

theorem repair_exists {a : ℝ} (ha : (1:ℝ)/2 < a) {t u : Tree α} {k}
    (h : Edit t u k) (b : Balanced a t) : ∃ v c, Repair a u v c := by
  classical
  induction h with
  | miss => exact ⟨_,0,Repair.stay b⟩
  | insert =>
      exact ⟨_,0,Repair.stay (half_balanced _ a ha.le (by simp [Half,size]))⟩
  | dropL => exact ⟨_,0,Repair.stay b.2.1⟩
  | dropR => exact ⟨_,0,Repair.stay b.2.2⟩
  | @left l l' r x y k h ih =>
      by_cases good : At a (.node l' y r)
      · obtain ⟨v,c,repair⟩ := ih b.2.1
        exact ⟨_,c,Repair.left repair good b.2.2⟩
      · exact ⟨_,_,Repair.root good⟩
  | @right l r r' x y k h ih =>
      by_cases good : At a (.node l y r')
      · obtain ⟨v,c,repair⟩ := ih b.2.2
        exact ⟨_,c,Repair.right repair good b.2.1⟩
      · exact ⟨_,_,Repair.root good⟩

theorem repair_bounds {a : ℝ} (ha : (1:ℝ)/2 < a) {t u : Tree α} {k}
    (h : Repair a t u k) :
    size u = size t ∧ inorder u = inorder t ∧ Balanced a u ∧
    (k:ℝ) + potential a u ≤ potential a t := by
  have hd : 0 < 2*a-1 := by linarith
  induction h with
  | stay h => exact ⟨rfl,rfl,h,by simp⟩
  | @root t h =>
      have ⟨s,e,b⟩ := rebuild_spec t
      exact ⟨s,e,half_balanced _ a ha.le b,by
        simpa [potential, half_zero _ b] using rebuild_paid a ha _ h⟩
  | left h har hbr ih =>
      obtain ⟨s,e,b,p⟩ := ih
      refine ⟨by simp [size,s],by simp [inorder,e],⟨by simpa only [At,s] using har,b,hbr⟩,?_⟩
      simp only [potential,rawCredit,s,Nat.cast_add, add_div] at p ⊢
      linarith
  | right h har hbl ih =>
      obtain ⟨s,e,b,p⟩ := ih
      refine ⟨by simp [size,s],by simp [inorder,e],⟨by simpa only [At,s] using har,hbl,b⟩,?_⟩
      simp only [potential,rawCredit,s,Nat.cast_add,add_div] at p ⊢
      linarith

theorem repair_valid [LT α] {a : ℝ} (ha : (1:ℝ)/2 < a)
    {t u : Tree α} {k} (h : Repair a t u k) (v : SearchTrees.Valid t) :
    SearchTrees.Valid u := by
  simpa only [SearchTrees.Valid,(repair_bounds ha h).2.1] using v

theorem amortized_edit_and_repair {a : ℝ} (ha : (1:ℝ)/2 < a)
    {t u v : Tree α} {k c} (edit : Edit t u k) (repair : Repair a u v c) :
    (k:ℝ)+c+potential a v ≤ potential a t+(1+2/(2*a-1))*k := by
  have hd : 0 < 2*a-1 := by linarith
  have he := (edit_bounds edit).2.2.2
  have hb : (rawCredit u:ℝ) ≤ (rawCredit t:ℝ)+2*k := by exact_mod_cast he
  have p := div_le_div_of_nonneg_right hb hd.le
  rw [add_div, mul_div_assoc (2:ℝ)] at p
  have h := (repair_bounds ha repair).2.2.2
  have p' : potential a u ≤ potential a t+2/(2*a-1)*k := by
    have e : 2 * ((k:ℝ) / (2*a-1)) = 2/(2*a-1)*k := by ring
    rw [e] at p
    exact p
  rw [add_mul,one_mul]
  linarith [p']

theorem amortized_logarithmic {a : ℝ} (ha : (1:ℝ)/2 < a) (a1 : a < 1)
    {t u : Tree α} {k} (b : Balanced a t) (hn : 0 < size t) (edit : Edit t u k) :
    ∃ v c, Repair a u v c ∧ Balanced a v ∧
      (k:ℝ)+c+potential a v ≤ potential a t+
        (1+2/(2*a-1))*(Real.log (size t)/(-Real.log a)+2) := by
  obtain ⟨v,c,repair⟩ := repair_exists ha edit b
  refine ⟨v,c,repair,(repair_bounds ha repair).2.2.1,?_⟩
  apply le_trans (amortized_edit_and_repair ha edit repair)
  have hd : 0 < 2*a-1 := by linarith
  have hc : 0 ≤ 1+2/(2*a-1) := by positivity
  apply add_le_add_left (mul_le_mul_of_nonneg_left ?_ hc)
  have h := height_logarithmic t a (by linarith) a1 b hn
  have hk : k ≤ (height t-1)+2 := by
    have := (edit_bounds edit).2.2.1
    omega
  have hk' : (k:ℝ) ≤ ((height t-1 : ℕ):ℝ)+2 := by exact_mod_cast hk
  linarith

end CLRS.Amortized.WeightBalanced
