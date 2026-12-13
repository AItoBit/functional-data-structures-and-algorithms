import FibHeap.Heap234Union

namespace CLRS.FibHeap.Heap234

/-- Replace a leaf through its handle, recomputing cached minima on the path. -/
def replace [LinearOrder α] (k : α) : Tree α h → Handle → Option (Tree α h)
  | .leaf _, [] => some (.leaf k)
  | .two _ a b, 0::p => (replace k a p).map (fun a' => two a' b)
  | .two _ a b, 1::p => (replace k b p).map (fun b' => two a b')
  | .three _ a b c, 0::p => (replace k a p).map (fun a' => three a' b c)
  | .three _ a b c, 1::p => (replace k b p).map (fun b' => three a b' c)
  | .three _ a b c, 2::p => (replace k c p).map (fun c' => three a b c')
  | .four _ a b c d, 0::p => (replace k a p).map (fun a' => four a' b c d)
  | .four _ a b c d, 1::p => (replace k b p).map (fun b' => four a b' c d)
  | .four _ a b c d, 2::p => (replace k c p).map (fun c' => four a b c' d)
  | .four _ a b c d, 3::p => (replace k d p).map (fun d' => four a b c d')
  | _, _ => none

def decrease [LinearOrder α] (t : Tree α h) (p : Handle) (k : α) : Option (Tree α h) :=
  match read t p with
  | none => none
  | some old => if k ≤ old then replace k t p else none

theorem replace_spec [LinearOrder α] (k : α) (t : Tree α h) (ht : Valid t) (p : Handle) (old : α)
    (e : read t p = some old) :
    ∃ u pre post, replace k t p = some u ∧ read u p = some k ∧ Valid u ∧
      keys t = pre ++ old :: post ∧ keys u = pre ++ k :: post := by
  induction t generalizing p with
  | leaf a =>
    cases p with
    | nil =>
      simp [read] at e
      subst old
      exact ⟨.leaf k,[],[],rfl,rfl,trivial,rfl,rfl⟩
    | cons i p => cases i <;> simp [read] at e
  | two m a b ia ib =>
    obtain ⟨_,va,vb⟩ := ht
    cases p with
    | nil => simp [read] at e
    | cons i p =>
      cases i with
      | zero =>
        have e' : read a p = some old := e
        obtain ⟨a',pre,post,rep,r,v,source,result⟩ := ia va p e'
        refine ⟨two a' b,(pre),(post ++ keys b),?_,r,(valid_two a' b).mpr ⟨v,vb⟩,?_,?_⟩
        · rw [replace,rep]; rfl
        · simp [keys,source,List.append_assoc]
        · simp [keys_two,result,List.append_assoc]
      | succ i =>
        cases i with
        | zero =>
          have e' : read b p = some old := e
          obtain ⟨b',pre,post,rep,r,v,source,result⟩ := ib vb p e'
          refine ⟨two a b',(keys a ++ pre),(post),?_,r,(valid_two a b').mpr ⟨va,v⟩,?_,?_⟩
          · rw [replace,rep]; rfl
          · simp [keys,source,List.append_assoc]
          · simp [keys_two,result,List.append_assoc]
        | succ i =>
          simp [read] at e
  | three m a b c ia ib ic =>
    obtain ⟨_,va,vb,vc⟩ := ht
    cases p with
    | nil => simp [read] at e
    | cons i p =>
      cases i with
      | zero =>
        have e' : read a p = some old := e
        obtain ⟨a',pre,post,rep,r,v,source,result⟩ := ia va p e'
        refine ⟨three a' b c,(pre),(post ++ keys b ++ keys c),?_,r,(valid_three a' b c).mpr ⟨v,vb,vc⟩,?_,?_⟩
        · rw [replace,rep]; rfl
        · simp [keys,source,List.append_assoc]
        · simp [keys_three,result,List.append_assoc]
      | succ i =>
        cases i with
        | zero =>
          have e' : read b p = some old := e
          obtain ⟨b',pre,post,rep,r,v,source,result⟩ := ib vb p e'
          refine ⟨three a b' c,(keys a ++ pre),(post ++ keys c),?_,r,(valid_three a b' c).mpr ⟨va,v,vc⟩,?_,?_⟩
          · rw [replace,rep]; rfl
          · simp [keys,source,List.append_assoc]
          · simp [keys_three,result,List.append_assoc]
        | succ i =>
          cases i with
          | zero =>
            have e' : read c p = some old := e
            obtain ⟨c',pre,post,rep,r,v,source,result⟩ := ic vc p e'
            refine ⟨three a b c',(keys a ++ keys b ++ pre),(post),?_,r,(valid_three a b c').mpr ⟨va,vb,v⟩,?_,?_⟩
            · rw [replace,rep]; rfl
            · simp [keys,source,List.append_assoc]
            · simp [keys_three,result,List.append_assoc]
          | succ i =>
            simp [read] at e
  | four m a b c d ia ib ic id =>
    obtain ⟨_,va,vb,vc,vd⟩ := ht
    cases p with
    | nil => simp [read] at e
    | cons i p =>
      cases i with
      | zero =>
        have e' : read a p = some old := e
        obtain ⟨a',pre,post,rep,r,v,source,result⟩ := ia va p e'
        refine ⟨four a' b c d,(pre),(post ++ keys b ++ keys c ++ keys d),?_,r,(valid_four a' b c d).mpr ⟨v,vb,vc,vd⟩,?_,?_⟩
        · rw [replace,rep]; rfl
        · simp [keys,source,List.append_assoc]
        · simp [keys_four,result,List.append_assoc]
      | succ i =>
        cases i with
        | zero =>
          have e' : read b p = some old := e
          obtain ⟨b',pre,post,rep,r,v,source,result⟩ := ib vb p e'
          refine ⟨four a b' c d,(keys a ++ pre),(post ++ keys c ++ keys d),?_,r,(valid_four a b' c d).mpr ⟨va,v,vc,vd⟩,?_,?_⟩
          · rw [replace,rep]; rfl
          · simp [keys,source,List.append_assoc]
          · simp [keys_four,result,List.append_assoc]
        | succ i =>
          cases i with
          | zero =>
            have e' : read c p = some old := e
            obtain ⟨c',pre,post,rep,r,v,source,result⟩ := ic vc p e'
            refine ⟨four a b c' d,(keys a ++ keys b ++ pre),(post ++ keys d),?_,r,(valid_four a b c' d).mpr ⟨va,vb,v,vd⟩,?_,?_⟩
            · rw [replace,rep]; rfl
            · simp [keys,source,List.append_assoc]
            · simp [keys_four,result,List.append_assoc]
          | succ i =>
            cases i with
            | zero =>
              have e' : read d p = some old := e
              obtain ⟨d',pre,post,rep,r,v,source,result⟩ := id vd p e'
              refine ⟨four a b c d',(keys a ++ keys b ++ keys c ++ pre),(post),?_,r,(valid_four a b c d').mpr ⟨va,vb,vc,v⟩,?_,?_⟩
              · rw [replace,rep]; rfl
              · simp [keys,source,List.append_assoc]
              · simp [keys_four,result,List.append_assoc]
            | succ i =>
              simp [read] at e

theorem decrease_spec [LinearOrder α] (t : Tree α h) (ht : Valid t) (p : Handle)
    (old k : α) (e : read t p = some old) (le : k ≤ old) :
    ∃ u pre post, decrease t p k = some u ∧ read u p = some k ∧ Valid u ∧
      keys t = pre ++ old :: post ∧ keys u = pre ++ k :: post := by
  simp only [decrease,e]
  rw [if_pos le]
  exact replace_spec k t ht p old e

end CLRS.FibHeap.Heap234
