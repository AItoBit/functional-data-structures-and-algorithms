import Greedy.ActivityHalls
import Greedy.HallQueueLemmas
import Mathlib.Data.Prod.Lex

namespace CLRS.Greedy.Activity.Halls

open CLRS.Heap

abbrev Key := ℕ ×ₗ ℕ

def fid (a : Key) : ℕ := (ofLex a).2
def endAt (a : Key) : ℕ := (ofLex a).1
def key (e id : ℕ) : Key := toLex (e,id)

@[simp] theorem key_fid (e id : ℕ) : fid (key e id) = id := rfl
@[simp] theorem key_end (e id : ℕ) : endAt (key e id) = e := rfl

theorem endAt_mono {a b : Key} (h : a ≤ b) : endAt a ≤ endAt b :=
  (Prod.Lex.le_iff.mp h).elim Nat.le_of_lt (fun e => e.1.le)

structure QueueState where
  count : ℕ
  keys : ℕ → Key
  rooms : ℕ → List Job

def emptyQueue : QueueState := ⟨0,fun _ => key 0 0,fun _ => []⟩

def QueueState.live (q : QueueState) := active q.count q.keys

def QueueState.view (q : QueueState) : Rooms := q.live.map (fun k => q.rooms (fid k))

def OK (q : QueueState) :=
  Queue.IsMinHeap q.keys q.count ∧ (q.live.map fid).Nodup ∧
  ∀ k ∈ q.live, fid k < q.count ∧ ∃ x xs, q.rooms (fid k) = x :: xs ∧ x.finish = endAt k

theorem empty_ok : OK emptyQueue := by
  refine ⟨?_,by simp [emptyQueue,QueueState.live,active],by simp [emptyQueue,QueueState.live,active]⟩
  intro i hi h
  change i ≤ 0 at h
  omega

@[simp] theorem view_length (q : QueueState) : q.view.length = q.count := by
  simp [QueueState.view,QueueState.live,active]

theorem live_key {q : QueueState} {j : ℕ} (a : 1 ≤ j) (b : j ≤ q.count) :
    q.keys j ∈ q.live := by
  let i : Fin q.count := ⟨j-1,by omega⟩
  apply List.mem_ofFn.mpr
  refine ⟨i,congrArg q.keys ?_⟩
  change j-1+1 = j
  omega

theorem root_min {q : QueueState} (ok : OK q) (h : 0 < q.count) :
    ∀ x ∈ q.live, endAt (q.keys 1) ≤ endAt x := by
  obtain ⟨B,hB,heap,top⟩ := Queue.min_extract_correct ok.1 h
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact endAt_mono (top _ (by omega) (by omega))

def addRoom (q : QueueState) (x : Job) : QueueState :=
  ⟨q.count+1, Queue.insertMin q.keys q.count (key x.finish q.count),
    Function.update q.rooms q.count [x]⟩

def reuseRoom (q : QueueState) (k : Key) (rear : ℕ → Key) (x : Job) : QueueState :=
  ⟨q.count, Queue.insertMin rear (q.count-1) (key x.finish (fid k)),
    Function.update q.rooms (fid k) (x :: q.rooms (fid k))⟩

theorem no_update (rooms : ℕ → List Job) (i : ℕ) (xs : List Job) (ks : List Key)
    (h : ∀ k ∈ ks, fid k ≠ i) :
    ks.map (fun k => (Function.update rooms i xs) (fid k)) =
    ks.map (fun k => rooms (fid k)) := by
  apply List.map_congr_left
  intro k hk
  exact Function.update_of_ne (h k hk) _ _

theorem addRoom_ok (q : QueueState) (x : Job) (h : OK q) :
    OK (addRoom q x) ∧ (QueueState.view (addRoom q x)).Perm ([x] :: q.view) := by
  have pm : (QueueState.live (addRoom q x)).Perm (key x.finish q.count :: q.live) :=
    active_insert (α:=OrderDual Key) q.keys q.count (key x.finish q.count)
  have old (k : Key) (hk : k ∈ q.live) : fid k ≠ q.count := (h.2.2 k hk).1.ne
  refine ⟨⟨Queue.min_insert_correct h.1 _, ?_, ?_⟩, ?_⟩
  · apply (pm.map fid).nodup_iff.mpr
    simp only [List.map_cons,key_fid,List.nodup_cons]
    refine ⟨?_,h.2.1⟩
    intro hm
    obtain ⟨k,hk,e⟩ := List.mem_map.mp hm
    exact old k hk e
  · intro k hk
    rcases List.mem_cons.mp (pm.mem_iff.mp hk) with rfl | hm
    · exact ⟨by simp [addRoom],x,[],by simp [addRoom]⟩
    · obtain ⟨lt,j,js,e,f⟩ := h.2.2 k hm
      exact ⟨lt.trans (Nat.lt_succ_self _),j,js,(Function.update_of_ne (old k hm) _ _).trans e,f⟩
  · unfold QueueState.view
    refine (pm.map _).trans ?_
    change ((Function.update q.rooms q.count [x]) (fid (key x.finish q.count)) ::
      q.live.map (fun k => (Function.update q.rooms q.count [x]) (fid k))).Perm
      ([x] :: q.live.map (fun k => q.rooms (fid k)))
    rw [key_fid,Function.update_self,no_update q.rooms q.count [x] q.live old]

theorem reuseRoom_ok (q : QueueState) (x : Job) (k : Key) (rear : ℕ → Key) (h : OK q)
    (pos : 0 < q.count) (ext : Queue.extractMin q.keys q.count = some (k,rear)) :
    OK (reuseRoom q k rear x) ∧
      (QueueState.view (reuseRoom q k rear x)).Perm ((x :: q.rooms (fid k)) ::
        (active (q.count-1) rear).map (fun p => q.rooms (fid p))) ∧
      (q.rooms (fid k) :: (active (q.count-1) rear).map (fun p => q.rooms (fid p))).Perm q.view := by
  let tail := active (q.count-1) rear
  have ex : (k :: tail).Perm q.live := active_extract (α:=OrderDual Key) pos ext
  have pm : (QueueState.live (reuseRoom q k rear x)).Perm (key x.finish (fid k) :: tail) := by
    have e : q.count-1+1 = q.count := by omega
    simpa only [reuseRoom,QueueState.live,e] using
      (active_insert (α:=OrderDual Key) rear (q.count-1) (key x.finish (fid k)))
  have nd : (fid k :: tail.map fid).Nodup := (ex.map fid).nodup_iff.mpr h.2.1
  have old (p : Key) (hp : p ∈ tail) : fid p ≠ fid k :=
    fun e => (List.nodup_cons.mp nd).1 (List.mem_map.mpr ⟨p,hp,e⟩)
  have mk0 : k ∈ q.live := ex.mem_iff.mp (by simp)
  have HeapTail : Queue.IsMinHeap rear (q.count-1) := by
    obtain ⟨r,er,H,_⟩ := Queue.min_extract_correct h.1 pos
    rw [ext] at er
    cases er
    exact H
  refine ⟨⟨?_,?_,?_⟩,?_,ex.map (fun p => q.rooms (fid p))⟩
  · have H := Queue.min_insert_correct HeapTail (key x.finish (fid k))
    have e : q.count-1+1 = q.count := by omega
    simpa only [reuseRoom,e] using H
  · exact (pm.map fid).nodup_iff.mpr (by simpa using nd)
  · intro p hp
    rcases List.mem_cons.mp (pm.mem_iff.mp hp) with rfl | hp
    · exact ⟨(h.2.2 k mk0).1,x,q.rooms (fid k),by simp [reuseRoom]⟩
    · obtain ⟨lt,j,js,e,f⟩ := h.2.2 p (ex.mem_iff.mp (List.mem_cons_of_mem _ hp))
      exact ⟨lt,j,js,(Function.update_of_ne (old p hp) _ _).trans e,f⟩
  · refine (pm.map _).trans ?_
    change ((Function.update q.rooms (fid k) (x :: q.rooms (fid k))) (fid (key x.finish (fid k))) ::
      tail.map (fun p => (Function.update q.rooms (fid k) (x :: q.rooms (fid k))) (fid p))).Perm
      ((x :: q.rooms (fid k)) :: tail.map (fun p => q.rooms (fid p)))
    rw [key_fid,Function.update_self,no_update q.rooms (fid k) _ tail old]

def addWork (q : QueueState) (x : Job) : ℕ :=
  Queue.riseCount (α:=OrderDual Key) q.keys (q.count+1) (key x.finish q.count) + 1

def reuseWork (q : QueueState) (x : Job) (k : Key) (rear : ℕ → Key) : ℕ :=
  Queue.extractVisits (α:=OrderDual Key) q.keys q.count +
    Queue.riseCount (α:=OrderDual Key) rear q.count (key x.finish (fid k)) + 1

def assign (q : QueueState) (x : Job) : QueueState × ℕ :=
  if 0 < q.count ∧ endAt (q.keys 1) ≤ x.start then
    match Queue.extractMin q.keys q.count with
    | none => (addRoom q x, addWork q x)
    | some (k,rear) => (reuseRoom q k rear x,reuseWork q x k rear)
  else (addRoom q x,addWork q x)

theorem head_good (x : Job) (l : List Job) (h : l.Pairwise (fun a b => Before b a))
    (p : Proper l) (free : canUse x l = true) :
    (x :: l).Pairwise (fun a b => Before b a) := by
  apply List.pairwise_cons.mpr
  refine ⟨?_,h⟩
  intro b hb
  cases l with
  | nil => simp at hb
  | cons a r =>
    have e : a.finish ≤ x.start := of_decide_eq_true free
    rcases List.mem_cons.mp hb with rfl | hb
    · exact e
    · exact ((List.pairwise_cons.mp h).1 b hb).trans ((p a (by simp)).le.trans e)

theorem good_perm {a b : Rooms} (h : a.Perm b) : Good a ↔ Good b := by
  unfold Good
  constructor
  · exact fun g xs hx => g xs (h.mem_iff.mpr hx)
  · exact fun g xs hx => g xs (h.mem_iff.mp hx)

theorem assign_spec (q : QueueState) (x : Job) (ok : OK q) (g : Good q.view)
    (p : Proper q.view.flatten) :
    let q' := (assign q x).1
    OK q' ∧ Good q'.view ∧ q'.view.flatten.Perm (x :: q.view.flatten) ∧
      (q'.count = q.count ∨
        (q'.count = q.count+1 ∧ ∀ l ∈ q.view, canUse x l = false)) := by
  by_cases h : 0 < q.count ∧ endAt (q.keys 1) ≤ x.start
  · obtain ⟨rear,ext,heap,root⟩ := Queue.min_extract_correct ok.1 h.1
    obtain ⟨H,pr,old⟩ := reuseRoom_ok q x _ rear ok h.1 ext
    simp only [assign,h,if_true,ext]
    have hm : q.rooms (fid (q.keys 1)) ∈ q.view := old.mem_iff.mp (by simp)
    have free : canUse x (q.rooms (fid (q.keys 1))) = true := by
      obtain ⟨_,j,js,eq,f⟩ := ok.2.2 _ (live_key (j:=1) (by decide) (by omega))
      simp [eq,canUse,f,h.2]
    have ghead := head_good x _ (g _ hm).2 (fun a ha => p a (List.mem_flatten.mpr ⟨_,hm,ha⟩)) free
    refine ⟨H,(good_perm pr).mpr ?_, (pr.flatten).trans ?_, Or.inl rfl⟩
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact ⟨by simp,ghead⟩
      · exact g l (old.mem_iff.mp (List.mem_cons_of_mem _ hl))
    · exact old.flatten.cons x
  · obtain ⟨H,E⟩ := addRoom_ok q x ok
    simp only [assign,h,if_false]
    refine ⟨H,(good_perm E).mpr ?_,E.flatten,Or.inr ⟨rfl,?_⟩⟩
    · intro ys hy
      rcases List.mem_cons.mp hy with rfl | hy
      · simp
      · exact g _ hy
    · intro l hl
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
      obtain ⟨lt,j,js,e,f⟩ := ok.2.2 k hk
      have pos : 0 < q.count := by omega
      have no : ¬ endAt (q.keys 1) ≤ x.start := fun t => h ⟨pos,t⟩
      have order := root_min ok pos k hk
      simp only [e,canUse,decide_eq_false_iff_not,f]
      omega

theorem assign_work (q : QueueState) (x : Job) :
    (assign q x).2 ≤ 2*Nat.log 2 (q.count+1)+3 ∧ (assign q x).1.count ≤ q.count+1 := by
  have add := Queue.riseCount_bound (α:=OrderDual Key) q.keys (q.count+1) (key x.finish q.count)
  have d := Nat.log_mono_right (b:=2) (Nat.le_succ q.count)
  change Nat.log 2 q.count ≤ Nat.log 2 (q.count+1) at d
  have ex := Queue.extractVisits_bound (α:=OrderDual Key) q.keys q.count
  unfold assign
  split
  · split
    · simp [addRoom,addWork]; omega
    · next k rear ext =>
      have w := Queue.riseCount_bound (α:=OrderDual Key) rear q.count (key x.finish (fid k))
      simp only [reuseWork,reuseRoom]
      omega
  · simp [addRoom,addWork]; omega

def heapRun (q : QueueState) : List Job → QueueState × ℕ
  | [] => (q,0)
  | j :: jobs =>
    let step := assign q j
    let final := heapRun step.1 jobs
    (final.1,step.2+final.2)

theorem heapRun_work (q : QueueState) (xs : List Job) (n : ℕ) (cap : q.count + xs.length ≤ n) :
    (heapRun q xs).2 ≤ xs.length * (2*Nat.log 2 n+3) := by
  induction xs generalizing q with
  | nil => simp [heapRun]
  | cons j xs ih =>
    have ⟨c,s⟩ := assign_work q j
    have bound := ih (assign q j).1 (by simp at cap; omega)
    have mono := Nat.log_mono_right (b:=2) (by simp at cap; omega : q.count+1 ≤ n)
    simp only [heapRun,List.length_cons,Nat.add_mul,one_mul]
    omega

end CLRS.Greedy.Activity.Halls
