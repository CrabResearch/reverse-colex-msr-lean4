import Proofs.ReverseColexMsr.RC_A1_TransferTreeAndConcat

/-!
# The prescribed successor and stackless generation

Indices in a word are zero-based. In particular, `lastTail` is the paper's
j minus one. The chain maximum uses an integer sentinel, while all tested
digits are naturals and subtraction is guarded by the available weight.
-/

namespace Proofs.ReverseColexMsr.RC_ASM
open RC_A1
noncomputable section
open Classical

variable {N n W p b t : ℕ} {F : Finset (Word N)} {a d : Word N}
  {α : Word (N-1)} {A B : List ℕ}

def missing (W : ℕ) (x : Word n) := W - weight x

def lastTail (x : Word n) : ℕ :=
  (insert 0 ((Finset.range n).filter fun i ↦ 0 < sym x i)).max' (by simp)

def pad (x : Word n) := n - 1 - lastTail x

theorem pad_le (x : Word n) : pad x ≤ n-1 := Nat.sub_le _ _

theorem pad_zero (x : Word n) (i : ℕ) (hi : n - pad x ≤ i) : sym x i = 0 := by
  by_cases h : i < n
  · by_contra! e
    have le : i ≤ lastTail x :=
      Finset.le_max' (insert 0 ((Finset.range n).filter fun j ↦ 0 < sym x j)) i
        (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h,Nat.pos_of_ne_zero e⟩))
    unfold pad at hi
    omega
  · exact dite_eq_right h

theorem pad_spec (x : Word n) (hp : p < n)
    (hz : ∀ i, n-p ≤ i → i < n → sym x i = 0)
    (he : n-p-1 = 0 ∨ 0 < sym x (n-p-1)) : pad x = p := by
  let s := insert 0 ((Finset.range n).filter fun i ↦ 0 < sym x i)
  have hm : lastTail x ∈ s := Finset.max'_mem _ _
  have hlo : n-p-1 ≤ lastTail x := by
    rcases he with h|h
    · omega
    exact Finset.le_max' s _ (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩))
  simp only [s,Finset.mem_insert,Finset.mem_filter,Finset.mem_range] at hm
  unfold pad
  rcases hm with h|⟨h,g⟩
  · omega
  by_contra! bad
  exact g.ne' (hz _ (by omega) h)

def available (W : ℕ) (x : Word n) := missing W x + sym x 0

/-- The suffix u occupies the coordinates strictly after p+1. -/
def chainWord (W : ℕ) (x : Word (N-1)) (b : ℕ) : Word N := fun i ↦
  if i.val < pad x then 0 else if i.val = pad x then b
  else if i.val = pad x + 1 then available W x - b else sym x (i.val - (pad x + 1))

def Test (F : Finset (Word N)) (W : ℕ) (x : Word (N-1)) (b : ℕ) : Prop :=
  0 < b ∧ b ≤ available W x ∧ chainWord W x b ∈ F

def indices (F : Finset (Word N)) (W : ℕ) (x : Word (N-1)) :=
  (Finset.Icc 1 (available W x)).filter (fun b ↦ chainWord W x b ∈ F)

def topIndex (s : Finset ℕ) : ℤ := if h : s.Nonempty then ↑(s.max' h) else -1

def chainB (F : Finset (Word N)) (W : ℕ) (x : Word (N-1)) :=
  topIndex (indices F W x)

def output (B : ℤ) (z : ℕ) :=
  if B ≠ -1 ∧ (z : ℤ) = B then 0 else if B ≠ -1 ∧ (z : ℤ) < B then z+1 else z

def hF (F : Finset (Word N)) (W : ℕ) (x : Word (N-1)) :=
  output (chainB F W x) (missing W x)

theorem mem_indices : b ∈ indices F W α ↔ Test F W α b := by
  simp only [indices,Finset.mem_filter,Finset.mem_Icc,Test,and_assoc,Nat.one_le_iff_ne_zero,
    Nat.pos_iff_ne_zero]

theorem chain_first (hN : 3 ≤ N) (W : ℕ) (x : Word (N-1)) (hb : 0 < b) :
    firstPos (chainWord W x b) = pad x := by
  have := pad_le x
  apply first_spec
  · rw [sym_mk _ (by omega)]
    simpa [chainWord] using hb
  · intro i hi
    rw [sym_mk _ (by omega)]
    simp [chainWord,hi]

theorem chain_parent (hN : 3 ≤ N) (W : ℕ) (x : Word (N-1)) (hb : 0 < b)
    (hs : b ≤ available W x) :
    par (chainWord W x b) = chainWord W x (b-1) := by
  rw [par,chain_first hN W x hb]
  funext i
  unfold shift chainWord
  split_ifs <;> omega

theorem test_parent (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W)
    (h : Test F W α b) : chainWord W α (b-1) ∈ F := by
  rw [← chain_parent hN W α h.1 h.2.1]
  apply hf.2.2 _ h.2.2
  intro e
  have := chain_first hN W α h.1
  rw [e,root_first (by omega) hW] at this
  have := pad_le α
  omega

/-- Every nonempty chain includes the zero end and has no gaps. -/
theorem chain_interval (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W)
    (h : Test F W α b) : ∀ k ≤ b, chainWord W α k ∈ F := by
  induction b with
  | zero => have := h.1; omega
  | succ b ih =>
    intro k hk
    rcases hk.eq_or_lt with e|l
    · exact e.symm ▸ h.2.2
    have hm : chainWord W α b ∈ F := test_parent hN hW hf h
    rcases Nat.eq_zero_or_pos b with e|g
    · rwa [show k = b by omega]
    exact ih ⟨g,le_trans (Nat.le_succ _) h.2.1,hm⟩ k (by omega)

theorem test_iff (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W) :
    Test F W α b ↔ 0 < b ∧ (b : ℤ) ≤ chainB F W α := by
  unfold chainB topIndex
  split
  · rename_i h
    have hm := mem_indices.mp (Finset.max'_mem _ h)
    constructor
    · intro he
      exact ⟨he.1,Int.ofNat_le.mpr (Finset.le_max' _ _ (mem_indices.mpr he))⟩
    · rintro ⟨hb,hle⟩
      exact ⟨hb,le_trans (Int.ofNat_le.mp hle) hm.2.1,
        chain_interval hN hW hf hm _ (Int.ofNat_le.mp hle)⟩
  · rename_i h
    constructor
    · exact fun he ↦ False.elim (h ⟨_,mem_indices.mpr he⟩)
    · omega

/-- Local form of the permutation 0,1,...,B ↦ 1,2,...,B,0. -/
theorem hF_local (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W) (x : Word (N-1)) :
    hF F W x = if Test F W x (missing W x + 1) then missing W x + 1
      else if Test F W x (missing W x) then 0 else missing W x := by
  rw [test_iff hN hW hf,test_iff hN hW hf,hF,output]
  split_ifs <;> omega

/-- Window immediately before the exchange at offset p inside the zero run. -/
def face (a : Word N) (p : ℕ) := short (rot (p+1) a)

theorem face_sym (a : Word N) (_hp : p+1 < N) {i : ℕ} (hi : i < N-1) :
    sym (face a p) i = sym a ((p+1+i)%N) := by
  rw [sym_mk _ hi]
  rfl

theorem face_missing (hp : p+1 < N) (ha : weight a = W) :
    missing W (face a p) = sym a p := by
  have h := weight_short (by omega : 0 < N) (rot (p+1) a)
  rw [weight_rot,ha,sym_mk _ (by omega),rot] at h
  change W = weight (face a p) + sym a ((p+1+(N-1))%N) at h
  rw [show p+1+(N-1) = N+p by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)] at h
  unfold missing
  omega

theorem face_mem (hp : p+1 < N) (a : Word N) : face a p ∈ orbit a :=
  Finset.mem_image.mpr ⟨⟨_,hp⟩,Finset.mem_univ _,rfl⟩

/-- The last positive symbol of the necklace pins down the split u | 0^p.
This also handles empty u. -/
theorem face_pad (hp : p+1 < N) (hp' : p ≤ firstPos a)
    (hw : 0 < weight a) (hn : IsNecklace a) : pad (face a p) = p := by
  apply pad_spec _ (by omega)
  · intro i hl hi
    rw [face_sym a hp hi,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    exact first_zero a (by omega)
  · right
    rw [face_sym a hp (by omega),show p+1+(N-1-p-1) = N-1 by omega,
      Nat.mod_eq_of_lt (by omega)]
    exact last_positive hw hn

theorem chain_recover (hp : p+1 < N) (hp' : p ≤ firstPos a)
    (hw : 0 < weight a) (hn : IsNecklace a) (ha : weight a = W) :
    chainWord W (face a p) (missing W (face a p)) = a := by
  have ez := face_missing hp ha
  have e0 : sym (face a p) 0 = sym a (p+1) := by
    rw [face_sym a hp (by omega),add_zero,Nat.mod_eq_of_lt hp]
  funext i
  rw [chainWord,face_pad hp hp' hw hn,available,ez,e0,← sym_val a i]
  split_ifs with l e g
  · exact (first_zero a (by omega)).symm
  · rw [e]
  · rw [g,Nat.add_sub_cancel_left]
  · rw [face_sym a hp (by omega),show p+1+(i.val-(p+1)) = i.val by omega,
      Nat.mod_eq_of_lt i.isLt]

theorem face_chain (hN : 3 ≤ N) (W : ℕ) (x : Word (N-1)) :
    face (chainWord W x (missing W x)) (pad x) = x := by
  have h := pad_le x
  funext i
  rw [← sym_val (face _ _) i,face_sym _ (by omega) i.isLt,← sym_val x i]
  by_cases hi : pad x+1+i.val < N
  · rw [Nat.mod_eq_of_lt hi,sym_mk _ hi]
    by_cases e : i.val = 0
    · simp [chainWord,e,available]
    · simp [chainWord,show pad x+1+i.val ≠ pad x by omega,
        show ¬ pad x+1+i.val < pad x by omega,e]
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega),sym_mk _ (by omega),
      pad_zero x i.val (by omega)]
    simp [chainWord,show pad x+1+i.val-N < pad x by omega]

/-! ## Tracking continuations across a cyclic splice -/

def Emits (C : List ℕ) (x : Word n) (y : ℕ) : Prop :=
  ∃ i : ℤ, window n C i = x ∧ cyc C (i+n) = y

theorem Emits.swap {x : Word n} {y : ℕ} (h : Emits (A++B) x y) : Emits (B++A) x y := by
  obtain ⟨i,hi,hy⟩ := h
  refine ⟨i-A.length,?_,?_⟩
  · rwa [← window_swap,show (A.length : ℤ)+(i-A.length) = i by omega]
  · rwa [← cyc_swap,show (A.length : ℤ)+(i-A.length+n) = i+n by omega]

theorem Emits.unique {S : Finset (Word n)} {x : Word n} {y : ℕ}
    (hu : IsUniversalCycle n S A) (hA : 0 < A.length) (h : Emits A x y)
    {i : ℤ} (hi : window n A i = x) : cyc A (i+n) = y := by
  obtain ⟨j,hj,hy⟩ := h
  let idx (k : ℤ) : Fin A.length := ⟨(k%A.length).toNat,by
    have := Int.emod_lt_of_pos k (by omega : 0 < (A.length : ℤ))
    omega⟩
  have e (k : ℤ) : ((idx k).val : ℤ) = k % A.length :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have he (k : ℤ) : window n A (idx k).val = window n A k := by
    rw [e]; simpa using window_reduce n A k 0
  have eq : idx i = idx j := hu.bijection.2.1 (Set.mem_univ _) (Set.mem_univ _)
    ((he i).trans (hi.trans (hj.symm.trans (he j).symm)))
  rw [← cyc_reduce A i,← e,eq,e,cyc_reduce,hy]

theorem emits_ap (hN : 0 < N) (ha : weight a = W) (hx : α ∈ orbit a) :
    Emits (ap a) α (missing W α) := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  refine ⟨i.val,ap_window hN a _,?_⟩
  have he := weight_short hN (rot i.val a)
  rw [weight_rot,ha,sym_mk _ (by omega),rot] at he
  rw [← Nat.cast_add,cyc_ap hN,missing]
  change W = weight (short (rot i.val a)) + sym a ((i.val+(N-1))%N) at he
  omega

theorem at_cut (hp : p+1 < N) (hp' : p ≤ firstPos a) (he : EndsIn A a)
    (hz : StartsZero A p) :
    window (N-1) A ((p : ℤ)+1-N) = face a p := by
  funext i
  rw [window,← sym_val (face _ _) i,face_sym a hp i.isLt]
  by_cases h : p+1+i.val < N
  · rw [Nat.mod_eq_of_lt h,← he _ h]; congr 1; omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega),first_zero a (by omega),
    show (p : ℤ)+1-N+i.val = ((p+1+i.val-N : ℕ) : ℤ) by omega,hz _ (by omega)]

theorem window_period (n : ℕ) (A : List ℕ) (i : ℤ) :
    window n A (i+A.length) = window n A i := by
  funext j
  rw [window,window,add_right_comm,cyc_period]

/-- The only altered continuation on the A side is the last one in
the interval of representatives [-q, |A|-q). It now reads B[p]. -/
theorem splice_emit {q y : ℕ} {S : Finset (Word n)} {x : Word n}
    (hA : 0 < A.length) (hB : p < B.length)
    (hs : Shared A B q p) (hn : n = q+p+1) (hu : IsUniversalCycle n S A)
    (hx : x ∈ S) (hy : Emits A x y) :
    Emits (A++B) x (if x = window n A (-(q : ℤ)-1) then cyc B p else y) := by
  have hb : 0 < B.length := by omega
  split
  · rename_i he
    let i := -(q : ℤ)-1+A.length
    refine ⟨i,?_,?_⟩
    · rw [shared_window hA hb hs hn i (by unfold i; omega) (by unfold i; omega)]
      exact (window_period _ _ _).trans he.symm
    · rw [show i + n = (A.length : ℤ)+p by unfold i; omega]
      exact cyc_append_right (by omega) (by omega)
  · rename_i he
    obtain ⟨i,lo,hi,ei⟩ := window_rep q (hu.2.symm ▸ hx : x ∈ windows n A)
    have lt : i+1 < (A.length : ℤ)-q := by
      by_contra! h
      exact he (ei.symm.trans (by rw [show i = -(q : ℤ)-1+A.length by omega,window_period]))
    refine ⟨i,(shared_window hA hb hs hn i lo hi).trans ei,?_⟩
    have e := congrFun (shared_window hA hb hs hn (i+1) (by omega) lt) ⟨n-1,by omega⟩
    change cyc (A++B) (i+1+((n-1 : ℕ) : ℤ)) = cyc A (i+1+((n-1 : ℕ) : ℤ)) at e
    rw [show i+1+((n-1 : ℕ) : ℤ) = i+n by omega] at e
    exact e.trans (hy.unique hu hA ei)

def Down (W : ℕ) (x : Word (N-1)) (d : Word N) : Prop :=
  0 < missing W x ∧ chainWord W x (missing W x) = d

def Up (W : ℕ) (x : Word (N-1)) (d : Word N) : Prop :=
  missing W x + 1 ≤ available W x ∧ chainWord W x (missing W x + 1) = d

theorem down_iff (hN : 3 ≤ N) (hj : firstPos d+1 < N)
    (hw : 0 < weight d) (hn : IsNecklace d) (hd : weight d = W) :
    Down W α d ↔ α = face d (firstPos d) := by
  constructor
  · rintro ⟨hz,rfl⟩
    rw [chain_first hN _ _ hz,face_chain hN]
  · rintro rfl
    exact ⟨by rw [face_missing hj hd]; exact (first_positive hw).2,
      chain_recover hj le_rfl hw hn hd⟩

theorem up_iff (hN : 3 ≤ N) (hc : Child a d)
    (hw : 0 < weight d) (hn : IsNecklace d) (hd : weight d = W) :
    Up W α d ↔ α = face a (firstPos d) := by
  have hj := hc.1
  constructor
  · rintro ⟨hs,e⟩
    rw [← hc.2,← e,chain_first hN _ _ (Nat.succ_pos _),
      chain_parent hN _ _ (Nat.succ_pos _) hs,Nat.succ_sub_one,face_chain hN]
  · rintro rfl
    have le : firstPos d ≤ firstPos a := by rw [← hc.2]; rcases par_first hj with h|h <;> omega
    have wa : weight a = W := by rw [← hc.2,par_weight hw hj,hd]
    have hwa : 0 < weight a := by omega
    have na : IsNecklace a := by rw [← hc.2]; exact (par_necklace hw hn hj).1
    have h1 : 0 < sym (face a (firstPos d)) 0 := by
      rw [face_sym _ hj (by omega),add_zero,Nat.mod_eq_of_lt hj,← hc.2,par_next d hj]
      omega
    have hs : missing W (face a (firstPos d))+1 ≤ available W (face a (firstPos d)) :=
      Nat.add_le_add_left h1 _
    refine ⟨hs,?_⟩
    let x := face a (firstPos d)
    let c : Word N := chainWord W x (missing W x+1)
    have hfc : firstPos c = firstPos d :=
      (chain_first hN W x (Nat.succ_pos _)).trans (face_pad hj le hwa na)
    have hpc : par c = a := (chain_parent hN W x (Nat.succ_pos _) hs).trans
      (chain_recover hj le hwa na wa)
    have hwc : 0 < weight c := by
      have hh : sym c (firstPos d) = missing W x+1 := by
        rw [sym_mk _ (by omega)]
        simp [c,chainWord,x,face_pad hj le hwa na]
      have hh' := Finset.single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨firstPos d,by omega⟩ : Fin N))
      rw [sym_mk _ (by omega)] at hh
      exact lt_of_lt_of_le (by omega) hh'
    change c = d
    calc
      c = unshift (par c) (firstPos c) := (unshift_par hwc).symm
      _ = d := by rw [hpc,hfc,← hc.2,unshift_par hw]

theorem test_insert_up (d : Word N) :
    Test (insert d F) W α (missing W α+1) ↔ Test F W α (missing W α+1) ∨ Up W α d := by
  simp only [Test,Up,Finset.mem_insert,Nat.succ_pos,true_and]
  tauto

theorem test_insert_down (d : Word N) :
    Test (insert d F) W α (missing W α) ↔ Test F W α (missing W α) ∨ Down W α d := by
  have le : missing W α ≤ available W α := Nat.le_add_right _ _
  simp only [Test,Down,Finset.mem_insert,le,true_and]
  tauto

theorem chain_mem (hN : 3 ≤ N) (hm : chainWord W α (missing W α) ∈ F) :
    α ∈ shorthandSet F := by
  have := pad_le α
  exact Finset.mem_biUnion.mpr ⟨_,hm,by
    simpa only [face_chain hN] using
      face_mem (N := N) (p := pad α) (by omega) (chainWord W α (missing W α))⟩

theorem absent_tests (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W)
    (hx : α ∉ shorthandSet F) :
    ¬ Test F W α (missing W α+1) ∧ ¬ Test F W α (missing W α) :=
  ⟨fun h ↦ hx (chain_mem hN (test_parent hN hW hf h)),fun h ↦ hx (chain_mem hN h.2.2)⟩

theorem extend_closed (hf : TransferClosed F W) (hd : weight d = W ∧ IsNecklace d)
    (ha : par d ∈ F) : TransferClosed (insert d F) W := by
  refine ⟨Finset.insert_nonempty _ _,?_,?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact hd
    · exact hf.2.1 x h
  · intro x hx hn
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact Finset.mem_insert_of_mem ha
    · exact Finset.mem_insert_of_mem (hf.2.2 x h hn)

/-- One step of the chain: the old endpoint has output zero, which
moves to the newly inserted child. All other chains are untouched. -/
theorem exchange (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W)
    (hc : Child a d) (ha : a ∈ F) (hd : weight d = W ∧ IsNecklace d)
    (dis : Disjoint (shorthandSet F) (orbit d)) :
    hF F W (face a (firstPos d)) = 0 ∧
    (∀ x ∈ shorthandSet F, hF (insert d F) W x =
      if x = face a (firstPos d) then sym d (firstPos d) else hF F W x) ∧
    (∀ x ∈ orbit d, hF (insert d F) W x =
      if x = face d (firstPos d) then 0 else missing W x) := by
  have hw : 0 < weight d := by rw [hd.1]; exact hW
  have hj := hc.1
  have hnew := extend_closed hf hd (by rwa [hc.2])
  have ep := (hf.2.1 a ha).1
  have hp := (first_positive hw).2
  have hne : d ∉ F := fun h ↦ Finset.disjoint_left.mp dis
    (Finset.mem_biUnion.mpr ⟨d,h,face_mem hj d⟩) (face_mem hj d)
  have up (x : Word (N-1)) := up_iff (α := x) hN hc hw hd.2 hd.1
  have down (x : Word (N-1)) := down_iff (α := x) hN hj hw hd.2 hd.1
  constructor
  · let x := face a (firstPos d)
    have hu := (up x).mpr rfl
    have no : ¬ Test F W x (missing W x+1) := fun h ↦ hne (hu.2 ▸ h.2.2)
    have hm : chainWord W x (missing W x) ∈ F := by
      have he := chain_parent hN W x (Nat.succ_pos _) hu.1
      rw [hu.2,hc.2,Nat.succ_sub_one] at he
      rwa [← he]
    rw [hF_local hN hW hf,ite_eq_right no]
    split
    · rfl
    · rename_i hn
      exact Nat.eq_zero_of_not_pos fun h ↦ hn ⟨h,Nat.le_add_right _ _,hm⟩
  constructor
  · intro x hx
    have ne : x ≠ face d (firstPos d) := fun e ↦
      Finset.disjoint_left.mp dis hx (e.symm ▸ face_mem hj d)
    rw [hF_local hN hW hnew,hF_local hN hW hf,test_insert_up,test_insert_down,up,down]
    by_cases e : x = face a (firstPos d)
    · subst x
      simp only [or_true,↓reduceIte,face_missing hj ep]
      rw [← hc.2,par_here d (by omega)]
      omega
    · simp [e,ne]
  · intro x hx
    have no : x ∉ shorthandSet F := fun h ↦ Finset.disjoint_left.mp dis h hx
    have ht := absent_tests hN hW hf no
    have ne : x ≠ face a (firstPos d) := fun e ↦
      no (e.symm ▸ Finset.mem_biUnion.mpr ⟨a,ha,face_mem hj a⟩)
    rw [hF_local hN hW hnew,test_insert_up,test_insert_down,up,down]
    simp [ht.1,ht.2,ne]

def Realizes (F : Finset (Word N)) (W : ℕ) (A : List ℕ) : Prop :=
  TransferClosed F W ∧ IsUniversalCycle (N-1) (shorthandSet F) A ∧
    ∀ x ∈ shorthandSet F, Emits A x (hF F W x)

theorem realize_insert (hN : 3 ≤ N) (hW : 0 < W) (hold : Realizes F W A)
    (hc : Child a d) (ha : a ∈ F) (hd : weight d = W ∧ IsNecklace d)
    (hA : firstPos d < A.length) (he : EndsIn A a) (hz : StartsZero A (firstPos d))
    (dis : Disjoint (shorthandSet F) (orbit d)) :
    Realizes (insert d F) W (ap d ++ A) := by
  obtain ⟨hf,hu,hy⟩ := hold
  have hw : 0 < weight d := by rw [hd.1]; exact hW
  have hj := hc.1
  have le : firstPos d ≤ firstPos a := by rw [← hc.2]; rcases par_first hj with h|h <;> omega
  have hb : firstPos d < (ap d).length := by rw [ap_length]; exact first_lt_period hw
  have hs := transfer_context hN hw hc he hz
  have ex := exchange hN hW hf hc ha hd dis
  have ecut : -((N-2-firstPos d : ℕ) : ℤ)-1 = (firstPos d : ℤ)+1-N := by omega
  have old := at_cut hj le he hz
  have new := at_cut hj le_rfl (ap_ends (by omega) d) (ap_starts hw)
  have zero : cyc A (firstPos d) = 0 := by
    have hm : face a (firstPos d) ∈ shorthandSet F :=
      Finset.mem_biUnion.mpr ⟨a,ha,face_mem hj a⟩
    have h := (hy _ hm).unique hu (by omega) old
    rw [show (firstPos d : ℤ)+1-N+((N-1 : ℕ) : ℤ) = firstPos d by omega,ex.1] at h
    exact h
  refine ⟨extend_closed hf hd (by rwa [hc.2]),?_,?_⟩
  · rw [shorthand_insert]
    exact lem_insert hN hw hc (by omega) hu he hz dis
  · intro x hx
    rw [shorthand_insert,Finset.mem_union] at hx
    rcases hx with h|h
    · have e := splice_emit (by omega) hb hs (by omega) hu h (hy x h)
      rw [ecut,old,cyc_ap (by omega),Nat.mod_eq_of_lt (by omega),← ex.2.1 x h] at e
      exact e.swap
    · have e := splice_emit (by omega) hA hs.symm (by omega) (ap_cycle (by omega) d) h
        (emits_ap (by omega) hd.1 h)
      rw [ecut,new,zero,← ex.2.2 x h] at e
      exact e

def Correct (W : ℕ) (xs : List (Word N)) := Realizes xs.toFinset W (blocks xs)

theorem Correct.swap {l r : List (Word N)} (h : Correct W (l++r)) :
    Correct W (r++l) := by
  unfold Correct at *
  rw [blocks_append,List.toFinset_append] at h ⊢
  rw [Finset.union_comm]
  exact ⟨h.1,h.2.1.swap,fun x hx ↦ (h.2.2 x hx).swap⟩

theorem Correct.rotate {z : List (Word N)} (h : Correct W (a::z)) : Correct W (z++[a]) :=
  Correct.swap (l := [a]) (r := z) h

theorem Correct.unrotate {z : List (Word N)} (h : Correct W (z++[a])) : Correct W (a::z) := h.swap

variable {xs : List (Word N)}

def Expands (F : Finset (Word N)) (W : ℕ) (a : Word N) (xs : List (Word N)) : Prop :=
  ∀ z : List (Word N), Valid F (xs++z) → Correct W (a::z) →
    StartsZero (blocks z ++ ap a) (firstPos a) → xs ≠ [] → Correct W (xs++z)

theorem expand_edge (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W)
    (g : Grows F d xs) (ih : Expands F W d xs)
    (edge : xs ≠ [] → Child a d ∧ firstPos d ≤ firstPos a)
    (z : List (Word N)) (hv : Valid F (a :: (xs ++ z))) (base : Correct W (a::z))
    (hz : StartsZero (blocks z ++ ap a) (firstPos a)) :
    Correct W (a :: (xs ++ z)) := by
  cases g with
  | empty => exact base
  | @node d l r hb _ _ _ _ =>
    obtain ⟨hc,hp⟩ := edge (by simp)
    have hw := hf.pos hW d hb
    have ha : IsAperiodic a := by
      rw [← hc.2]
      exact (par_necklace hw (hf.2.1 d hb).2 hc.1).2
    have hlen : (ap a).length = N := (ap_length a).trans ha
    have hv' := hv.rotate
    rw [List.append_assoc] at hv'
    apply Correct.unrotate
    rw [List.append_assoc]
    apply ih (z++[a]) hv' _ _ (by simp)
    · have small : Valid F (d::(z++[a])) := by
        apply hv'.sub
        exact List.Sublist.cons_cons _ (List.sublist_append_right _ _)
      have hd := disjoint_rest hf hb (l := z++[a]) (fun x hx ↦ small.2 x (by simp [hx]))
        (List.nodup_cons.mp small.1).1
      have prev := base.rotate
      unfold Correct at prev ⊢
      simp only [blocks_append,blocks_cons,blocks_nil,List.append_nil] at prev ⊢
      rw [List.toFinset_cons]
      have hj := hc.1
      exact realize_insert hN hW prev hc (by simp) (hf.2.1 _ hb)
        (by simp only [List.length_append,hlen]; omega)
        (literal_parent (by omega) ha _) (hz.mono hp) hd
    · simp only [blocks_append,blocks_cons,blocks_nil,List.append_nil]
      exact (hz.mono hp).append (by rw [List.length_append,hlen]; have := hc.1; omega) _

theorem expand_tree (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W)
    (g : Grows F a xs) : Expands F W a xs := by
  induction g with
  | empty => exact fun _ _ _ _ h ↦ False.elim (h rfl)
  | @node a l r ha hl hr gl gr il ir =>
    intro z hv base hz _
    have hw := hf.pos hW a ha
    rw [List.cons_append,List.append_assoc] at hv ⊢
    have vr : Valid F (a::(r++z)) :=
      hv.sub (List.Sublist.cons_cons _ (List.sublist_append_right _ _))
    have right := expand_edge hN hW hf gr ir
      (fun h ↦ ⟨(right_spec (hr h)).2,(right_spec (hr h)).1.le⟩) z vr base hz
    apply expand_edge hN hW hf gl il _ (r++z) hv right
    · cases gr with
      | empty => exact hz
      | @node b u v hb _ _ _ _ =>
        have e := (right_spec (hr (by simp))).1
        have hwb := hf.pos hW _ hb
        have hp := first_lt_period hwb
        rw [List.cons_append,blocks_cons,List.append_assoc]
        exact ((ap_starts hwb).mono e.ge).append (by rw [ap_length]; omega) _
    · intro h
      have he := left_spec hw (hl h)
      exact ⟨he.2,by omega⟩

theorem root_correct (hN : 3 ≤ N) (hW : 0 < W) :
    Correct W [rootWord N W] := by
  let r := rootWord N W
  have hw : weight r = W := root_weight (by omega)
  have hf : TransferClosed {r} W := by
    refine ⟨by simp,?_,?_⟩
    · simpa using And.intro hw (root_necklace (by omega : 0 < N) hW).1
    · intro x hx hn
      exact False.elim (hn (Finset.mem_singleton.mp hx))
  have no (x : Word (N-1)) (k : ℕ) : ¬ Test {r} W x k := by
    intro h
    have e := chain_first hN W x h.1
    rw [Finset.mem_singleton.mp h.2.2,show r = rootWord N W from rfl,
      root_first (by omega) hW] at e
    have := pad_le x
    omega
  simp only [Correct,List.toFinset_cons,List.toFinset_nil,
    blocks_cons,blocks_nil,List.append_nil]
  change Realizes {r} W (ap r)
  refine ⟨hf,by simpa [shorthandSet] using ap_cycle (by omega : 0 < N) r,?_⟩
  intro x hx
  rw [hF_local hN hW hf,ite_eq_right (no x _),ite_eq_right (no x _)]
  exact emits_ap (by omega) hw (by simpa [shorthandSet] using hx)

theorem realizes_concat (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W) :
    Realizes F W (concat F W) := by
  let r := rootWord N W
  let l := preorder F r
  have hs := lem_order hW hf
  have hm : ∀ x, x ∈ l ↔ x ∈ F := hs.2.2
  have hv : Valid F l := ⟨hs.2.1,fun x ↦ (hm x).mp⟩
  have hg : Grows F r l := walk_grows F _ _
  have hn : l ≠ [] := List.ne_nil_of_mem ((hm r).mpr (root_mem hW hf))
  have hz : StartsZero (blocks ([] : List (Word N)) ++ ap r) (firstPos r) :=
    ap_starts (hf.pos hW r (root_mem hW hf))
  have rep := expand_tree hN hW hf hg [] (by simpa using hv) (root_correct hN hW) hz hn
  rw [List.append_nil] at rep
  have eq : l.toFinset = F := by ext x; simp [hm x]
  unfold Correct at rep
  rw [eq] at rep
  exact rep

def Follows (C : List ℕ) (x : Word n) (y : ℕ) : Prop :=
  Emits C x y ∧ ∀ i : ℤ, window n C i = x → cyc C (i+n) = y

theorem rc_prop_successor (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W)
    (hx : α ∈ shorthandSet F) : Follows (concat F W) α (hF F W α) := by
  obtain ⟨_,hu,hy⟩ := realizes_concat hN hW hf
  have hl : 0 < (concat F W).length := hu.1.symm ▸ Finset.card_pos.mpr ⟨_,hx⟩
  exact ⟨hy _ hx, fun _ e ↦ (hy _ hx).unique hu hl e⟩

/-! ## Charging periodic leaves -/

def aperiodicCount (F : Finset (Word N)) := (F.filter IsAperiodic).card
def periodicCount (F : Finset (Word N)) := (F.filter fun x ↦ ¬ IsAperiodic x).card

theorem split_count (F : Finset (Word N)) :
    aperiodicCount F + periodicCount F = F.card :=
  Finset.card_filter_add_card_filter_not _

theorem charge_leaves (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W) :
    periodicCount F ≤ 2 * aperiodicCount F := by
  let s := F.filter IsAperiodic
  have sub : (F.filter fun x ↦ ¬ IsAperiodic x) ⊆
      s.image leftChild ∪ s.image rightChild := by
    intro x hx
    obtain ⟨h,hn⟩ := Finset.mem_filter.mp hx
    have ne : x ≠ rootWord N W := by
      rintro rfl
      exact hn (root_necklace (by omega) hW).2
    have hp := hf.2.2 _ h ne
    have he := lem_parent hW (⟨x,hf.2.1 x h⟩ : Necklaces N W) ne
    have hm : par x ∈ s := Finset.mem_filter.mpr ⟨hp,he.2.2.2.1⟩
    rcases (par_eq_iff_compositions hW he.2.1 (hf.2.1 x h).1).mp rfl with h|h
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,hm,h.2.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hm,h.2.symm⟩)
  rw [two_mul]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))

theorem count_windows (hN : 3 ≤ N) (hf : TransferClosed F W) :
    N * aperiodicCount F ≤ (shorthandSet F).card := by
  let s := F.filter IsAperiodic
  have dis : (s : Set (Word N)).PairwiseDisjoint orbit := by
    intro x hx y hy hne
    have h := hf.2.1 x (Finset.mem_filter.mp hx).1
    have g := hf.2.1 y (Finset.mem_filter.mp hy).1
    exact orbit_disjoint h.2 g.2 (h.1.trans g.1.symm) hne
  have sub : shorthandSet s ⊆ shorthandSet F := by
    intro x hx
    obtain ⟨y,hy,ho⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨_,(Finset.mem_filter.mp hy).1,ho⟩
  apply le_trans _ (Finset.card_le_card sub)
  rw [shorthandSet,Finset.card_biUnion dis]
  have he (x) (hx : x ∈ s) : (orbit x).card = N :=
    (orbit_card (by omega) x).trans (Finset.mem_filter.mp hx).2
  rw [Finset.sum_congr rfl he,Finset.sum_const,smul_eq_mul,mul_comm]
  exact le_rfl

theorem lem_charge (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W) :
    periodicCount F ≤ 2 * aperiodicCount F ∧
    N * (aperiodicCount F + periodicCount F) ≤ 3 * (shorthandSet F).card := by
  have h := charge_leaves hN hW hf
  refine ⟨h,?_⟩
  calc
    _ ≤ N * (3 * aperiodicCount F) := Nat.mul_le_mul_left _ (by omega)
    _ = 3 * (N * aperiodicCount F) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (count_windows hN hf)

/-! ## Reverse search. The transition does not store a path. -/

inductive Phase where
  | first | leftDone | rightDone
  deriving DecidableEq

def returnPhase (d : Word N) :=
  if sym d (firstPos d) = 1 then Phase.leftDone else Phase.rightDone

theorem recover_phase (hw : 0 < weight d) (hc : Child a d) :
    (returnPhase d = .leftDone ↔ sym d (firstPos d) = 1) ∧
    (returnPhase d = .rightDone ↔ 1 < sym d (firstPos d)) ∧
    (returnPhase d = .leftDone ↔ HasLeft a ∧ d = leftChild a) ∧
    (returnPhase d = .rightDone ↔ HasRight a ∧ d = rightChild a) := by
  have hj := hc.1
  have hp := (first_positive hw).2
  have hwa : 0 < weight a := by rw [← hc.2,par_weight hw hj]; exact hw
  have he : sym a (firstPos d) = sym d (firstPos d)-1 := by
    rw [← hc.2,par_here d (by omega)]
  have cases' := (children_iff hwa hw).mp hc
  have left (h : HasLeft a ∧ d = leftChild a) : sym d (firstPos d) = 1 := by
    have hf := (left_spec hwa h.1).1
    rw [← h.2] at hf
    rw [first_zero a (by omega)] at he
    omega
  have right (h : HasRight a ∧ d = rightChild a) : 1 < sym d (firstPos d) := by
    have hf := (right_spec h.1).1
    rw [← h.2] at hf
    have hpos := (first_positive hwa).2
    rw [← hf,he] at hpos
    omega
  by_cases h : sym d (firstPos d) = 1
  · have nr := fun g ↦ (right g).ne h.symm
    have hl := cases'.resolve_right nr
    rw [returnPhase,ite_eq_left h]
    exact ⟨iff_of_true rfl h,iff_of_false (by decide) (by omega),iff_of_true rfl hl,
      iff_of_false (by decide) nr⟩
  · have nl := fun g ↦ h (left g)
    have hr := cases'.resolve_left nl
    rw [returnPhase,ite_eq_right h]
    exact ⟨iff_of_false (by decide) h,iff_of_true rfl (right hr),iff_of_false (by decide) nl,
      iff_of_true rfl hr⟩

abbrev State (N : ℕ) := Word N × Phase
abbrev Result (N : ℕ) := Option (State N) × List ℕ × ℕ

def attempt (F : Finset (Word N)) (a d : Word N) (ok : Prop) (next : Phase)
    (out : List ℕ) : Result N :=
  if ok ∧ d ∈ F then (some (d,.first),out,1) else (some (a,next),out,0)

/-- The result consists of the next state (none means stop), the block
streamed during this phase, and the number of tree edges crossed. -/
def step (F : Finset (Word N)) (W : ℕ) : State N → Result N
  | (a,.first) => attempt F a (leftChild a) (HasLeft a) .leftDone (ap a)
  | (a,.leftDone) => attempt F a (rightChild a) (HasRight a) .rightDone []
  | (a,.rightDone) =>
    if a = rootWord N W then (none,[],0) else (some (par a,returnPhase a),[],1)

/-- Finite trace semantics. The step counter and the trace are observations,
not extra registers of the transition function. -/
inductive Runs (F : Finset (Word N)) (W : ℕ) :
    Option (State N) → Option (State N) → List ℕ → ℕ → ℕ → Prop
  | one {s t l e} : step F W s = (t,l,e) → Runs F W (some s) t l 1 e
  | seq {s t u l r k j e f} : Runs F W s t l k e → Runs F W t u r j f →
      Runs F W s u (l++r) (k+j) (e+f)

def run (F : Finset (Word N)) (W : ℕ) : ℕ → Option (State N) → Result N
  | 0, s => (s,[],0)
  | _+1, none => (none,[],0)
  | k+1, some s =>
    let (t,l,e) := step F W s
    let (u,r,f) := run F W k t
    (u,l++r,e+f)

theorem run_add (F : Finset (Word N)) (W k j : ℕ) (s : Option (State N)) :
    run F W (k+j) s =
      let (t,l,e) := run F W k s
      let (u,r,f) := run F W j t
      (u,l++r,e+f) := by
  induction k generalizing s with
  | zero => simp [run]
  | succ k ih =>
    rw [Nat.succ_add]
    cases s with
    | none => cases j <;> simp [run]
    | some s =>
      simp only [run,ih,List.append_assoc,add_assoc]

theorem Runs.result {s t : Option (State N)} {l : List ℕ} {k e : ℕ}
    (h : Runs F W s t l k e) : run F W k s = (t,l,e) := by
  induction h with
  | one h => simp [run,h]
  | seq _ _ il ir => rw [run_add,il]; simp only [ir]

def Visit (F : Finset (Word N)) (W : ℕ) (a : Word N) (l : List (Word N)) : Prop :=
  Runs F W (some (a,.first)) (some (a,.rightDone)) (blocks l)
    (3*l.length-1) (2*l.length-2)

theorem visit_side (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W)
    {k : ℕ} {ok : Prop} [Decidable ok] {fromPhase next : Phase} {out : List ℕ}
    (hk : potential a < k+1)
    (edge : ok → Child a d)
    (ret : ok → 0 < weight d → returnPhase d = next)
    (start : step F W (a,fromPhase) = attempt F a d ok next out)
    (ih : ∀ x ∈ F, potential x < k → Visit F W x (walk F k x)) :
    let l := if ok then walk F k d else []
    Runs F W (some (a,fromPhase)) (some (a,next)) (out ++ blocks l)
      (1+3*l.length) (2*l.length) := by
  by_cases good : ok ∧ d ∈ F
  · have hc := edge good.1
    have hw := hf.pos hW _ good.2
    have he := potential_step hw hc.1
    rw [hc.2] at he
    have hd : potential d < k := by omega
    have hm := walk_root good.2 (show 0 < k by omega)
    have hl := List.length_pos_of_mem hm
    have ne : d ≠ rootWord N W := by
      intro e
      have hj := hc.1
      rw [e,root_first (by omega) hW] at hj
      omega
    have down : Runs F W (some (a,fromPhase)) (some (d,.first)) out 1 1 :=
      .one (by rw [start,attempt,ite_eq_left good])
    have up : Runs F W (some (d,.rightDone)) (some (a,next)) [] 1 1 :=
      .one (by rw [step,ite_eq_right ne,hc.2,ret good.1 hw])
    have tr := (down.seq (ih _ good.2 hd)).seq up
    rw [List.append_nil,show 1+(3*(walk F k d).length-1)+1 = 1+3*(walk F k d).length by omega,
      show 1+(2*(walk F k d).length-2)+1 = 2*(walk F k d).length by omega] at tr
    simpa only [ite_eq_left good.1] using tr
  · have nil : (if ok then walk F k d else []) = [] := by
      split
      · rename_i h
        have hn : d ∉ F := fun e ↦ good ⟨h,e⟩
        cases k <;> simp [walk,hn]
      · rfl
    simp only [nil,blocks_nil,List.append_nil,List.length_nil,mul_zero,add_zero]
    exact .one (by rw [start,attempt,ite_eq_right good])

theorem visit_walk (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W)
    (k : ℕ) : ∀ a ∈ F, potential a < k → Visit F W a (walk F k a) := by
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro a ha hk
    have hw := hf.pos hW _ ha
    have left := visit_side hN hW hf (d := leftChild a) (ok := HasLeft a)
      (fromPhase := .first) (next := .leftDone) (out := ap a) hk
      (fun h ↦ (left_spec hw h).2)
      (fun h g ↦ (recover_phase g (left_spec hw h).2).2.2.1.mpr ⟨h,rfl⟩) rfl ih
    have right := visit_side hN hW hf (d := rightChild a) (ok := HasRight a)
      (fromPhase := .leftDone) (next := .rightDone) (out := []) hk
      (fun h ↦ (right_spec h).2)
      (fun h g ↦ (recover_phase g (right_spec h).2).2.2.2.mpr ⟨h,rfl⟩) rfl ih
    have h := left.seq right
    rw [Visit,walk,ite_eq_left ha,blocks_cons,blocks_append,List.length_cons,List.length_append]
    simp only [List.nil_append,List.append_assoc] at h
    convert h using 1 <;> omega

theorem walk_trace (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W) :
    Runs F W (some (rootWord N W,.first)) none (concat F W) (3*F.card) (2*F.card-2) := by
  let r := rootWord N W
  have h := lem_order hW hf
  have eq : (preorder F r).toFinset = F := by ext x; exact List.mem_toFinset.trans (h.2.2 _)
  have hl : (preorder F r).length = F.card := (List.toFinset_card_of_nodup h.2.1).symm.trans
    (congrArg Finset.card eq)
  have tr : Visit F W r (preorder F r) := visit_walk hN hW hf _ _ (root_mem hW hf) (by omega)
  have stop : Runs F W (some (r,.rightDone)) none [] 1 0 := .one (by simp [step,r])
  have hh := tr.seq stop
  have pos := Finset.card_pos.mpr hf.1
  rw [List.append_nil,hl,show 3*F.card-1+1 = 3*F.card by omega,add_zero] at hh
  exact hh

/-- Count calls that inspect a word, including rejected attempts. Period
and candidate tests each count as one operation, as does recovering the
phase and transferring back. The bound is for this word-operation model. -/
def scans (F : Finset (Word N)) (W : ℕ) : ℕ → Option (State N) → ℕ
  | 0, _ => 0
  | _+1, none => 0
  | k+1, some s =>
    (if s.2 = .first then 2 else 1) + scans F W k (step F W s).1

theorem scans_le (F : Finset (Word N)) (W k : ℕ) (s : Option (State N)) :
    scans F W k s ≤ 2*k := by
  induction k generalizing s with
  | zero => simp [scans]
  | succ k ih =>
    cases s with
    | none => simp [scans]
    | some s =>
      have := ih (step F W s).1
      rw [scans]
      split <;> omega

/-- One phase uses at most two word operations (period and left test,
right test, or return). We charge a whole N-coordinate scan per operation.
An implementation with a constant multiple of this scan cost scales the
bound by the same constant. The streamed symbols cost one each in addition. -/
def Generation (F : Finset (Word N)) (W : ℕ) : Prop :=
  Runs F W (some (rootWord N W,.first)) none (concat F W) (3*F.card) (2*F.card-2) ∧
  run F W (3*F.card) (some (rootWord N W,.first)) = (none,concat F W,2*F.card-2) ∧
  2*F.card-2 ≤ 2*F.card ∧
  N * scans F W (3*F.card) (some (rootWord N W,.first)) ≤ 18 * (concat F W).length

theorem generation (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W) : Generation F W := by
  have tr := walk_trace hN hW hf
  refine ⟨tr,tr.result,Nat.sub_le _ _,?_⟩
  have h := (lem_charge hN hW hf).2
  rw [split_count,← (thm_family hN hW hf).1] at h
  apply le_trans (Nat.mul_le_mul_left N (scans_le F W (3*F.card) _))
  rw [show N * (2 * (3*F.card)) = 6*(N*F.card) by ring]
  omega

theorem rc_lem_charge_and_walk (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W) :
    periodicCount F ≤ 2 * aperiodicCount F ∧
    N * (aperiodicCount F + periodicCount F) ≤ 3 * (shorthandSet F).card ∧
    (∀ d ∈ F, d ≠ rootWord N W →
      (returnPhase d = .leftDone ↔ sym d (firstPos d) = 1) ∧
      (returnPhase d = .rightDone ↔ 1 < sym d (firstPos d)) ∧
      (returnPhase d = .leftDone ↔ HasLeft (par d) ∧ d = leftChild (par d)) ∧
      (returnPhase d = .rightDone ↔ HasRight (par d) ∧ d = rightChild (par d))) ∧
    Generation F W := by
  have h := lem_charge hN hW hf
  refine ⟨h.1,h.2,?_,generation hN hW hf⟩
  intro d hd ne
  have hj := (lem_parent hW (⟨d,hf.2.1 _ hd⟩ : Necklaces N W) ne).1
  change firstPos d < N-1 at hj
  exact recover_phase (hf.pos hW _ hd) ⟨by omega,rfl⟩

/-! ## All fixed-weight necklaces and the source alphabet -/

theorem digit_le (x : Word N) (i : Fin N) : x i ≤ weight x :=
  Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

def box (N W : ℕ) : Finset (Word N) :=
  Finset.univ.image fun x : Fin N → Fin (W+1) ↦ fun i ↦ (x i).val

theorem mem_box (hw : weight a ≤ W) : a ∈ box N W :=
  Finset.mem_image.mpr ⟨fun i ↦ ⟨a i,Nat.lt_succ_of_le ((digit_le a i).trans hw)⟩,
    Finset.mem_univ _,rfl⟩

def allNecklaces (N W : ℕ) :=
  (box N W).filter fun a ↦ weight a = W ∧ IsNecklace a

theorem mem_all : a ∈ allNecklaces N W ↔ weight a = W ∧ IsNecklace a :=
  ⟨fun h ↦ (Finset.mem_filter.mp h).2,fun h ↦ Finset.mem_filter.mpr ⟨mem_box h.1.le,h⟩⟩

theorem all_closed (hN : 0 < N) (hW : 0 < W) : TransferClosed (allNecklaces N W) W := by
  refine ⟨⟨rootWord N W,mem_all.mpr ⟨root_weight hN,(root_necklace hN hW).1⟩⟩,
    fun _ h ↦ mem_all.mp h,?_⟩
  intro x hx hn
  have hp := lem_parent hW (⟨x,mem_all.mp hx⟩ : Necklaces N W) hn
  exact mem_all.mpr ⟨hp.2.1,hp.2.2.1⟩

theorem least_rotation (hN : 0 < N) (a : Word N) : ∃ i : Fin N, IsNecklace (rot i.val a) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin N ↦ toLex (rot i.val a)) ⟨⟨0,hN⟩,Finset.mem_univ _⟩
  refine ⟨i,?_⟩
  intro j k hk
  by_contra! bad
  have hlt : toLex (rot j.val (rot i.val a)) < toLex (rot i.val a) :=
    ⟨k,fun u hu ↦ (hk u hu).symm,bad⟩
  have he := hi ⟨(j.val+i.val)%N,Nat.mod_lt _ hN⟩ (Finset.mem_univ _)
  simp only [rot_mod,rot_add] at he
  exact hlt.not_ge he

def complete (W : ℕ) (x : Word n) : Word (n+1) := fun i ↦
  if h : i.val < n then x ⟨_,h⟩ else missing W x

theorem complete_short (W : ℕ) (x : Word n) : short (complete W x) = x := by
  funext i
  exact dite_eq_left i.isLt

theorem complete_weight {x : Word n} (h : weight x ≤ W) : weight (complete W x) = W := by
  rw [weight_short (by omega),complete_short,sym_mk _ (by omega)]
  simp [complete,missing,Nat.add_sub_of_le h]

theorem shorthand_le (hN : 0 < N) (hf : ∀ a ∈ F, weight a = W)
    (hx : α ∈ shorthandSet F) : weight α ≤ W := by
  obtain ⟨a,ha,ho⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp ho
  have h := weight_short hN (rot i.val a)
  rw [weight_rot,hf a ha,e] at h
  omega

theorem source_set (x : Word n) :
    x ∈ shorthandSet (allNecklaces (n+1) W) ↔ weight x ≤ W := by
  refine ⟨shorthand_le (by omega) (fun _ h ↦ (mem_all.mp h).1),?_⟩
  intro hx
  obtain ⟨i,hi⟩ := least_rotation (by omega) (complete W x)
  refine Finset.mem_biUnion.mpr ⟨_,mem_all.mpr ⟨by rw [weight_rot,complete_weight hx],hi⟩,?_⟩
  let k := n+1-i.val
  refine Finset.mem_image.mpr ⟨⟨k%(n+1),Nat.mod_lt _ (by omega)⟩,Finset.mem_univ _,?_⟩
  change short (rot (k%(n+1)) (rot i.val (complete W x))) = x
  rw [rot_mod,rot_inverse _ i.isLt.le,complete_short]

def sourceSet (n t W : ℕ) :=
  (box n W).filter fun x ↦ weight x ≤ W ∧ ∀ i, x i < t

theorem source_digits (hw : W < t) {x : Word n} (hx : weight x ≤ W) :
    ∀ i, x i < t := fun i ↦ lt_of_le_of_lt ((digit_le x i).trans hx) hw

theorem alphabet_eq (n : ℕ) (hw : W < t) :
    shorthandSet (allNecklaces (n+1) W) = sourceSet n t W := by
  ext x
  rw [source_set,sourceSet,Finset.mem_filter]
  exact ⟨fun h ↦ ⟨mem_box h,h,source_digits hw h⟩,fun h ↦ h.2.1⟩

theorem chain_weight (hN : 3 ≤ N) (hx : weight α ≤ W) (hb : b ≤ available W α) :
    weight (chainWord W α b) = W := by
  have hp := pad_le α
  have eq (k : ℕ) (hk : k ≤ available W α) :
      weight (chainWord W α k) = weight (chainWord W α 0) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hw : 0 < weight (chainWord W α (k+1)) := by
        have h := digit_le (chainWord W α (k+1)) ⟨pad α,by omega⟩
        simp only [chainWord,lt_self_iff_false,↓reduceIte] at h
        exact lt_of_lt_of_le (Nat.succ_pos _) h
      have hj : firstPos (chainWord W α (k+1)) = pad α := chain_first hN W α (Nat.succ_pos k)
      rw [← par_weight hw (by omega),chain_parent hN _ _ (Nat.succ_pos _) hk,Nat.succ_sub_one]
      exact ih (by omega)
  rw [eq b hb,← eq (missing W α) (Nat.le_add_right _ _)]
  let d : Word N := chainWord W α (missing W α)
  have h := weight_short (by omega : 0 < N) (rot (pad α+1) d)
  rw [weight_rot,sym_mk _ (by omega),rot] at h
  change weight d = weight (face d (pad α)) + sym d ((pad α+1+(N-1))%N) at h
  rw [show pad α+1+(N-1) = N+pad α by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega),
    sym_mk _ (by omega)] at h
  change weight d = W
  rw [h]
  rw [show face d (pad α) = α from face_chain hN W α]
  simp [d,chainWord,missing,Nat.add_sub_of_le hx]

/-- The source test uses alphabet bounds on both digits x and y=s-x,
and a least-rotation test. It makes no reference to a family. -/
def sourceIndices (t W : ℕ) (x : Word n) :=
  (Finset.Ico 1 t).filter fun b ↦ b ≤ available W x ∧ available W x - b < t ∧
    IsNecklace (chainWord (N := n+1) W x b)

def h₂ (t W : ℕ) (x : Word n) :=
  output (topIndex (sourceIndices t W x)) (missing W x)

theorem source_test (hn : 2 ≤ n) (hw : W < t) {x : Word n} (hx : weight x ≤ W) :
    indices (allNecklaces (n+1) W) W x = sourceIndices t W x := by
  have h0 : sym x 0 ≤ weight x := by rw [sym_mk _ (by omega)]; exact digit_le x _
  have hs : available W x < t := by unfold available missing; omega
  ext k
  rw [mem_indices,Test,mem_all,sourceIndices,Finset.mem_filter,Finset.mem_Ico]
  constructor
  · rintro ⟨h1,h2,_,h3⟩
    exact ⟨⟨h1,by omega⟩,h2,by omega,h3⟩
  · rintro ⟨⟨h1,_⟩,h2,_,h3⟩
    exact ⟨h1,h2,chain_weight (N := n+1) (by omega) hx h2,h3⟩

theorem source_rule (hn : 2 ≤ n) (hw : W < t) {x : Word n} (hx : weight x ≤ W) :
    hF (allNecklaces (n+1) W) W x = h₂ t W x := by
  rw [hF,chainB,source_test hn hw hx,h₂]

theorem zero_eq (h : weight a = 0) : a = 0 := by
  funext i
  have := digit_le a i
  change a i = 0
  omega

theorem zero_family (N : ℕ) : allNecklaces N 0 = {0} := by
  ext x
  rw [mem_all,Finset.mem_singleton]
  refine ⟨fun h ↦ zero_eq h.1,?_⟩
  rintro rfl
  exact ⟨by simp [weight],fun _ _ _ ↦ Nat.zero_le _⟩

theorem zero_concat (n : ℕ) : concat (allNecklaces (n+1) 0) 0 = [0] := by
  have er : rootWord (n+1) 0 = 0 := by funext i; simp [rootWord]
  have hp : period (0 : Word (n+1)) = 1 := by
    have hs := period_spec (by omega : 0 < n+1) 0
    have he : rot 1 (0 : Word (n+1)) = 0 := by
      funext i
      rw [rot,sym_mk _ (Nat.mod_lt _ (by omega))]
      rfl
    have := hs.2.2 1 (by decide) he
    omega
  have ha : ap (0 : Word (n+1)) = [0] := by
    rw [ap,hp]
    simp [List.ofFn_succ,sym]
  have he : potential (0 : Word (n+1)) = 0 := by simp [potential]
  rw [concat,preorder,er,he,zero_family]
  simp [walk,ha]

theorem zero_set (n : ℕ) : shorthandSet (allNecklaces (n+1) 0) = {0} := by
  ext x
  rw [source_set,Finset.mem_singleton]
  exact ⟨fun h ↦ zero_eq (by omega),by rintro rfl; simp [weight]⟩

theorem source_cycle (hn : 2 ≤ n) (W : ℕ) :
    IsUniversalCycle n (shorthandSet (allNecklaces (n+1) W))
      (concat (allNecklaces (n+1) W) W) := by
  rcases Nat.eq_zero_or_pos W with rfl|hW
  · rw [zero_concat,zero_set]
    have ew : ∀ i, window n [0] i = 0 := by
      intro i
      funext j
      simp [window,cyc]
    constructor
    · simp
    · simp [windows,ew]
  exact thm_family (by omega) hW (all_closed (by omega) hW)

theorem source_follows (hn : 2 ≤ n) (hw : W < t) {x : Word n} (hx : weight x ≤ W) :
    Follows (concat (allNecklaces (n+1) W) W) x (h₂ t W x) := by
  rcases Nat.eq_zero_or_pos W with rfl|hW
  · have e := zero_eq (show weight x = 0 by omega)
    subst x
    have hs : sourceIndices t 0 (0 : Word n) = ∅ := by
      ext i
      simp [sourceIndices,available,missing,weight,sym]
      omega
    rw [zero_concat,h₂,hs]
    have ew : window n [0] 0 = 0 := by funext i; simp [window,cyc]
    simp [Follows,Emits,topIndex,output,missing,weight,cyc]
    exact ⟨0,ew⟩
  rw [← source_rule hn hw hx]
  exact rc_prop_successor (by omega) hW (all_closed (by omega) hW) ((source_set x).mpr hx)

/-- Source register from the all-zero state. Read the first digit before
each transition, for exactly the size of the source alphabet family. -/
def sourceStep (t W : ℕ) (x : Word n) : Word n := fun i ↦
  if i.val+1 < n then sym x (i.val+1) else h₂ t W x

def V (n t W : ℕ) : List ℕ :=
  List.ofFn fun i : Fin (sourceSet n t W).card ↦
    sym ((sourceStep t W)^[i.val] (0 : Word n)) 0

theorem source_rotation (hn : 2 ≤ n) (hw : W < t) :
    ∃ k < (concat (allNecklaces (n+1) W) W).length,
      (concat (allNecklaces (n+1) W) W).rotate k = V n t W := by
  let c := concat (allNecklaces (n+1) W) W
  have hu : IsUniversalCycle n (shorthandSet (allNecklaces (n+1) W)) c := source_cycle hn W
  have hl : c.length = (sourceSet n t W).card := by rw [hu.1,alphabet_eq n hw]
  have hz : (0 : Word n) ∈ windows n c := by rw [hu.2,source_set]; simp [weight]
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hz
  have step_eq (i : ℤ) : sourceStep t W (window n c i) = window n c (i+1) := by
    have hx := window_mem (Nat.zero_lt_of_lt k.isLt) n i
    rw [hu.2,source_set] at hx
    have he : cyc c (i+n) = h₂ t W (window n c i) := (source_follows hn hw hx).2 i rfl
    funext j
    rw [sourceStep]
    conv => rhs; rw [window]
    split
    · rename_i h
      rw [sym_mk _ h,window]
      change cyc c (i+((j.val+1 : ℕ) : ℤ)) = cyc c (i+1+j.val)
      congr 1; omega
    · rw [← he]; congr 1; omega
  have he (i : ℕ) : (sourceStep t W)^[i] (0 : Word n) = window n c (k.val+i) := by
    induction i with
    | zero => simpa using hk.symm
    | succ i ih => rw [Function.iterate_succ_apply',ih,step_eq]; simp [add_assoc]
  refine ⟨k.val,k.isLt,?_⟩
  change c.rotate k.val = V n t W
  unfold V
  apply List.ext_getElem
  · simp [hl]
  · intro i hi hj
    rw [List.getElem_rotate,List.getElem_ofFn,he,sym_mk _ (by omega),window]
    simp only [Nat.cast_zero,add_zero]
    have hm := Nat.mod_lt (i+k.val) (Nat.zero_lt_of_lt k.isLt)
    rw [← cyc_get _ _ hm,add_comm i k.val]
    simp [cyc,Int.natCast_emod]

theorem source_V_cycle (hn : 2 ≤ n) (hw : W < t) :
    IsUniversalCycle n (sourceSet n t W) (V n t W) := by
  obtain ⟨k,hk,he⟩ := source_rotation hn hw
  have h := source_cycle hn W
  rw [alphabet_eq n hw] at h
  rw [← he,List.rotate_eq_drop_append_take hk.le]
  apply IsUniversalCycle.swap
  rwa [List.take_append_drop]

def SourceConclusion (n t W : ℕ) : Prop :=
  let F := allNecklaces (n+1) W
  (∀ x : Word n, x ∈ shorthandSet F ↔ weight x ≤ W) ∧
  shorthandSet F = sourceSet n t W ∧
  (∀ a ∈ F, ∀ i, a i < t) ∧
  (∀ x : Word n, weight x ≤ W →
    (∀ i, x i < t) ∧ missing W x < t ∧
    (∃! a : Word (n+1), weight a = W ∧ short a = x) ∧
    hF F W x = h₂ t W x ∧ Follows (concat F W) x (h₂ t W x)) ∧
  (∀ y ∈ concat F W, y < t) ∧
  IsUniversalCycle n (sourceSet n t W) (concat F W) ∧
  IsUniversalCycle n (sourceSet n t W) (V n t W) ∧
  (∃ k < (concat F W).length, (concat F W).rotate k = V n t W) ∧
  (W = 0 → concat F W = [0] ∧ V n t W = [0]) ∧
  (0 < W → Generation F W)

theorem rc_cor_source (hn : 2 ≤ n) (_ht : 2 ≤ t) (hw : W < t) :
    SourceConclusion n t W := by
  have hu := source_cycle hn W
  refine ⟨source_set,alphabet_eq n hw,fun _ h ↦ source_digits hw (mem_all.mp h).1.le,?_,?_,
    by rw [← alphabet_eq n hw]; exact hu,source_V_cycle hn hw,source_rotation hn hw,?_,
    fun h ↦ generation (by omega) h (all_closed (by omega) h)⟩
  · intro x hx
    refine ⟨source_digits hw hx,by unfold missing; omega,?_,source_rule hn hw hx,
      source_follows hn hw hx⟩
    exact ⟨complete W x,⟨complete_weight hx,complete_short _ _⟩,fun a ha ↦
      missing_symbol (by omega) (ha.1.trans (complete_weight hx).symm)
        (ha.2.trans (complete_short _ _).symm)⟩
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hy
    have hx := window_mem (Nat.zero_lt_of_lt hi) n i
    rw [hu.2,source_set] at hx
    have h := source_digits hw hx ⟨0,by omega⟩
    simpa [window,cyc_get _ i hi] using h
  · intro e
    subst W
    obtain ⟨k,hk,he⟩ := source_rotation hn hw
    rw [zero_concat] at hk he
    simp only [List.length_cons,List.length_nil] at hk
    rw [show k = 0 by omega,List.rotate_zero] at he
    exact ⟨zero_concat n,he.symm⟩

/-! ## Prefix barriers -/

def prefixSum (a : Word N) (k : ℕ) :=
  ∑ i : Fin N, (if i.val ≤ k then 1 else 0) * a i

def Within (q : Word (N-1)) (a : Word N) := ∀ k : Fin (N-1), prefixSum a k.val ≤ q k

def barrierFamily (N W : ℕ) (q : Word (N-1)) :=
  (allNecklaces N W).filter (Within q)

theorem prefix_transfer (hw : 0 < weight a) (hj : firstPos a + 1 < N) (k : ℕ) :
    prefixSum (par a) k + (if k = firstPos a then 1 else 0) = prefixSum a k := by
  have h := charge_balance hw hj (fun i ↦ if i.val ≤ k then 1 else 0)
  change prefixSum (par a) k + (if firstPos a ≤ k then 1 else 0) =
    prefixSum a k + (if firstPos a + 1 ≤ k then 1 else 0) at h
  split_ifs at * <;> omega

theorem barrier_closed (hN : 3 ≤ N) (hW : 0 < W) (q : Word (N-1)) :
    TransferClosed (barrierFamily N W q) W := by
  have hf := all_closed (by omega : 0 < N) hW
  refine ⟨⟨rootWord N W,Finset.mem_filter.mpr ⟨root_mem hW hf,?_⟩⟩,
    fun a ha ↦ mem_all.mp (Finset.mem_filter.mp ha).1,?_⟩
  · intro k
    have e : prefixSum (rootWord N W) k.val = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      unfold rootWord
      split_ifs <;> omega
    rw [e]
    exact Nat.zero_le _
  · intro a ha hn
    obtain ⟨hm,hq⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨hf.2.2 _ hm hn,?_⟩
    have hw := hf.pos hW _ hm
    have hj := first_lt_last hw (by rwa [(hf.2.1 _ hm).1])
    intro k
    exact le_trans (Nat.le_add_right _ _)
      ((prefix_transfer hw (by omega) k.val).le.trans (hq k))

theorem rc_cor_barrier (hN : 3 ≤ N) (hW : 0 < W) (q : Word (N-1)) :
    let F := barrierFamily N W q
    TransferClosed F W ∧ IsUniversalCycle (N-1) (shorthandSet F) (concat F W) ∧
      Generation F W := by
  have h := barrier_closed hN hW q
  exact ⟨h,thm_family hN hW h,generation hN hW h⟩

def exampleQ : Word 3 := ![0,0,1]
def kept : List (Word 4) := [![0,0,0,4],![0,0,1,3]]

theorem mem_barrier {q : Word (N-1)} :
    a ∈ barrierFamily N W q ↔ (weight a = W ∧ IsNecklace a) ∧ Within q a := by
  rw [barrierFamily,Finset.mem_filter,mem_all]

private instance decWithin4 (a : Word 4) : Decidable (Within exampleQ a) := by
  unfold Within
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem barrier_members :
    barrierFamily 4 4 exampleQ = kept.toFinset := by
  have he : ∀ a ∈ exampleList, Within exampleQ a ↔ a ∈ kept := by decide +kernel
  have sub : ∀ a ∈ kept, a ∈ exampleList := by decide +kernel
  ext a
  rw [mem_barrier,← example_all,exampleFamily,
    List.mem_toFinset,List.mem_toFinset]
  exact ⟨fun h ↦ (he _ h.1).mp h.2,fun h ↦ ⟨sub a h,(he _ (sub a h)).mpr h⟩⟩

theorem barrier_example :
    barrierFamily 4 4 exampleQ = kept.toFinset ∧
    concat (barrierFamily 4 4 exampleQ) 4 = [0,0,0,4,0,0,1,3] ∧
    IsUniversalCycle 3 (shorthandSet (barrierFamily 4 4 exampleQ)) [0,0,0,4,0,0,1,3] := by
  have hf := barrier_closed (by decide : 3 ≤ 4) (by decide : 0 < 4) exampleQ
  have hs := lem_order (by decide) hf
  have hp : kept.Pairwise revColexLt :=
    show (exampleList.take 2).Pairwise revColexLt from example_sorted.take
  have hn : kept.Nodup := hp.imp (fun {x y} h (e : x = y) ↦
    revColexLt.irrefl x (by rwa [← e] at h))
  have eq : preorder (barrierFamily 4 4 exampleQ) (rootWord 4 4) = kept := by
    apply List.Perm.eq_of_pairwise _ hs.1 hp
    · apply (List.perm_ext_iff_of_nodup hs.2.1 hn).mpr
      intro x
      rw [hs.2.2,barrier_members,List.mem_toFinset]
    · intro x y _ _ h g
      exact False.elim (revColexLt.irrefl x (h.trans g))
  have he : kept.map ap = [[0,0,0,4],[0,0,1,3]] :=
    congrArg (List.take 2) example_blocks
  have hc : concat (barrierFamily 4 4 exampleQ) 4 = [0,0,0,4,0,0,1,3] := by
    rw [concat,eq,List.flatMap_def,he]
    rfl
  exact ⟨barrier_members,hc,hc ▸ thm_family (by decide) (by decide) hf⟩

/-- A nonclosed family must be listed directly: a pruned tree walk would
never reach the isolated necklace 111. -/
def deletedList : List (Word 3) := [![0,0,3],![1,1,1]]
def deletedFamily := deletedList.toFinset

private instance decNecklace3 (a : Word 3) : Decidable (IsNecklace a) := by
  unfold IsNecklace LexLE
  infer_instance

private instance decOrder3 : DecidableRel (@revColexLt 3) := by
  intro x y
  unfold revColexLt
  infer_instance

theorem omitted_parent : par ![1,1,1] = ![0,2,1] := by
  have he : firstPos ![1,1,1] = 0 := first_spec (by decide) (by simp)
  rw [par,he]
  decide +kernel

theorem deleted_blocks : blocks deletedList = [0,0,3,1] := by
  have e : ![0,0,3] = rootWord 3 3 := by decide +kernel
  have hp : period ![0,0,3] = 3 := by
    rw [e]
    exact (root_necklace (by decide) (by decide)).2
  have hq : period ![1,1,1] = 1 := by
    have h := period_spec (by decide : 0 < 3) ![1,1,1]
    have := h.2.2 1 (by decide) (by decide +kernel)
    omega
  rw [deletedList,blocks_cons,blocks_cons,blocks_nil,ap,ap,hp,hq]
  decide +kernel

def DeletionFailure : Prop :=
  (∀ a ∈ deletedList, weight a = 3 ∧ IsNecklace a) ∧
  deletedList.Pairwise revColexLt ∧
  par ![1,1,1] = ![0,2,1] ∧ ![0,2,1] ∉ deletedFamily ∧
  ¬ TransferClosed deletedFamily 3 ∧
  blocks deletedList = [0,0,3,1] ∧
  windows 2 (blocks deletedList) = {![0,0],![0,3],![3,1],![1,0]} ∧
  shorthandSet deletedFamily = {![0,0],![0,3],![3,0],![1,1]} ∧
  windows 2 (blocks deletedList) ≠ shorthandSet deletedFamily ∧
  ¬ IsUniversalCycle 2 (shorthandSet deletedFamily) (blocks deletedList)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem counterexample : DeletionFailure := by
  have hm : ![0,2,1] ∉ deletedFamily := by decide +kernel
  have hn : ¬ TransferClosed deletedFamily 3 := by
    intro hf
    have h := hf.2.2 ![1,1,1] (by decide +kernel) (by decide +kernel)
    exact hm (omitted_parent ▸ h)
  have hw : windows 2 (blocks deletedList) = {![0,0],![0,3],![3,1],![1,0]} := by
    rw [deleted_blocks]
    decide +kernel
  have hs : shorthandSet deletedFamily = {![0,0],![0,3],![3,0],![1,1]} := by decide +kernel
  have ne : windows 2 (blocks deletedList) ≠ shorthandSet deletedFamily := by
    rw [hw,hs]; decide +kernel
  exact ⟨by decide +kernel,by decide +kernel,omitted_parent,hm,hn,deleted_blocks,hw,hs,ne,
    fun h ↦ ne h.2⟩

/-! ## Unified statement

The tree facts are quantified independently of a chosen family. In
particular the inverse-move statements also cover general compositions.
-/

structure Assembly : Prop where
  parent : ∀ {N W : ℕ}, 0 < W → ∀ a : Necklaces N W, a.val ≠ rootWord N W →
    firstPos a.val < N-1 ∧ weight (par a.val) = W ∧ IsNecklace (par a.val) ∧
    IsAperiodic (par a.val) ∧ ∃ k ≤ (N-1)*W, par^[k] a.val = rootWord N W
  children_iff : ∀ {N : ℕ} {a d : Word N}, 0 < weight a → 0 < weight d →
    (Child a d ↔ (HasLeft a ∧ d = leftChild a) ∨ (HasRight a ∧ d = rightChild a))
  par_eq_iff_compositions : ∀ {N W : ℕ} {a d : Word N}, 0 < W →
    weight a = W → weight d = W →
    (par d = a ↔ (HasLeft a ∧ d = leftChild a) ∨ (HasRight a ∧ d = rightChild a))
  periodic_leaf : ∀ {N : ℕ} {a d : Word N}, 0 < weight d → IsNecklace d →
    d ≠ rootWord N (weight d) → ¬ IsAperiodic a → par d ≠ a
  order : ∀ {N W : ℕ} {F : Finset (Word N)}, 0 < W → TransferClosed F W →
    let l := preorder F (rootWord N W)
    l.Pairwise revColexLt ∧ l.Nodup ∧ ∀ a, a ∈ l ↔ a ∈ F
  insertion : ∀ {N : ℕ} {a d : Word N} {A : List ℕ} {U : Finset (Word (N-1))},
    3 ≤ N → 0 < weight d → Child a d → 0 < A.length → IsUniversalCycle (N-1) U A →
    EndsIn A a → StartsZero A (firstPos d) → Disjoint U (orbit d) →
    IsUniversalCycle (N-1) (U ∪ orbit d) (ap d ++ A)
  thm_family : ∀ {N W : ℕ} {F : Finset (Word N)}, 3 ≤ N → 0 < W → TransferClosed F W →
    rootWord N W ∈ F ∧ IsUniversalCycle (N-1) (shorthandSet F) (concat F W) ∧ Generation F W
  successor : ∀ {N W : ℕ} {F : Finset (Word N)}, 3 ≤ N → 0 < W → TransferClosed F W →
    ∀ x ∈ shorthandSet F, Follows (concat F W) x (hF F W x)
  source : ∀ {n t W : ℕ}, 2 ≤ n → 2 ≤ t → W < t → SourceConclusion n t W
  charge_and_walk : ∀ {N W : ℕ} {F : Finset (Word N)}, 3 ≤ N → 0 < W → TransferClosed F W →
    periodicCount F ≤ 2 * aperiodicCount F ∧
    N * (aperiodicCount F + periodicCount F) ≤ 3 * (shorthandSet F).card ∧
    (∀ d ∈ F, d ≠ rootWord N W →
      (returnPhase d = .leftDone ↔ sym d (firstPos d) = 1) ∧
      (returnPhase d = .rightDone ↔ 1 < sym d (firstPos d)) ∧
      (returnPhase d = .leftDone ↔ HasLeft (par d) ∧ d = leftChild (par d)) ∧
      (returnPhase d = .rightDone ↔ HasRight (par d) ∧ d = rightChild (par d))) ∧
    Generation F W
  barrier : ∀ {N W : ℕ}, 3 ≤ N → 0 < W → ∀ q : Word (N-1),
    let F := barrierFamily N W q
    TransferClosed F W ∧ IsUniversalCycle (N-1) (shorthandSet F) (concat F W) ∧
      Generation F W
  example_all : ∀ a : Word 4, a ∈ exampleFamily ↔ weight a = 4 ∧ IsNecklace a
  worked_example :
    (preorder exampleFamily (rootWord 4 4)).map ap = exampleBlocks ∧
    concat exampleFamily 4 = exampleBlocks.flatten ∧
    (shorthandSet exampleFamily).card = 35 ∧
    IsUniversalCycle 3 (shorthandSet exampleFamily) exampleBlocks.flatten ∧
    ∀ x : Word 3, x ∈ shorthandSet exampleFamily ↔ weight x ≤ 4
  barrier_example :
    barrierFamily 4 4 exampleQ = kept.toFinset ∧
    concat (barrierFamily 4 4 exampleQ) 4 = [0,0,0,4,0,0,1,3] ∧
    IsUniversalCycle 3 (shorthandSet (barrierFamily 4 4 exampleQ)) [0,0,0,4,0,0,1,3]
  deletion : DeletionFailure

theorem rc_main : Assembly where
  parent := RC_A1.lem_parent
  children_iff := RC_A1.children_iff
  par_eq_iff_compositions := RC_A1.par_eq_iff_compositions
  periodic_leaf := RC_A1.periodic_leaf
  order := RC_A1.lem_order
  insertion := fun hn hw hc ↦ RC_A1.lem_insert hn hw hc
  thm_family := fun hn hw hf ↦
    ⟨RC_A1.root_mem hw hf,RC_A1.thm_family hn hw hf,generation hn hw hf⟩
  successor := fun hn hw hf _ hx ↦ rc_prop_successor hn hw hf hx
  source := rc_cor_source
  charge_and_walk := rc_lem_charge_and_walk
  barrier := rc_cor_barrier
  example_all := RC_A1.example_all
  worked_example := RC_A1.worked_example
  barrier_example := barrier_example
  deletion := counterexample

end

end Proofs.ReverseColexMsr.RC_ASM
