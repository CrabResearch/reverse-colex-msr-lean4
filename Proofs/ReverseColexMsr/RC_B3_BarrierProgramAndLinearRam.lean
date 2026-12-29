import Proofs.ReverseColexMsr.RC_B2_ManuscriptIndexCostAndWorkspace

/-!
# A prefix-barrier RAM for Corollary 5.2

The caller in RC_B2 preserves weight and checks least rotation.
The callee reads the N−1 bounds in order, comparing each to the sum through
the corresponding digit. It exits on the first violation. The same code
works for every descriptor, even when some bounds exceed the total weight.

The call trace below records bounds on every register and instruction
pointer. The time and space statements use RC_B2's block and word model.
We also account separately for writing the initial N zeros.
-/

namespace Proofs.ReverseColexMsr.RC_B3

open RC_A1 RC_ASM RC_B1 RC_B2

variable {N W M : ℕ} {a : Word N} {q : Bank (N-1)}

/-- Register 0 is the next index, 1 is the accumulator and 2 holds first
a digit, then its bound. The end test precedes both indexed reads. -/
def barrierCode : Vector (Instr 3) 11 :=
  #v[.lit 0 0, .lit 1 0, .lit 2 0,
     .jumpDataEnd 0 10, .digit 2 0, .calc 1 .add 1 2, .data 2 0,
     .inc 0, .jumpLE 1 2 3, .answer false, .answer true]

/-- The input bank is used verbatim. No preprocessing depends on W. -/
def barrierProgram (N _W : ℕ) (q : Bank (N-1)) : Program 3 (N-1) 11 :=
  ⟨barrierCode,q⟩

/-! ## Prefix arithmetic -/

private def before (a : Word N) (i : ℕ) :=
  ∑ j : Fin N, if j.val < i then a j else 0

private theorem before_le (a : Word N) (i : ℕ) : before a i ≤ weight a := by
  apply Finset.sum_le_sum
  intro j _
  split <;> omega

private theorem before_succ (a : Word N) {i : ℕ} (hi : i < N) :
    before a i + rd (pack a) i = before a (i+1) := by
  have splitSum (j : Fin N) :
      (if j.val < i+1 then a j else 0) =
        (if j.val < i then a j else 0) + (if j = ⟨i,hi⟩ then a j else 0) := by
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  simp only [before,splitSum,Finset.sum_add_distrib]
  simp [sym_mk a hi]

private theorem through (a : Word N) (i : ℕ) :
    before a (i+1) = prefixSum a i := by
  simp [before,prefixSum,ite_mul]

/-! ## Value bounds along the actual dispatch trace

The maximum includes old register contents since calls may start in any
store. In particular zero registers cost no extra range. Bounds are
non-strict, so a word representing all values through M suffices.
-/

def wordBound (N W : ℕ) (q : Bank (N-1)) (u : Store 3 0) :=
  max (max 10 N) (max W (max (Finset.univ.sup q.get) (Finset.univ.sup u.reg.get)))

def Fits (M ip : ℕ) (u : Store 3 0) : Prop :=
  ip ≤ M ∧ u.reg.get 0 ≤ M ∧ u.reg.get 1 ≤ M ∧ u.reg.get 2 ≤ M

/-- A refinement of `Call` that checks every state, including entry
and both possible return sites. -/
inductive FitsCall (P : Program 3 (N-1) 11) (W : ℕ) (v : Bank N) (M : ℕ) :
    ℕ → Store 3 0 → Bool → Store 3 0 → ℕ → Prop
  | done {ip u b} : Fits M ip u → dispatch P W v ip u = .inl b →
      FitsCall P W v M ip u b u 1
  | more {ip u jp w b z k} : Fits M ip u → dispatch P W v ip u = .inr (jp,w) →
      FitsCall P W v M jp w b z k → FitsCall P W v M ip u b z (k+1)

theorem FitsCall.call {P : Program 3 (N-1) 11} {v : Bank N} {ip k : ℕ}
    {u z : Store 3 0} {b : Bool} (h : FitsCall P W v M ip u b z k) :
    Call P W v ip u b z k := by
  induction h with
  | done _ e => exact .done e
  | more _ e _ ih => exact .more e ih

theorem FitsCall.result {P : Program 3 (N-1) 11} {v : Bank N} {ip k : ℕ}
    {u z : Store 3 0} {b : Bool} (h : FitsCall P W v M ip u b z k) :
    ∀ j, z.reg.get j ≤ M := by
  induction h with
  | done ok _ =>
    intro j
    fin_cases j
    · exact ok.2.1
    · exact ok.2.2.1
    · exact ok.2.2.2
  | more _ _ _ ih => exact ih

/-- A rejected or successful call may leave stale registers for the
next candidate. Neither outcome increases the required word range. -/
theorem FitsCall.reuse {v : Bank N} {k : ℕ} {u z : Store 3 0} {b : Bool}
    (h : FitsCall (barrierProgram N W q) W v (wordBound N W q u) 0 u b z k) :
    wordBound N W q z ≤ wordBound N W q u := by
  have le : Finset.univ.sup z.reg.get ≤ wordBound N W q u :=
    Finset.sup_le fun j _ ↦ h.result j
  unfold wordBound at le ⊢
  omega

private def bank (i s x : ℕ) : Store 3 0 := ⟨#v[i,s,x],#v[]⟩

private theorem bank_eq (u : Store 3 0) :
    bank (u.reg.get 0) (u.reg.get 1) (u.reg.get 2) = u := by
  have reg : #v[u.reg.get 0,u.reg.get 1,u.reg.get 2] = u.reg := by
    apply Vector.ext
    intro j hj
    interval_cases j <;> rfl
  have work : #v[] = u.work := by apply Vector.ext; intros; omega
  unfold bank
  rw [reg,work]

private def Done (q : Bank (N-1)) (W : ℕ) (a : Word N) (M ip : ℕ)
    (u : Store 3 0) (B : ℕ) : Prop :=
  ∃ b z k, FitsCall (barrierProgram N W q) W (pack a) M ip u b z k ∧
    k ≤ B ∧ (b = true ↔ Within q.get a)

private theorem Done.prev {ip jp B : ℕ} {u w : Store 3 0}
    (h : Done q W a M jp w B)
    (e : dispatch (barrierProgram N W q) W (pack a) ip u = .inr (jp,w))
    (ok : Fits M ip u) : Done q W a M ip u (B+1) := by
  obtain ⟨b,z,k,tr,hk,ans⟩ := h
  exact ⟨b,z,k+1,.more ok e tr,by omega,ans⟩

/-- At label 3 the first i inequalities hold and the accumulator is
the sum of the first i digits. Each successful iteration uses six dispatches.
Rejection needs only one further instruction after the comparison. -/
private theorem scan (W : ℕ) (pc : 10 ≤ M) (size : N ≤ M)
    (wt : weight a ≤ M) (data : ∀ j, q.get j ≤ M)
    (n i x : ℕ) (len : i+n = N-1) (tmp : x ≤ M)
    (checked : ∀ j : Fin (N-1), j.val < i → prefixSum a j.val ≤ q.get j) :
    Done q W a M 3 (bank i (before a i) x) (6*n+2) := by
  induction n generalizing i x with
  | zero =>
    have endIdx : N-1 ≤ i := by omega
    have acc := (before_le a i).trans wt
    have idx : i ≤ M := by omega
    have ok : Fits M 10 (bank i (before a i) x) := ⟨pc,idx,acc,tmp⟩
    have yes : Within q.get a := fun j ↦ checked j (by omega)
    have stop : Done q W a M 10 (bank i (before a i) x) 1 :=
      ⟨true,_,1,.done ok rfl,le_rfl,iff_of_true rfl yes⟩
    have jump : dispatch (barrierProgram N W q) W (pack a) 3 (bank i (before a i) x) =
        .inr (if N-1 ≤ i then 10 else 4,bank i (before a i) x) := rfl
    rw [ite_eq_left endIdx] at jump
    exact stop.prev jump ⟨by omega,idx,acc,tmp⟩
  | succ n ih =>
    have hi : i < N-1 := by omega
    let d := rd (pack a) i
    let s := before a i + d
    let y := rd q i
    have step : s = before a (i+1) := before_succ a (by omega)
    have sum : s = prefixSum a i := step.trans (through a i)
    have bound : y = q.get ⟨i,hi⟩ := by simp [y,rd,hi]; rfl
    have idx : i ≤ M := by omega
    have incIdx : i+1 ≤ M := by omega
    have hs : s ≤ M := step.le.trans ((before_le a (i+1)).trans wt)
    have hd : d ≤ M := (Nat.le_add_left d (before a i)).trans hs
    have acc := (before_le a i).trans wt
    have hy := bound.le.trans (data _)
    have jump : dispatch (barrierProgram N W q) W (pack a) 8 (bank (i+1) s y) =
        .inr (if s ≤ y then 3 else 9,bank (i+1) s y) := rfl
    have h8 : Done q W a M 8 (bank (i+1) s y) (6*n+3) := by
      by_cases pass : s ≤ y
      · have more : ∀ j : Fin (N-1), j.val < i+1 → prefixSum a j.val ≤ q.get j := by
          intro j hj
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|eq
          · exact checked j lt
          · rw [show j = ⟨i,hi⟩ from Fin.ext eq]
            exact sum.symm.le.trans (pass.trans bound.le)
        have next := ih (i+1) y (by omega) hy more
        rw [← step] at next
        rw [ite_eq_left pass] at jump
        exact next.prev jump ⟨by omega,incIdx,hs,hy⟩
      · have no : ¬Within q.get a :=
          fun h ↦ pass (sum.le.trans ((h ⟨i,hi⟩).trans bound.symm.le))
        have stop : Done q W a M 9 (bank (i+1) s y) (6*n+2) :=
          ⟨false,_,1,.done ⟨by omega,incIdx,hs,hy⟩ rfl,by omega,
            iff_of_false Bool.false_ne_true no⟩
        rw [ite_eq_right pass] at jump
        exact stop.prev jump ⟨by omega,incIdx,hs,hy⟩
    have h7 : Done q W a M 7 (bank i s y) (6*n+4) :=
      h8.prev rfl ⟨by omega,idx,hs,hy⟩
    have h6 : Done q W a M 6 (bank i s d) (6*n+5) :=
      h7.prev rfl ⟨by omega,idx,hs,hd⟩
    have h5 : Done q W a M 5 (bank i (before a i) d) (6*n+6) :=
      h6.prev rfl ⟨by omega,idx,acc,hd⟩
    have h4 : Done q W a M 4 (bank i (before a i) x) (6*n+7) :=
      h5.prev rfl ⟨by omega,idx,acc,tmp⟩
    have enter : dispatch (barrierProgram N W q) W (pack a) 3 (bank i (before a i) x) =
        .inr (if N-1 ≤ i then 10 else 4,bank i (before a i) x) := rfl
    rw [ite_eq_right (not_le.mpr hi)] at enter
    rw [show 6*(n+1)+2 = 6*n+7+1 by omega]
    exact h4.prev enter ⟨by omega,idx,acc,tmp⟩

/-- The three setup instructions overwrite arbitrary old registers. The
same trace witnesses both correctness on the guarded domain and bounded
values. The only arithmetic results are i+1 ≤ N−1 and sums ≤ W. -/
theorem barrier_call (q : Bank (N-1)) (hw : weight a = W) (u : Store 3 0) :
    ∃ b z k, FitsCall (barrierProgram N W q) W (pack a) (wordBound N W q u) 0 u b z k ∧
      k ≤ 6*(N-1)+5 ∧ (b = true ↔ Within q.get a) := by
  let B := wordBound N W q u
  have pc : 10 ≤ B := by unfold B wordBound; omega
  have size : N ≤ B := by unfold B wordBound; omega
  have wt : weight a ≤ B := by unfold B wordBound; omega
  have data (j : Fin (N-1)) : q.get j ≤ B := by
    have : q.get j ≤ Finset.univ.sup q.get := Finset.le_sup (f := q.get) (Finset.mem_univ j)
    unfold B wordBound
    omega
  have reg (j : Fin 3) : u.reg.get j ≤ B := by
    have : u.reg.get j ≤ Finset.univ.sup u.reg.get :=
      Finset.le_sup (f := u.reg.get) (Finset.mem_univ j)
    unfold B wordBound
    omega
  have h3 := scan W pc size wt data (N-1) 0 0 (by omega) (Nat.zero_le _) (by simp)
  rw [show before a 0 = 0 by simp [before]] at h3
  have h2 : Done q W a B 2 (bank 0 0 (u.reg.get 2)) (6*(N-1)+3) :=
    h3.prev rfl ⟨by omega,Nat.zero_le _,Nat.zero_le _,reg 2⟩
  have h1 : Done q W a B 1 (bank 0 (u.reg.get 1) (u.reg.get 2)) (6*(N-1)+4) :=
    h2.prev rfl ⟨by omega,Nat.zero_le _,reg 1,reg 2⟩
  have h0 : Done q W a B 0 (bank (u.reg.get 0) (u.reg.get 1) (u.reg.get 2)) (6*(N-1)+5) :=
    h1.prev rfl ⟨Nat.zero_le _,reg 0,reg 1,reg 2⟩
  rw [bank_eq] at h0
  exact h0

/-- The descriptor is a vector on the RAM and a function in the family
specification. Both use the same zero-based coordinates. -/
theorem barrier_member (hN : 0 < N) (W : ℕ) (q : Bank (N-1)) :
    Member (barrierProgram N W q) (barrierFamily N W q.get) W 0 (6*N) := by
  intro a hw hn u
  obtain ⟨b,z,k,tr,hk,ans⟩ := barrier_call q hw u
  refine ⟨b,z,k,tr.call,by omega,?_⟩
  rw [mem_barrier]
  exact ans.trans ⟨fun h ↦ ⟨⟨hw,hn⟩,h⟩,fun h ↦ h.2⟩

private theorem get_pack (q : Word N) : (pack q).get = q := by
  funext i
  simp [pack]

theorem barrier_member_pack (hN : 0 < N) (W : ℕ) (q : Word (N-1)) :
    Member (barrierProgram N W (pack q)) (barrierFamily N W q) W 0 (6*N) := by
  simpa only [get_pack] using barrier_member hN W (pack q)

/-! ## Streaming and initialization -/

/-- The root's block alone pays for a complete pass over the word.
This applies to any transfer-closed family of positive weight. -/
theorem initialization_le_output {F : Finset (Word N)} (hN : 3 ≤ N)
    (hW : 0 < W) (hf : TransferClosed F W) : N ≤ (shorthandSet F).card := by
  rw [← (thm_family hN hW hf).1,length_sum hN hW hf]
  have hr : period (rootWord N W) = N := (root_necklace (by omega) hW).2
  exact hr.symm.le.trans (Finset.single_le_sum (f := period)
    (fun _ _ ↦ Nat.zero_le _) (root_mem hW hf))

/-- One initialization block writes cell i and advances the cursor.
The cursor can use the pivot slot before boot. The counter in the
relation is the number of such blocks, starting from an arbitrary bank. -/
inductive ZeroFill (v : Bank N) : ℕ → Bank N → Prop
  | empty : ZeroFill v 0 v
  | write {i w} : ZeroFill v i w → i < N → ZeroFill v (i+1) (wr w i 0)

theorem zero_fill (v : Bank N) : ZeroFill v N (Vector.replicate N 0) := by
  have fill (n : ℕ) (hn : n ≤ N) :
      ∃ w, ZeroFill v n w ∧ ∀ j : Fin N, j.val < n → w[j.val] = 0 := by
    induction n with
    | zero => exact ⟨v,.empty,fun _ h ↦ by omega⟩
    | succ n ih =>
      obtain ⟨w,tr,zero⟩ := ih (by omega)
      refine ⟨_,.write tr hn,?_⟩
      intro j hj
      rw [write_at]
      split
      · rfl
      · exact zero j (by omega)
  obtain ⟨w,tr,zero⟩ := fill N le_rfl
  have eq : w = Vector.replicate N 0 := by
    apply Vector.ext
    intro j hj
    rw [Vector.getElem_replicate]
    exact zero ⟨j,hj⟩ hj
  rwa [← eq]

/-- Corollary 5.2 with the input bank itself as descriptor. The 50L
bound is for the RC_B2 path starting with a zero word. The N−1 data
cells and the two scalars N and W are included in the resident count. -/
theorem rc_b3_main (hN : 3 ≤ N) (hW : 0 < W) (q : Bank (N-1)) :
    let P := barrierProgram N W q
    let F := barrierFamily N W q.get
    let L := (shorthandSet F).card
    TransferClosed F W ∧ Generation F W ∧
    IsUniversalCycle (N-1) (shorthandSet F) (concat F W) ∧
    (∀ x ∈ shorthandSet F, Follows (concat F W) x (hF F W x)) ∧
    Space P N 0 (N+7) (2*N+8) ∧ N ≤ L ∧
    ∀ u : Store 3 0, Streamed P W (start N u) (concat F W) (50*L) := by
  have hf := barrier_closed hN hW q.get
  obtain ⟨gen,cycle,succ,tr,sp,_⟩ := manuscript_ram hN hW hf
    (barrier_member (by omega) W q) (t := 6) (s := 0) le_rfl (by omega)
  rw [show N+3+0+(N-1)+6 = 2*N+8 by omega] at sp
  exact ⟨hf,gen,cycle,succ,sp,initialization_le_output hN hW hf,tr⟩

/-- The input in the manuscript's function notation. Charge all writes
starting from an arbitrary word bank. At weight zero boot emits 0 without
reading any cell, so in this case we omit the fill altogether. -/
theorem rc_cor_barrier_ram (hN : 3 ≤ N) (W : ℕ) (q : Word (N-1)) :
    let P := barrierProgram N W (pack q)
    let F := barrierFamily N W q
    let L := (shorthandSet F).card
    let n := if W = 0 then 0 else N
    IsUniversalCycle (N-1) (shorthandSet F) (concat F W) ∧
    Space P N 0 (N+7) (2*N+8) ∧
    ∀ (v : Bank N) (u : Store 3 0), ∃ w f k,
      ZeroFill v n w ∧ Path P W ⟨w,0,.boot,u⟩ f (concat F W) k ∧
      f.pc = .halt ∧ n+k ≤ 51*L := by
  dsimp only
  rcases Nat.eq_zero_or_pos W with rfl|hW
  · have eq : barrierFamily N 0 q = allNecklaces N 0 := by
      ext a
      rw [mem_barrier,mem_all]
      refine ⟨fun h ↦ h.1,fun h ↦ ⟨h,?_⟩⟩
      rw [zero_eq h.1]
      intro j
      simp [prefixSum]
    rw [eq,ite_eq_left rfl]
    have sp := footprint (barrierProgram N 0 (pack q)) (N := N) (S := 0)
    rw [show N+3+0+(N-1)+6 = 2*N+8 by omega] at sp
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
    refine ⟨source_cycle (by omega) 0,⟨layout_injective,sp⟩,?_⟩
    intro v u
    rw [zero_concat,zero_set,Finset.card_singleton]
    exact ⟨v,⟨v,0,.halt,u⟩,1,.empty,.one (o := some 0) (by simp) rfl,rfl,by decide⟩
  · have main := rc_b3_main hN hW (pack q)
    dsimp only at main
    rw [get_pack] at main
    obtain ⟨_,_,cycle,_,sp,le,run⟩ := main
    rw [ite_eq_right hW.ne']
    refine ⟨cycle,sp,?_⟩
    intro v u
    obtain ⟨f,k,path,halt,time⟩ := run u
    exact ⟨_,f,k,zero_fill v,path,halt,by omega⟩

/-- The worked example with bounds (0,0,1), including its RAM output
from every incoming register bank. -/
theorem barrier_example_ram :
    let P := barrierProgram 4 4 (pack exampleQ)
    Space P 4 0 11 16 ∧
    ∀ u : Store 3 0, Streamed P 4 (start 4 u) [0,0,0,4,0,0,1,3] 400 := by
  obtain ⟨_,_,_,_,sp,_,run⟩ :=
    rc_b3_main (by decide : 3 ≤ 4) (by decide : 0 < 4) (pack exampleQ)
  have count : (shorthandSet (barrierFamily 4 4 exampleQ)).card = 8 :=
    barrier_example.2.2.1.symm
  simp only [get_pack,barrier_example.2.1,count] at run
  exact ⟨sp,run⟩

end Proofs.ReverseColexMsr.RC_B3
