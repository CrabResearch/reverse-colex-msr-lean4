import Proofs.ReverseColexMsr.RC_B1_RamAlgorithmAndLinearSpace

/-!
# Reverse colex generation from unindexed input

## Manuscript and code comparison

Theorem family and Section 5 of `reverse_colex_msr.tex` take a membership
algorithm with linear time and working space. The output is streamed.
The paper assumes unit-cost arithmetic on coordinates and indices. It
does not supply a transfer index or require building one. Write M = |F|
and L = |S(F)|. The positive-weight statements use N ≥ 3 and W ≥ 1.

* RC_ASM proves the phase walk, including rejected attempts, on a
  mathematical finset. It has 3M phases, 2M−2 edge crossings and exactly
  4M scan marks. Its N times scans bound charges abstract operations.
  The finset test and the construction of the list of outputs there do
  not specify the cost or the storage of a membership implementation.
* RC_B1 implements this walk with a different input interface. For m
  slots, the three link arrays and root occupy 3m+1 read-only words,
  m ≥ M. Its zero-filled writable RAM has peak N+6. Together with N
  and W the resident data count is N+3m+9. Its instruction count plus
  five is (5N+12)M+3L, with at most 18L instructions during traversal.
  These are the same execution's observables in `indexed_correspondence`.
  `no_uniform_index_bound` rules out bounding the index by cN uniformly
  in W even for the full family, for each N in scope.
* `offline_online` separates B1's optional `buildIndex` on m raw rows
  of N coordinates from that traversal. Erasing the meter gives exactly
  B1's index. With m=M the number Q of row equality probes in its
  first-hit searches satisfies m(m+1) ≤ 2Q and Q ≤ (3m+1)m. Every member
  must be found via the root or a child link. A hit in slot i takes i+1
  probes. `build_not_output_linear` shows that Q alone can exceed cL for
  every proposed c. A probe can scan up to N digits. The probe count
  excludes leading-position scans, root comparisons outside searches,
  array construction and allocation. It is neither an exact instruction
  count for preprocessing nor a lower bound for other representations.

## Index-free refinement

`simulate` implements the same RC_ASM transitions on one mutable word.
A trial changes two cells in place and rejection undoes both changes.
A single prefix scan certifies least rotation and shortest period,
including the divisibility check. The pivot identifies the root and
recovers the caller's phase. No ancestor or link table is consulted.
The root period is N. The separate zero-weight source case emits 0 and
halts in one block. The transition inputs are code, data, N, W and the
current machine. The family, period specification, certificates, trace,
elapsed time and output list occur only in the proofs or observations.

One `pulse` counts a bounded straight-line RAM block. Its addressed
loads, writes, comparisons, arithmetic and branches have constant cost.
Vector updates model individual cell writes. The constants below count
blocks, independently of B1's instruction convention. Space counts
allocated RAM words at these transitions. The pivot, control label and
two operands take four words by `layout_injective`. Fixed instruction
text and combinational operands are outside the data store. Keeping a
copy of the output would additionally cost L words. No bit-complexity
or Lean evaluator memory bound is asserted.

* `rc_b2_main` fixes one finite program and register count R. `Member`
  requires correct calls on confirmed fixed-weight necklaces from every
  old register and work bank. All setup by the program is charged.
  `RawMember.guarded` also accepts a tester on all fixed-weight words.
  For call time ≤ tN and work S ≤ sN the traversal takes ≤ (6t+14)L
  blocks with N+R+S+4 writable words. The data-inclusive total is
  N+R+S+I+6 for I descriptor words, including N and W. Uniform linear
  total space follows when I ≤ iN with fixed i. This condition is extra
  for total space. The manuscript asks for auxiliary space.
* `all_index_free` and `rc_b2_source` use a single finish-true instruction
  after canonicality, with R=S=I=0. The entire data store is N+6 words
  and the positive-weight bound is 20L blocks. `Raw.raw_table_traversal`
  instead reads unindexed rows directly. It uses N+7 writable words,
  mN+N+9 including input, and ≤ (6(2+7m)+14)L blocks. Linear search in
  a growing raw list gives no uniform constant amortized time guarantee.
-/

namespace Proofs.ReverseColexMsr.RC_B2

open RC_A1 RC_ASM RC_B1

variable {N W m R S I C : ℕ} {a : Word N} {F : Finset (Word N)}

/-! ## Testing the candidate and finding its period in the same pass

A nonzero register p represents the least shift of the prefix already read.
Every suffix of that prefix compares at least as large as its matching
initial segment. A downward mismatch is fatal. On an upward mismatch
the only surviving shift is the entire new length.
-/

def Ordered (a : Word N) (k : ℕ) : Prop :=
  ∀ q i, q+i < k → (∀ t < i, sym a t = sym a (q+t)) → sym a i ≤ sym a (q+i)

def ValidScan (a : Word N) (k p : ℕ) := Shortest a k p ∧ Ordered a k

theorem extend {k p : ℕ} (h : ValidScan a k p)
    (ok : sym a (k-p) ≤ sym a k) :
    ValidScan a (k+1) (if sym a (k-p) = sym a k then p else k+1) := by
  obtain ⟨⟨pos,le,agree,least⟩,ord⟩ := h
  have last (q : ℕ) (hq : q ≤ k) (hp : p ≤ q)
      (e : ∀ t < k-q, sym a t = sym a (q+t)) :
      sym a (k-q) ≤ sym a (k-p) := by
    have g := ord (q-p) (k-q) (by omega) (by
      intro t ht
      rw [e t ht,agree (q-p+t) (by omega),show p+(q-p+t) = q+t by omega])
    rwa [show q-p+(k-q) = k-p by omega] at g
  constructor
  · have prev (q : ℕ) (hq : 0 < q) (eq : Matches a (k+1) q) : p ≤ q :=
      least q hq fun i hi ↦ eq i (by omega)
    split
    · rename_i eq
      refine ⟨pos,by omega,?_,prev⟩
      intro i hi
      by_cases lt : p+i < k
      · exact agree i lt
      rw [show i = k-p by omega,show p+(k-p) = k by omega,eq]
    · rename_i ne
      refine ⟨by omega,le_rfl,fun _ hi ↦ by omega,?_⟩
      intro q hq eq
      by_contra! small
      have g := last q (by omega) (prev q hq eq) (fun t ht ↦ eq t (by omega))
      rw [eq (k-q) (by omega),show q+(k-q) = k by omega] at g
      exact ne (le_antisymm ok g)
  · intro q i hi e
    by_cases lt : q+i < k
    · exact ord q i lt e
    by_cases z : q = 0
    · simp [z]
    have pq := least q (by omega) (fun t ht ↦ e t (by omega))
    rw [show q+i = k by omega,show i = k-q by omega]
    exact (last q (by omega) pq (by simpa [show k-q = i by omega] using e)).trans ok

theorem scan_necklace {p : ℕ} (h : ValidScan a N p) (hd : p ∣ N) : IsNecklace a := by
  obtain ⟨⟨pos,le,agree,least⟩,ord⟩ := h
  have reduce (i : ℕ) (hi : i < N) : sym a i = sym a (i%p) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases small : i < p
      · rw [Nat.mod_eq_of_lt small]
      rw [Nat.mod_eq_sub_mod (by omega),← ih (i-p) (by omega) (by omega),
        agree (i-p) (by omega),Nat.add_sub_of_le (by omega)]
  have modrot (q : ℕ) : rot q a = rot (q%p) a := by
    funext i
    simp only [rot]
    rw [reduce _ (Nat.mod_lt _ (by omega : 0 < N)),
      reduce ((q%p+i.val)%N) (Nat.mod_lt _ (by omega : 0 < N)),
      Nat.mod_mod_of_dvd _ hd,Nat.mod_mod_of_dvd _ hd,Nat.mod_add_mod]
  intro q
  rw [modrot]
  generalize hr : q.val % p = r
  have hrp : r < p := hr ▸ Nat.mod_lt _ pos
  by_cases z : r = 0
  · rw [z,rot_zero]
    exact fun _ _ ↦ le_rfl
  intro i hi
  have eq (t : ℕ) (ht : t < i.val) (hn : r+t < N) : sym a t = sym a (r+t) := by
    have e := hi ⟨t,by omega⟩ ht
    rw [rot,Nat.mod_eq_of_lt hn] at e
    exact (sym_mk a (by omega : t < N)).trans e
  have lt : r+i.val < N := by
    by_contra! bad
    exact (not_le.mpr hrp) (least r (by omega) (fun t ht ↦ eq t (by omega) ht))
  rw [rot,Nat.mod_eq_of_lt lt,← sym_val a i]
  exact ord r _ lt fun t ht ↦ eq t ht (by omega)

/-- Zero is a sticky rejection. The final divisibility test is essential
for a least linear shift to be a cyclic period. -/
def update (v : Bank N) (k p : ℕ) :=
  if p = 0 then 0 else
  let x := rd v (k-p)
  let y := rd v k
  if x > y then 0 else if x = y then p else k+1

def Invariant (a : Word N) (k p : ℕ) : Prop :=
  (p = 0 ∧ ¬IsNecklace a) ∨ ValidScan a k p

theorem initial (a : Word N) : Invariant a 1 1 := by
  right
  exact ⟨⟨by decide,le_rfl,fun _ h ↦ by omega,fun _ h _ ↦ h⟩, by
    intro q i h _
    simp [show q = 0 by omega]⟩

theorem invariant_step {k p : ℕ} (hk : k < N) (h : Invariant a k p) :
    Invariant a (k+1) (update (pack a) k p) := by
  rcases h with ⟨rfl,hn⟩|h
  · exact Or.inl ⟨by simp [update],hn⟩
  have pos := h.1.1
  have le := h.1.2.1
  simp only [update,read_pack,ne_of_gt pos,↓reduceIte]
  split
  · rename_i bad
    refine Or.inl ⟨rfl,fun hn ↦ ?_⟩
    have e := compare_shift hn (p := p) (i := k-p) (by omega)
      (fun t ht ↦ h.1.2.2.1 t (by omega))
    rw [Nat.add_sub_of_le le] at e
    exact bad.not_ge e
  · rename_i good
    exact Or.inr (extend h (le_of_not_gt good))

theorem finish_scan {p : ℕ} (h : Invariant a N p) :
    (0 < p ∧ N % p = 0 ↔ IsNecklace a) ∧ (IsNecklace a → p = period a) := by
  rcases h with ⟨rfl,hn⟩|h
  · simp [hn]
  have he := fun hn ↦ shortest_period hn h.1
  exact ⟨⟨fun g ↦ scan_necklace h (Nat.dvd_of_mod_eq_zero g.2),
    fun hn ↦ ⟨h.1.1,he hn ▸ Nat.mod_eq_zero_of_dvd (period_dvd (by
      have := h.1.1; have := h.1.2.1; omega) a)⟩⟩,he⟩

/-! ## A finite membership program

The program is shared by all calls. Constants and register operands live in
fixed-width instructions. Variable read-only input lives in the data bank.
Out-of-range reads are zero, out-of-range writes have no effect, falling
off the code rejects. The program can read the trial word but cannot alter
it. All registers and scratch words are passed through, even on rejection.
-/

structure Store (R S : ℕ) where
  reg : Bank R
  work : Bank S

inductive Op where
  | add | sub | mul | rem

def Op.eval : Op → ℕ → ℕ → ℕ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .rem => (· % ·)

inductive Instr (R : ℕ) where
  | lit (d : Fin R) (value : ℕ)
  | length (d : Fin R)
  | total (d : Fin R)
  | digit (d i : Fin R)
  | data (d i : Fin R)
  | load (d i : Fin R)
  | store (i x : Fin R)
  | calc (d : Fin R) (op : Op) (x y : Fin R)
  | jumpLE (x y : Fin R) (target : ℕ)
  | inc (x : Fin R)
  | jumpDataEnd (x : Fin R) (target : ℕ)
  | jumpWordLT (x : Fin R) (target : ℕ)
  | jumpEqualAt (dataIndex wordIndex : Fin R) (target : ℕ)
  | jumpZero (x : Fin R) (target : ℕ)
  | answer (b : Bool)

structure Program (R I C : ℕ) where
  code : Vector (Instr R) C
  data : Bank I

variable (P : Program R I C)

def dispatch (W : ℕ) (v : Bank N) (ip : ℕ) (u : Store R S) :
    Bool ⊕ (ℕ × Store R S) :=
  let r := u.reg.get
  let put := fun (d : Fin R) x ↦ Sum.inr (ip+1,{u with reg := wr u.reg d.val x})
  match P.code[ip]?.getD (.answer false) with
  | .lit d x => put d x
  | .length d => put d N
  | .total d => put d W
  | .digit d i => put d (rd v (r i))
  | .data d i => put d (rd P.data (r i))
  | .load d i => put d (rd u.work (r i))
  | .store i x => .inr (ip+1,{u with work := wr u.work (r i) (r x)})
  | .calc d op x y => put d (op.eval (r x) (r y))
  | .jumpLE x y target => .inr (if r x ≤ r y then target else ip+1,u)
  | .inc x => put x (r x + 1)
  | .jumpDataEnd x target => .inr (if I ≤ r x then target else ip+1,u)
  | .jumpWordLT x target => .inr (if r x < N then target else ip+1,u)
  | .jumpEqualAt x y target =>
    .inr (if rd P.data (r x) = rd v (r y) then target else ip+1,u)
  | .jumpZero x target => .inr (if r x = 0 then target else ip+1,u)
  | .answer b => .inl b

inductive Call (W : ℕ) (v : Bank N) :
    ℕ → Store R S → Bool → Store R S → ℕ → Prop
  | done {ip u b} : dispatch P W v ip u = .inl b → Call W v ip u b u 1
  | more {ip u jp w b z k} : dispatch P W v ip u = .inr (jp,w) →
      Call W v jp w b z k → Call W v ip u b z (k+1)

/-- The manuscript premise restricted to the domain on which we actually
call the program. T includes any clearing or setup by the member program. -/
def Member (F : Finset (Word N)) (W S T : ℕ) : Prop :=
  ∀ a : Word N, weight a = W → IsNecklace a → ∀ u : Store R S,
    ∃ b z k, Call P W (pack a) 0 u b z k ∧ k ≤ T ∧ (b = true ↔ a ∈ F)

def RawMember (F : Finset (Word N)) (W S T : ℕ) : Prop :=
  ∀ a : Word N, weight a = W → ∀ u : Store R S,
    ∃ b z k, Call P W (pack a) 0 u b z k ∧ k ≤ T ∧ (b = true ↔ a ∈ F)

variable {P} {T : ℕ}

theorem RawMember.guarded (h : RawMember P F W S T) : Member P F W S T :=
  fun a hw _ ↦ h a hw

def full : Program 0 0 1 := ⟨#v[.answer true],#v[]⟩

theorem full_member (N W : ℕ) : Member full (allNecklaces N W) W 0 1 := by
  intro a hw hn u
  exact ⟨true,u,1,.done rfl,le_rfl,iff_of_true rfl (mem_all.mpr ⟨hw,hn⟩)⟩

/-! ## A stackless, in-place RAM

One transition is a bounded straight-line RAM block with conditional
branches. In particular only one comparison of a pair of digits, one
member instruction or one port write occurs in a block. Left/right are
distinct control labels. The pivot is changed when starting a trial and
restored if the trial fails. Initialization uses the same zero-fill
convention as B1. No instruction takes a family, index or trace argument.
-/

inductive Control where
  | boot
  | send (d i : ℕ)
  | probe (left : Bool)
  | scan (left : Bool) (k p : ℕ)
  | call (left : Bool) (p ip : ℕ)
  | undo (left : Bool)
  | up
  | halt

structure Machine (N R S : ℕ) where
  v : Bank N
  j : ℕ
  pc : Control
  store : Store R S

def start (N : ℕ) (u : Store R S) : Machine N R S := ⟨Vector.replicate N 0,0,.boot,u⟩

def resume (left : Bool) : Control := if left then .probe false else .up

def down (v : Bank N) (j : ℕ) := dec (inc v j) (j+1)
def back (v : Bank N) (j : ℕ) := dec (inc v (j+1)) j

def existsSide (v : Bank N) (j : ℕ) (left : Bool) : Bool :=
  if left then decide (0 < j) else decide (j+1 < N ∧ 0 < rd v (j+1))

def pulse (P : Program R I C) (W : ℕ) (s : Machine N R S) :
    Machine N R S × Option ℕ :=
  let j := s.j
  match s.pc with
  | .boot =>
    if W = 0 then ({s with pc := .halt},some 0)
    else (⟨wr s.v (N-1) W,N-1,.send N 0,s.store⟩,none)
  | .send d i =>
    ({s with pc := if i+1 < d then .send d (i+1) else .probe true},some (rd s.v i))
  | .probe l =>
    if existsSide s.v j l then
      let i := j-l.toNat
      (⟨down s.v i,i,.scan l 1 1,s.store⟩,none)
    else ({s with pc := resume l},none)
  | .scan l k p =>
    if k < N then ({s with pc := .scan l (k+1) (update s.v k p)},none)
    else ({s with pc := if 0 < p ∧ N % p = 0 then .call l p 0 else .undo l},none)
  | .call l p ip =>
    match dispatch P W s.v ip s.store with
    | .inl b => ({s with pc := if b then .send p 0 else .undo l},none)
    | .inr (jp,w) => ({s with pc := .call l p jp, store := w},none)
  | .undo l => (⟨back s.v j,j+l.toNat,resume l,s.store⟩,none)
  | .up =>
    if j+1 = N then ({s with pc := .halt},none)
    else
      let l := rd s.v j == 1
      (⟨back s.v j,j+l.toNat,resume l,s.store⟩,none)
  | .halt => (s,none)

/-- A port transcript and block count are external observations. -/
inductive Path (P : Program R I C) (W : ℕ) :
    Machine N R S → Machine N R S → List ℕ → ℕ → Prop
  | one {s t o} : s.pc ≠ .halt → pulse P W s = (t,o) → Path P W s t o.toList 1
  | seq {s t u l r k n} : Path P W s t l k → Path P W t u r n →
      Path P W s u (l++r) (k+n)

/-- Explicit serialization of the finite control into a label and two
operands. There is no pointer to a parent, an ancestor stack or a table. -/
def header : Control → ℕ × ℕ × ℕ
  | .boot => (0,0,0)
  | .send p i => (1,p,i)
  | .probe l => (2+l.toNat,0,0)
  | .scan l k p => (4+l.toNat,k,p)
  | .call l p ip => (6+l.toNat,p,ip)
  | .undo l => (8+l.toNat,0,0)
  | .up => (10,0,0)
  | .halt => (11,0,0)

def decode : ℕ × ℕ × ℕ → Control
  | (0,_,_) => .boot
  | (1,p,i) => .send p i
  | (2,_,_) => .probe false
  | (3,_,_) => .probe true
  | (4,k,p) => .scan false k p
  | (5,k,p) => .scan true k p
  | (6,p,i) => .call false p i
  | (7,p,i) => .call true p i
  | (8,_,_) => .undo false
  | (9,_,_) => .undo true
  | (10,_,_) => .up
  | _ => .halt

theorem decode_header (c : Control) : decode (header c) = c := by
  cases c <;> first | rfl | (rename_i l; cases l <;> rfl) |
    (rename_i l _ _; cases l <;> rfl)

def layout (s : Machine N R S) := (s.v,s.store.reg,s.store.work,s.j,header s.pc)

theorem layout_injective : Function.Injective (layout (N := N) (R := R) (S := S)) := by
  let restore := fun z : Bank N × Bank R × Bank S × ℕ × ℕ × ℕ × ℕ ↦
    (⟨z.1,z.2.2.2.1,decode z.2.2.2.2,⟨z.2.1,z.2.2.1⟩⟩ : Machine N R S)
  have inv : Function.LeftInverse restore layout := by
    intro s
    simp [restore,layout,decode_header]
  exact inv.injective

def auxiliary (s : Machine N R S) := s.v.size + s.store.reg.size + s.store.work.size + 4

/-- Fixed allocation throughout, including the callee, regardless of the
depth. N and W are counted in inclusive space. Program text is fixed. -/
def resident (P : Program R I C) (s : Machine N R S) := auxiliary s + P.data.size + 2

theorem footprint (P : Program R I C) (s : Machine N R S) :
    auxiliary s = N + R + S + 4 ∧ resident P s = N + R + S + I + 6 := by
  constructor
  · rfl
  · change N + R + S + 4 + I + 2 = _
    omega

/-! ## Block-by-block correspondence -/

noncomputable def atWord (a : Word N) (pc : Control) (u : Store R S) : Machine N R S :=
  ⟨pack a,firstPos a,pc,u⟩

noncomputable section
open Classical

variable {u z : Store R S} {d : Word N} {l b : Bool} {ip k p : ℕ}

theorem scan_path (P : Program R I C) (W : ℕ) (l : Bool) (u : Store R S)
    (n : ℕ) (len : k+n = N) (h : Invariant a k p) :
    Path P W (atWord a (.scan l k p) u)
      (atWord a (if IsNecklace a then .call l (period a) 0 else .undo l) u) [] (n+1) := by
  induction n generalizing k p with
  | zero =>
    have eq : k = N := by omega
    subst k
    obtain ⟨test,per⟩ := finish_scan h
    refine .one (o := none) (by simp [atWord]) ?_
    by_cases hn : IsNecklace a
    · simp only [pulse,atWord,lt_self_iff_false,↓reduceIte,ite_eq_left (test.mpr hn),
        ite_eq_left hn]
      rw [per hn]
    · simp [pulse,atWord,hn,mt test.mp hn]
  | succ n ih =>
    have lt : k < N := by omega
    have one : Path P W (atWord a (.scan l k p) u)
        (atWord a (.scan l (k+1) (update (pack a) k p)) u) [] 1 :=
      .one (o := none) (by simp [atWord]) (by simp [atWord,pulse,lt])
    rw [show n+1+1 = 1+(n+1) by omega]
    exact one.seq (ih (by omega) (invariant_step lt h))

theorem call_path (l : Bool) (p : ℕ) (h : Call P W (pack a) ip u b z k) :
    Path P W (atWord a (.call l p ip) u)
      (atWord a (if b then .send p 0 else .undo l) z) [] k := by
  induction h with
  | done eq => exact .one (o := none) (by simp [atWord]) (by simp [atWord,pulse,eq])
  | @more ip u jp w b z k eq _ ih =>
    have one : Path P W (atWord a (.call l p ip) u) (atWord a (.call l p jp) w) [] 1 :=
      .one (o := none) (by simp [atWord]) (by simp [atWord,pulse,eq])
    rw [add_comm]
    exact one.seq ih

theorem stream_path (P : Program R I C) (W : ℕ) (a : Word N) (u : Store R S)
    (n i : ℕ) (len : i+n+1 = period a) :
    Path P W (atWord a (.send (period a) i) u) (atWord a (.probe true) u)
      ((ap a).drop i) (n+1) := by
  induction n generalizing i with
  | _ =>
    have one : Path P W (atWord a (.send (period a) i) u)
        (atWord a (if i+1 < period a then .send (period a) (i+1) else .probe true) u)
        [sym a i] 1 :=
      .one (o := some (sym a i)) (by simp [atWord]) (by simp [pulse,atWord])
    have lt : i < (ap a).length := by rw [ap_length]; omega
    rw [List.drop_eq_getElem_cons lt,show (ap a)[i] = sym a i by simp [ap]]
    first
    | rw [show i+1 = (ap a).length by rw [ap_length]; omega,List.drop_length]
      rw [ite_eq_right (by omega)] at one
      exact one
    | rename_i n ih
      rw [ite_eq_left (by omega)] at one
      rw [show n+1+1 = 1+(n+1) by omega]
      exact one.seq (ih (i+1) (by omega))

def side (a : Word N) (l : Bool) := if l then HasLeft a else HasRight a
def candidate (a : Word N) (l : Bool) := unshift a (firstPos a-l.toNat)
def after (l : Bool) := if l then Phase.leftDone else Phase.rightDone

theorem side_iff : existsSide (pack a) (firstPos a) l = true ↔ side a l := by
  cases l <;> simp [existsSide,side,HasLeft,HasRight]

theorem candidate_spec (hw : 0 < weight a) (h : side a l) :
    let d := candidate a l
    firstPos d = firstPos a-l.toNat ∧ firstPos d+l.toNat = firstPos a ∧
    Child a d ∧ 0 < weight d ∧ weight d = weight a := by
  have g : firstPos (candidate a l) = firstPos a-l.toNat ∧
      firstPos (candidate a l)+l.toNat = firstPos a ∧ Child a (candidate a l) := by
    cases l
    · exact ⟨(right_spec (a := a) h).1,(right_spec (a := a) h).1,(right_spec (a := a) h).2⟩
    · obtain ⟨hj,hc⟩ := left_spec hw h
      exact ⟨by change firstPos (leftChild a) = firstPos a-1; omega,hj,hc⟩
  have pos : 0 < weight (candidate a l) := by
    by_contra! bad
    have e := zero_eq (Nat.eq_zero_of_le_zero bad)
    have f : firstPos (0 : Word N) = N := by
      have hz (i : ℕ) : sym (0 : Word N) i = 0 := by simp [sym]
      simp [firstPos,hz]
    have := g.2.2.1
    rw [e,f] at this
    omega
  exact ⟨g.1,g.2.1,g.2.2,pos,by
    rw [← par_weight pos g.2.2.1,g.2.2.2]⟩

def control (a : Word N) : Phase → Control
  | .first => .send (period a) 0
  | .leftDone => .probe false
  | .rightDone => .up

theorem resume_eq (a : Word N) (l : Bool) : control a (after l) = resume l := by
  cases l <;> rfl

theorem trial (P : Program R I C) (W : ℕ) (u : Store R S)
    (hw : 0 < weight a) (h : side a l) :
    Path P W (atWord a (.probe l) u) (atWord (candidate a l) (.scan l 1 1) u) [] 1 := by
  obtain ⟨hj,_,hc,_⟩ := candidate_spec hw h
  have hi := hc.1
  rw [hj] at hi
  exact .one (o := none) (by simp [atWord]) (by
    simp only [atWord,pulse,side_iff.mpr h,↓reduceIte,down,down_cells a _ hi,hj]
    rfl)

theorem undo (P : Program R I C) (W : ℕ) (u : Store R S)
    (hw : 0 < weight a) (h : side a l) :
    Path P W (atWord (candidate a l) (.undo l) u) (atWord a (resume l) u) [] 1 := by
  obtain ⟨_,hj,hc,_⟩ := candidate_spec hw h
  have he : back (pack (candidate a l)) (firstPos (candidate a l)) = pack a :=
    (up_cells _ _ hc.1).2.trans (congrArg pack hc.2)
  exact .one (o := none) (by simp [atWord]) (by simp [atWord,pulse,hj,he])

/-- This includes both absent slots and both kinds of rejection. -/
theorem probe_path (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W)
    (hm : Member P F W S T) (ha : a ∈ F) (l : Bool) (u : Store R S) :
    ∃ z k, k ≤ N + T + 2 ∧ Path P W (atWord a (.probe l) u)
      (if side a l ∧ candidate a l ∈ F then
        atWord (candidate a l) (.send (period (candidate a l)) 0) z
       else atWord a (resume l) z) [] k := by
  by_cases h : side a l
  · have hw := hf.pos hW _ ha
    obtain ⟨_,_,_,_,hw'⟩ := candidate_spec hw h
    have tr := (trial P W u hw h).seq
      (scan_path P W l u (N-1) (by omega) (initial (candidate a l)))
    by_cases hn : IsNecklace (candidate a l)
    · rw [ite_eq_left hn] at tr
      obtain ⟨b,z,k,call,hk,iff⟩ := hm _ (hw'.trans (hf.2.1 _ ha).1) hn u
      have go := tr.seq (call_path l _ call)
      cases b
      · have no : candidate a l ∉ F := fun e ↦ Bool.false_ne_true (iff.mpr e)
        simp only [no,and_false,↓reduceIte]
        exact ⟨z,_,by omega,go.seq (undo P W z hw h)⟩
      · simp only [h,iff.mp rfl,and_self,↓reduceIte]
        exact ⟨z,_,by omega,go⟩
    · have no : candidate a l ∉ F := fun e ↦ hn (hf.2.1 _ e).2
      rw [ite_eq_right hn] at tr
      simp only [no,and_false,↓reduceIte]
      exact ⟨u,_,by omega,tr.seq (undo P W u hw h)⟩
  · simp only [h,false_and,↓reduceIte]
    exact ⟨u,1,by omega,.one (o := none) (by simp [atWord])
      (by simp [atWord,pulse,side_iff,h])⟩

def reprState (W : ℕ) (u : Store R S) : Option (State N) → Machine N R S
  | none => atWord (rootWord N W) .halt u
  | some (a,p) => atWord a (control a p) u

theorem probe_sim (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W)
    (hm : Member P F W S T) (ha : a ∈ F) (l : Bool) (u : Store R S) (out : List ℕ) :
    let y := attempt F a (candidate a l) (side a l) (after l) out
    Good F y.1 ∧ y.2.1 = out ∧
    ∃ z k, k ≤ N+T+2 ∧ Path P W (atWord a (.probe l) u) (reprState W z y.1) [] k := by
  obtain ⟨z,k,hk,tr⟩ := probe_path hN hW hf hm ha l u
  simp only [attempt]
  split
  · rename_i h
    rw [ite_eq_left h] at tr
    exact ⟨h.2,rfl,z,k,hk,tr⟩
  · rename_i h
    rw [ite_eq_right h,← resume_eq] at tr
    exact ⟨ha,rfl,z,k,hk,tr⟩

theorem return_path (P : Program R I C) (W : ℕ) (u : Store R S)
    (hw : 0 < weight a) (hj : firstPos a+1 < N) :
    Path P W (atWord a .up u) (atWord (par a) (control (par a) (returnPhase a)) u) [] 1 := by
  have he : back (pack a) (firstPos a) = pack (par a) := (up_cells a _ hj).2
  refine .one (o := none) (by simp [atWord]) ?_
  by_cases h : sym a (firstPos a) = 1
  · have eq : firstPos (par a) = firstPos a+1 := by
      apply first_spec
      · rw [par_next a hj]; omega
      intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · exact par_before a lt
      · rw [par_here a (by omega),h]
    simp [pulse,atWord,he,h,eq,returnPhase,control,resume,hj.ne]
  · have eq : firstPos (par a) = firstPos a := by
      apply first_spec
      · rw [par_here a (by omega)]; have := (first_positive hw).2; omega
      exact fun _ hi ↦ par_before a hi
    simp [pulse,atWord,he,h,eq,returnPhase,control,resume,hj.ne]

theorem simulate_step (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W)
    (hm : Member P F W S T) (s : State N) (hs : s.1 ∈ F) (u : Store R S) :
    let y := step F W s
    Good F y.1 ∧ ∃ z k, k ≤ N+T+2+y.2.1.length ∧
      Path P W (reprState W u (some s)) (reprState W z y.1) y.2.1 k := by
  obtain ⟨a,p⟩ := s
  change a ∈ F at hs
  cases p with
  | first =>
    have pos := (period_spec (show 0 < N by omega) a).1
    have tr := stream_path P W a u (period a-1) 0 (by omega)
    rw [List.drop_zero,Nat.sub_add_cancel pos] at tr
    obtain ⟨g,e,z,k,hk,h⟩ := probe_sim hN hW hf hm hs true u (ap a)
    have go := tr.seq h
    rw [List.append_nil] at go
    change (step F W (a,.first)).2.1 = ap a at e
    refine ⟨g,z,period a+k,?_,?_⟩
    · rw [e,ap_length]
      omega
    · rw [e]
      exact go
  | leftDone =>
    obtain ⟨g,e,z,k,hk,h⟩ := probe_sim hN hW hf hm hs false u []
    change (step F W (a,.leftDone)).2.1 = [] at e
    refine ⟨g,z,k,hk.trans (Nat.le_add_right _ _),?_⟩
    rw [e]
    exact h
  | rightDone =>
    simp only [step]
    by_cases h : a = rootWord N W
    · subst a
      simp only [↓reduceIte]
      exact ⟨trivial,u,1,by omega,.one (o := none) (by simp [reprState,atWord,control])
        (by simp [pulse,reprState,atWord,control,root_first (by omega : 0 < N) hW,
          Nat.sub_add_cancel (by omega : 1 ≤ N)])⟩
    · rw [ite_eq_right h]
      have hw := hf.pos hW _ hs
      have := first_lt_last hw (by rwa [(hf.2.1 a hs).1])
      exact ⟨hf.2.2 _ hs h,u,1,by omega,return_path P W u hw (by omega)⟩

/-- The same end states and emitted symbols as the three-phase semantics.
The member bank returned by the left subtrace starts the right subtrace. -/
theorem simulate (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W)
    (hm : Member P F W S T) {x y : Option (State N)} {out : List ℕ} {n e : ℕ}
    (h : Runs F W x y out n e) (hx : Good F x) (u : Store R S) :
    Good F y ∧ ∃ z k, k ≤ n*(N+T+2)+out.length ∧
      Path P W (reprState W u x) (reprState W z y) out k := by
  induction h generalizing u with
  | @one s t l e eq =>
    have tr := simulate_step hN hW hf hm s (by cases s; exact hx) u
    rw [eq] at tr
    rw [one_mul]
    exact tr
  | seq _ _ ih ig =>
    obtain ⟨g,w,k,hk,a⟩ := ih hx u
    obtain ⟨f,z,n,hn,b⟩ := ig g w
    refine ⟨f,z,k+n,?_,a.seq b⟩
    rw [List.length_append,add_mul]
    omega

theorem init_path (P : Program R I C) (hN : 3 ≤ N) (hW : 0 < W) (u : Store R S) :
    Path P W (start N u) (reprState W u (some (rootWord N W,.first))) [] 1 := by
  have cells : wr (Vector.replicate N 0) (N-1) W = pack (rootWord N W) := by
    apply Vector.ext
    intro i hi
    rw [write_at _ _ _ ⟨i,hi⟩]
    simp [pack,rootWord,show i = N-1 ↔ i+1 = N by omega]
  have hd : period (rootWord N W) = N := (root_necklace (by omega) hW).2
  exact .one (o := none) (by simp [start]) (by
    simp [pulse,start,ne_of_gt hW,cells,reprState,atWord,control,hd,
      root_first (by omega : 0 < N) hW])

/-! ## From a bounded membership algorithm to the manuscript bound -/

/-- Every prefix, including those inside a trial or member call, has
the same allocated widths. The transcript never enters the next state. -/
def Space (P : Program R I C) (N S aux total : ℕ) : Prop :=
  Function.Injective (layout (N := N) (R := R) (S := S)) ∧
  ∀ s : Machine N R S, auxiliary s = aux ∧ resident P s = total

def Streamed (P : Program R I C) (W : ℕ) (s : Machine N R S) (out : List ℕ) (time : ℕ) :=
  ∃ f k, Path P W s f out k ∧ f.pc = .halt ∧ k ≤ time

theorem unindexed_trace (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W)
    (hm : Member P F W S T) (u : Store R S) :
    Streamed P W (start N u) (concat F W)
      (1 + (3*F.card*(N+T+2) + (concat F W).length)) := by
  obtain ⟨_,z,k,hk,tr⟩ := simulate hN hW hf hm (walk_trace hN hW hf) (root_mem hW hf) u
  exact ⟨_,_,(init_path P hN hW u).seq tr,rfl,Nat.add_le_add_left hk 1⟩

theorem time_bound (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W)
    {t : ℕ} (ht : T ≤ t*N) :
    let L := (concat F W).length
    1 + (3*F.card*(N+T+2)+L) ≤ (6*t+14)*L := by
  let L := (concat F W).length
  have charge : F.card*N ≤ 2*L := by
    have := (length_bounds hN hW hf).1
    rw [add_mul,one_mul,mul_comm N] at this
    unfold L
    omega
  have pos := Finset.card_pos.mpr hf.1
  have hl : 0 < L := by
    have := Nat.mul_pos pos (show 0 < N by omega)
    omega
  have unit : N+T+2 ≤ (t+2)*N := by rw [add_mul]; omega
  change 1 + (3*F.card*(N+T+2)+L) ≤ (6*t+14)*L
  calc
    _ ≤ 1 + (3*F.card*((t+2)*N)+L) := by gcongr
    _ = 1 + (3*(t+2)*(F.card*N)+L) := by ring
    _ ≤ 1 + (3*(t+2)*(2*L)+L) := by gcongr
    _ = 1 + (6*t+13)*L := by ring
    _ ≤ (6*t+14)*L := by rw [add_mul,add_mul]; omega

/-- Separate constants for call time and writable work. No size
hypothesis on the input data is needed for the *auxiliary* statement. -/
theorem manuscript_ram (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W)
    (hm : Member P F W S T) {t s : ℕ} (ht : T ≤ t*N) (hs : S ≤ s*N) :
    let out := concat F W
    let L := (shorthandSet F).card
    Generation F W ∧ IsUniversalCycle (N-1) (shorthandSet F) out ∧
    (∀ x ∈ shorthandSet F, Follows out x (hF F W x)) ∧
    (∀ u : Store R S, Streamed P W (start N u) out ((6*t+14)*L)) ∧
    Space P N S (N+R+S+4) (N+R+S+I+6) ∧ N+R+S+4 ≤ (1+R+s+4)*N := by
  have hu := thm_family hN hW hf
  refine ⟨generation hN hW hf,hu,fun _ h ↦ rc_prop_successor hN hW hf h,?_,
    ⟨layout_injective,footprint P⟩,?_⟩
  · intro u
    obtain ⟨f,k,tr,halt,bound⟩ := unindexed_trace hN hW hf hm u
    refine ⟨f,k,tr,halt,bound.trans ?_⟩
    rw [← hu.1]
    exact time_bound hN hW hf ht
  · have := Nat.mul_le_mul_left R (show 1 ≤ N by omega)
    simp only [add_mul,one_mul,mul_one] at *
    omega

/-- A raw tester with linear-size data and scratch. This bound includes
the descriptor, both input scalars and the entire member register bank. -/
theorem raw_index_free (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W)
    (hm : RawMember P F W S T) {t s i : ℕ} (ht : T ≤ t*N) (hs : S ≤ s*N) (hi : I ≤ i*N) :
    (∀ u : Store R S, Streamed P W (start N u) (concat F W)
      ((6*t+14)*(shorthandSet F).card)) ∧
    Space P N S (N+R+S+4) (N+R+S+I+6) ∧ N+R+S+I+6 ≤ (1+R+s+i+6)*N := by
  obtain ⟨_,_,_,tr,sp,aux⟩ := manuscript_ram hN hW hf hm.guarded ht hs
  refine ⟨tr,sp,?_⟩
  simp only [add_mul] at aux ⊢
  omega

/-- No variable data, registers or member scratch. The pivot and the
three control words are the only extra mutable cells. -/
theorem all_index_free (hN : 3 ≤ N) (W : ℕ) :
    let F := allNecklaces N W
    Space full N 0 (N+4) (N+6) ∧
    (∀ u : Store 0 0, Streamed full W (start N u) (concat F W)
      (if W = 0 then 1 else 20*(shorthandSet F).card)) ∧
    IsUniversalCycle (N-1) (shorthandSet F) (concat F W) := by
  dsimp only
  rcases Nat.eq_zero_or_pos W with rfl|hw
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
    refine ⟨⟨layout_injective,footprint full⟩,?_,source_cycle (by omega) 0⟩
    intro u
    rw [zero_concat,ite_eq_left rfl]
    exact ⟨{start (n+1) u with pc := .halt},1,
      .one (o := some 0) (by simp [start]) (by simp [start,pulse]),rfl,le_rfl⟩
  · obtain ⟨_,hu,_,tr,sp,_⟩ := manuscript_ram hN hw (all_closed (by omega) hw)
      (full_member N W) (t := 1) (s := 0) (by omega) (by omega)
    rw [ite_eq_right hw.ne']
    exact ⟨sp,tr,hu⟩

/-! ## What the indexed traversal actually charges -/

def indexWords (D : Index m) := D.left.size + D.right.size + D.parent.size + 1

theorem index_size (D : Index m) : indexWords D = 3*m+1 := by
  simp only [indexWords,Vector.size]
  omega

theorem indexed_correspondence (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W)
    {D : Index m} {id : Word N → Fin m} (hd : Encodes D id F W) :
    let x : Option (State N) := some (rootWord N W,.first)
    let L := (shorthandSet F).card
    let r := generate D N W
    let aux := peak D W r.ops (boot N m)
    RamGeneration D F W ∧ F.card ≤ m ∧
    scans F W (3*F.card) x = 4*F.card ∧
    r.ops + 5 = (5*N+12)*F.card + 3*L ∧ r.ops ≤ 18*L ∧
    aux = N+6 ∧ indexWords D = 3*m+1 ∧
    aux + indexWords D + 2 = N + 3*m + 9 := by
  have cap := Finset.card_le_univ (F.image id)
  rw [Finset.card_image_of_injOn hd.inj,Fintype.card_fin] at cap
  obtain ⟨_,_,_,_,_,_,_,_,time,bound,space,_⟩ := ram_generation hN hW hf hd
  refine ⟨ram_generation hN hW hf hd,cap,(full_trace hN hW hf hd).1,?_,?_,space,index_size D,?_⟩
  · rwa [← (thm_family hN hW hf).1]
  · rwa [← (thm_family hN hW hf).1]
  · rw [space,index_size]; omega

/-- There are at least W+1 different shorthand states even if we vary
only the first coordinate. -/
theorem output_lower {n : ℕ} (hn : 2 ≤ n) (W : ℕ) :
    W+1 ≤ (shorthandSet (allNecklaces (n+1) W)).card := by
  let j : Fin n := ⟨0,by omega⟩
  let f := fun k : Fin (W+1) ↦ (fun i : Fin n ↦ if i = j then k.val else 0)
  have inj : Function.Injective f := by
    intro a b h
    exact Fin.ext (by simpa [f] using congrFun h j)
  have sub : Finset.univ.image f ⊆ shorthandSet (allNecklaces (n+1) W) := by
    intro x hx
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
    rw [source_set]
    simpa [f,weight] using Nat.le_of_lt_succ k.isLt
  simpa [Finset.card_image_of_injective _ inj] using Finset.card_le_card sub

/-- For any length in scope and any proposed multiplier, even a *minimal*
B1 input can exceed that multiple of N. Padding cannot improve it. -/
theorem no_uniform_index_bound (hN : 3 ≤ N) (c : ℕ) :
    ∃ W, 0 < W ∧ c*N < 3*(allNecklaces N W).card+1 ∧
      ∀ {m : ℕ} (D : Index m) (id : Word N → Fin m),
        Encodes D id (allNecklaces N W) W → c*N < indexWords D := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  rw [Nat.succ_eq_add_one] at hN ⊢
  let W := (n+1)*(c*(n+1))+1
  have hw : 0 < W := Nat.succ_pos _
  have hf := all_closed (show 0 < n+1 by omega) hw
  have lower := output_lower (show 2 ≤ n by omega) W
  rw [← (thm_family hN hw hf).1] at lower
  have large : c*(n+1) < (allNecklaces (n+1) W).card := by
    by_contra! h
    have bad := (lower.trans (length_bounds hN hw hf).2).trans (Nat.mul_le_mul_left _ h)
    exact (Nat.not_succ_le_self W) (bad.trans (Nat.le_succ _))
  refine ⟨W,hw,by omega,?_⟩
  intro m D id hd
  have := (indexed_correspondence hN hw hf hd).2.1
  rw [index_size]
  omega

/-! ## An independent meter for B1's optional offline converter

One probe compares a query with one raw row. The scan stops at the first
hit. The root and the three vectors have disjoint slots, including
disabled slots, which issue no lookup. This measures the actual searches,
independently of the enumeration and of how digit equality is implemented.
-/

variable (v : Vector (Word N) m)

def search (a : Word N) : List (Fin m) → Option (Fin m) × ℕ
  | [] => (none,0)
  | i::is => if v.get i = a then (some i,1)
    else let r := search a is; (r.1,r.2+1)

theorem search_eq (a : Word N) (is : List (Fin m)) :
    (search v a is).1 = is.find? (fun i ↦ decide (v.get i = a)) ∧
    (search v a is).2 ≤ is.length := by
  induction is with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i is ih =>
    by_cases e : v.get i = a
    · simp [search,e]
    · simp [search,e,ih.1,ih.2]

theorem search_pos {i : Fin m} (is : List (Fin m)) (h : (search v a is).1 = some i) :
    ∃ j, is[j]? = some i ∧ (search v a is).2 = j+1 := by
  induction is with
  | nil => simp [search] at h
  | cons x xs ih =>
    by_cases e : v.get x = a
    · simp [search,e] at h
      exact ⟨0,by simp [h],by simp [search,e]⟩
    · simp only [search,ite_eq_right e] at h
      obtain ⟨j,hj,eq⟩ := ih h
      exact ⟨j+1,by simp [hj],by simp [search,e,eq]⟩

abbrev Slot (m : ℕ) := Option (Fin m × Option Bool)

def query (W : ℕ) : Slot m → Option (Word N)
  | none => some (rootWord N W)
  | some (i,s) =>
    let a := v.get i
    let j := leading a N
    match s with
    | some true => if 0 < j then some (unshift a (j-1)) else none
    | some false => if j+1 < N ∧ 0 < sym a (j+1) then some (unshift a j) else none
    | none => if a = rootWord N W then none else some (shift a j)

def meter (W : ℕ) (s : Slot m) : Option (Fin m) × ℕ :=
  match query v W s with
  | none => (none,0)
  | some a => search v a (List.finRange m)

def probes (W : ℕ) := ∑ s : Slot m, (meter v W s).2

theorem meter_eq (W : ℕ) (s : Slot m) :
    (meter v W s).1 = (query v W s).bind (locate v) := by
  unfold meter
  cases query v W s with
  | none => rfl
  | some a => exact (search_eq v a _).1

def measuredIndex (base : Fin m) (W : ℕ) : Index m where
  root := (meter v W none).1.getD base
  left := Vector.ofFn fun i ↦ (meter v W (some (i,some true))).1
  right := Vector.ofFn fun i ↦ (meter v W (some (i,some false))).1
  parent := Vector.ofFn fun i ↦ (meter v W (some (i,none))).1

theorem erase_meter (base : Fin m) (W : ℕ) :
    measuredIndex v base W = buildIndex v base W := by
  simp only [measuredIndex,buildIndex,meter_eq,query,address]
  congr 2 <;> funext i <;> split <;> rfl

theorem meter_hit {s : Slot m} {i : Fin m} (h : (meter v W s).1 = some i) :
    (meter v W s).2 = i.val+1 := by
  unfold meter at h ⊢
  cases e : query v W s with
  | none => simp [e] at h
  | some a =>
    rw [e] at h
    obtain ⟨j,hj,eq⟩ := search_pos v (a := a) (List.finRange m) (i := i) h
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hj
    rw [List.getElem_finRange lt]
    exact eq

theorem probes_upper (W : ℕ) : probes v W ≤ (3*m+1)*m := by
  have bound (s : Slot m) (_ : s ∈ Finset.univ) : (meter v W s).2 ≤ m := by
    unfold meter
    cases query v W s with
    | none => exact Nat.zero_le _
    | some a => simpa using (search_eq v a (List.finRange m)).2
  have h := Finset.sum_le_card_nsmul _ _ m bound
  simpa [probes,Slot,Fintype.card_option,mul_comm m 3] using h

/-- Every member is a successful search target, either at the root or in
its parent's appropriate child slot. -/
theorem covered_slot (hW : 0 < W) (hf : TransferClosed F W) (base : Fin m)
    (cover : ∀ a, a ∈ F ↔ ∃ i, v.get i = a) (ha : a ∈ F) :
    ∃ s, (meter v W s).1 = some (address v base a) := by
  have hd := buildIndex_spec hW hf v base cover
  rw [← erase_meter] at hd
  by_cases hr : a = rootWord N W
  · subst a
    refine ⟨none,?_⟩
    rw [meter_eq]
    change locate v (rootWord N W) = some (address v base (rootWord N W))
    unfold address
    cases e : locate v (rootWord N W) with
    | some i => rfl
    | none =>
      obtain ⟨i,hi⟩ := (cover _).mp ha
      exact False.elim ((List.find?_eq_none.mp e i (List.mem_finRange i)) (decide_eq_true hi))
  · have hp := hf.2.2 a ha hr
    rcases (par_eq_iff_compositions hW (hf.2.1 _ hp).1 (hf.2.1 _ ha).1).mp rfl with h|h
    · have hit := hd.left _ hp
      rw [ite_eq_left ⟨h.1,h.2 ▸ ha⟩,← h.2] at hit
      exact ⟨some (address v base (par a),some true),by
        simpa only [measuredIndex,Vector.get_ofFn] using hit⟩
    · have hit := hd.right _ hp
      rw [ite_eq_left ⟨h.1,h.2 ▸ ha⟩,← h.2] at hit
      exact ⟨some (address v base (par a),some false),by
        simpa only [measuredIndex,Vector.get_ofFn] using hit⟩

theorem probes_lower (hW : 0 < W) (hf : TransferClosed F W) (base : Fin m)
    (cover : ∀ a, a ∈ F ↔ ∃ i, v.get i = a) (size : F.card = m) :
    m*(m+1) ≤ 2*probes v W := by
  have hd := buildIndex_spec hW hf v base cover
  let id := address v base
  have all : F.image id = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [Finset.card_image_of_injOn hd.inj,size,Fintype.card_fin])
  have hits (i : Fin m) : ∃ s, (meter v W s).1 = some i := by
    have hi : i ∈ F.image id := all.symm ▸ Finset.mem_univ i
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    exact covered_slot v hW hf base cover ha
  choose f hit using hits
  have inj : Function.Injective f := by
    intro i j e
    exact Option.some.inj (by rw [← hit i,e,hit])
  have sum : (∑ i : Fin m, (i.val+1)) ≤ probes v W := by
    have sub := Finset.sum_le_sum_of_subset (f := fun s ↦ (meter v W s).2)
      (Finset.subset_univ (Finset.univ.image f))
    rw [Finset.sum_image inj.injOn] at sub
    simp only [fun i ↦ meter_hit v (hit i)] at sub
    exact sub
  rw [Finset.sum_add_distrib,Fin.sum_univ_eq_sum_range (fun i ↦ i),
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at sum
  have eq := Finset.sum_range_id_mul_two m
  rw [Nat.mul_sub, mul_one] at eq
  have : m ≤ m*m := by simpa using Nat.mul_le_mul_left m (show 1 ≤ m from
    Nat.zero_lt_of_lt base.isLt)
  rw [mul_add,mul_one]
  omega

/-- Offline and online accounting for an unpadded raw array. The two
time currencies are deliberately kept distinct. -/
theorem offline_online (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W)
    (base : Fin m) (cover : ∀ a, a ∈ F ↔ ∃ i, v.get i = a) (size : F.card = m) :
    let D := buildIndex v base W
    let r := generate D N W
    let L := (shorthandSet F).card
    measuredIndex v base W = D ∧ Encodes D (address v base) F W ∧
    m*(m+1) ≤ 2*probes v W ∧ probes v W ≤ (3*m+1)*m ∧
    indexWords D = 3*m+1 ∧ peak D W r.ops (boot N m) = N+6 ∧
    r.out = concat F W ∧ r.ops + 5 = (5*N+12)*m+3*L ∧ r.ops ≤ 18*L := by
  have hd := buildIndex_spec hW hf v base cover
  obtain ⟨ram,_,_,eq,le,peak',words,_⟩ := indexed_correspondence hN hW hf hd
  rw [size] at eq
  exact ⟨erase_meter v base W,hd,probes_lower v hW hf base cover size,probes_upper v W,
    words,peak',ram.2.2.1,eq,le⟩

/-- A family of counterexamples to charging this particular converter to
the output with a uniform constant. Even counting row probes alone suffices.
The quantification over enumerations is nonvacuous. -/
theorem build_not_output_linear (hN : 3 ≤ N) (c : ℕ) :
    ∃ W, 0 < W ∧
      let F := allNecklaces N W
      (∃ v : Vector (Word N) F.card, ∀ a, a ∈ F ↔ ∃ i, v.get i = a) ∧
      ∀ v : Vector (Word N) F.card, (∀ a, a ∈ F ↔ ∃ i, v.get i = a) →
        c*(concat F W).length < probes v W := by
  obtain ⟨W,hW,large,_⟩ := no_uniform_index_bound hN (6*c)
  let F := allNecklaces N W
  have hf : TransferClosed F W := all_closed (by omega) hW
  let e : ↥F ≃ Fin F.card := Fintype.equivFinOfCardEq (by simp)
  refine ⟨W,hW,⟨Vector.ofFn fun i ↦ (e.symm i).val,?_⟩,?_⟩
  · intro a
    simp only [Vector.get_ofFn]
    exact ⟨fun ha ↦ ⟨e ⟨a,ha⟩,by simp⟩,by rintro ⟨i,rfl⟩; exact (e.symm i).property⟩
  intro v cover
  have pos := Finset.card_pos.mpr hf.1
  have low := probes_lower v hW hf ⟨0,pos⟩ cover rfl
  have high := (length_bounds hN hW hf).2
  change 6*c*N < 3*F.card+1 at large
  rw [mul_assoc] at large
  have lt : 2*(c*N) < F.card+1 := by omega
  have bound : 2*(c*(concat F W).length) < 2*probes v W := by
    calc
      _ ≤ 2*(c*(N*F.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ high)
      _ = F.card*(2*(c*N)) := by ring
      _ < F.card*(F.card+1) := Nat.mul_lt_mul_of_pos_left lt pos
      _ ≤ _ := low
  change c*(concat F W).length < probes v W
  omega

end

/-! ## Concrete raw input, without preprocessing

The three registers are the flat address, column and running equality
flag. A row is read to its end even after a mismatch. No data other than
the supplied coordinates are needed. The algorithm is intentionally a
linear search, so its time constant depends on the row count.
-/

namespace Raw

def flat (v : Vector (Word N) m) : Bank (m*N) :=
  Vector.ofFn fun k : Fin (m*N) ↦
    if h : k.val/N < m then sym (v.get ⟨_,h⟩) (k.val%N) else 0

def table (v : Vector (Word N) m) : Program 3 (m*N) 12 where
  data := flat v
  code := #v[.lit 0 0, .lit 1 0, .lit 2 1, .jumpDataEnd 0 11,
             .jumpEqualAt 0 1 6, .lit 2 0, .inc 0, .inc 1, .jumpWordLT 1 4,
             .jumpZero 2 1, .answer true, .answer false]

def bank (i j f : ℕ) : Store 3 0 := ⟨#v[i,j,f],#v[]⟩

variable {v : Vector (Word N) m} {j n i f B : ℕ} {b : Bool}

theorem flat_rd (v : Vector (Word N) m) (hi : i < m) (hj : j < N) :
    rd (flat v) (i*N+j) = sym (v.get ⟨i,hi⟩) j := by
  have lt : i*N+j < m*N := calc
    _ < (i+1)*N := by rw [add_mul,one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ hi
  have div : (i*N+j)/N = i := by
    rw [add_comm,Nat.add_mul_div_right _ _ (by omega : 0 < N),Nat.div_eq_of_lt hj,zero_add]
  have rem : (i*N+j)%N = j := by rw [add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj]
  simp [rd,flat,lt,div,rem,hi]

def Done (v : Vector (Word N) m) (W : ℕ) (a : Word N) (pc : ℕ)
    (u : Store 3 0) (b : Bool) (B : ℕ) :=
  ∃ z k, Call (table v) W (pack a) pc u b z k ∧ k ≤ B

theorem Done.prev {pc pc' D : ℕ} {u w : Store 3 0}
    (g : Done v W a pc' w b B)
    (h : dispatch (table v) W (pack a) pc u = .inr (pc',w)) (le : B+1 ≤ D) :
    Done v W a pc u b D := by
  obtain ⟨z,k,tr,hk⟩ := g
  exact ⟨z,k+1,.more h tr,by omega⟩

/-- Continue at label 9 with precisely the comparison of this row. -/
theorem row (hi : i < m) (n : ℕ) (len : j+n+1 = N)
    (flag : f ≠ 0 ↔ ∀ t < j, sym (v.get ⟨i,hi⟩) t = sym a t)
    (next : ∀ g, (g ≠ 0 ↔ v.get ⟨i,hi⟩ = a) →
      Done v W a 9 (bank ((i+1)*N) N g) b B) :
    Done v W a 4 (bank (i*N+j) j f) b (B+5*(n+1)) := by
  induction n generalizing j f with
  | _ =>
    let x := v.get ⟨i,hi⟩
    let g := if sym x j = sym a j then f else 0
    have fg : g ≠ 0 ↔ ∀ t < j+1, sym x t = sym a t := by
      rw [Nat.forall_lt_succ_right]
      change f ≠ 0 ↔ ∀ t < j, sym x t = sym a t at flag
      by_cases h : sym x j = sym a j <;> simp [g,h,flag]
    have finish : Done v W a (if j+1 < N then 4 else 9)
        (bank (i*N+j+1) (j+1) g) b (B+5*(N-j-1)) := by
      first
      | have e : j+1 = N := by omega
        rw [ite_eq_right (by omega),add_assoc,e,← show (i+1)*N = i*N+N by ring]
        rw [show N-j-1 = 0 by omega,mul_zero,add_zero]
        apply next
        rw [e] at fg
        refine fg.trans ⟨fun h ↦ ?_,fun h t _ ↦ by rw [show x = a from h]⟩
        funext t
        simpa [x] using h t.val t.isLt
      | rename_i n ih
        rw [ite_eq_left (by omega),add_assoc]
        rw [show N-j-1 = n+1 by omega]
        exact ih (by omega) fg
    have h8 : Done v W a 8 (bank (i*N+j+1) (j+1) g) b (B+5*(N-j-1)+1) :=
      finish.prev rfl (by omega)
    have h7 : Done v W a 7 (bank (i*N+j+1) j g) b (B+5*(N-j-1)+2) :=
      h8.prev rfl le_rfl
    have h6 : Done v W a 6 (bank (i*N+j) j g) b (B+5*(N-j-1)+3) :=
      h7.prev rfl le_rfl
    have jump : dispatch (table v) W (pack a) 4 (bank (i*N+j) j f) =
        .inr ((if sym x j = sym a j then 6 else 5),bank (i*N+j) j f) := by
      rw [← read_pack a j,show sym x j = _ from (flat_rd v hi (show j < N by omega)).symm]
      rfl
    by_cases e : sym x j = sym a j
    · rw [ite_eq_left e] at jump
      simp only [g,ite_eq_left e] at h6
      exact h6.prev jump (by omega)
    · rw [ite_eq_right e] at jump
      simp only [g,ite_eq_right e] at h6
      have h5 : Done v W a 5 (bank (i*N+j) j f) b (B+5*(N-j-1)+4) :=
        h6.prev rfl le_rfl
      exact h5.prev jump (by omega)

def Hit (v : Vector (Word N) m) (a : Word N) (i : ℕ) :=
  ∃ t : Fin m, i ≤ t.val ∧ v.get t = a

theorem rows (hN : 0 < N) (v : Vector (Word N) m) (a : Word N) (W n : ℕ)
    (len : i+n = m) (ans : b = true ↔ Hit v a i) :
    Done v W a 3 (bank (i*N) 0 1) b (2+n*(5*N+4)) := by
  induction n generalizing i with
  | zero =>
    have e : i = m := by omega
    subst i
    have no : ¬Hit v a m := by rintro ⟨t,ht,_⟩; omega
    have hb : b = false := Bool.eq_false_iff.mpr (mt ans.mp no)
    subst b
    have stop : Done v W a 11 (bank (m*N) 0 1) false 1 := ⟨_,_,.done rfl,le_rfl⟩
    have jump : dispatch (table v) W (pack a) 3 (bank (m*N) 0 1) =
        .inr (if m*N ≤ m*N then 11 else 4,bank (m*N) 0 1) := rfl
    rw [ite_eq_left le_rfl] at jump
    exact stop.prev jump (by omega)
  | succ n ih =>
    have hi : i < m := by omega
    let B := 2+n*(5*N+4)
    have next (g : ℕ) (flag : g ≠ 0 ↔ v.get ⟨i,hi⟩ = a) :
        Done v W a 9 (bank ((i+1)*N) N g) b (B+3) := by
      have jump : dispatch (table v) W (pack a) 9 (bank ((i+1)*N) N g) =
          .inr (if g = 0 then 1 else 10,bank ((i+1)*N) N g) := rfl
      by_cases h : g = 0
      · rw [ite_eq_left h] at jump
        have tail : b = true ↔ Hit v a (i+1) := by
          apply ans.trans
          constructor
          · rintro ⟨t,ht,e⟩
            refine ⟨t,?_,e⟩
            by_contra! bad
            have eq : (⟨i,hi⟩ : Fin m) = t := Fin.ext (by simp; omega)
            exact flag.mpr (eq ▸ e) h
          · rintro ⟨t,ht,e⟩
            exact ⟨t,by omega,e⟩
        have h3 := ih (by omega) tail
        have h2 : Done v W a 2 (bank ((i+1)*N) 0 g) b (B+1) := h3.prev rfl le_rfl
        have h1 : Done v W a 1 (bank ((i+1)*N) N g) b (B+2) := h2.prev rfl le_rfl
        exact h1.prev jump le_rfl
      · rw [ite_eq_right h] at jump
        have hb := ans.mpr ⟨⟨i,hi⟩,le_rfl,flag.mp h⟩
        subst b
        have stop : Done v W a 10 (bank ((i+1)*N) N g) true 1 := ⟨_,_,.done rfl,le_rfl⟩
        exact stop.prev jump (by omega)
    have row0 := row (j := 0) (f := 1) hi (N-1) (by omega) (by simp) next
    rw [Nat.sub_add_cancel hN,add_zero] at row0
    have jump : dispatch (table v) W (pack a) 3 (bank (i*N) 0 1) =
        .inr (if m*N ≤ i*N then 11 else 4,bank (i*N) 0 1) := rfl
    rw [ite_eq_right (not_le.mpr (Nat.mul_lt_mul_of_pos_right hi hN))] at jump
    exact row0.prev jump (by unfold B; rw [add_mul,one_mul]; omega)

theorem init (u : Store 3 0) (h : Done v W a 3 (bank 0 0 1) b B) :
    Done v W a 0 u b (B+3) := by
  let u1 : Store 3 0 := ⟨wr u.reg 0 0,u.work⟩
  let u2 : Store 3 0 := ⟨wr u1.reg 1 0,u.work⟩
  have clear : (⟨wr u2.reg 2 1,u.work⟩ : Store 3 0) = bank 0 0 1 := by
    have work : u.work = #v[] := by apply Vector.ext; intros; omega
    have reg : wr u2.reg 2 1 = #v[0,0,1] := by
      apply Vector.ext
      intro j hj
      simp only [u2,u1,wr,show 0 < 3 by decide,show 1 < 3 by decide,show 2 < 3 by decide,
        ↓reduceDIte,Vector.getElem_set]
      interval_cases j <;> rfl
    rw [reg,work]
    rfl
  have h2 : Done v W a 2 u2 b (B+1) := h.prev (by rw [← clear]; rfl) le_rfl
  have h1 : Done v W a 1 u1 b (B+2) := h2.prev rfl le_rfl
  exact h1.prev rfl le_rfl

theorem raw_member (hN : 0 < N) (v : Vector (Word N) m)
    (cover : ∀ a, a ∈ F ↔ ∃ i, v.get i = a) (W : ℕ) :
    RawMember (table v) F W 0 (5+m*(5*N+4)) := by
  intro a _ u
  have ans : decide (a ∈ F) = true ↔ Hit v a 0 := by simp [Hit,cover]
  have run := rows hN v a W m (i := 0) (by omega) ans
  rw [zero_mul] at run
  obtain ⟨z,k,h,hk⟩ := init u run
  exact ⟨_,z,k,h,by omega,by simp⟩

theorem raw_table_traversal (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W)
    (v : Vector (Word N) m) (cover : ∀ a, a ∈ F ↔ ∃ i, v.get i = a) :
    Space (table v) N 0 (N+7) (N+m*N+9) ∧
    ∀ u : Store 3 0, Streamed (table v) W (start N u) (concat F W)
      ((6*(2+7*m)+14)*(shorthandSet F).card) := by
  have hm := raw_member (by omega : 0 < N) v cover W
  have time : 5+m*(5*N+4) ≤ (2+7*m)*N := by
    have := Nat.mul_le_mul_left m (show 5*N+4 ≤ 7*N by omega)
    rw [mul_left_comm m 7] at this
    rw [add_mul,mul_assoc 7]
    omega
  obtain ⟨_,_,_,tr,sp,_⟩ := manuscript_ram hN hW hf hm.guarded time
    (s := 0) (by omega)
  rw [show N+3+0+4 = N+7 by omega,show N+3+0+m*N+6 = N+m*N+9 by omega] at sp
  exact ⟨sp,tr⟩

end Raw

/-! ## Uniformity and the full source corollary -/

/-- The same finite text, register count and two constants work across
all instances meeting the stated tester premise. The input sizes may vary.
Only the last implication uses a linear bound on the descriptor. -/
theorem rc_b2_main (code : Vector (Instr R) C) (t s : ℕ) :
    ∀ {N W S I : ℕ} {F : Finset (Word N)} (data : Bank I),
      3 ≤ N → 0 < W → TransferClosed F W →
      Member ⟨code,data⟩ F W S (t*N) → S ≤ s*N →
      let P : Program R I C := ⟨code,data⟩
      let L := (shorthandSet F).card
      Generation F W ∧ IsUniversalCycle (N-1) (shorthandSet F) (concat F W) ∧
      (∀ u : Store R S, Streamed P W (start N u) (concat F W) ((6*t+14)*L)) ∧
      Space P N S (N+R+S+4) (N+R+S+I+6) ∧
      N+R+S+4 ≤ (1+R+s+4)*N ∧
      ∀ i, I ≤ i*N → N+R+S+I+6 ≤ (1+R+s+i+6)*N := by
  intro N W S I F data hN hW hf hm hs
  obtain ⟨gen,hu,_,tr,sp,aux⟩ := manuscript_ram hN hW hf hm le_rfl hs
  refine ⟨gen,hu,tr,sp,aux,?_⟩
  intro i hi
  simp only [add_mul] at aux ⊢
  omega

theorem rc_b2_source {n t : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t) (hw : W < t) :
    let F := allNecklaces (n+1) W
    SourceConclusion n t W ∧ Space full (n+1) 0 ((n+1)+4) ((n+1)+6) ∧
    ∀ u : Store 0 0, Streamed full W (start (n+1) u) (concat F W)
      (if W = 0 then 1 else 20*(sourceSet n t W).card) := by
  obtain ⟨sp,tr,_⟩ := all_index_free (show 3 ≤ n+1 by omega) W
  rw [alphabet_eq n hw] at tr
  exact ⟨rc_cor_source hn ht hw,sp,tr⟩

end Proofs.ReverseColexMsr.RC_B2
