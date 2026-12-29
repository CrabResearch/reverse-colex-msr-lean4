import Proofs.ReverseColexMsr.RC_ASM_SuccessorChargeAndMain

/-!
# Reverse colex generation on an indexed word RAM

The input is a read-only binary transfer trie with back links, in arbitrary
node numbering. Its three arrays describe the family, with no labels,
periods, output or traversal order. As usual for an indexed input, building
the index from another representation is outside the traversal bound.
The writable store starts zeroed. Output goes to a write-only port.

The complexity measure below counts instructions of the machine defined
here. In particular a period is computed by indexed digit comparisons.
The other cost observable counts the full scans charged by the specification.
-/

namespace Proofs.ReverseColexMsr.RC_B1

open RC_A1 RC_ASM

variable {N W m : ℕ} {F : Finset (Word N)} {a : Word N}

/-! ## A one-pass period algorithm on necklaces -/

/-- Agreement of a prefix of length k with its translate, up to its end. -/
def Matches (a : Word N) (k p : ℕ) : Prop :=
  ∀ i, p + i < k → sym a i = sym a (p + i)

def Shortest (a : Word N) (k p : ℕ) : Prop :=
  0 < p ∧ p ≤ k ∧ Matches a k p ∧ ∀ q, 0 < q → Matches a k q → p ≤ q

theorem compare_shift (ha : IsNecklace a) {p i : ℕ} (hi : p+i < N)
    (h : ∀ t < i, sym a t = sym a (p+t)) : sym a i ≤ sym a (p+i) := by
  have e (t : Fin N) (ht : p+t.val < N) :
      rot p a t = sym a (p+t.val) := by rw [rot,Nat.mod_eq_of_lt ht]
  let s : Fin N := ⟨i,by omega⟩
  have le := ha.le_rot (by omega) p s (by
    intro t ht
    change t.val < i at ht
    rw [e _ (by omega),← sym_val a t]
    exact h _ ht)
  rw [e s hi,← sym_val a s] at le
  exact le

/-- On a mismatch at k, no longer shift q can survive either. Comparing
the common overlap at offset q-p would force the opposite inequality. -/
theorem extend_shortest (ha : IsNecklace a) {k p : ℕ} (hk : k < N)
    (hp : Shortest a k p) :
    Shortest a (k+1) (if sym a (k-p) = sym a k then p else k+1) := by
  obtain ⟨pos,le,agree,least⟩ := hp
  have prev (q : ℕ) (hq : 0 < q) (h : Matches a (k+1) q) : p ≤ q :=
    least q hq fun i hi ↦ h i (by omega)
  split
  · rename_i eq
    refine ⟨pos,by omega,?_,prev⟩
    intro i hi
    by_cases lt : p+i < k
    · exact agree i lt
    rw [show p+i = k by omega,show i = k-p by omega,eq]
  · rename_i ne
    refine ⟨by omega,le_rfl,fun i hi ↦ by omega,?_⟩
    intro q hq matchq
    have pq := prev q hq matchq
    by_contra! small
    have h₁ := compare_shift ha (p := p) (i := k-p) (by omega)
      (fun t ht ↦ agree t (by omega))
    have h₂ := compare_shift ha (p := q-p) (i := k-q) (by omega) (by
      intro t ht
      rw [matchq t (by omega),agree (q-p+t) (by omega),show p+(q-p+t) = q+t by omega])
    rw [show p+(k-p) = k by omega] at h₁
    rw [matchq (k-q) (by omega),show q+(k-q) = k by omega,
      show q-p+(k-q) = k-p by omega] at h₂
    exact ne (le_antisymm h₁ h₂)

/-- A border of a least rotation is cyclic. Compare the two complementary
rotations after cancelling the common prefix. -/
theorem cyclic_match (ha : IsNecklace a) {p : ℕ} (hp : p ≤ N)
    (h : Matches a N p) : rot p a = a := by
  by_cases hn : N = 0
  · rw [show p = 0 by omega,rot_zero]
  have eq (t : Fin N) (ht : p+t.val < N) : a t = rot p a t := by
    rw [rot,Nat.mod_eq_of_lt ht,← sym_val a t]
    exact h _ ht
  apply LexLE.antisymm _ (ha.le_rot (by omega) p)
  intro i hi
  by_cases lt : p+i.val < N
  · exact (eq i lt).ge
  let j := p+i.val-N
  have ej : N-p+j = i.val := by unfold j; omega
  have modulo (t : ℕ) (ht : t < p) : (p+(N-p+t))%N = t := by
    rw [show p+(N-p+t) = N+t by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  have le := compare_shift ha (p := N-p) (i := j) (by omega) (by
    intro t ht
    let u : Fin N := ⟨N-p+t,by omega⟩
    have he := hi u (show N-p+t < i.val by omega)
    rw [rot,show u.val = N-p+t from rfl,modulo _ (by omega),← sym_val a u] at he
    exact he)
  rw [ej,sym_val] at le
  rw [rot,show (p+i.val)%N = j by conv => lhs; rw [← ej]
                                  exact modulo _ (by omega)]
  exact le

theorem shortest_period (ha : IsNecklace a) {p : ℕ} (hp : Shortest a N p) :
    p = period a := by
  have hs := period_spec (show 0 < N from hp.1.trans_le hp.2.1) a
  refine le_antisymm (hp.2.2.2 _ hs.1 ?_)
    (hs.2.2 p hp.1 (cyclic_match ha hp.2.1 hp.2.2.1))
  intro i hi
  have e := congrFun hs.2.1 ⟨i,by omega⟩
  rw [rot,Nat.mod_eq_of_lt hi] at e
  exact (sym_mk a (by omega : i < N)).trans e.symm

/-! ## Indexed input -/

structure Index (m : ℕ) where
  root : Fin m
  left : Vector (Option (Fin m)) m
  right : Vector (Option (Fin m)) m
  parent : Vector (Option (Fin m)) m

open scoped Classical in
structure Encodes (D : Index m) (id : Word N → Fin m) (F : Finset (Word N)) (W : ℕ) :
    Prop where
  inj : Set.InjOn id (↑F)
  start : D.root = id (rootWord N W)
  left : ∀ a ∈ F, D.left.get (id a) =
    if HasLeft a ∧ leftChild a ∈ F then some (id (leftChild a)) else none
  right : ∀ a ∈ F, D.right.get (id a) =
    if HasRight a ∧ rightChild a ∈ F then some (id (rightChild a)) else none
  up : ∀ a ∈ F, D.parent.get (id a) =
    if a = rootWord N W then none else some (id (par a))

/-- An optional input converter for a plain array of members. It works
with any enumeration. Linear searches here are confined to preparation
of the read-only input, and do not occur in the instruction interpreter. -/
def leading (a : Word N) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let i := leading a k
    if i < k then i else if sym a k = 0 then k+1 else k

theorem leading_eq (hw : 0 < weight a) : leading a N = firstPos a := by
  have h (k : ℕ) : leading a k = min (firstPos a) k := by
    induction k with
    | zero => simp [leading]
    | succ k ih =>
      rw [leading,ih]
      rcases lt_trichotomy k (firstPos a) with lt|eq|gt
      · rw [first_zero a lt]; split_ifs <;> omega
      · subst k
        have := (first_positive hw).2
        split_ifs <;> omega
      · split_ifs <;> omega
  exact (h N).trans (min_eq_left (first_positive hw).1.le)

def locate (v : Vector (Word N) m) (a : Word N) : Option (Fin m) :=
  (List.finRange m).find? fun i ↦ decide (v.get i = a)

def address (v : Vector (Word N) m) (base : Fin m) (a : Word N) :=
  (locate v a).getD base

def buildIndex (v : Vector (Word N) m) (base : Fin m) (W : ℕ) : Index m where
  root := address v base (rootWord N W)
  left := Vector.ofFn fun i ↦
    let a := v.get i
    let j := leading a N
    if 0 < j then locate v (unshift a (j-1)) else none
  right := Vector.ofFn fun i ↦
    let a := v.get i
    let j := leading a N
    if j+1 < N ∧ 0 < sym a (j+1) then locate v (unshift a j) else none
  parent := Vector.ofFn fun i ↦
    let a := v.get i
    if a = rootWord N W then none else locate v (shift a (leading a N))

theorem buildIndex_spec (hW : 0 < W) (hf : TransferClosed F W)
    (v : Vector (Word N) m) (base : Fin m) (cover : ∀ a, a ∈ F ↔ ∃ i, v.get i = a) :
    Encodes (buildIndex v base W) (address v base) F W := by
  classical
  have hit (a : Word N) (ha : a ∈ F) :
      locate v a = some (address v base a) ∧ v.get (address v base a) = a := by
    unfold address
    cases he : locate v a with
    | none =>
      obtain ⟨i,hi⟩ := (cover a).mp ha
      exact False.elim ((List.find?_eq_none.mp he i (List.mem_finRange i)) (decide_eq_true hi))
    | some i =>
      have hi := List.find?_some (p := fun j : Fin m ↦ decide (v.get j = a))
        (l := List.finRange m) (a := i) he
      exact ⟨rfl,of_decide_eq_true hi⟩
  have lookup (a : Word N) :
      locate v a = if a ∈ F then some (address v base a) else none := by
    split
    · rename_i h; exact (hit _ h).1
    · rename_i h
      apply List.find?_eq_none.mpr
      intro i _ e
      exact h ((cover a).mpr ⟨i,of_decide_eq_true e⟩)
  refine ⟨?_,rfl,?_,?_,?_⟩
  · intro a ha c hc he
    exact (hit a ha).2.symm.trans ((congrArg v.get he).trans (hit c hc).2)
  · intro a ha
    simp only [buildIndex,Vector.get_ofFn,(hit a ha).2,leading_eq (hf.pos hW _ ha),
      HasLeft,leftChild,lookup]
    by_cases hp : 0 < firstPos a <;> by_cases hq : unshift a (firstPos a-1) ∈ F <;>
      simp [hp,hq]
  · intro a ha
    simp only [buildIndex,Vector.get_ofFn,(hit a ha).2,leading_eq (hf.pos hW _ ha),
      HasRight,rightChild,lookup]
    by_cases hp : firstPos a+1 < N ∧ 0 < sym a (firstPos a+1) <;>
      by_cases hq : unshift a (firstPos a) ∈ F <;> simp [hp,hq]
  · intro a ha
    simp only [buildIndex,Vector.get_ofFn,(hit a ha).2,leading_eq (hf.pos hW _ ha),par]
    by_cases h : a = rootWord N W
    · simp [h]
    · rw [ite_eq_right h,ite_eq_right h]
      exact (hit _ (hf.2.2 _ ha h)).1

/-- Only three link words per member and one root pointer are needed.
The numbering may be chosen independently of the traversal. -/
theorem indexed (hW : 0 < W) (hf : TransferClosed F W) :
    ∃ (D : Index F.card) (id : Word N → Fin F.card), Encodes D id F W := by
  classical
  let e : ↥F ≃ Fin F.card := Fintype.equivFinOfCardEq (by simp)
  let base := e ⟨rootWord N W,root_mem hW hf⟩
  let v := Vector.ofFn fun i ↦ (e.symm i).val
  refine ⟨_,_,buildIndex_spec hW hf v base ?_⟩
  intro a
  simp only [v,Vector.get_ofFn]
  constructor
  · intro ha
    exact ⟨e ⟨a,ha⟩,by simp⟩
  · rintro ⟨i,rfl⟩
    exact (e.symm i).property

/-! ## Instruction semantics

The finite control names the next instruction. Its payload gives the live
scratch registers at that label. The RAM supports indexed loads, comparing
with memory, unit changes in memory (setting the zero flag), conditional
register moves, and conditional jumps. An indexed operand can use a base
plus or minus a register or immediate displacement. Each nonhalt case of
`tick` executes one instruction. We count the PC throughout and a flag
as one scratch word whenever it is live. The two probe directions are
distinct labels. The length and weight are read-only input parameters.
-/

abbrev Bank (N : ℕ) := Vector ℕ N

def rd (v : Bank N) (i : ℕ) : ℕ := if h : i < N then v[i] else 0
def wr (v : Bank N) (i x : ℕ) : Bank N := if h : i < N then v.set i x else v

def inc (v : Bank N) (i : ℕ) := wr v i (rd v i + 1)
def dec (v : Bank N) (i : ℕ) := wr v i (rd v i - 1)

inductive PC (m : ℕ) where
  | initJ | initRoot | initDigit
  | first | initI (p : ℕ)
  | load (p i : ℕ) | cmp (p i x : ℕ) | bump (p i : ℕ) (z : Bool)
  | select (p i : ℕ) (z : Bool) | loop (p i : ℕ)
  | rewind (p : ℕ) | emit (p i : ℕ) | advance (p i : ℕ) | more (p i : ℕ)
  | probe (left : Bool) | test (left : Bool) (link : Option (Fin m))
  | move (left : Bool) (dest : Fin m) | offset (left : Bool)
  | plus | minus
  | up | check | restore | dropDigit | adjust (z : Bool) | resume (z : Bool)
  | halt

structure CPU (N m : ℕ) where
  v : Bank N
  j : ℕ
  node : Option (Fin m)
  pc : PC m

variable (D : Index m)

/-- Unused words in the zero-initialized workspace are zero or null. -/
def boot (N m : ℕ) : CPU N m := ⟨Vector.replicate N 0,0,none,.initJ⟩

/-- The optional symbol is a port event, never written back into RAM. -/
def tick (W : ℕ) (s : CPU N m) : CPU N m × Option ℕ :=
  let q := s.node.getD D.root
  match s.pc with
  | .initJ => ({s with j := N-1, pc := .initRoot},none)
  | .initRoot => ({s with node := some D.root, pc := .initDigit},none)
  | .initDigit => ({s with v := wr s.v s.j W, pc := .first},none)
  | .first => ({s with pc := .initI 1},none)
  | .initI p => ({s with pc := .load p 1},none)
  | .load p i => ({s with pc := .cmp p i (rd s.v (i-p))},none)
  | .cmp p i x => ({s with pc := .bump p i (x == rd s.v i)},none)
  | .bump p i z => ({s with pc := .select p (i+1) z},none)
  | .select p i z => ({s with pc := .loop (if z then p else i) i},none)
  | .loop p i => ({s with pc := if i < N then .load p i else .rewind p},none)
  | .rewind p => ({s with pc := .emit p 0},none)
  | .emit p i => ({s with pc := .advance p i},some (rd s.v i))
  | .advance p i => ({s with pc := .more p (i+1)},none)
  | .more p i => ({s with pc := if i < p then .emit p i else .probe true},none)
  | .probe l => ({s with pc := .test l ((if l then D.left else D.right).get q)},none)
  | .test l d => ({s with pc := match d with
      | some y => .move l y
      | none => if l then .probe false else .up},none)
  | .move l y => ({s with node := some y, pc := .offset l},none)
  | .offset l => ({s with j := s.j - l.toNat, pc := .plus},none)
  | .plus => ({s with v := inc s.v s.j, pc := .minus},none)
  | .minus => ({s with v := dec s.v (s.j+1), pc := .first},none)
  | .up => ({s with node := D.parent.get q, pc := .check},none)
  | .check => ({s with pc := if s.node.isSome then .restore else .halt},none)
  | .restore => ({s with v := inc s.v (s.j+1), pc := .dropDigit},none)
  | .dropDigit =>
    let x := rd s.v s.j - 1
    ({s with v := wr s.v s.j x, pc := .adjust (x == 0)},none)
  | .adjust z => ({s with j := s.j + z.toNat, pc := .resume z},none)
  | .resume z => ({s with pc := if z then .probe false else .up},none)
  | .halt => (s,none)

/-! ## Trace observations -/

/-- For the workspace count, reserve the program counter, pivot and node
register. At most three more words are live (e.g. p, i and the loaded digit).
The side of a probe is encoded in its instruction address. -/
def scratch : PC m → ℕ
  | .cmp .. | .bump .. | .select .. => 3
  | .load .. | .loop .. | .emit .. | .advance .. | .more .. => 2
  | .initI .. | .rewind .. | .test .. | .move .. | .adjust .. | .resume .. => 1
  | _ => 0

def live (s : CPU N m) := s.v.size + 3 + scratch s.pc

def peak (W : ℕ) : ℕ → CPU N m → ℕ
  | 0,s => live s
  | k+1,s => max (live s) (peak W k (tick D W s).1)

theorem live_le (s : CPU N m) : live s ≤ N+6 := by
  have h : scratch s.pc ≤ 3 := by cases s.pc <;> simp [scratch]
  simp only [live,Vector.size]
  omega

theorem peak_le (W k : ℕ) (s : CPU N m) : peak D W k s ≤ N+6 := by
  induction k generalizing s with
  | zero => exact live_le s
  | succ k ih => exact max_le (live_le s) (ih _)

def scanMark : PC m → ℕ
  | .first | .probe .. | .up => 1
  | _ => 0

def edgeMark : PC m → ℕ
  | .plus | .restore => 1
  | _ => 0

def cost : PC m → ℕ
  | .halt => 0
  | _ => 1

structure Report (N m : ℕ) where
  cpu : CPU N m
  out : List ℕ
  scans : ℕ
  edges : ℕ
  ops : ℕ

/-- Fuel bounds the observation horizon. The halted state stutters at
zero cost. The trace and all counters are external to the machine. -/
def execute (W : ℕ) : ℕ → CPU N m → Report N m
  | 0,s => ⟨s,[],0,0,0⟩
  | k+1,s =>
    let (t,o) := tick D W s
    let r := execute W k t
    ⟨r.cpu,o.toList ++ r.out,scanMark s.pc + r.scans,edgeMark s.pc + r.edges,cost s.pc + r.ops⟩

variable {D : Index m} {s t u : CPU N m} {l r : List ℕ} {k n b c e f : ℕ}

theorem execute_add (D : Index m) (W k n : ℕ) (s : CPU N m) :
    execute D W (k+n) s =
      let x := execute D W k s
      let y := execute D W n x.cpu
      ⟨y.cpu,x.out ++ y.out,x.scans+y.scans,x.edges+y.edges,x.ops+y.ops⟩ := by
  induction k generalizing s with
  | zero => simp [execute]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [execute,ih,List.append_assoc,add_assoc]

/-- All k instructions in a segment must be active. -/
def Segment (D : Index m) (W : ℕ) (s t : CPU N m) (l : List ℕ) (k b e : ℕ) :=
  execute D W k s = ⟨t,l,b,e,k⟩

theorem Segment.thenDo (h : Segment D W s t l k b e) (g : Segment D W t u r n c f) :
    Segment D W s u (l++r) (k+n) (b+c) (e+f) := by
  unfold Segment at *
  rw [execute_add,h]
  simp only [g]

/-! ## Simulating a phase -/

def pack (a : Word N) := Vector.ofFn a

@[simp] theorem read_pack (a : Word N) (i : ℕ) : rd (pack a) i = sym a i := by
  simp [rd,pack,sym]

theorem write_at (v : Bank N) (j x : ℕ) (i : Fin N) :
    (wr v j x)[i.val] = if i.val = j then x else v[i.val] := by
  unfold wr
  split
  · simp [Vector.getElem_set,eq_comm]
  · rw [ite_eq_right (by omega)]

theorem down_cells (a : Word N) (j : ℕ) (hj : j+1 < N) :
    dec (inc (pack a) j) (j+1) = pack (unshift a j) := by
  have next : rd (inc (pack a) j) (j+1) = sym a (j+1) := by
    rw [rd,dite_eq_left hj,inc,write_at _ _ _ ⟨j+1,hj⟩]
    simp [pack,sym_mk _ hj]
  unfold dec
  rw [next,inc,read_pack]
  apply Vector.ext
  intro i hi
  rw [write_at _ _ _ ⟨i,hi⟩,write_at _ _ _ ⟨i,hi⟩]
  simp only [pack,Vector.getElem_ofFn,unshift]
  rw [sym_mk _ hj,sym_mk _ (show j < N by omega)]
  split_ifs <;> first | rfl | omega | (subst i; rfl)

theorem up_cells (a : Word N) (j : ℕ) (hj : j+1 < N) :
    rd (inc (pack a) (j+1)) j = sym a j ∧
    dec (inc (pack a) (j+1)) j = pack (shift a j) := by
  have h : j < N := by omega
  have here : rd (inc (pack a) (j+1)) j = sym a j := by
    rw [rd,dite_eq_left h,inc,write_at _ _ _ ⟨j,h⟩]
    simp [pack,sym_mk _ h]
  refine ⟨here,?_⟩
  unfold dec
  rw [here,inc,read_pack]
  apply Vector.ext
  intro i hi
  rw [write_at _ _ _ ⟨i,hi⟩,write_at _ _ _ ⟨i,hi⟩]
  simp only [pack,Vector.getElem_ofFn,shift]
  rw [sym_mk _ hj,sym_mk _ (show j < N by omega)]
  split_ifs <;> first | rfl | omega | (subst i; rfl)

def frame (a : Word N) (j : ℕ) (q : Fin m) (pc : PC m) : CPU N m :=
  ⟨pack a,j,some q,pc⟩

theorem measure_loop (ha : IsNecklace a) (j : ℕ) (q : Fin m)
    (n i p : ℕ) (hi : i+n+1 = N) (hp : Shortest a i p) :
    Segment D W (frame a j q (.load p i)) (frame a j q (.rewind (period a)))
      [] (5*(n+1)) 0 0 := by
  induction n generalizing p i with
  | _ =>
    let d := if sym a (i-p) = sym a i then p else i+1
    have hd : Shortest a (i+1) d := extend_shortest ha (by omega) hp
    have one : Segment D W (frame a j q (.load p i))
        (frame a j q (if i+1 < N then .load d (i+1) else .rewind d)) [] 5 0 0 := by
      simp [Segment,execute,tick,frame,scanMark,edgeMark,cost,d]
    first
    | have en : i+1 = N := by omega
      rw [en] at hd
      rw [ite_eq_right (by omega),shortest_period ha hd] at one
      exact one
    | rename_i n ih
      rw [ite_eq_left (by omega)] at one
      have tr := one.thenDo (ih (i+1) d (by omega) hd)
      rwa [show 5*(n+1+1) = 5+5*(n+1) by omega]

theorem stream_loop (a : Word N) (j : ℕ) (q : Fin m) (n i : ℕ)
    (hi : i+n+1 = period a) :
    Segment D W (frame a j q (.emit (period a) i)) (frame a j q (.probe true))
      ((ap a).drop i) (3*(n+1)) 0 0 := by
  induction n generalizing i with
  | _ =>
    have one : Segment D W (frame a j q (.emit (period a) i))
        (frame a j q (if i+1 < period a then .emit (period a) (i+1) else .probe true))
        [sym a i] 3 0 0 := by
      simp [Segment,execute,tick,frame,scanMark,edgeMark,cost]
    have lt : i < (ap a).length := by rw [ap_length]; omega
    rw [List.drop_eq_getElem_cons lt,show (ap a)[i] = sym a i by simp [ap]]
    first
    | have en : i+1 = (ap a).length := by rw [ap_length]; omega
      rw [en,List.drop_length]
      rw [ite_eq_right (by omega)] at one
      exact one
    | rename_i n ih
      rw [ite_eq_left (by omega)] at one
      have tr := one.thenDo (ih (i+1) (by omega))
      rw [show 3*(n+1+1) = 3+3*(n+1) by omega]
      exact tr

def overhead (N : ℕ) := 5*(N-1)+3

theorem print_block (hN : 3 ≤ N) (ha : IsNecklace a) (j : ℕ) (q : Fin m) :
    Segment D W (frame a j q .first) (frame a j q (.probe true)) (ap a)
      (overhead N + 3*(ap a).length) 1 0 := by
  have start : Segment D W (frame a j q .first) (frame a j q (.load 1 1)) [] 2 1 0 := by
    simp [Segment,execute,tick,frame,scanMark,edgeMark,cost]
  have hp : Shortest a 1 1 := ⟨by decide,le_rfl,fun i hi ↦ by omega,fun _ h _ ↦ h⟩
  have go := measure_loop (D := D) (W := W) ha j q (N-2) 1 1 (by omega) hp
  have reset : Segment D W (frame a j q (.rewind (period a)))
      (frame a j q (.emit (period a) 0)) [] 1 0 0 := by
    simp [Segment,execute,tick,frame,scanMark,edgeMark,cost]
  have pos := (period_spec (show 0 < N by omega) a).1
  have send := stream_loop (D := D) (W := W) a j q (period a-1) 0 (by omega)
  have tr := ((start.thenDo go).thenDo reset).thenDo send
  simp only [List.nil_append,List.drop_zero] at tr
  rw [show overhead N + 3*(ap a).length = 2+5*(N-2+1)+1+3*(period a-1+1) by
    rw [ap_length,overhead]; omega]
  exact tr

/-! ## Transfer instructions -/

def link (D : Index m) (l : Bool) (q : Fin m) :=
  (if l then D.left else D.right).get q

theorem descend {q y : Fin m} {side : Bool} {j : ℕ}
    (hd : link D side q = some y) (hi : j-side.toNat+1 < N) :
    Segment D W (frame a j q (.probe side))
      (frame (unshift a (j-side.toNat)) (j-side.toNat) y .first) [] 6 1 1 := by
  unfold link at hd
  simp [Segment,execute,tick,frame,scanMark,edgeMark,cost,hd,down_cells _ _ hi]

theorem reject {q : Fin m} {side : Bool} {j : ℕ} (hd : link D side q = none) :
    Segment D W (frame a j q (.probe side))
      (frame a j q (if side then .probe false else .up)) [] 2 1 0 := by
  unfold link at hd
  simp [Segment,execute,tick,frame,scanMark,edgeMark,cost,hd]

def label : Phase → PC m
  | .first => .first
  | .leftDone => .probe false
  | .rightDone => .up

theorem ascend {q y : Fin m} (hw : 0 < weight a)
    (hi : firstPos a+1 < N) (hd : D.parent.get q = some y) :
    Segment D W (frame a (firstPos a) q .up)
      (frame (par a) (firstPos (par a)) y (label (returnPhase a))) [] 6 1 1 := by
  have hj := (first_positive hw).2
  have hc := up_cells a _ hi
  have read := hc.1
  unfold dec at hc
  rw [read] at hc
  have tr : Segment D W (frame a (firstPos a) q .up)
      (frame (par a) (firstPos a) y (.adjust (sym a (firstPos a)-1 == 0))) [] 4 1 1 := by
    simp [Segment,execute,tick,frame,scanMark,edgeMark,cost,hd,read,hc.2,par]
  have rest : Segment D W
      (frame (par a) (firstPos a) y (.adjust (sym a (firstPos a)-1 == 0)))
      (frame (par a) (firstPos (par a)) y (label (returnPhase a))) [] 2 0 0 := by
    by_cases h : sym a (firstPos a) = 1
    · have he : firstPos (par a) = firstPos a+1 := by
        apply first_spec
        · rw [par_next a hi]; omega
        intro i ht
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with lt|rfl
        · exact par_before a lt
        · rw [par_here a (by omega),h]
      simp [Segment,execute,tick,frame,scanMark,edgeMark,cost,h,he,returnPhase,label]
    · have hz : sym a (firstPos a)-1 ≠ 0 := by omega
      have he : firstPos (par a) = firstPos a :=
        first_spec (by rw [par_here a (by omega)]; omega) (fun _ h ↦ par_before a h)
      simp [Segment,execute,tick,frame,scanMark,edgeMark,cost,h,hz,he,returnPhase,label]
  exact tr.thenDo rest

noncomputable def encode (id : Word N → Fin m) (W : ℕ) : Option (State N) → CPU N m
  | none => ⟨pack (rootWord N W),firstPos (rootWord N W),none,.halt⟩
  | some (a,p) => frame a (firstPos a) (id a) (label p)

def Good (F : Finset (Word N)) : Option (State N) → Prop
  | none => True
  | some (a,_) => a ∈ F

def entry : Option (State N) → ℕ
  | some (_, .first) => 1
  | _ => 0

noncomputable def level (W : ℕ) : Option (State N) → ℕ
  | some (a,_) => potential a
  | none => potential (rootWord N W)

variable {id : Word N → Fin m}

/-- The potential difference cancels on a complete trace. This also
recovers the exact number of period computations from the edge count. -/
def Sim (D : Index m) (id : Word N → Fin m) (F : Finset (Word N)) (W : ℕ)
    (s t : Option (State N)) (l : List ℕ) (k e b : ℕ) : Prop :=
  Good F t ∧
  2*(b + entry t) + level W t = e + 2*entry s + level W s ∧
  Segment D W (encode id W s) (encode id W t) l
    (2*k + 4*e + overhead N*b + 3*l.length) (k+b) e

/-! ## Refinement -/

theorem sim_step (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W)
    (hd : Encodes D id F W) (x : State N) (hx : x.1 ∈ F) :
    let z := step F W x
    Sim D id F W (some x) z.1 z.2.1 1 z.2.2 (entry (some x)) := by
  classical
  obtain ⟨a,p⟩ := x
  change a ∈ F at hx
  have hw := hf.pos hW a hx
  have balance {d : Word N} (h : d ∈ F) (hc : Child a d) :
      potential a = potential d + 1 := by
    simpa only [hc.2] using potential_step (hf.pos hW _ h) hc.1
  cases p with
  | first =>
    have start := print_block (D := D) (W := W) hN (hf.2.1 a hx).2 (firstPos a) (id a)
    have hlink := hd.left a hx
    simp only [step,attempt]
    by_cases h : HasLeft a ∧ leftChild a ∈ F
    · rw [ite_eq_left h] at hlink ⊢
      have hc := left_spec hw h.1
      have hj : firstPos a - true.toNat = firstPos (leftChild a) := by
        simp only [Bool.toNat_true]; omega
      have tr := start.thenDo (descend (side := true) hlink (by rw [hj]; exact hc.2.1))
      change Segment _ _ _ (frame (leftChild a) (firstPos a-true.toNat) _ _) _ _ _ _ at tr
      rw [hj,List.append_nil] at tr
      refine ⟨h.2,?_,?_⟩
      · have := balance h.2 hc.2
        simp only [level,entry]; omega
      · simp only [encode,label,entry,mul_one]
        convert tr using 1
        omega
    · rw [ite_eq_right h] at hlink ⊢
      have tr := start.thenDo (reject (side := true) hlink)
      rw [List.append_nil] at tr
      refine ⟨hx,?_,?_⟩
      · simp [entry,level]
      · simp only [encode,label,entry,mul_one,mul_zero]
        convert tr using 1 <;> first | rfl | omega
  | leftDone =>
    have hlink := hd.right a hx
    simp only [step,attempt]
    by_cases h : HasRight a ∧ rightChild a ∈ F
    · rw [ite_eq_left h] at hlink ⊢
      have hc := right_spec h.1
      refine ⟨h.2,?_,?_⟩
      · have := balance h.2 hc.2
        simp only [level,entry]; omega
      · simp only [encode,label,entry,hc.1,mul_zero,add_zero,List.length_nil]
        exact descend (side := false) hlink h.1.1
    · rw [ite_eq_right h] at hlink ⊢
      exact ⟨hx,rfl,by
        simp only [encode,label,entry,mul_zero,add_zero,List.length_nil]
        exact reject (side := false) hlink⟩
  | rightDone =>
    have hlink := hd.up a hx
    simp only [step]
    by_cases h : a = rootWord N W
    · rw [ite_eq_left h] at hlink ⊢
      subst a
      refine ⟨trivial,rfl,?_⟩
      simp [Segment,encode,frame,label,entry,execute,tick,hlink,scanMark,edgeMark,cost]
    · rw [ite_eq_right h] at hlink ⊢
      have hj := first_lt_last hw (by rwa [(hf.2.1 _ hx).1])
      have hi : firstPos a+1 < N := by omega
      refine ⟨hf.2.2 _ hx h,?_,?_⟩
      · have := potential_step hw hi
        unfold returnPhase
        split <;> simp only [entry,level] <;> omega
      · simp only [encode,label,entry,mul_zero,add_zero,List.length_nil]
        exact ascend hw hi hlink

theorem Sim.seq {x y z : Option (State N)}
    (h : Sim D id F W x y l k e b) (g : Sim D id F W y z r n f c) :
    Sim D id F W x z (l++r) (k+n) (e+f) (b+c) := by
  obtain ⟨_,h₁,h₂⟩ := h
  obtain ⟨good,g₁,g₂⟩ := g
  refine ⟨good,by omega,?_⟩
  rw [List.length_append,mul_add (overhead N)]
  convert h₂.thenDo g₂ using 1 <;> omega

theorem scans_add (F : Finset (Word N)) (W k n : ℕ) (x : Option (State N)) :
    scans F W (k+n) x = scans F W k x + scans F W n (run F W k x).1 := by
  induction k generalizing x with
  | zero => simp [scans,run]
  | succ k ih =>
    rw [Nat.succ_add]
    cases x with
    | none => cases n <;> simp [scans,run]
    | some x => simp only [scans,run,ih,add_assoc]

theorem sim_run (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W)
    (hd : Encodes D id F W) {x y : Option (State N)}
    (h : Runs F W x y l k e) (hx : Good F x) :
    ∃ b, Sim D id F W x y l k e b ∧ scans F W k x = k+b := by
  induction h with
  | @one s t l e eq =>
    have ht := sim_step hN hW hf hd s (by cases s; exact hx)
    rw [eq] at ht
    refine ⟨entry (some s),ht,?_⟩
    obtain ⟨a,p⟩ := s
    cases p <;> simp [scans,entry]
  | seq left _ ih ig =>
    obtain ⟨b,hb,sb⟩ := ih hx
    obtain ⟨c,hc,sc⟩ := ig hb.1
    refine ⟨_,hb.seq hc,?_⟩
    rw [scans_add,left.result,sb]
    simp only [sc]
    omega

/-! ## Exact correspondence with the scan observable -/

theorem initialization (hN : 3 ≤ N) (hW : 0 < W) (hd : Encodes D id F W) :
    Segment D W (boot N m) (encode id W (some (rootWord N W,.first))) [] 3 0 0 := by
  have cells : wr (Vector.replicate N 0) (N-1) W = pack (rootWord N W) := by
    apply Vector.ext
    intro i hi
    rw [write_at _ _ _ ⟨i,hi⟩]
    simp [pack,rootWord,show i = N-1 ↔ i+1 = N by omega]
  simp [Segment,execute,tick,boot,encode,label,frame,scanMark,edgeMark,cost,cells,
    root_first (show 0 < N by omega) hW,hd.start]

/-- Three boot instructions, two instructions per phase, four more per
crossed edge, a period scan and rewind per entry, three per port write. -/
def instructions (N C L : ℕ) :=
  3 + (2*(3*C) + 4*(2*C-2) + overhead N*C + 3*L)

theorem full_trace (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W)
    (hd : Encodes D id F W) :
    let L := (concat F W).length
    let x : Option (State N) := some (rootWord N W,.first)
    scans F W (3*F.card) x = 4*F.card ∧
    Segment D W (boot N m) (encode id W none) (concat F W)
      (instructions N F.card L) (scans F W (3*F.card) x) (2*F.card-2) := by
  have pos := Finset.card_pos.mpr hf.1
  obtain ⟨b,⟨_,balance,tr⟩,scan⟩ :=
    sim_run hN hW hf hd (walk_trace hN hW hf) (root_mem hW hf)
  simp only [entry,level] at balance
  have eq : b = F.card := by omega
  subst b
  dsimp only
  rw [scan]
  refine ⟨by omega,?_⟩
  simpa only [List.nil_append,zero_add,instructions] using (initialization hN hW hd).thenDo tr

/-! ## Charging individual instructions

There are only two child slots per aperiodic member, and the root's
right slot is empty. In addition every periodic leaf emits at least one
symbol. These two refinements leave room to charge the port and boot too.
-/

theorem slots (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W) :
    F.card ≤ 2 * aperiodicCount F := by
  classical
  let r := rootWord N W
  let A := F.filter IsAperiodic
  have hr : r ∈ F := root_mem hW hf
  have hm : r ∈ A := Finset.mem_filter.mpr ⟨hr,(root_necklace (by omega) hW).2⟩
  have sub : F.erase r ⊆ A.image leftChild ∪ (A.erase r).image rightChild := by
    intro x hx
    obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
    have hp := lem_parent hW (⟨x,hf.2.1 _ hx⟩ : Necklaces N W) hne
    have hpa : par x ∈ A := Finset.mem_filter.mpr ⟨hf.2.2 _ hx hne,hp.2.2.2.1⟩
    rcases (par_eq_iff_compositions hW hp.2.1 (hf.2.1 _ hx).1).mp rfl with h|h
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,hpa,h.2.symm⟩)
    · have ne : par x ≠ r := by
        intro eq
        have := h.1.1
        rw [eq,show r = rootWord N W from rfl,root_first (by omega) hW] at this
        omega
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨_,Finset.mem_erase.mpr ⟨ne,hpa⟩,h.2.symm⟩)
  have bound : (F.erase r).card ≤ A.card + (A.erase r).card :=
    (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  rw [Finset.card_erase_of_mem hr,Finset.card_erase_of_mem hm] at bound
  have := Finset.card_pos.mpr ⟨_,hm⟩
  change F.card ≤ 2*A.card
  omega

theorem length_sum (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W) :
    (concat F W).length = ∑ a ∈ F, period a := by
  have dis : (↑F : Set (Word N)).PairwiseDisjoint orbit := by
    intro x hx y hy hne
    have h := hf.2.1 _ hx
    have g := hf.2.1 _ hy
    exact orbit_disjoint h.2 g.2 (h.1.trans g.1.symm) hne
  rw [(thm_family hN hW hf).1,shorthandSet,Finset.card_biUnion dis]
  exact Finset.sum_congr rfl fun a _ ↦ orbit_card (by omega) a

theorem length_bounds (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W) :
    (N+1)*F.card ≤ 2*(concat F W).length ∧ (concat F W).length ≤ N*F.card := by
  classical
  have lower : F.card + aperiodicCount F * (N-1) ≤ (concat F W).length := by
    rw [length_sum hN hW hf]
    calc
      _ = ∑ a ∈ F, (1 + if IsAperiodic a then N-1 else 0) := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter]
        simp [aperiodicCount]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro a _
        have := (period_spec (show 0 < N by omega) a).1
        unfold IsAperiodic
        split <;> omega
  constructor
  · calc
      _ = 2*F.card + (N-1)*F.card := by rw [← add_mul,show 2+(N-1) = N+1 by omega]
      _ ≤ 2*F.card + (N-1)*(2*aperiodicCount F) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (slots hN hW hf)) _
      _ = 2*(F.card + aperiodicCount F*(N-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ lower
  · rw [length_sum hN hW hf]
    calc
      _ ≤ ∑ _a ∈ F, N := Finset.sum_le_sum fun a _ ↦ period_le (by omega) a
      _ = _ := by simp [mul_comm]

theorem instruction_bound (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W) :
    let L := (concat F W).length
    instructions N F.card L + 5 = (5*N+12)*F.card + 3*L ∧
    instructions N F.card L ≤ 18*L := by
  dsimp only
  have pos := Finset.card_pos.mpr hf.1
  have eq : instructions N F.card (concat F W).length + 5 =
      (5*N+12)*F.card + 3*(concat F W).length := by
    unfold instructions overhead
    rw [show 5*(N-1)+3 = 5*N-2 by omega,Nat.sub_mul]
    have := Nat.mul_le_mul_right F.card (show 2 ≤ 5*N by omega)
    rw [add_mul (5*N) 12]
    omega
  refine ⟨eq,?_⟩
  have h := Nat.mul_le_mul_right F.card (show 2*(5*N+12) ≤ 15*(N+1) by omega)
  rw [mul_assoc,mul_assoc] at h
  have := (length_bounds hN hW hf).1
  omega

/-! ## End-to-end guarantees -/

theorem peak_boot (D : Index m) (N W k : ℕ) (hk : 6 ≤ k) :
    peak D W k (boot N m) = N+6 := by
  refine le_antisymm (peak_le D W k _) ?_
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm 6 n]
  change N+6 ≤ peak D W (n+1+1+1+1+1+1) (boot N m)
  iterate 6
    rw [peak]
    apply le_max_of_le_right
  cases n <;> simp [peak,live,scratch,tick,boot]

theorem stopped (D : Index m) (W n : ℕ) (s : CPU N m) (h : s.pc = .halt) :
    execute D W n s = ⟨s,[],0,0,0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [execute,tick,h,ih,scanMark,edgeMark,cost]

/-- The observation horizon depends only on the dimensions of the input. -/
def generate (D : Index m) (N W : ℕ) := execute D W (18*(N*m)) (boot N m)

theorem generated (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W)
    (hd : Encodes D id F W) :
    generate D N W = ⟨encode id W none,concat F W,4*F.card,2*F.card-2,
      instructions N F.card (concat F W).length⟩ := by
  have hm : F.card ≤ m := by
    have h := Finset.card_le_univ (F.image id)
    rw [Finset.card_image_of_injOn hd.inj,Fintype.card_fin] at h
    exact h
  have bound := (instruction_bound hN hW hf).2.trans
    (Nat.mul_le_mul_left 18 ((length_bounds hN hW hf).2.trans (Nat.mul_le_mul_left N hm)))
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le bound
  obtain ⟨hs,tr⟩ := full_trace hN hW hf hd
  unfold Segment at tr
  rw [generate,hn,execute_add,tr]
  simp only [stopped D W n (encode id W none) rfl,hs,List.append_nil,add_zero]

/-! ## Regression cases -/

def single : Index 1 := ⟨0,#v[none],#v[none],#v[none]⟩

/-- Node numbering 2,1,3,0 in visit order. Includes both child directions,
both return phases and the period-one leaf 111. -/
def four : Index 4 :=
  buildIndex (N := 3) #v[![1,1,1],![0,1,2],![0,0,3],![0,2,1]] 0 3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem single_test :
    let r := generate single 3 1
    r.out = [0,0,1] ∧ r.ops = 31 ∧ r.scans = 4 ∧ r.edges = 0 ∧
      peak single 1 r.ops (boot 3 1) = 9 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem four_test :
    let r := generate four 3 3
    r.out = [0,0,3,0,1,2,0,2,1,1] ∧ r.ops = 133 ∧ r.scans = 16 ∧ r.edges = 6 ∧
      peak four 3 r.ops (boot 3 4) = 9 := by
  decide +kernel

/-! ## Word capacity -/

/-- Maximum natural-valued payload. Link registers already have the
bounded type Option (Fin m), and control and flags use finite alphabets. -/
def payload : PC m → ℕ
  | .initI p | .rewind p => p
  | .cmp p i x => max (max p i) x
  | .load p i | .bump p i _ | .select p i _ | .loop p i
  | .emit p i | .advance p i | .more p i => max p i
  | _ => 0

def Fits (s : CPU N m) (B : ℕ) :=
  (∀ i, rd s.v i ≤ B) ∧ s.j ≤ B ∧ payload s.pc ≤ B

theorem write_bound {v : Bank N} {B j x : ℕ} (hv : ∀ i, rd v i ≤ B) (hx : x ≤ B+1) :
    ∀ i, rd (wr v j x) i ≤ B+1 := by
  intro i
  have h := hv i
  by_cases hi : i < N
  · rw [rd,dite_eq_left hi] at h ⊢
    rw [write_at _ _ _ ⟨i,hi⟩]
    split
    · exact hx
    · exact h.trans (Nat.le_succ _)
  · simp [rd,hi]

theorem tick_bound {B : ℕ} (hN : N ≤ B) (hW : W ≤ B) (h : Fits s B) :
    Fits (tick D W s).1 (B+1) := by
  obtain ⟨hv,hj,hp⟩ := h
  have same : ∀ i, rd s.v i ≤ B+1 := fun i ↦ (hv i).trans (Nat.le_succ B)
  have add (j : ℕ) : ∀ i, rd (inc s.v j) i ≤ B+1 :=
    write_bound hv (Nat.succ_le_succ (hv j))
  have sub (j : ℕ) : ∀ i, rd (dec s.v j) i ≤ B+1 :=
    write_bound hv (by have := hv j; omega)
  refine ⟨?_,?_,?_⟩
  · cases e : s.pc <;> simp only [tick,e] <;>
      first | exact same | exact add _ | exact sub _ | exact write_bound hv (by omega)
  · cases e : s.pc <;> simp only [tick,e] <;> try omega
    rename_i z
    cases z <;> simp <;> omega
  · cases e : s.pc <;> rw [e] at hp <;> simp only [payload] at hp <;> simp only [tick,e]
    case test l d => cases l <;> cases d <;> simp [payload]
    case load p i => exact max_le (hp.trans (Nat.le_succ _)) (same (i-p))
    all_goals
      try split_ifs
      all_goals simp only [payload]; omega

/-- A fixed word range polynomial in the input dimensions suffices, even
with no promise on the links. No word has to hold a whole necklace. -/
theorem word_bound (D : Index m) (N W k : ℕ) (hk : k ≤ 18*(N*m)) :
    Fits (execute D W k (boot N m)).cpu (N+W+18*(N*m)) := by
  have aux (n : ℕ) : Fits (execute D W n (boot N m)).cpu (N+W+n) := by
    induction n with
    | zero =>
      simp [execute,boot,Fits,payload,rd]
    | succ n ih =>
      rw [execute_add]
      simp only [execute,← add_assoc]
      exact tick_bound (by omega) (by omega) ih
  obtain ⟨h,j,p⟩ := aux k
  exact ⟨fun i ↦ by have := h i; omega,by omega,by omega⟩

/-! ## The complete machine theorem -/

/-- The abstract generation contract, the interpreter result, and the
two different cost observables on the same execution. -/
def RamGeneration (D : Index m) (F : Finset (Word N)) (W : ℕ) : Prop :=
  let x : Option (State N) := some (rootWord N W,.first)
  let r := generate D N W
  let L := (concat F W).length
  Generation F W ∧
  r.cpu.pc = .halt ∧ r.out = concat F W ∧ r.edges = 2*F.card-2 ∧
  run F W (3*F.card) x = (none,r.out,r.edges) ∧
  r.scans = scans F W (3*F.card) x ∧ r.scans = 4*F.card ∧ N*r.scans ≤ 18*L ∧
  r.ops + 5 = (5*N+12)*F.card + 3*L ∧ r.ops ≤ 18*L ∧
  peak D W r.ops (boot N m) = N+6 ∧
  (∀ k ≤ r.ops, Fits (execute D W k (boot N m)).cpu (N+W+18*(N*m))) ∧
  IsUniversalCycle (N-1) (shorthandSet F) r.out ∧
  ∀ x ∈ shorthandSet F, Follows r.out x (hF F W x)

theorem ram_generation (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W)
    (hd : Encodes D id F W) : RamGeneration D F W := by
  have hg := generation hN hW hf
  have costBound := instruction_bound hN hW hf
  have hs := (full_trace hN hW hf hd).1
  have pos := Finset.card_pos.mpr hf.1
  have hm := Finset.card_le_univ (F.image id)
  rw [Finset.card_image_of_injOn hd.inj,Fintype.card_fin] at hm
  unfold RamGeneration
  rw [generated hN hW hf hd]
  refine ⟨hg,rfl,rfl,rfl,hg.2.1,hs.symm,rfl,?_,costBound.1,costBound.2,
    peak_boot _ _ _ _ (by dsimp only [instructions]; omega),?_,thm_family hN hW hf,
    fun _ hx ↦ rc_prop_successor hN hW hf hx⟩
  · rw [← hs]
    exact hg.2.2.2
  · intro k hk
    exact word_bound D N W k (hk.trans (costBound.2.trans
      (Nat.mul_le_mul_left 18 ((length_bounds hN hW hf).2.trans (Nat.mul_le_mul_left N hm)))))

/-- Every transfer-closed family has a representation of exactly its
cardinality, with the entire traversal theorem and no oracle premise. -/
theorem rc_b1_main (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W) :
    ∃ (D : Index F.card) (id : Word N → Fin F.card),
      Encodes D id F W ∧ RamGeneration D F W := by
  obtain ⟨D,id,hd⟩ := indexed hW hf
  exact ⟨D,id,hd,ram_generation hN hW hf hd⟩

end Proofs.ReverseColexMsr.RC_B1
