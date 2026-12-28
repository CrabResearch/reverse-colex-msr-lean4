import Mathlib

/-!
# Fixed-weight transfer trees and reverse colex concatenation

All positions are zero-based. The cut in a cyclic word can be addressed from
either side, including when the context crosses the boundary several times.
-/

namespace Proofs.ReverseColexMsr.RC_A1

abbrev Word (N : ℕ) := Fin N → ℕ

variable {N W : ℕ}

def weight (a : Word N) := ∑ i, a i

def sym (a : Word N) (i : ℕ) : ℕ := if h : i < N then a ⟨i,h⟩ else 0

@[simp] theorem sym_val (a : Word N) (i : Fin N) : sym a i.val = a i :=
  dite_eq_left i.isLt

def rot (k : ℕ) (a : Word N) : Word N := fun i ↦ sym a ((k + i.val) % N)

@[simp] theorem rot_zero (a : Word N) : rot 0 a = a := by
  funext i
  simp [rot, Nat.mod_eq_of_lt i.isLt]

@[simp] theorem rot_size (a : Word N) : rot N a = a := by
  funext i
  simp [rot, Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]

theorem rot_add (k l : ℕ) (a : Word N) : rot (k+l) a = rot k (rot l a) := by
  funext i
  have hi := Nat.mod_lt (k+i.val) (Nat.zero_lt_of_lt i.isLt)
  change sym a ((k+l+i.val)%N) = sym (rot l a) ((k+i.val)%N)
  rw [show sym (rot l a) ((k+i.val)%N) = rot l a ⟨_,hi⟩ from dite_eq_left hi]
  change sym a ((k+l+i.val)%N) = sym a ((l+(k+i.val)%N)%N)
  rw [Nat.add_mod_mod, ← Nat.add_assoc, add_comm l k]

theorem rot_mod (k : ℕ) (a : Word N) : rot (k%N) a = rot k a := by
  funext i
  simp [rot, Nat.mod_add_mod]

def LexLE (a b : Word N) : Prop :=
  ∀ i : Fin N, (∀ t : Fin N, t < i → a t = b t) → a i ≤ b i

def IsNecklace (a : Word N) : Prop := ∀ k : Fin N, LexLE a (rot k.val a)

def Necklaces (N W : ℕ) := {a : Word N // weight a = W ∧ IsNecklace a}

def rootWord (N W : ℕ) : Word N := fun i ↦ if i.val + 1 = N then W else 0

def revColexLt (a b : Word N) : Prop :=
  ∃ i : Fin N, b i < a i ∧ ∀ t : Fin N, i < t → a t = b t

theorem revColexLt.irrefl (a : Word N) : ¬ revColexLt a a := by
  rintro ⟨i,h,_⟩
  exact (lt_irrefl _ h)

theorem revColexLt.trans {a b c : Word N} (h : revColexLt a b)
    (g : revColexLt b c) : revColexLt a c := by
  obtain ⟨i,hi,ei⟩ := h
  obtain ⟨j,hj,ej⟩ := g
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact ⟨j, by rwa [ei j lt], fun t ht ↦ (ei t (lt_trans lt ht)).trans (ej t ht)⟩
  · exact ⟨i, lt_trans hj hi, fun t ht ↦ (ei t ht).trans (ej t ht)⟩
  · exact ⟨i, by rwa [← ej i gt], fun t ht ↦ (ei t ht).trans (ej t (lt_trans gt ht))⟩

noncomputable section
open Classical

def firstPos (a : Word N) : ℕ :=
  if h : ∃ i, 0 < sym a i then Nat.find h else N

theorem first_spec {a : Word N} {j : ℕ} (hj : 0 < sym a j)
    (hz : ∀ i < j, sym a i = 0) : firstPos a = j := by
  have hex : ∃ i, 0 < sym a i := ⟨j,hj⟩
  rw [firstPos, dite_eq_left hex]
  exact le_antisymm (Nat.find_min' hex hj) (le_of_not_gt fun h ↦
    (Nat.ne_of_gt (Nat.find_spec hex)) (hz _ h))

theorem first_zero (a : Word N) {i : ℕ} (hi : i < firstPos a) : sym a i = 0 := by
  by_contra! h
  have hex : ∃ j, 0 < sym a j := ⟨i,Nat.pos_of_ne_zero h⟩
  rw [firstPos, dite_eq_left hex] at hi
  exact (Nat.find_min hex hi) (Nat.pos_of_ne_zero h)

theorem first_positive {a : Word N} (hw : 0 < weight a) :
    firstPos a < N ∧ 0 < sym a (firstPos a) := by
  have hex : ∃ j, 0 < sym a j := by
    by_contra! h
    have h0 : ∀ i, a i = 0 := fun i ↦ Nat.eq_zero_of_le_zero (by simpa using h i.val)
    simp [weight,h0] at hw
  rw [firstPos, dite_eq_left hex]
  refine ⟨?_, Nat.find_spec hex⟩
  by_contra! h
  have := Nat.find_spec hex
  exact this.ne' (dite_eq_right (not_lt.mpr h))

def shift (a : Word N) (j : ℕ) : Word N :=
  fun i ↦ if i.val = j then a i - 1 else if i.val = j+1 then a i + 1 else a i

def par (a : Word N) := shift a (firstPos a)

def unshift (a : Word N) (j : ℕ) : Word N :=
  fun i ↦ if i.val = j then a i + 1 else if i.val = j+1 then a i - 1 else a i

def leftChild (a : Word N) := unshift a (firstPos a - 1)
def rightChild (a : Word N) := unshift a (firstPos a)

def HasLeft (a : Word N) : Prop := 0 < firstPos a
def HasRight (a : Word N) : Prop :=
  firstPos a + 1 < N ∧ 0 < sym a (firstPos a + 1)

def TransferClosed (F : Finset (Word N)) (W : ℕ) : Prop :=
  F.Nonempty ∧ (∀ a ∈ F, weight a = W ∧ IsNecklace a) ∧
  ∀ a ∈ F, a ≠ rootWord N W → par a ∈ F

def period (a : Word N) : ℕ :=
  if h : ∃ d, 0 < d ∧ rot d a = a then Nat.find h else N

theorem period_spec (hN : 0 < N) (a : Word N) :
    0 < period a ∧ rot (period a) a = a ∧
    ∀ d, 0 < d → rot d a = a → period a ≤ d := by
  have h : ∃ d, 0 < d ∧ rot d a = a := ⟨N,hN,rot_size a⟩
  rw [period, dite_eq_left h]
  exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun d hd he ↦ Nat.find_min' h ⟨hd,he⟩⟩

theorem rot_period_mod (hN : 0 < N) (a : Word N) (k : ℕ) :
    rot (k % period a) a = rot k a := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hp := period_spec hN a
    by_cases hk : k < period a
    · rw [Nat.mod_eq_of_lt hk]
    rw [Nat.mod_eq_sub_mod (by omega : period a ≤ k), ih _ (by omega)]
    conv => rhs; rw [← Nat.sub_add_cancel (by omega : period a ≤ k), rot_add, hp.2.1]

theorem period_dvd (hN : 0 < N) (a : Word N) : period a ∣ N := by
  have hp := period_spec hN a
  apply Nat.dvd_of_mod_eq_zero
  by_contra! h
  exact (Nat.not_le.mpr (Nat.mod_lt N hp.1))
    (hp.2.2 _ (Nat.pos_of_ne_zero h) ((rot_period_mod hN a N).trans (rot_size a)))

theorem period_le (hN : 0 < N) (a : Word N) : period a ≤ N :=
  (period_spec hN a).2.2 N hN (rot_size a)

theorem period_isLeast (hN : 0 < N) (a : Word N) :
    IsLeast {d : ℕ | 0 < d ∧ d ∣ N ∧ rot d a = a} (period a) := by
  have h := period_spec hN a
  exact ⟨⟨h.1,period_dvd hN a,h.2.1⟩,fun d hd ↦ h.2.2 d hd.1 hd.2.2⟩

def IsAperiodic (a : Word N) := period a = N

def ap (a : Word N) : List ℕ := List.ofFn fun i : Fin (period a) ↦ sym a i.val

@[simp] theorem ap_length (a : Word N) : (ap a).length = period a := by simp [ap]

theorem sym_mk (a : Word N) {i : ℕ} (hi : i < N) : sym a i = a ⟨i,hi⟩ :=
  dite_eq_left hi

/-- Every cyclic zero run is at most as long as the initial run. When
the lengths tie, the symbol following it is at least the initial one. -/
theorem longest_initial_run {a : Word N} (hw : 0 < weight a) (ha : IsNecklace a)
    (k : Fin N) :
    firstPos (rot k.val a) ≤ firstPos a ∧
    (firstPos (rot k.val a) = firstPos a →
      sym a (firstPos a) ≤ sym (rot k.val a) (firstPos a)) := by
  have hf := first_positive hw
  have bound (h : firstPos a ≤ firstPos (rot k.val a)) :
      sym a (firstPos a) ≤ sym (rot k.val a) (firstPos a) := by
    have hpos : firstPos a < N := hf.1
    rw [sym_mk a hpos,sym_mk (rot k.val a) hpos]
    apply ha k
    intro t ht
    change t.val < firstPos a at ht
    rw [← sym_val a t,← sym_val (rot k.val a) t,first_zero a ht,
      first_zero _ (lt_of_lt_of_le ht h)]
  refine ⟨?_,fun e ↦ bound e.ge⟩
  by_contra! h
  have le := bound h.le
  rw [first_zero _ h] at le
  exact hf.2.not_ge le

theorem last_positive {a : Word N} (hw : 0 < weight a) (ha : IsNecklace a) :
    0 < sym a (N-1) := by
  have hf := first_positive hw
  let k : Fin N := ⟨N-1,by omega⟩
  have he : k.val = N-1 := rfl
  have zero (i : ℕ) (h : 0 < i) (hi : i ≤ firstPos a) :
      sym (rot k.val a) i = 0 := by
    rw [sym_mk _ (by omega),rot]
    change sym a ((k.val + i) % N) = 0
    rw [show k.val+i = N+(i-1) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
    exact first_zero a (by omega)
  by_contra! bad
  have allzero (i : ℕ) (hi : i ≤ firstPos a) : sym (rot k.val a) i = 0 := by
    rcases Nat.eq_zero_or_pos i with rfl|h
    · rw [sym_mk _ (by omega),rot]
      simpa [Nat.mod_eq_of_lt k.isLt, he, Nat.mod_eq_of_lt (show N-1 < N by omega)]
        using Nat.eq_zero_of_le_zero bad
    exact zero i h hi
  have h := ha k ⟨_,hf.1⟩ (by
    intro t ht
    change t.val < firstPos a at ht
    rw [← sym_val a t,← sym_val (rot k.val a) t,first_zero a ht,allzero _ ht.le])
  have eq := allzero (firstPos a) le_rfl
  rw [sym_mk _ hf.1] at eq
  rw [eq] at h
  exact hf.2.not_ge (by rwa [sym_mk _ hf.1])

theorem root_first (hN : 0 < N) (hW : 0 < W) :
    firstPos (rootWord N W) = N - 1 := by
  apply first_spec
  · rw [sym_mk _ (by omega)]
    simpa [rootWord, Nat.sub_add_cancel hN]
  · intro i hi
    rw [sym_mk _ (by omega)]
    simp [rootWord, show i+1 ≠ N by omega]

theorem root_weight (hN : 0 < N) : weight (rootWord N W) = W := by
  let z : Fin N := ⟨N-1,by omega⟩
  have eq (i : Fin N) : i.val + 1 = N ↔ i = z := by simp only [z,Fin.ext_iff]; omega
  simp [weight,rootWord,eq]

theorem first_lt_last {a : Word N} (hw : 0 < weight a)
    (hne : a ≠ rootWord N (weight a)) : firstPos a < N - 1 := by
  have hf := first_positive hw
  by_contra! h
  apply hne
  funext i
  unfold rootWord
  split
  · rename_i hi
    symm
    apply Finset.sum_eq_single i
    · intro t _ hti
      exact (sym_val a t).symm.trans (first_zero a (by omega))
    · simp
  · exact (sym_val a i).symm.trans (first_zero a (by omega))

theorem par_before (a : Word N) {i : ℕ} (hi : i < firstPos a) :
    sym (par a) i = 0 := by
  by_cases h : i < N
  · rw [sym_mk _ h]
    simpa [par,shift, show i ≠ firstPos a by omega, show i ≠ firstPos a + 1 by omega]
      using (sym_mk a h).symm.trans (first_zero a hi)
  · simp [sym,h]

theorem par_here (a : Word N) (h : firstPos a < N) :
    sym (par a) (firstPos a) = sym a (firstPos a) - 1 := by
  rw [sym_mk _ h,sym_mk _ h]
  simp [par,shift]

theorem par_next (a : Word N) (h : firstPos a + 1 < N) :
    sym (par a) (firstPos a + 1) = sym a (firstPos a + 1) + 1 := by
  rw [sym_mk _ h,sym_mk _ h]
  simp [par,shift]

def potential (a : Word N) := ∑ i, (i.val + 1) * a i

theorem charge_balance {a : Word N} (hw : 0 < weight a) (hj : firstPos a + 1 < N)
    (c : Fin N → ℕ) :
    (∑ i, c i * par a i) + c ⟨firstPos a, by omega⟩ =
      (∑ i, c i * a i) + c ⟨firstPos a+1,hj⟩ := by
  let j : Fin N := ⟨firstPos a, by omega⟩
  let k : Fin N := ⟨firstPos a+1,hj⟩
  have hp : 0 < a j := (sym_mk a j.isLt) ▸ (first_positive hw).2
  have e (i : Fin N) : c i * par a i + (if i = j then c i else 0) =
      c i * a i + (if i = k then c i else 0) := by
    by_cases h : i = j
    · subst i
      have hne : j ≠ k := by simp [j,k]
      simp [hne, par, shift, show j.val = firstPos a from rfl]
      rw [← Nat.mul_succ,show (a j - 1).succ = a j by omega]
    by_cases g : i = k
    · subst i
      simp [par,shift,h,k,Nat.mul_add]
    have h1 : i.val ≠ firstPos a := fun he ↦ h (Fin.ext he)
    have h2 : i.val ≠ firstPos a + 1 := fun he ↦ g (Fin.ext he)
    simp [par,shift,h,g,h1,h2]
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ e i)
  simpa [Finset.sum_add_distrib,j,k] using he

theorem par_weight {a : Word N} (hw : 0 < weight a) (hj : firstPos a + 1 < N) :
    weight (par a) = weight a := by
  simpa [weight] using charge_balance hw hj (fun _ ↦ 1)

theorem potential_step {a : Word N} (hw : 0 < weight a) (hj : firstPos a + 1 < N) :
    potential (par a) = potential a + 1 := by
  have h := charge_balance hw hj (fun i ↦ i.val + 1)
  change potential (par a) + (firstPos a + 1) = potential a + (firstPos a + 1 + 1) at h
  omega

theorem potential_bounds (a : Word N) :
    weight a ≤ potential a ∧ potential a ≤ N * weight a := by
  unfold weight potential
  rw [Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_left _ (by omega)
  · exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ i.isLt

/-- There is a strict improvement in the initial zeros or at the old
first positive coordinate, for every nonidentity cyclic start. -/
theorem par_witness {a : Word N} (hw : 0 < weight a) (ha : IsNecklace a)
    (hj : firstPos a + 1 < N) (k : Fin N) (hk : 0 < k.val) :
    ∃ i : Fin N, i.val ≤ firstPos a ∧ par a i < rot k.val (par a) i := by
  have hf := first_positive hw
  let j := firstPos a
  have hj' : j + 1 < N := hj
  have hf' : 0 < sym a j := hf.2
  have eh : sym (par a) j = sym a j - 1 := par_here a hf.1
  have en : 0 < sym (par a) (j+1) := by rw [par_next _ hj]; omega
  by_cases hs : k.val ≤ j+1
  · by_cases h : k.val = 1 ∧ 1 < sym a j
    · by_cases hz : j = 0
      · let t : Fin N := ⟨0,by omega⟩
        have hl := ha k t (fun u hu ↦ by have : u.val < 0 := hu; omega)
        have ee : (k.val+t.val)%N = j+1 := by
          rw [show t.val = 0 from rfl,add_zero,Nat.mod_eq_of_lt k.isLt]; omega
        rw [← sym_val a t,rot,ee,show t.val = j from hz.symm] at hl
        refine ⟨t,hz.symm.le,?_⟩
        rw [← sym_val (par a) t,rot,ee,show t.val = j from hz.symm,eh,par_next a hj]
        unfold j at *
        omega
      let i : Fin N := ⟨j-1, by omega⟩
      have hi : i.val < j := by simp only [i]; omega
      refine ⟨i,hi.le,?_⟩
      rw [← sym_val (par a) i,par_before _ hi,rot,
        show k.val+i.val = j by simp only [i]; omega, Nat.mod_eq_of_lt (by omega), eh]
      omega
    let i : Fin N := ⟨j+1-k.val,by omega⟩
    have hi : i.val ≤ j := by simp only [i]; omega
    refine ⟨i,hi,?_⟩
    rw [← sym_val (par a) i,rot,show k.val+i.val = j+1 by simp only [i]; omega,
      Nat.mod_eq_of_lt hj']
    rcases hi.eq_or_lt with e|l
    · have : k.val = 1 := by simp only [i] at e; omega
      rw [e,eh]
      omega
    · rwa [par_before _ l]
  have same (i : Fin N) (hi : i.val ≤ j) : rot k.val (par a) i = rot k.val a i := by
    have hm := Nat.mod_lt (k.val+i.val) (Nat.zero_lt_of_lt k.isLt)
    have ho : (k.val+i.val)%N < j ∨ j+1 < (k.val+i.val)%N := by
      by_cases h : k.val + i.val < N
      · rw [Nat.mod_eq_of_lt h]; omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    unfold rot
    rw [sym_mk _ hm, sym_mk _ hm]
    simp only [par, shift]
    split_ifs <;> first | rfl | omega
  by_contra! bad
  let s : Fin N := ⟨j,by omega⟩
  have hl := ha k s (by
    intro t ht
    have tl : t.val < j := ht
    have e := bad t tl.le
    rw [same t tl.le, ← sym_val (par a) t,par_before _ tl] at e
    rw [← sym_val a t, first_zero a tl]
    omega)
  have e := bad s (le_refl _)
  rw [same s le_rfl,← sym_val (par a) s] at e
  rw [← sym_val a s] at hl
  change rot k.val a s ≤ sym (par a) j at e
  change sym a j ≤ rot k.val a s at hl
  omega

theorem strict_start {a : Word N} (hN : 0 < N)
    (h : ∀ k : Fin N, 0 < k.val → LexLE a (rot k.val a) ∧ rot k.val a ≠ a) :
    IsNecklace a ∧ IsAperiodic a := by
  constructor
  · intro k
    by_cases hk : 0 < k.val
    · exact (h k hk).1
    rw [show k.val = 0 by omega,rot_zero]
    exact fun _ _ ↦ le_rfl
  · apply le_antisymm (period_le hN a)
    by_contra! lt
    have hp := period_spec hN a
    exact (h ⟨_,lt⟩ hp.1).2 hp.2.1

theorem par_necklace {a : Word N} (hw : 0 < weight a) (ha : IsNecklace a)
    (hj : firstPos a + 1 < N) : IsNecklace (par a) ∧ IsAperiodic (par a) := by
  apply strict_start (by omega)
  intro k hk
  obtain ⟨i,hi,he⟩ := par_witness hw ha hj k hk
  constructor
  · intro t ht
    rcases lt_trichotomy t i with l|rfl|g
    · rw [← sym_val (par a) t,par_before a (by omega)]
      exact Nat.zero_le _
    · exact he.le
    · exact False.elim (he.ne (ht i g))
  · intro eq
    rw [eq] at he
    exact lt_irrefl _ he

theorem root_necklace (hN : 0 < N) (hW : 0 < W) :
    IsNecklace (rootWord N W) ∧ IsAperiodic (rootWord N W) := by
  apply strict_start hN
  intro k hk
  let i : Fin N := ⟨N-1-k.val,by omega⟩
  have ei : i.val + 1 < N := by simp only [i]; omega
  have el : rootWord N W i < rot k.val (rootWord N W) i := by
    rw [rot,show k.val+i.val = N-1 by simp only [i]; omega,
      Nat.mod_eq_of_lt (by omega),sym_mk _ (by omega)]
    simp [rootWord,ei.ne,Nat.sub_add_cancel hN,hW]
  constructor
  · intro t ht
    by_cases h : i < t
    · exact False.elim (el.ne (ht i h))
    simp [rootWord,show t.val+1 ≠ N by omega]
  · intro e
    rw [e] at el
    exact lt_irrefl _ el

theorem reaches_root {a : Word N} (hw : 0 < weight a) :
    ∃ k ≤ (N-1) * weight a, par^[k] a = rootWord N (weight a) := by
  suffices aux : ∀ m : ℕ, ∀ b : Word N, 0 < weight b →
      N * weight b - potential b ≤ m →
      ∃ k ≤ m, par^[k] b = rootWord N (weight b) by
    apply aux _ a hw
    rw [Nat.sub_mul,one_mul]
    have := potential_bounds a
    omega
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro b hb hm
    by_cases e : b = rootWord N (weight b)
    · exact ⟨0,Nat.zero_le _,e⟩
    have hj := first_lt_last hb e
    have hj' : firstPos b + 1 < N := by omega
    have ew := par_weight hb hj'
    have ep := potential_step hb hj'
    have eb := (potential_bounds (par b)).2
    rw [ew] at eb
    obtain ⟨k,hk,he⟩ := ih (m-1) (by omega) (par b) (by omega) (by rw [ew]; omega)
    rw [ew] at he
    exact ⟨k+1,by omega, by rw [Function.iterate_succ_apply,he]⟩

theorem lem_parent (hW : 0 < W) (a : Necklaces N W) (hne : a.val ≠ rootWord N W) :
    firstPos a.val < N - 1 ∧ weight (par a.val) = W ∧ IsNecklace (par a.val) ∧
    IsAperiodic (par a.val) ∧ ∃ k ≤ (N-1)*W, par^[k] a.val = rootWord N W := by
  obtain ⟨ew,ha⟩ := a.property
  have hw : 0 < weight a.val := by omega
  have hj := first_lt_last hw (by rwa [ew])
  have hn := par_necklace hw ha (by omega)
  exact ⟨hj,(par_weight hw (by omega)).trans ew,hn.1,hn.2,by simpa [ew] using reaches_root hw⟩

theorem induction_from_root {F : Finset (Word N)} (hW : 0 < W) (hf : TransferClosed F W)
    {P : Word N → Prop} (base : ∀ a ∈ F, a = rootWord N W → P a)
    (step : ∀ a ∈ F, a ≠ rootWord N W → P (par a) → P a) (a : Word N) (ha : a ∈ F) :
    P a := by
  have e := (hf.2.1 a ha).1
  obtain ⟨k,hbound,hk⟩ := reaches_root (show 0 < weight a by omega)
  rw [e] at hk
  clear e hbound
  induction k generalizing a with
  | zero => exact base a ha hk
  | succ k ih =>
    by_cases h : a = rootWord N W
    · exact base a ha h
    rw [Function.iterate_succ_apply] at hk
    exact step a ha h (ih _ (hf.2.2 a ha h) hk)

theorem root_mem {F : Finset (Word N)} (hW : 0 < W) (hf : TransferClosed F W) :
    rootWord N W ∈ F := by
  obtain ⟨a,ha⟩ := hf.1
  exact induction_from_root hW hf (P := fun _ ↦ rootWord N W ∈ F)
    (fun b hb e ↦ e ▸ hb) (fun _ _ _ h ↦ h) a ha

theorem periodic_leaf {a b : Word N} (hw : 0 < weight b) (hb : IsNecklace b)
    (hne : b ≠ rootWord N (weight b)) (hp : ¬ IsAperiodic a) : par b ≠ a := by
  rintro rfl
  have := first_lt_last hw hne
  exact hp (par_necklace hw hb (by omega)).2

/-! ## Inverting a transfer -/

def Child (a b : Word N) : Prop := firstPos b + 1 < N ∧ par b = a

theorem unshift_par {b : Word N} (hw : 0 < weight b) :
    unshift (par b) (firstPos b) = b := by
  funext i
  by_cases h : i.val = firstPos b
  · have hi := (first_positive hw).2
    rw [← h,sym_val] at hi
    simp [unshift,par,shift,h,Nat.sub_add_cancel hi]
  · simp [unshift,par,shift,h]
    split <;> simp

theorem par_first {b : Word N} (hj : firstPos b + 1 < N) :
    firstPos (par b) = firstPos b + 1 ∨ firstPos (par b) = firstPos b := by
  by_cases h : sym (par b) (firstPos b) = 0
  · left
    apply first_spec
    · rw [par_next b hj]; omega
    · intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl
      · exact par_before b l
      · exact h
  · exact Or.inr (first_spec (Nat.pos_of_ne_zero h) (fun _ hi ↦ par_before b hi))

theorem inverse_move {a : Word N} {j : ℕ} (hj : j+1 < N) (h0 : j ≤ firstPos a)
    (hp : 0 < sym a (j+1)) :
    firstPos (unshift a j) = j ∧ Child a (unshift a j) := by
  have hf : firstPos (unshift a j) = j := by
    apply first_spec
    · rw [sym_mk _ (by omega)]
      simp [unshift]
    intro i hi
    rw [sym_mk _ (by omega)]
    simp only [unshift,show i ≠ j by omega,show i ≠ j+1 by omega,↓reduceIte]
    exact (sym_mk a (by omega : i < N)).symm.trans (first_zero a (by omega))
  refine ⟨hf,?_⟩
  rw [Child,par,hf]
  refine ⟨hj,?_⟩
  funext i
  by_cases h : i.val = j + 1
  · rw [← h,sym_val] at hp
    simp [shift,unshift,h,Nat.sub_add_cancel hp]
  · simp [shift,unshift,h]
    split <;> simp

theorem left_spec {a : Word N} (hw : 0 < weight a) (h : HasLeft a) :
    firstPos (leftChild a) + 1 = firstPos a ∧ Child a (leftChild a) := by
  have hf := first_positive hw
  unfold HasLeft at h
  have e : firstPos a - 1 + 1 = firstPos a := by omega
  have hs := inverse_move (a := a) (j := firstPos a - 1) (by omega) (by omega) (by rw [e]; exact hf.2)
  exact ⟨congrArg (· + 1) hs.1 |>.trans e,hs.2⟩

theorem right_spec {a : Word N} (h : HasRight a) :
    firstPos (rightChild a) = firstPos a ∧ Child a (rightChild a) :=
  inverse_move h.1 le_rfl h.2

theorem children_iff {a b : Word N} (ha : 0 < weight a) (hb : 0 < weight b) :
    Child a b ↔ (HasLeft a ∧ b = leftChild a) ∨ (HasRight a ∧ b = rightChild a) := by
  constructor
  · rintro ⟨hj,rfl⟩
    rcases par_first hj with l|r
    · left
      exact ⟨by unfold HasLeft; omega,by rw [leftChild,l,Nat.add_sub_cancel,unshift_par hb]⟩
    · right
      exact ⟨by unfold HasRight; rw [r,par_next b hj]; exact ⟨hj,by omega⟩,
        by rw [rightChild,r,unshift_par hb]⟩
  · rintro (⟨h,rfl⟩|⟨h,rfl⟩)
    · exact (left_spec ha h).2
    · exact (right_spec h).2

theorem par_eq_iff {a b : Word N} (ha : 0 < weight a) (hb : 0 < weight b)
    (hne : b ≠ rootWord N (weight b)) :
    par b = a ↔ (HasLeft a ∧ b = leftChild a) ∨ (HasRight a ∧ b = rightChild a) := by
  have := first_lt_last hb hne
  rw [← children_iff ha hb,Child,and_iff_right (by omega)]

/-- At fixed positive weight even the total function par cannot send
the root to a composition of that weight. Thus no guard on b is needed. -/
theorem par_eq_iff_compositions {a b : Word N} (hW : 0 < W)
    (ha : weight a = W) (hb : weight b = W) :
    par b = a ↔ (HasLeft a ∧ b = leftChild a) ∨ (HasRight a ∧ b = rightChild a) := by
  have hw : 0 < weight b := by omega
  have ha' : 0 < weight a := by omega
  by_cases hn : b ≠ rootWord N (weight b)
  · exact par_eq_iff ha' hw hn
  rw [← children_iff ha' hw,Child]
  have hN : 0 < N := Nat.zero_lt_of_lt (first_positive hw).1
  have e : b = rootWord N W := by rw [← hb]; exact not_ne_iff.mp hn
  have hroot : par (rootWord N W) = rootWord N (W-1) := by
    funext i
    rw [par,root_first hN hW]
    unfold shift rootWord
    split_ifs <;> first | rfl | omega
  have hne : par b ≠ a := by
    intro he
    rw [← he,e,hroot,root_weight hN] at ha
    omega
  simp [hne]

theorem Child.order {a b : Word N} (h : Child a b) : revColexLt a b := by
  rcases h with ⟨hj,rfl⟩
  refine ⟨⟨_,hj⟩,by simp [par,shift],?_⟩
  intro t ht
  change firstPos b + 1 < t.val at ht
  simp [par,shift,show t.val ≠ firstPos b by omega,ht.ne']

/-- The only coordinate strictly to the right of the first positive
position that can still change is the next one, and it can only fall. -/
def Below (a x : Word N) : Prop :=
  (revColexLt a x ∨ a = x) ∧
    (∀ i : Fin N, firstPos a < i.val → x i ≤ a i) ∧
    ∀ i : Fin N, firstPos a + 1 < i.val → x i = a i

theorem Below.refl (a : Word N) : Below a a :=
  ⟨Or.inr rfl,fun _ _ ↦ le_rfl, fun _ _ ↦ rfl⟩

theorem Below.step {a b x : Word N} (h : Child a b) (hf : firstPos b ≤ firstPos a)
    (hx : Below b x) : Below a x ∧ revColexLt a x := by
  have lt : revColexLt a x := hx.1.elim (revColexLt.trans h.order) (fun e ↦ e ▸ h.order)
  refine ⟨⟨Or.inl lt,?_,?_⟩,lt⟩
  · intro i hi
    apply le_trans (hx.2.1 i (by omega))
    rw [← h.2]
    simp [par,shift,show i.val ≠ firstPos b by omega]
    split <;> omega
  · intro i hi
    rw [hx.2.2 i (by omega),← h.2]
    simp [par,shift,show i.val ≠ firstPos b by omega,show i.val ≠ firstPos b+1 by omega]

theorem left_before_right {a x y : Word N} (hw : 0 < weight a)
    (hl : HasLeft a) (hr : HasRight a) (hx : Below (leftChild a) x)
    (hy : Below (rightChild a) y) : revColexLt x y := by
  have el := (left_spec hw hl).1
  have er := (right_spec hr).1
  let i : Fin N := ⟨_,hr.1⟩
  have ei : i.val = firstPos a + 1 := rfl
  have hp : 0 < a i := (sym_mk a i.isLt) ▸ hr.2
  unfold HasLeft at hl
  refine ⟨i,?_,?_⟩
  · apply lt_of_le_of_lt (hy.2.1 i (by omega))
    rw [hx.2.2 i (by omega)]
    simp [leftChild,rightChild,unshift,ei,show firstPos a + 1 ≠ firstPos a - 1 by omega,
      show firstPos a ≠ firstPos a - 1 by omega]
    exact hp
  · intro t ht
    rw [hx.2.2 t (by omega),hy.2.2 t (by omega)]
    unfold leftChild rightChild unshift
    split_ifs <;> first | rfl | omega

/-! ## Pruned preorder -/

def walk (F : Finset (Word N)) : ℕ → Word N → List (Word N)
  | 0, _ => []
  | k+1, a => if a ∈ F then
      a :: ((if HasLeft a then walk F k (leftChild a) else []) ++
            (if HasRight a then walk F k (rightChild a) else []))
    else []

def preorder (F : Finset (Word N)) (a : Word N) := walk F (potential a + 1) a

inductive Grows (F : Finset (Word N)) : Word N → List (Word N) → Prop
  | empty (a) : Grows F a []
  | node {a l r} : a ∈ F → (l ≠ [] → HasLeft a) → (r ≠ [] → HasRight a) →
      Grows F (leftChild a) l → Grows F (rightChild a) r → Grows F a (a :: (l ++ r))

variable {F : Finset (Word N)} {a b : Word N} {xs : List (Word N)}

theorem walk_grows (F : Finset (Word N)) (k : ℕ) (a : Word N) : Grows F a (walk F k a) := by
  induction k generalizing a with
  | zero => exact .empty a
  | succ k ih =>
    rw [walk]
    split
    · rename_i ha
      refine .node ha ?_ ?_ ?_ ?_
      · split <;> simp_all
      · split <;> simp_all
      · split
        · exact ih _
        · exact .empty _
      · split
        · exact ih _
        · exact .empty _
    · exact .empty _

theorem Grows.head (g : Grows F a xs) (h : xs ≠ []) : a ∈ F ∧ a ∈ xs := by
  cases g with
  | empty => contradiction
  | node ha _ _ _ _ => exact ⟨ha,by simp⟩

theorem Grows.sorted (g : Grows F a xs) (pos : ∀ x ∈ F, 0 < weight x) :
    xs.Pairwise revColexLt ∧ ∀ x ∈ xs, x ∈ F ∧ Below a x := by
  induction g with
  | empty => simp
  | @node a l r ha hl hr _ _ il ir =>
    have hw := pos a ha
    have dl (x) (hx : x ∈ l) : Below a x ∧ revColexLt a x := by
      have h := left_spec hw (hl (List.ne_nil_of_mem hx))
      exact Below.step h.2 (by omega) (il.2 _ hx).2
    have dr (x) (hx : x ∈ r) : Below a x ∧ revColexLt a x := by
      have h := right_spec (hr (List.ne_nil_of_mem hx))
      exact Below.step h.2 h.1.le (ir.2 _ hx).2
    constructor
    · rw [List.pairwise_cons,List.pairwise_append]
      refine ⟨?_,il.1,ir.1,?_⟩
      · intro x hx
        exact (List.mem_append.mp hx).elim (fun e ↦ (dl x e).2) (fun e ↦ (dr x e).2)
      · intro x hx y hy
        exact left_before_right hw (hl (List.ne_nil_of_mem hx)) (hr (List.ne_nil_of_mem hy))
          (il.2 _ hx).2 (ir.2 _ hy).2
    · intro x hx
      simp only [List.mem_cons,List.mem_append] at hx
      rcases hx with rfl|h|h
      · exact ⟨ha,Below.refl _⟩
      · exact ⟨(il.2 _ h).1,(dl _ h).1⟩
      · exact ⟨(ir.2 _ h).1,(dr _ h).1⟩

theorem walk_root {k : ℕ} (ha : a ∈ F) (hk : 0 < k) : a ∈ walk F k a := by
  cases k with
  | zero => omega
  | succ => simp [walk,ha]

theorem walk_child (pos : ∀ x ∈ F, 0 < weight x) {k : ℕ} (hk : potential a < k)
    (hb : b ∈ F) (hc : Child a b) : b ∈ walk F (k-1) b := by
  have hp := potential_step (pos b hb) hc.1
  rw [hc.2] at hp
  exact walk_root hb (by omega)

theorem walk_closed (pos : ∀ x ∈ F, 0 < weight x) (k : ℕ) (a : Word N)
    (hk : potential a < k) {x : Word N} (hx : x ∈ walk F k a)
    (hb : b ∈ F) (hc : Child x b) : b ∈ walk F k a := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    rw [walk] at hx ⊢
    split at hx
    · rename_i ha
      rw [ite_eq_left ha]
      have hw := pos a ha
      simp only [List.mem_cons,List.mem_append] at hx ⊢
      rcases hx with e|h|h
      · subst x
        have hm := walk_child pos hk hb hc
        rcases (children_iff hw (pos b hb)).mp hc with ⟨l,el⟩|⟨r,er⟩
        · exact Or.inr (Or.inl (by rw [ite_eq_left l,← el]; exact hm))
        · exact Or.inr (Or.inr (by rw [ite_eq_left r,← er]; exact hm))
      · split at h
        · rename_i hl
          have hs := (left_spec hw hl).2
          have hm := ((walk_grows F k _).head (List.ne_nil_of_mem h)).1
          have ep := potential_step (pos _ hm) hs.1
          rw [hs.2] at ep
          exact Or.inr (Or.inl (by rw [ite_eq_left hl]; exact ih _ (by omega) h))
        · simp at h
      · split at h
        · rename_i hr
          have hs := (right_spec hr).2
          have hm := ((walk_grows F k _).head (List.ne_nil_of_mem h)).1
          have ep := potential_step (pos _ hm) hs.1
          rw [hs.2] at ep
          exact Or.inr (Or.inr (by rw [ite_eq_left hr]; exact ih _ (by omega) h))
        · simp at h
    · simp at hx

theorem TransferClosed.pos (hf : TransferClosed F W) (hW : 0 < W) (x) (hx : x ∈ F) :
    0 < weight x := by rw [(hf.2.1 x hx).1]; exact hW

theorem lem_order (hW : 0 < W) (hf : TransferClosed F W) :
    let l := preorder F (rootWord N W)
    l.Pairwise revColexLt ∧ l.Nodup ∧ ∀ x, x ∈ l ↔ x ∈ F := by
  have hs := (walk_grows F (potential (rootWord N W) + 1) (rootWord N W)).sorted (hf.pos hW)
  refine ⟨hs.1,hs.1.imp (fun {x y} h (e : x = y) ↦ revColexLt.irrefl x (by rwa [← e] at h)),?_⟩
  intro x
  refine ⟨fun h ↦ (hs.2 _ h).1,?_⟩
  exact induction_from_root hW hf (P := fun y ↦ y ∈ preorder F (rootWord N W))
    (fun y hy e ↦ by subst y; exact walk_root hy (by omega))
    (fun y hy hn hm ↦ by
      have hj := first_lt_last (hf.pos hW y hy) (by rwa [(hf.2.1 y hy).1])
      exact walk_closed (hf.pos hW) _ _ (by omega) hm hy ⟨by omega,rfl⟩) x

/-! ## Cyclic windows and joining

A cut is described by its two sides. With q symbols before it and p
after it, place the actual splice at the cut and number the edges from
-q. No lower bound on either cycle length in terms of p or q is needed.
-/

def cyc (c : List ℕ) (i : ℤ) : ℕ := (getElem? c (i % (c.length : ℤ)).toNat).getD 0

def window (n : ℕ) (c : List ℕ) (i : ℤ) : Word n := fun t ↦ cyc c (i + t.val)

def windows (n : ℕ) (c : List ℕ) : Finset (Word n) :=
  Finset.univ.image (fun i : Fin c.length ↦ window n c i.val)

def IsUniversalCycle (n : ℕ) (S : Finset (Word n)) (c : List ℕ) : Prop :=
  c.length = S.card ∧ windows n c = S

variable {n : ℕ} {S T : Finset (Word n)} {A B : List ℕ}

theorem IsUniversalCycle.bijection (h : IsUniversalCycle n S A) :
    Set.BijOn (fun i : Fin A.length ↦ window n A i.val) Set.univ ↑S := by
  have he : (windows n A).card = (Finset.univ : Finset (Fin A.length)).card := by
    rw [h.2,← h.1]; simp
  have hi := Finset.card_image_iff.mp he
  rw [← h.2]
  refine ⟨fun i _ ↦ Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,by simpa using hi,?_⟩
  intro w hw
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp hw
  exact ⟨i,Set.mem_univ _,e⟩

theorem cyc_get (A : List ℕ) (i : ℕ) (hi : i < A.length) : cyc A i = A[i] := by
  unfold cyc
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_natCast,List.getElem?_eq_getElem hi]
  rfl

theorem cyc_period (A : List ℕ) (i : ℤ) : cyc A (i + A.length) = cyc A i := by
  simp [cyc,Int.add_emod_right]

theorem cyc_reduce (A : List ℕ) (i t : ℤ) :
    cyc A (i % A.length + t) = cyc A (i+t) := by
  simp [cyc,Int.emod_add_emod]

theorem window_reduce (n : ℕ) (A : List ℕ) (i t : ℤ) :
    window n A (i % A.length + t) = window n A (i+t) := by
  funext j
  simp only [window,add_assoc,cyc_reduce]

theorem window_mem (h : 0 < A.length) (n : ℕ) (i : ℤ) : window n A i ∈ windows n A := by
  have lo := Int.emod_nonneg i (by omega : (A.length : ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos i (by omega : 0 < (A.length : ℤ))
  refine Finset.mem_image.mpr ⟨⟨(i%A.length).toNat,by omega⟩,Finset.mem_univ _,?_⟩
  simpa [Int.toNat_of_nonneg lo] using window_reduce n A i 0

theorem window_rep (q : ℕ) {w : Word n} (hw : w ∈ windows n A) :
    ∃ i : ℤ, -(q : ℤ) ≤ i ∧ i < (A.length : ℤ) - q ∧ window n A i = w := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
  have hn := j.isLt
  let k : ℤ := j.val + (q : ℤ)
  have lo := Int.emod_nonneg k (by omega : (A.length : ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos k (by omega : 0 < (A.length : ℤ))
  refine ⟨k%A.length + -(q : ℤ),by omega,by omega,?_⟩
  rw [window_reduce]
  simp [k]

theorem cyc_append_left {i : ℤ} (h : 0 ≤ i) (hi : i < A.length) :
    cyc (A++B) i = cyc A i := by
  have e : i = (i.toNat : ℤ) := by omega
  rw [e,cyc_get _ _ (by simp; omega),cyc_get _ _ (by omega),List.getElem_append_left (by omega)]

theorem cyc_append_right {i : ℤ} (h : 0 ≤ i) (hi : i < B.length) :
    cyc (A++B) (A.length + i) = cyc B i := by
  have e : i = (i.toNat : ℤ) := by omega
  rw [e,← Nat.cast_add,cyc_get _ _ (by simp; omega),cyc_get _ _ (by omega),
    List.getElem_append_right (by omega)]
  simp

theorem cyc_swap (A B : List ℕ) (i : ℤ) :
    cyc (A++B) (A.length + i) = cyc (B++A) i := by
  by_cases hz : (B++A).length = 0
  · simp at hz
    simp [hz.1,hz.2]
  have bound : ∀ t : ℤ, 0 ≤ t → t < (B++A).length →
      cyc (A++B) (A.length + t) = cyc (B++A) t := by
    intro t ht hu
    by_cases h : t < B.length
    · rw [cyc_append_right ht h,cyc_append_left ht h]
    simp only [List.length_append,Nat.cast_add] at hu
    have e : (A.length : ℤ) + t = (t - B.length) + (A++B).length := by
      simp only [List.length_append,Nat.cast_add]; omega
    rw [e,cyc_period,cyc_append_left (by omega) (by omega)]
    have he := cyc_append_right (A := B) (B := A) (i := t - B.length)
      (by omega) (by omega)
    rw [show (B.length : ℤ) + (t - B.length) = t by omega] at he
    exact he.symm
  have he := bound (i % (B++A).length) (Int.emod_nonneg _ (by omega))
    (Int.emod_lt_of_pos _ (by omega))
  have eq : (B++A).length = (A++B).length := by simp [add_comm]
  have es : cyc (A++B) (A.length + i % (B++A).length) = cyc (A++B) (A.length+i) := by
    rw [add_comm (A.length : ℤ),eq,cyc_reduce,add_comm i]
  rw [es] at he
  simpa [cyc] using he

theorem window_swap (n : ℕ) (A B : List ℕ) (i : ℤ) :
    window n (A++B) (A.length + i) = window n (B++A) i := by
  funext t
  simp only [window,add_assoc,cyc_swap]

theorem windows_swap (n : ℕ) (A B : List ℕ) : windows n (A++B) = windows n (B++A) := by
  suffices aux : ∀ U V : List ℕ, windows n (V++U) ⊆ windows n (U++V) from
    Finset.Subset.antisymm (aux B A) (aux A B)
  intro U V w hw
  obtain ⟨i,h1,h2,rfl⟩ := window_rep 0 hw
  rw [← window_swap]
  simp only [List.length_append,Nat.cast_add] at h2
  exact window_mem (by simp; omega) n _

theorem IsUniversalCycle.swap (h : IsUniversalCycle n S (A++B)) :
    IsUniversalCycle n S (B++A) :=
  ⟨by simpa [add_comm] using h.1,(windows_swap n B A).trans h.2⟩

theorem before_cut (A B : List ℕ) (i : ℤ) :
    cyc (A++B) i = cyc (B++A) (B.length + i) := (cyc_swap B A i).symm

theorem share_suffix (q : ℕ) (hA : 0 < A.length) (hB : 0 < B.length)
    (same : ∀ i : ℤ, -(q : ℤ) ≤ i → i < 0 → cyc A i = cyc B i)
    (i : ℤ) (lo : -(q : ℤ) ≤ i) (hi : i < 0) : cyc (A++B) i = cyc A i := by
  induction d : i.natAbs using Nat.strong_induction_on generalizing A B i with
  | h d ih =>
    rw [before_cut,same i lo hi,← cyc_period B i, add_comm i]
    by_cases h : 0 ≤ (B.length : ℤ) + i
    · exact cyc_append_left h (by omega)
    exact ih ((B.length : ℤ) + i).natAbs (by omega) hB hA (fun t hl hu ↦ (same t hl hu).symm)
      (B.length + i) (by omega) (by omega) rfl

theorem share_prefix (p : ℕ) (hA : 0 < A.length) (hB : 0 < B.length)
    (same : ∀ i : ℤ, 0 ≤ i → i < p → cyc A i = cyc B i)
    (i : ℤ) (lo : 0 ≤ i) (hi : i < p) : cyc (A++B) i = cyc A i := by
  induction d : i.natAbs using Nat.strong_induction_on generalizing A B i with
  | h d ih =>
    by_cases h : i < A.length
    · exact cyc_append_left lo h
    let t := i - A.length
    have e : (A.length : ℤ) + t = i := by unfold t; omega
    have ht : 0 ≤ t := by unfold t; omega
    have hu : t < i := by unfold t; omega
    have ep := cyc_period A t
    rw [add_comm t,e] at ep
    exact (show cyc (A++B) i = cyc (B++A) t by rw [← e,cyc_swap]).trans
      ((ih t.natAbs (by omega) hB hA (fun j hl hh ↦ (same j hl hh).symm)
        t ht (by omega) rfl).trans ((same t ht (by omega)).symm.trans ep.symm))

def Shared (A B : List ℕ) (q p : ℕ) : Prop :=
  ∀ i : ℤ, -(q : ℤ) ≤ i → i < p → cyc A i = cyc B i

variable {p q : ℕ}

theorem Shared.symm (h : Shared A B q p) : Shared B A q p :=
  fun i hl hu ↦ (h i hl hu).symm

theorem shared_window (hA : 0 < A.length) (hB : 0 < B.length)
    (same : Shared A B q p) (hn : n = q+p+1)
    (i : ℤ) (lo : -(q : ℤ) ≤ i) (hi : i < (A.length : ℤ) - q) :
    window n (A++B) i = window n A i := by
  funext j
  have hj := j.isLt
  let t := i + (j.val : ℤ)
  change cyc (A++B) t = cyc A t
  have hl : -(q : ℤ) ≤ t := by unfold t; omega
  have hu : t < (A.length : ℤ) + p := by unfold t; omega
  by_cases hz : t < 0
  · exact share_suffix q hA hB (fun k hk h ↦ same k hk (by omega)) t hl hz
  by_cases hx : t < A.length
  · exact cyc_append_left (by omega) hx
  let u := t - A.length
  have e : (A.length : ℤ) + u = t := by unfold u; omega
  have h1 : 0 ≤ u := by unfold u; omega
  have h2 : u < p := by unfold u; omega
  have ep := cyc_period A u
  rw [add_comm u,e] at ep
  rw [← e,cyc_swap,e,ep,share_prefix p hB hA (fun k hk h ↦ same.symm k (by omega) h) u h1 h2]
  exact same.symm u (by omega) h2

theorem join_windows (hA : 0 < A.length) (hB : 0 < B.length)
    (same : Shared A B q p) (hn : n = q+p+1) :
    windows n (A++B) = windows n A ∪ windows n B := by
  have sub {U V : List ℕ} (hu : 0 < U.length) (hv : 0 < V.length)
      (hs : Shared U V q p) : windows n U ⊆ windows n (U++V) := by
    intro w hw
    obtain ⟨i,lo,hi,rfl⟩ := window_rep q hw
    rw [← shared_window hu hv hs hn i lo hi]
    exact window_mem (by simp; omega) n i
  apply Finset.Subset.antisymm
  · intro w hw
    obtain ⟨i,lo,hi,rfl⟩ := window_rep q hw
    simp only [List.length_append,Nat.cast_add] at hi
    rw [Finset.mem_union]
    by_cases h : i < (A.length : ℤ) - q
    · left
      rw [shared_window hA hB same hn i lo h]
      exact window_mem hA _ _
    · right
      let j := i - A.length
      rw [show i = (A.length : ℤ) + j by unfold j; omega,window_swap,
        shared_window hB hA same.symm hn j (by unfold j; omega) (by unfold j; omega)]
      exact window_mem hB _ _
  · apply Finset.union_subset (sub hA hB same)
    rw [windows_swap]
    exact sub hB hA same.symm

theorem join_cycles (hA : 0 < A.length) (hB : 0 < B.length)
    (hs : IsUniversalCycle n S A) (ht : IsUniversalCycle n T B) (hd : Disjoint S T)
    (same : Shared A B q p) (hn : n = q+p+1) :
    IsUniversalCycle n (S ∪ T) (A++B) := by
  exact ⟨by rw [List.length_append,hs.1,ht.1,Finset.card_union_of_disjoint hd],
    by rw [join_windows hA hB same hn,hs.2,ht.2]⟩

/-- Cutting just after a shared context is the case p = 0. -/
theorem join_at_context {S' T' : Finset (Word (n+1))} (hA : 0 < A.length) (hB : 0 < B.length)
    (hs : IsUniversalCycle (n+1) S' A) (ht : IsUniversalCycle (n+1) T' B)
    (hd : Disjoint S' T') (same : Shared A B n 0) :
    IsUniversalCycle (n+1) (S' ∪ T') (A++B) :=
  join_cycles hA hB hs ht hd same rfl

/-! ## Shorthand rotation classes -/

def short (a : Word N) : Word (N-1) := fun i ↦ a ⟨i.val,by omega⟩

def orbit (a : Word N) : Finset (Word (N-1)) :=
  Finset.univ.image (fun i : Fin N ↦ short (rot i.val a))

def shorthandSet (F : Finset (Word N)) : Finset (Word (N-1)) := F.biUnion orbit

theorem weight_rot (a : Word N) (k : ℕ) : weight (rot k a) = weight a := by
  by_cases hN : 0 < N
  · let : NeZero N := ⟨hN.ne'⟩
    let j : Fin N := ⟨k%N,Nat.mod_lt _ hN⟩
    have e : rot k a = fun i ↦ a (j+i) := by
      funext i
      rw [rot,← sym_val a (j+i),Fin.val_add]
      simp [j,Nat.mod_add_mod]
    rw [e]
    exact Equiv.sum_comp (Equiv.addLeft j) a
  · have : N = 0 := by omega
    subst N
    simp [weight]

theorem weight_short (hN : 0 < N) (a : Word N) :
    weight a = weight (short a) + sym a (N-1) := by
  cases N with
  | zero => omega
  | succ n =>
    rw [sym_mk _ (by omega)]
    exact Fin.sum_univ_castSucc a

theorem missing_symbol (hN : 0 < N) (hw : weight a = weight b) (he : short a = short b) :
    a = b := by
  rw [weight_short hN a,weight_short hN b,he] at hw
  funext i
  by_cases hi : i.val < N-1
  · exact congrFun he ⟨_,hi⟩
  rw [← sym_val a i,← sym_val b i,show i.val = N-1 by omega]
  omega

theorem rot_inverse (a : Word N) {k : ℕ} (hk : k ≤ N) :
    rot (N-k) (rot k a) = a := by
  rw [← rot_add,Nat.sub_add_cancel hk,rot_size]

theorem IsNecklace.le_rot (hN : 0 < N) (ha : IsNecklace a) (k : ℕ) :
    LexLE a (rot k a) := by
  rw [← rot_mod k]
  exact ha ⟨_,Nat.mod_lt _ hN⟩

theorem LexLE.antisymm (h : LexLE a b) (g : LexLE b a) : a = b := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih => exact le_antisymm (h i ih) (g i (fun j hj ↦ (ih j hj).symm))

theorem same_necklace (ha : IsNecklace a) (hb : IsNecklace b) (i j : Fin N)
    (e : rot i.val a = rot j.val b) : a = b := by
  have hN := Nat.zero_lt_of_lt i.isLt
  apply LexLE.antisymm
  · have h := ha.le_rot hN (N-j.val+i.val)
    rwa [rot_add,e,rot_inverse _ j.isLt.le] at h
  · have h := hb.le_rot hN (N-i.val+j.val)
    rwa [rot_add,← e,rot_inverse _ i.isLt.le] at h

theorem orbit_disjoint (ha : IsNecklace a) (hb : IsNecklace b)
    (hw : weight a = weight b) (hne : a ≠ b) : Disjoint (orbit a) (orbit b) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨j,_,he⟩ := Finset.mem_image.mp h2
  exact hne (same_necklace ha hb i j (missing_symbol (Nat.zero_lt_of_lt i.isLt)
    (by rw [weight_rot,weight_rot,hw]) he.symm))

theorem rot_inj_period (hN : 0 < N) {i j : ℕ} (hi : i < period a) (hj : j < period a)
    (he : rot i a = rot j a) : i = j := by
  have aux {u v : ℕ} (hv : v < period a) (h : u < v) (e : rot u a = rot v a) : False := by
    have hu : u ≤ N := by have := period_le hN a; omega
    have eq : rot (v-u) a = a := by
      have t := congrArg (rot (N-u)) e
      rw [rot_inverse _ hu,← rot_add,show N-u+v = v-u+N by omega,rot_add,rot_size] at t
      exact t.symm
    have := (period_spec hN a).2.2 _ (by omega : 0 < v-u) eq
    omega
  exact le_antisymm (le_of_not_gt fun l ↦ aux hi l he.symm) (le_of_not_gt fun l ↦ aux hj l he)

theorem cyc_ap (hN : 0 < N) (a : Word N) (k : ℕ) :
    cyc (ap a) k = sym a (k%N) := by
  have hm := Nat.mod_lt k (period_spec hN a).1
  have hb : k % period a < (ap a).length := by simpa
  have he := congrFun (rot_period_mod hN a k) (⟨0,hN⟩ : Fin N)
  simp only [rot,add_zero,Nat.mod_eq_of_lt (lt_of_lt_of_le hm (period_le hN a))] at he
  rw [← he]
  have hr : cyc (ap a) k = cyc (ap a) (↑(k % period a) : ℤ) := by
    simp [cyc,Int.natCast_emod]
  rw [hr,cyc_get _ _ hb]
  simp [ap]

theorem ap_window (hN : 0 < N) (a : Word N) (k : ℕ) :
    window (N-1) (ap a) k = short (rot k a) := by
  funext i
  rw [window,← Nat.cast_add,cyc_ap hN]
  rfl

theorem first_lt_period (hw : 0 < weight a) : firstPos a < period a := by
  have hf := first_positive hw
  have hn : 0 < N := by omega
  have he := congrFun (rot_period_mod hn a (firstPos a)) (⟨0,hn⟩ : Fin N)
  have hm := Nat.mod_lt (firstPos a) (period_spec hn a).1
  simp only [rot,add_zero,Nat.mod_eq_of_lt (lt_of_lt_of_le hm (period_le hn a)),
    Nat.mod_eq_of_lt hf.1] at he
  by_contra! h
  rw [first_zero a (lt_of_lt_of_le hm h)] at he
  exact hf.2.ne he

theorem ap_cycle (hN : 0 < N) (a : Word N) : IsUniversalCycle (N-1) (orbit a) (ap a) := by
  have ew : windows (N-1) (ap a) = orbit a := by
    ext w
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      have hi := lt_of_lt_of_eq i.isLt (ap_length a)
      exact Finset.mem_image.mpr ⟨⟨_,lt_of_lt_of_le hi (period_le hN a)⟩,Finset.mem_univ _,
        (ap_window hN a i.val).symm⟩
    · intro h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      rw [← ap_window hN]
      exact window_mem (by rw [ap_length]; exact (period_spec hN a).1) _ _
  refine ⟨?_,ew⟩
  rw [← ew]
  have hi : (windows (N-1) (ap a)).card = (Finset.univ : Finset (Fin (ap a).length)).card := by
    apply Finset.card_image_iff.mpr
    intro i _ j _ hij
    have li := lt_of_lt_of_eq i.isLt (ap_length a)
    have lj := lt_of_lt_of_eq j.isLt (ap_length a)
    simp only [ap_window hN] at hij
    exact Fin.ext (rot_inj_period hN li lj (missing_symbol hN
      (by rw [weight_rot,weight_rot]) hij))
  simpa using hi.symm

theorem orbit_card (hN : 0 < N) (a : Word N) : (orbit a).card = period a :=
  (ap_cycle hN a).1.symm.trans (ap_length a)

/-! ## Insertion at a parent block -/

/-- A full copy ends immediately before position zero, read cyclically. -/
def EndsIn (A : List ℕ) (a : Word N) : Prop :=
  ∀ i : ℕ, i < N → cyc A ((i : ℤ) - N) = sym a i

def StartsZero (A : List ℕ) (p : ℕ) : Prop :=
  ∀ i : ℕ, i < p → cyc A i = 0

theorem ap_ends (hN : 0 < N) (a : Word N) : EndsIn (ap a) a := by
  intro i hi
  have hd : ((ap a).length : ℤ) ∣ (N : ℤ) := by
    rw [ap_length]
    exact_mod_cast period_dvd hN a
  have he : cyc (ap a) ((i : ℤ) - N) = cyc (ap a) i := by
    unfold cyc
    rw [Int.sub_emod,Int.emod_eq_zero_of_dvd hd,sub_zero,Int.emod_emod]
  rw [he,cyc_ap hN,Nat.mod_eq_of_lt hi]

theorem ap_starts (hw : 0 < weight a) : StartsZero (ap a) (firstPos a) := by
  intro i hi
  have hf := first_positive hw
  rw [cyc_ap (by omega),Nat.mod_eq_of_lt (by omega),first_zero a hi]

theorem literal_parent (hN : 0 < N) (ha : IsAperiodic a) (B : List ℕ) :
    EndsIn (B ++ ap a) a := by
  intro i hi
  have he : (ap a).length = N := (ap_length a).trans ha
  rw [before_cut,he,show (N : ℤ) + (i - (N : ℤ)) = i by omega,
    cyc_append_left (by omega) (by omega),cyc_ap hN,Nat.mod_eq_of_lt hi]

theorem StartsZero.append (hz : StartsZero A p) (hp : p ≤ A.length) (B : List ℕ) :
    StartsZero (A++B) p := by
  intro i hi
  rw [cyc_append_left (by omega) (by omega),hz i hi]

theorem StartsZero.mono (hz : StartsZero A p) (h : q ≤ p) : StartsZero A q :=
  fun i hi ↦ hz i (by omega)

theorem transfer_context (hN : 3 ≤ N) (hw : 0 < weight b) (hc : Child a b)
    (endA : EndsIn A a) (hz : StartsZero A (firstPos b)) :
    Shared A (ap b) (N - 2 - firstPos b) (firstPos b) := by
  have hj := hc.1
  intro t lo hi
  by_cases h : t < 0
  · let i := ((N : ℤ) + t).toNat
    have e : t = (i : ℤ) - N := by unfold i; omega
    have hu : i < N := by omega
    have hl : firstPos b + 1 < i := by omega
    rw [e,endA i hu,ap_ends (by omega) b i hu,← hc.2,sym_mk _ hu,sym_mk _ hu]
    simp [par,shift,show i ≠ firstPos b by omega,hl.ne']
  · rw [show t = (t.toNat : ℤ) by omega,hz _ (by omega),ap_starts hw _ (by omega)]

/-- Lemma 3.1, based at the boundary immediately following the parent.
The inserted block comes before the old continuation A. -/
theorem lem_insert (hN : 3 ≤ N) (hw : 0 < weight b) (hc : Child a b)
    {U : Finset (Word (N-1))} (hA : 0 < A.length) (hs : IsUniversalCycle (N-1) U A)
    (endA : EndsIn A a) (hz : StartsZero A (firstPos b)) (hd : Disjoint U (orbit b)) :
    IsUniversalCycle (N-1) (U ∪ orbit b) (ap b ++ A) := by
  have hlen := first_lt_period hw
  have hj := hc.1
  exact (join_cycles hA (by rw [ap_length]; omega) hs (ap_cycle (by omega) b) hd
    (transfer_context hN hw hc endA hz) (by omega)).swap

/-- In an ordinary linear presentation, the inserted block lies between the
full parent and the suffix B. The zero run may wrap around the cycle. -/
theorem insert_after_parent (hN : 3 ≤ N) (hw : 0 < weight b) (hc : Child a b)
    (ha : IsAperiodic a) {U : Finset (Word (N-1))}
    (hs : IsUniversalCycle (N-1) U ((A ++ ap a) ++ B))
    (hz : StartsZero (B ++ (A ++ ap a)) (firstPos b)) (hd : Disjoint U (orbit b)) :
    IsUniversalCycle (N-1) (U ∪ orbit b) ((A ++ ap a) ++ (ap b ++ B)) := by
  have hlen : (ap a).length = N := (ap_length a).trans ha
  have he : EndsIn (B ++ (A ++ ap a)) a := by
    rw [← List.append_assoc]
    exact literal_parent (by omega) ha _
  have h := lem_insert hN hw hc
    (by simp only [List.length_append,hlen]; omega) hs.swap he hz hd
  rw [← List.append_assoc] at h
  exact h.swap

def blocks (xs : List (Word N)) := xs.flatMap ap

def Represents (xs : List (Word N)) : Prop :=
  IsUniversalCycle (N-1) (shorthandSet xs.toFinset) (blocks xs)

@[simp] theorem blocks_nil : blocks ([] : List (Word N)) = [] := rfl
@[simp] theorem blocks_cons (a : Word N) (l : List (Word N)) :
    blocks (a::l) = ap a ++ blocks l := rfl
@[simp] theorem blocks_append (l r : List (Word N)) : blocks (l++r) = blocks l ++ blocks r :=
  List.flatMap_append

theorem Represents.swap {l r : List (Word N)} (h : Represents (l++r)) :
    Represents (r++l) := by
  unfold Represents at *
  rw [blocks_append,List.toFinset_append] at h ⊢
  rw [Finset.union_comm]
  exact h.swap

theorem shorthand_insert (a : Word N) (F : Finset (Word N)) :
    shorthandSet (insert a F) = shorthandSet F ∪ orbit a := by
  ext w
  simp [shorthandSet,or_comm]

theorem disjoint_rest (hf : TransferClosed F W) {l : List (Word N)}
    (hb : b ∈ F) (hl : ∀ x ∈ l, x ∈ F) (hne : b ∉ l) :
    Disjoint (shorthandSet l.toFinset) (orbit b) := by
  rw [Finset.disjoint_left]
  intro w hw hw'
  obtain ⟨x,hx,h⟩ := Finset.mem_biUnion.mp hw
  have hm := List.mem_toFinset.mp hx
  have hs := hf.2.1 x (hl x hm)
  have ht := hf.2.1 b hb
  exact Finset.disjoint_left.mp (orbit_disjoint hs.2 ht.2 (hs.1.trans ht.1.symm)
    (fun e ↦ hne (e ▸ hm))) h hw'

/-! ## Right-first expansion -/

def Valid (F : Finset (Word N)) (l : List (Word N)) : Prop :=
  l.Nodup ∧ ∀ x ∈ l, x ∈ F

theorem Valid.sub {l r : List (Word N)} (hv : Valid F r) (hs : l.Sublist r) : Valid F l :=
  ⟨hv.1.sublist hs,fun x hx ↦ hv.2 x (hs.subset hx)⟩

theorem Valid.rotate {z : List (Word N)} (hv : Valid F (a::z)) : Valid F (z++[a]) := by
  have hp : (a::z).Perm (z++[a]) := List.perm_append_comm (l₁ := [a]) (l₂ := z)
  exact ⟨hp.nodup_iff.mp hv.1,fun x hx ↦ hv.2 x (hp.mem_iff.mpr hx)⟩

theorem Represents.rotate {z : List (Word N)} (h : Represents (a::z)) :
    Represents (z++[a]) := Represents.swap (l := [a]) (r := z) h

theorem Represents.unrotate {z : List (Word N)} (h : Represents (z++[a])) :
    Represents (a::z) := h.swap

def CanExpand (F : Finset (Word N)) (a : Word N) (xs : List (Word N)) : Prop :=
  ∀ z : List (Word N), Valid F (xs++z) → Represents (a::z) →
    StartsZero (blocks z ++ ap a) (firstPos a) → xs ≠ [] → Represents (xs++z)

/-- Insert a child, use its inherited zero run, and expand it completely.
The cycle is based at the child while the induction hypothesis is applied. -/
theorem expand_child (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W)
    (g : Grows F b xs) (ih : CanExpand F b xs)
    (edge : xs ≠ [] → Child a b ∧ firstPos b ≤ firstPos a)
    (z : List (Word N)) (hv : Valid F (a :: (xs ++ z))) (base : Represents (a::z))
    (hz : StartsZero (blocks z ++ ap a) (firstPos a)) :
    Represents (a :: (xs ++ z)) := by
  cases g with
  | empty => exact base
  | @node b l r hb _ _ _ _ =>
    obtain ⟨hc,hp⟩ := edge (by simp)
    have hw := hf.pos hW b hb
    have ha : IsAperiodic a := by
      rw [← hc.2]
      exact (par_necklace hw (hf.2.1 b hb).2 hc.1).2
    have hlen : (ap a).length = N := (ap_length a).trans ha
    have hv' := hv.rotate
    rw [List.append_assoc] at hv'
    apply Represents.unrotate
    rw [List.append_assoc]
    apply ih (z++[a]) hv' _ _ (by simp)
    · have small : Valid F (b::(z++[a])) := by
        apply hv'.sub
        exact List.Sublist.cons_cons _ (List.sublist_append_right _ _)
      have hd := disjoint_rest hf hb (l := z++[a]) (fun x hx ↦ small.2 x (by simp [hx]))
        (List.nodup_cons.mp small.1).1
      have prev := base.rotate
      unfold Represents at prev ⊢
      simp only [blocks_append,blocks_cons,blocks_nil,List.append_nil] at prev ⊢
      rw [List.toFinset_cons,shorthand_insert]
      exact lem_insert hN hw hc (by simp only [List.length_append,hlen]; omega) prev
        (literal_parent (by omega) ha _) (hz.mono hp) hd
    · simp only [blocks_append,blocks_cons,blocks_nil,List.append_nil]
      exact (hz.mono hp).append (by rw [List.length_append,hlen]; have := hc.1; omega) _

theorem Grows.expand (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W)
    (g : Grows F a xs) : CanExpand F a xs := by
  induction g with
  | empty => exact fun _ _ _ _ h ↦ False.elim (h rfl)
  | @node a l r ha hl hr gl gr il ir =>
    intro z hv base hz _
    have hw := hf.pos hW a ha
    rw [List.cons_append,List.append_assoc] at hv ⊢
    have vr : Valid F (a::(r++z)) :=
      hv.sub (List.Sublist.cons_cons _ (List.sublist_append_right _ _))
    have right := expand_child hN hW hf gr ir
      (fun h ↦ ⟨(right_spec (hr h)).2,(right_spec (hr h)).1.le⟩) z vr base hz
    apply expand_child hN hW hf gl il _ (r++z) hv right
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

def concat (F : Finset (Word N)) (W : ℕ) : List ℕ :=
  (preorder F (rootWord N W)).flatMap ap

theorem thm_family (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W) :
    IsUniversalCycle (N-1) (shorthandSet F) (concat F W) := by
  let r := rootWord N W
  let l := preorder F r
  have hs := lem_order hW hf
  have hm : ∀ x, x ∈ l ↔ x ∈ F := hs.2.2
  have hv : Valid F l := ⟨hs.2.1,fun x ↦ (hm x).mp⟩
  have hg : Grows F r l := walk_grows F _ _
  have hn : l ≠ [] := List.ne_nil_of_mem ((hm r).mpr (root_mem hW hf))
  have base : Represents [r] := by
    simpa [Represents,shorthandSet] using ap_cycle (by omega : 0 < N) r
  have hz : StartsZero (blocks ([] : List (Word N)) ++ ap r) (firstPos r) :=
    ap_starts (hf.pos hW r (root_mem hW hf))
  have rep := hg.expand hN hW hf [] (by simpa using hv) base hz hn
  rw [List.append_nil] at rep
  have eq : l.toFinset = F := by ext x; simp [hm x]
  unfold Represents at rep
  rw [eq] at rep
  exact rep

/-! ## The length-four, weight-four example -/

def exampleList : List (Word 4) :=
  [![0,0,0,4], ![0,0,1,3], ![0,1,0,3], ![0,0,2,2], ![0,1,1,2],
   ![0,2,0,2], ![0,0,3,1], ![0,1,2,1], ![0,2,1,1], ![1,1,1,1]]

def exampleFamily := exampleList.toFinset

def exampleBlocks : List (List ℕ) :=
  [[0,0,0,4], [0,0,1,3], [0,1,0,3], [0,0,2,2], [0,1,1,2],
   [0,2], [0,0,3,1], [0,1,2,1], [0,2,1,1], [1]]

private instance decNecklace4 (a : Word 4) : Decidable (IsNecklace a) := by
  unfold IsNecklace LexLE
  infer_instance

private instance decOrder4 : DecidableRel (@revColexLt 4) := by
  intro a b
  unfold revColexLt
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem example_valid : ∀ a ∈ exampleList, weight a = 4 ∧ IsNecklace a := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem example_sorted : exampleList.Pairwise revColexLt := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem example_cover_check : ∀ x y z : Fin 5, x.val + y.val + z.val ≤ 4 →
    ∃ i : Fin 4, rot i.val ![x.val,y.val,z.val,4-(x.val+y.val+z.val)] ∈ exampleList := by
  decide +kernel

theorem example_cover (a : Word 4) (hw : weight a = 4) :
    ∃ i : Fin 4, rot i.val a ∈ exampleList := by
  rw [weight, Fin.sum_univ_four] at hw
  have he : ![a 0, a 1, a 2, 4 - (a 0 + a 1 + a 2)] = a := by
    funext i
    fin_cases i <;> simp
    omega
  have h := example_cover_check ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩
    (by simp only; omega)
  rw [he] at h
  exact h

theorem example_all (a : Word 4) : a ∈ exampleFamily ↔ weight a = 4 ∧ IsNecklace a := by
  rw [exampleFamily,List.mem_toFinset]
  refine ⟨example_valid a,?_⟩
  rintro ⟨hw,ha⟩
  obtain ⟨i,hi⟩ := example_cover a hw
  have e := same_necklace ha (example_valid _ hi).2 i ⟨0,by decide⟩ (rot_zero _).symm
  exact e.symm ▸ hi

theorem example_closed : TransferClosed exampleFamily 4 := by
  refine ⟨⟨rootWord 4 4,(example_all _).mpr
    ⟨root_weight (by decide),(root_necklace (by decide) (by decide)).1⟩⟩,
    fun a ↦ (example_all a).mp,?_⟩
  intro a ha he
  have hp := lem_parent (by decide : 0 < 4) (⟨a,(example_all a).mp ha⟩ : Necklaces 4 4) he
  exact (example_all _).mpr ⟨hp.2.1,hp.2.2.1⟩

theorem example_preorder : preorder exampleFamily (rootWord 4 4) = exampleList := by
  have hs := lem_order (by decide) example_closed
  have hn : exampleList.Nodup :=
    example_sorted.imp (fun {x y} h (e : x = y) ↦ revColexLt.irrefl x (by rwa [← e] at h))
  apply List.Perm.eq_of_pairwise _ hs.1 example_sorted
  · exact (List.perm_ext_iff_of_nodup hs.2.1 hn).mpr
      (fun x ↦ (hs.2.2 x).trans List.mem_toFinset)
  · intro x y _ _ h g
    exact False.elim (revColexLt.irrefl x (h.trans g))

private theorem period_four (a : Word 4) :
    period a = if rot 1 a = a then 1 else if rot 2 a = a then 2 else 4 := by
  have hs := period_spec (by decide : 0 < 4) a
  have h := period_le (by decide : 0 < 4) a
  have ne : period a ≠ 3 := by
    intro e
    have hd := period_dvd (by decide : 0 < 4) a
    rw [e] at hd
    exact (by decide : ¬ 3 ∣ 4) hd
  split
  · rename_i he
    have := hs.2.2 1 (by decide) he
    omega
  rename_i h1
  have ne1 : period a ≠ 1 := fun e ↦ h1 (e ▸ hs.2.1)
  split
  · rename_i he
    have := hs.2.2 2 (by decide) he
    omega
  rename_i h2
  have ne2 : period a ≠ 2 := fun e ↦ h2 (e ▸ hs.2.1)
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem example_blocks : exampleList.map ap = exampleBlocks := by
  simp only [exampleList,List.map_cons,List.map_nil,ap,period_four]
  decide +kernel

theorem example_shorthand (w : Word 3) :
    w ∈ shorthandSet exampleFamily ↔ weight w ≤ 4 := by
  constructor
  · intro hw
    obtain ⟨a,ha,ho⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp ho
    have hs := weight_short (by decide : 0 < 4) (rot i.val a)
    rw [weight_rot,((example_all _).mp ha).1,e] at hs
    omega
  · intro hw
    let a : Word 4 := ![w 0,w 1,w 2,4-weight w]
    have he : short a = w := by
      funext i
      fin_cases i <;> rfl
    have ha : weight a = 4 := by
      rw [weight_short (by decide),he]
      change weight w + (4 - weight w) = 4
      omega
    obtain ⟨i,hi⟩ := example_cover a ha
    refine Finset.mem_biUnion.mpr ⟨rot i.val a,List.mem_toFinset.mpr hi,?_⟩
    let j : Fin 4 := ⟨(4-i.val)%4,Nat.mod_lt _ (by decide)⟩
    refine Finset.mem_image.mpr ⟨j,Finset.mem_univ _,?_⟩
    change short (rot ((4-i.val)%4) (rot i.val a)) = w
    rw [rot_mod,rot_inverse _ i.isLt.le,he]

theorem worked_example :
    (preorder exampleFamily (rootWord 4 4)).map ap = exampleBlocks ∧
    concat exampleFamily 4 = exampleBlocks.flatten ∧
    (shorthandSet exampleFamily).card = 35 ∧
    IsUniversalCycle 3 (shorthandSet exampleFamily) exampleBlocks.flatten ∧
    ∀ w : Word 3, w ∈ shorthandSet exampleFamily ↔ weight w ≤ 4 := by
  have h := thm_family (by decide) (by decide) example_closed
  have e : (preorder exampleFamily (rootWord 4 4)).map ap = exampleBlocks := by
    rw [example_preorder,example_blocks]
  have ec : concat exampleFamily 4 = exampleBlocks.flatten := by
    rw [concat,List.flatMap_def,e]
  rw [ec] at h
  exact ⟨e,ec,h.1.symm.trans (by decide),h,example_shorthand⟩

/-- Parent, traversal and universal-cycle conclusions for every closed family. -/
theorem rc_a1_main (hN : 3 ≤ N) (hW : 0 < W) (hf : TransferClosed F W) :
    rootWord N W ∈ F ∧
    (∀ a ∈ F, a ≠ rootWord N W →
      firstPos a < N-1 ∧ par a ∈ F ∧ IsAperiodic (par a) ∧
      ∃ k ≤ (N-1)*W, par^[k] a = rootWord N W) ∧
    (preorder F (rootWord N W)).Pairwise revColexLt ∧
    (preorder F (rootWord N W)).Nodup ∧
    (∀ a, a ∈ preorder F (rootWord N W) ↔ a ∈ F) ∧
    IsUniversalCycle (N-1) (shorthandSet F) (concat F W) := by
  have hs := lem_order hW hf
  refine ⟨root_mem hW hf,?_,hs.1,hs.2.1,hs.2.2,thm_family hN hW hf⟩
  intro a ha hn
  have h := lem_parent hW (⟨a,hf.2.1 _ ha⟩ : Necklaces N W) hn
  exact ⟨h.1,hf.2.2 _ ha hn,h.2.2.2.1,h.2.2.2.2⟩

end

end Proofs.ReverseColexMsr.RC_A1
