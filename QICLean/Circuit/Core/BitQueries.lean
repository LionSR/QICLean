/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Core.Coarsen
public import QICLean.Circuit.Core.Oracle
public import QICLean.Circuit.Core.Outcome
public import QICLean.Algebra.Unitary.MatrixUnitaryBetween
public import QICLean.Analysis.Order.DensityMatrix

/-!
# Bit queries and parity bounds for adaptive circuits

Each oracle entry is affine in the input bits. On every branch of a
circuit the degree of a Kraus entry is bounded by the number of calls on
that branch. A branch using fewer than half the number of selected bits has
zero correlation with parity, even when read out separately.

* `Circuit.parity_le_queryCount_of_map` bounds the query count given
  an estimate obtained from the output state alone.
* `Circuit.parity_le_queryCount` works with a branch-dependent readout
  having nonzero correlation, without assumptions on normalization.
* `Circuit.parity_cost` bounds the cost distribution by the correlation.
* `Circuit.parity_le_expectedQueries` gives the bound in terms of the
  mean absolute error for norm-bounded readouts and positive inputs.

`Oracle.parallel` is a circuit which queries every record in a specified subset once.
`Readout.parallel` realizes an arbitrary real-valued contraction on the resulting bits.

## References

* E. Farhi et al., arXiv:quant-ph/9802045, parity by cancellation.
* R. Beals et al., arXiv:quant-ph/9802049, degree of acceptance probabilities.
* A. Ambainis and R. de Wolf, arXiv:quant-ph/9904079, §8, average-case parity.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace QuantumCircuit

namespace Oracle

variable {ι β : Type} {d e : ℕ} {f g : (ι → Bool) → ℂ}

/-- Boolean degree at most d, expressed as a sum of functions of at most
d coordinates. No canonical polynomial representation is needed. -/
inductive Degree (d : ℕ) : ((ι → Bool) → ℂ) → Prop
  | depends {f : (ι → Bool) → ℂ} (T : Finset ι) (hc : T.card ≤ d)
      (h : ∀ b b', (∀ i ∈ T, b i = b' i) → f b = f b') : Degree d f
  | add {f g : (ι → Bool) → ℂ} (hf : Degree d f) (hg : Degree d g) :
      Degree d (fun b ↦ f b + g b)

namespace Degree

/-- A constant has degree zero. -/
theorem const (a : ℂ) : Degree (ι := ι) d (fun _ ↦ a) :=
  .depends ∅ (by simp) fun _ _ _ ↦ rfl

/-- Increasing the degree budget. -/
theorem mono (hf : Degree d f) (h : d ≤ e) : Degree e f := by
  induction hf with
  | depends T ht he => exact .depends T (ht.trans h) he
  | add _ _ h₁ h₂ => exact h₁.add h₂

/-- Complex conjugation preserves degree. -/
theorem conj (hf : Degree d f) : Degree d (fun b ↦ star (f b)) := by
  induction hf with
  | depends T ht he => exact .depends T ht fun b b' h ↦ congrArg star (he b b' h)
  | add _ _ h₁ h₂ => simpa only [star_add] using h₁.add h₂

/-- Products add degrees. -/
theorem mul (hf : Degree d f) (hg : Degree e g) :
    Degree (d + e) (fun b ↦ f b * g b) := by
  classical
  induction hf with
  | @depends f T ht he =>
    induction hg with
    | depends U hu he' =>
      refine .depends (T ∪ U) ((Finset.card_union_le _ _).trans (Nat.add_le_add ht hu)) ?_
      intro b b' h
      rw [he b b' (fun i hi ↦ h i (Finset.mem_union_left _ hi)),
        he' b b' (fun i hi ↦ h i (Finset.mem_union_right _ hi))]
    | add _ _ h₁ h₂ => simpa only [mul_add] using h₁.add h₂
  | add _ _ h₁ h₂ => simpa only [add_mul] using h₁.add h₂

end Degree

/-- Finite sums preserve an upper bound on degree. -/
theorem Degree.sum {α : Type*} (T : Finset α) {F : α → (ι → Bool) → ℂ}
    (h : ∀ i ∈ T, Degree d (F i)) : Degree d (fun b ↦ ∑ i ∈ T, F i b) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using (Degree.const (ι := ι) (d := d) 0)
  | @insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- The cost of a parallel product is additive, including repeated calls. -/
theorem Degree.prod {α : Type*} (T : Finset α) (w : α → ℕ) {F : α → (ι → Bool) → ℂ}
    (h : ∀ i ∈ T, Degree (w i) (F i)) :
    Degree (∑ i ∈ T, w i) (fun b ↦ ∏ i ∈ T, F i b) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using (Degree.const (ι := ι) (d := 0) 1)
  | @insert i T hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- A matrix product of two oracle-dependent functions has the sum
of their entrywise degree bounds. -/
theorem Degree.matrix_mul {α γ : Type*} [Fintype β]
    {A : (ι → Bool) → Matrix α β ℂ} {B : (ι → Bool) → Matrix β γ ℂ}
    (hA : ∀ i j, Degree d (fun b ↦ A b i j)) (hB : ∀ i j, Degree e (fun b ↦ B b i j))
    (i : α) (j : γ) : Degree (d + e) (fun b ↦ (A b * B b) i j) := by
  simp only [Matrix.mul_apply]
  exact Degree.sum _ (F := fun k b ↦ A b i k * B b k j) fun k _ ↦ (hA i k).mul (hB k j)

/-- The sign character of a subset of the input bits. -/
def parityOn (D : Finset ι) (b : ι → Bool) : ℂ := ∏ i ∈ D, if b i then -1 else 1

/-- The sign character of all input bits. -/
abbrev parity [Fintype ι] : (ι → Bool) → ℂ := parityOn Finset.univ

variable {D : Finset ι}

/-- Parity has unit magnitude. -/
theorem norm_parity (b : ι → Bool) : ‖parityOn D b‖ = 1 := by
  rw [parityOn, norm_prod]
  exact Finset.prod_eq_one fun i _ ↦ by split <;> simp

/-- Parity squares to one. -/
theorem parity_mul_self (b : ι → Bool) : parityOn D b * parityOn D b = 1 := by
  rw [parityOn, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ ↦ by split <;> simp

variable [DecidableEq ι]

private theorem parity_flip {i : ι} (hiD : i ∈ D) (b : ι → Bool) :
    parityOn D (Function.update b i (!b i)) = -parityOn D b := by
  let b' := Function.update b i (!b i)
  let t (c : ι → Bool) (j : ι) : ℂ := if c j then -1 else 1
  have he : (∏ j ∈ D.erase i, t b' j) = ∏ j ∈ D.erase i, t b j := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp [t, b', Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hi : t b' i = -t b i := by
    simp only [t, b', Function.update_self]
    cases b i <;> simp
  change (∏ j ∈ D, t b' j) = -(∏ j ∈ D, t b j)
  rw [← Finset.mul_prod_erase _ (t b') hiD,
    ← Finset.mul_prod_erase _ (t b) hiD, he, hi, neg_mul]

/-- If the function ignores one bit of the sign character, its
correlation with that character vanishes. -/
theorem sum_parity_of_depends [Fintype ι] {T : Finset ι}
    (he : ∀ b b', (∀ i ∈ T, b i = b' i) → f b = f b') (hD : ¬ D ⊆ T) :
    ∑ b, parityOn D b * f b = 0 := by
  obtain ⟨i, hiD, hi⟩ := Finset.not_subset.mp hD
  let flip (b : ι → Bool) := Function.update b i (!b i)
  have hflip : Function.Involutive flip := fun b ↦ by simp [flip]
  have h (b : ι → Bool) : f (flip b) = f b :=
    he _ _ fun j hj ↦ Function.update_of_ne (by rintro rfl; contradiction) _ _
  have eq := Equiv.sum_comp (hflip.toPerm flip) (fun b ↦ parityOn D b * f b)
  change (∑ b, parityOn D (flip b) * f (flip b)) = _ at eq
  simp only [h] at eq
  simp only [flip, parity_flip hiD, neg_mul, Finset.sum_neg_distrib] at eq
  exact neg_eq_self.mp eq

/-- A function of degree below the number of selected bits has zero correlation
with parity. Use the unnormalized sum, so this includes complex outputs. -/
theorem Degree.sum_parity_eq_zero [Fintype ι] (hf : Degree d f) (hd : d < D.card) :
    ∑ b, parityOn D b * f b = 0 := by
  induction hf with
  | @depends f T ht he =>
    exact sum_parity_of_depends he fun h ↦ hd.not_ge ((Finset.card_le_card h).trans ht)
  | add _ _ h₁ h₂ => simp only [mul_add, Finset.sum_add_distrib, h₁, h₂, add_zero]

omit [DecidableEq ι] in
private theorem re_parity_lower (b : ι → Bool) (z : ℂ) :
    1 - ‖z - parityOn D b‖ ≤ (parityOn D b * z).re := by
  have h := Complex.abs_re_le_norm (parityOn D b * (z - parityOn D b))
  rw [norm_mul, norm_parity, one_mul, mul_sub, parity_mul_self,
    Complex.sub_re, Complex.one_re] at h
  linarith [(abs_le.mp h).1]

/-- Uniform error below one suffices for nonzero parity correlation. -/
theorem parity_correlation [Fintype ι] (h : ∀ b, ‖f b - parityOn D b‖ < 1) :
    (∑ b, parityOn D b * f b) ≠ 0 := by
  intro he
  have hp : 0 < ∑ b, (parityOn D b * f b).re :=
    Finset.sum_pos (fun b _ ↦ (sub_pos.mpr (h b)).trans_le (re_parity_lower (D := D) b _))
      Finset.univ_nonempty
  rw [← Complex.re_sum, he, Complex.zero_re] at hp
  exact hp.false

omit [DecidableEq ι] in
/-- Approximate degree of the parity of any chosen set of input bits. -/
theorem Degree.parity_le [Finite ι] (hf : Degree d f)
    (h : ∀ b, ‖f b - parityOn D b‖ < 1) : D.card ≤ d := by
  classical
  let := Fintype.ofFinite ι
  exact le_of_not_gt fun hd ↦ parity_correlation h (hf.sum_parity_eq_zero hd)

end Oracle

variable {ι β : Type} {U : (ι → Bool) → Matrix β β ℂ}

/-- The oracle has matrix entries of degree at most one. This includes
controlled queries, inverse queries and phase queries, and does not impose
a bound on the size of its address space or the simulator's workspace. -/
def Oracle.LinearEntries (U : (ι → Bool) → Matrix β β ℂ) : Prop :=
  ∀ x y, Oracle.Degree 1 (fun b ↦ U b x y)

namespace Oracle

/-- A sufficient condition: each matrix entry depends on at most one
input coordinate, which can depend on the row and column. -/
theorem linearEntries_of_single_bit
    (h : ∀ x y, ∃ i, ∀ b b' : ι → Bool, b i = b' i → U b x y = U b' x y) : LinearEntries U := by
  intro x y
  obtain ⟨i,hi⟩ := h x y
  exact .depends {i} (by simp) fun _ _ he ↦ hi _ _ (he i (Finset.mem_singleton_self _))

/-- Reversible update of the answer bit at the queried address. -/
def xorPerm (b : ι → Bool) : Equiv.Perm (ι × Bool) where
  toFun z := (z.1, z.2 ^^ b z.1)
  invFun z := (z.1, z.2 ^^ b z.1)
  left_inv := by rintro ⟨i,a⟩; simp
  right_inv := by rintro ⟨i,a⟩; simp

/-- The usual coherent bit oracle on an address and one answer bit. -/
def bitQuery [DecidableEq ι] (b : ι → Bool) : Matrix (ι × Bool) (ι × Bool) ℂ :=
  (xorPerm b).permMatrix ℂ

/-- The bit oracle is unitary. -/
theorem bitQuery_unitary [DecidableEq ι] [Fintype ι] (b : ι → Bool) :
    bitQuery b ∈ unitaryGroup (ι × Bool) ℂ :=
  Equiv.Perm.permMatrix_mem_unitaryGroup (xorPerm b)

/-- Each entry of the bit oracle is affine in a single bit. -/
theorem bitQuery_linear [DecidableEq ι] : LinearEntries (bitQuery (ι := ι)) := by
  refine linearEntries_of_single_bit fun x y ↦ ⟨x.1, fun b b' h ↦ ?_⟩
  simp [bitQuery, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, xorPerm, h]

end Oracle

variable {S : Type} {G : Finset S → (S → Type) → (S → Type) → Type 1} [GateFamily G]
    [Fintype S] [DecidableEq S] {Γ : Geometry S} {X Y Z : S → Type}

namespace Circuit

/-- The number of oracle calls on a particular branch, summing every
call in each parallel layer along the path selected by the outcomes. -/
def branchQueries : {X Z : S → Type} →
    (c : Circuit Γ (GateSum G (Oracle β)) X Z) → c.Index → ℕ
  | _, _, done _, _ => 0
  | _, _, step L next, p =>
      L.cellCost (fun _ _ _ g ↦ Oracle.callCount g) + (next p.1).branchQueries p.2

/-- The number of queries on any one branch is at most the query count. -/
theorem branchQueries_le :
    {X Z : S → Type} → (c : Circuit Γ (GateSum G (Oracle β)) X Z) →
      (p : c.Index) → c.branchQueries p ≤ c.queryCount
  | _, _, done _, _ => le_rfl
  | _, _, step L next, p => by
    change L.cellCost _ + (next p.1).branchQueries p.2 ≤
      L.cellCost _ + Finset.univ.sup (fun i ↦ (next i).queryCount)
    exact Nat.add_le_add (le_refl _) ((branchQueries_le (next p.1) p.2).trans
      (Finset.le_sup (f := fun i ↦ (next i).queryCount) (Finset.mem_univ p.1)))

end Circuit

variable (ev : Interpretation G)

omit [Fintype S] [DecidableEq S] in
private theorem degree_gate (hu : Oracle.LinearEntries U)
    {D : Finset S} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (g : GateSum G (Oracle β) D X Y) (p : GateFamily.Outcome g)
    (y : RegionConfig Y D) (x : RegionConfig X D) :
    Oracle.Degree (Oracle.callCount g) (fun b ↦ (ev.sum (Oracle.ev (U b))) g p y x) := by
  cases g with
  | inl g => exact Oracle.Degree.const (ev g p y x)
  | inr g =>
    cases g with
    | call e => exact hu (e y) (e x)

private theorem degree_layer (hu : Oracle.LinearEntries U)
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (L : Layer Γ (GateSum G (Oracle β)) X Y) (p : L.Index) (y : Config Y) (x : Config X) :
    Oracle.Degree (L.cellCost fun _ _ _ g ↦ Oracle.callCount g)
      (fun b ↦ L.kraus (ev.sum (Oracle.ev (U b))) p y x) := by
  let f (j : L.cells) (b : ι → Bool) :=
    (ev.sum (Oracle.ev (U b))) (L.gate j) (p.1 j) (fun v ↦ y v) (fun v ↦ x v)
  have h := Oracle.Degree.prod Finset.univ (fun j ↦ Oracle.callCount (L.gate j))
    (F := f) (fun j _ ↦ degree_gate ev hu _ _ _ _)
  exact h.mul (Oracle.Degree.const (d := 0)
    (∏ s : L.Free, (L.onsite s).op (p.2 s) (y s) (x s)))

namespace Circuit

/-- Query degree of each branch amplitude, allowing intermediate
measurements, arbitrary workspace and outcome-dependent continuations. -/
theorem degree_kraus (hu : Oracle.LinearEntries U) :
    {X Z : S → Type} → [∀ s, Fintype (X s)] → [∀ s, DecidableEq (X s)] →
    (c : Circuit Γ (GateSum G (Oracle β)) X Z) → (p : c.Index) →
    (z : Config Z) → (x : Config X) → Oracle.Degree (c.branchQueries p)
      (fun b ↦ c.kraus (ev.sum (Oracle.ev (U b))) p z x)
  | _, _, _, _, done _, _, z, x => Oracle.Degree.const (((1 : Matrix _ _ ℂ) z x))
  | _, _, _, _, step L next, p, z, x => by
    change Oracle.Degree (L.cellCost _ + (next p.1).branchQueries p.2)
      (fun b ↦ ((next p.1).kraus (ev.sum (Oracle.ev (U b))) p.2 *
        L.kraus (ev.sum (Oracle.ev (U b))) p.1) z x)
    rw [Nat.add_comm]
    exact Oracle.Degree.matrix_mul (degree_kraus hu _ _) (degree_layer ev hu _ _) z x

variable [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] [∀ s, Fintype (Z s)]

/-- The unnormalized contribution from a branch to the mean of an observable. -/
noncomputable def branchMean (ev : Interpretation G) (c : Circuit Γ G X Z)
    (ρ : Matrix (Config X) (Config X) ℂ) (A : Matrix (Config Z) (Config Z) ℂ)
    (p : c.Index) : ℂ :=
  (c.kraus ev p * ρ * (c.kraus ev p)ᴴ * A).trace

/-- For a fixed readout the branch means sum to the usual trace pairing. -/
theorem sum_branchMean (ev : Interpretation G) (c : Circuit Γ G X Z)
    (ρ : Matrix (Config X) (Config X) ℂ) (A : Matrix (Config Z) (Config Z) ℂ) :
    (∑ p, c.branchMean ev ρ A p) = (c.map ev ρ * A).trace := by
  rw [map, KrausFamily.map_apply, Matrix.sum_mul, Matrix.trace_sum]
  rfl

open scoped ComplexOrder in
/-- A norm-one test contributes at most the branch probability. -/
theorem norm_branchMean_le_prob [∀ s, DecidableEq (Z s)] (ev : Interpretation G)
    (c : Circuit Γ G X Z) {ρ : Matrix (Config X) (Config X) ℂ} {A : Matrix (Config Z) (Config Z) ℂ}
    (hρ : ρ.PosSemidef) (ha : ‖A‖ ≤ 1) (p : c.Index) :
    ‖c.branchMean ev ρ A p‖ ≤ c.prob ev ρ p := by
  have h := hρ.mul_mul_conjTranspose_same (c.kraus ev p)
  exact (h.norm_trace_mul_le A).trans (mul_le_of_le_one_right
    (Complex.nonneg_iff.mp h.trace_nonneg).1 ha)

variable (c : Circuit Γ (GateSum G (Oracle β)) X Z)
    (ρ : Matrix (Config X) (Config X) ℂ) (A : c.Index → Matrix (Config Z) (Config Z) ℂ)

/-- The mean of any fixed branch observable has degree at most twice
the number of queries on that branch. -/
theorem degree_branchMean (hu : Oracle.LinearEntries U) (p : c.Index) :
    Oracle.Degree (2 * c.branchQueries p)
      (fun b ↦ c.branchMean (ev.sum (Oracle.ev (U b))) ρ (A p) p) := by
  let K (b : ι → Bool) := c.kraus (ev.sum (Oracle.ev (U b))) p
  have hk : ∀ i j, Oracle.Degree (c.branchQueries p) (fun b ↦ K b i j) := c.degree_kraus ev hu p
  have hh : ∀ i j, Oracle.Degree (c.branchQueries p) (fun b ↦ (K b)ᴴ i j) :=
    fun i j ↦ (hk j i).conj
  have hf := Oracle.Degree.matrix_mul (Oracle.Degree.matrix_mul (Oracle.Degree.matrix_mul hk
    (B := fun _ ↦ ρ) (fun i j ↦ Oracle.Degree.const (d := 0) _)) hh)
    (B := fun _ ↦ A p) (fun i j ↦ Oracle.Degree.const (d := 0) _)
  rw [two_mul]
  exact Oracle.Degree.sum _ (F := fun i b ↦ (K b * ρ * (K b)ᴴ * A p) i i)
    (fun i _ ↦ hf i i)

/-- The mean of a readout chosen separately for each outcome path. -/
noncomputable def readoutMean (ev : Interpretation G) (c : Circuit Γ G X Z)
    (ρ : Matrix (Config X) (Config X) ℂ)
    (A : c.Index → Matrix (Config Z) (Config Z) ℂ) : ℂ :=
  ∑ p, c.branchMean ev ρ (A p) p

/-- Probability-weighted cost for a given interpretation and input. -/
noncomputable def expectedQueries (ev : Interpretation (GateSum G (Oracle β)))
    (c : Circuit Γ (GateSum G (Oracle β)) X Z) (ρ : Matrix (Config X) (Config X) ℂ) : ℝ :=
  ∑ p, c.prob ev ρ p * (c.branchQueries p : ℝ)

variable [Fintype ι] [DecidableEq ι] {D : Finset ι}

/-- Every branch using fewer than half as many calls as selected bits
has zero correlation with parity, for every fixed observable. -/
theorem branch_parity_eq_zero (hu : Oracle.LinearEntries U) (p : c.Index)
    (hp : 2 * c.branchQueries p < D.card) :
    ∑ b, Oracle.parityOn D b * c.branchMean (ev.sum (Oracle.ev (U b))) ρ (A p) p = 0 :=
  (c.degree_branchMean ev ρ A hu p).sum_parity_eq_zero hp

/-- The usual parity lower bound, assuming just a nonzero correlation
on the uniform input distribution. -/
theorem parity_le_queryCount (hu : Oracle.LinearEntries U)
    (h : (∑ b, Oracle.parityOn D b * c.readoutMean (ev.sum (Oracle.ev (U b))) ρ A) ≠ 0) :
    D.card ≤ 2 * c.queryCount := by
  by_contra! hq
  apply h
  simp only [readoutMean, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun p _ ↦ c.branch_parity_eq_zero ev ρ A hu p
    ((Nat.mul_le_mul_left 2 (c.branchQueries_le p)).trans_lt hq)

omit [Fintype ι] [DecidableEq ι] in
/-- Pointwise error strictly less than one forces parity correlation.
The simulator may use arbitrary complex output operators. -/
theorem parity_le_queryCount_of_error [Finite ι] (hu : Oracle.LinearEntries U)
    (h : ∀ b, ‖c.readoutMean (ev.sum (Oracle.ev (U b))) ρ A - Oracle.parityOn D b‖ < 1) :
    D.card ≤ 2 * c.queryCount := by
  classical
  let := Fintype.ofFinite ι
  apply c.parity_le_queryCount ev ρ A hu
  exact Oracle.parity_correlation h

omit [Fintype ι] [DecidableEq ι] in
/-- A version directly in terms of the circuit's output state. -/
theorem parity_le_queryCount_of_map [Finite ι] (B : Matrix (Config Z) (Config Z) ℂ)
    (hu : Oracle.LinearEntries U)
    (h : ∀ b, ‖(c.map (ev.sum (Oracle.ev (U b))) ρ * B).trace - Oracle.parityOn D b‖ < 1) :
    D.card ≤ 2 * c.queryCount := by
  apply c.parity_le_queryCount_of_error ev ρ (fun _ ↦ B) hu
  simpa only [readoutMean, sum_branchMean] using h

variable [∀ s, DecidableEq (Z s)]

open scoped ComplexOrder

/-- **Distribution of the cost.** Uniform parity correlation times any
lower bound for the cost of a long path is at most the average cost.
Take the indicator of reaching half the input length to bound that tail.
Both sums are unnormalized. -/
theorem parity_cost (hu : Oracle.LinearEntries U) (hρ : ρ.PosSemidef)
    (ha : ∀ p, ‖A p‖ ≤ 1) {w : ℕ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hw : ∀ q, 0 ≤ w q) (hc : ∀ q, D.card ≤ 2 * q → R ≤ w q) :
    (∑ b, (Oracle.parityOn D b * c.readoutMean (ev.sum (Oracle.ev (U b))) ρ A).re) * R ≤
      ∑ b, ∑ p, c.prob (ev.sum (Oracle.ev (U b))) ρ p * w (c.branchQueries p) := by
  simp only [readoutMean, Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_comm, Finset.sum_mul, Finset.sum_comm (s := Finset.univ)
    (t := Finset.univ (α := c.Index))]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hp (b : ι → Bool) :=
    c.norm_branchMean_le_prob (ev.sum (Oracle.ev (U b))) hρ (ha p) p
  by_cases hq : 2 * c.branchQueries p < D.card
  · rw [← Complex.re_sum, c.branch_parity_eq_zero ev ρ A hu p hq, Complex.zero_re, zero_mul]
    exact Finset.sum_nonneg fun b _ ↦ mul_nonneg ((norm_nonneg _).trans (hp b)) (hw _)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ ↦ mul_le_mul ?_ (hc _ (le_of_not_gt hq))
    hR ((norm_nonneg _).trans (hp b))
  exact (Complex.re_le_norm _).trans (by rw [norm_mul, Oracle.norm_parity, one_mul]; exact hp b)

/-- If the mean absolute error is ε under uniform random bits, the
expected number of queries is at least (1−ε) times half the selected size
rounded up before multiplication.
The bound includes internal randomization and variable stopping times. -/
theorem parity_le_expectedQueries (hu : Oracle.LinearEntries U) (hρ : ρ.PosSemidef)
    (ha : ∀ p, ‖A p‖ ≤ 1) :
    (∑ b, (1 - ‖c.readoutMean (ev.sum (Oracle.ev (U b))) ρ A - Oracle.parityOn D b‖)) *
      (↑((D.card + 1) / 2) : ℝ) ≤
        ∑ b, c.expectedQueries (ev.sum (Oracle.ev (U b))) ρ := by
  refine le_trans (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun b _ ↦
    Oracle.re_parity_lower (D := D) b (c.readoutMean (ev.sum (Oracle.ev (U b))) ρ A))
      (by positivity : 0 ≤ (↑((D.card + 1) / 2) : ℝ))) ?_
  refine c.parity_cost ev ρ A (D := D) hu hρ ha (w := fun q ↦ q) (by positivity)
    (fun q ↦ by positivity) ?_
  intro q hq
  exact_mod_cast (show (D.card + 1) / 2 ≤ q by omega)

end Circuit

/-- A bounded real-valued output depending only on records in D. -/
def Readout (D : Finset ι) (f : (ι → Bool) → ℂ) : Prop :=
  (∀ b, star (f b) = f b ∧ ‖f b‖ ≤ 1) ∧
    ∀ b b', (∀ i ∈ D, b i = b' i) → f b = f b'

variable [Fintype ι] {f : (ι → Bool) → ℂ}

open scoped ComplexOrder

/-- Lower bounds for output means using any degree-one oracle, including
the XOR oracle. The first inequality uses worst-case queries. In the
second, divide both sums by the number of strings to obtain the bound
in terms of uniform mean absolute error and expected queries. -/
def QueryLowerBound (f : (ι → Bool) → ℂ) (N : ℕ) [DecidableEq ι] : Prop :=
  ∀ {S β : Type} [Fintype S] [DecidableEq S] {Γ : Geometry S}
    {G : Finset S → (S → Type) → (S → Type) → Type 1} [GateFamily G]
    {P Z : S → Type} [∀ s, Fintype (P s)] [∀ s, DecidableEq (P s)]
    [∀ s, Fintype (Z s)] [∀ s, DecidableEq (Z s)]
    (c : Circuit Γ (GateSum G (Oracle β)) P Z) (ev : Interpretation G)
    (ρ : Matrix (Config P) (Config P) ℂ) (A : c.Index → Matrix (Config Z) (Config Z) ℂ)
    {M : (ι → Bool) → Matrix β β ℂ}, Oracle.LinearEntries M →
    let err b := ‖c.readoutMean (ev.sum (Oracle.ev (M b))) ρ A - f b‖
    ((∀ b, err b < 1) → N ≤ c.queryCount) ∧
    (ρ.PosSemidef → (∀ p, ‖A p‖ ≤ 1) →
      (∑ b, (1 - err b)) * N ≤ ∑ b, c.expectedQueries (ev.sum (Oracle.ev (M b))) ρ)

/-- The lower bound includes arbitrary adaptive processing and mixed inputs. -/
theorem Oracle.parity_lower [DecidableEq ι] (D : Finset ι) :
    QueryLowerBound (Oracle.parityOn D) ((D.card + 1) / 2) := by
  intro S β _ _ Γ G _ P Z _ _ _ _ c ev ρ A M hM err
  constructor
  · intro he
    have := c.parity_le_queryCount_of_error ev ρ A (D := D) hM he
    omega
  exact fun hρ hA ↦ c.parity_le_expectedQueries ev ρ A (D := D) hM hρ hA

namespace Oracle

variable [DecidableEq ι]

/-- One site per queried address. -/
abbrev registers (D : Finset ι) := fun _ : ↥D ↦ ι × Bool

/-- One XOR call on each register, in a single parallel layer. -/
def parallelLayer (D : Finset ι) : Layer (Geometry.sites ↥D)
    (GateSum KrausGate (Oracle (ι × Bool))) (registers D) (registers D) where
  cells := Finset.univ
  pairwiseDisjoint := by
    intro i _ j _ hij
    exact Finset.disjoint_singleton.mpr hij
  gate i := .inr (.call (Layer.singletonEquiv (registers D) i.val).symm)
  onsite i := (i.property (Finset.mem_biUnion.mpr
    ⟨i.val,Finset.mem_univ _,Finset.mem_singleton_self _⟩)).elim

/-- The nonadaptive circuit for a set of addresses D. -/
def parallel (D : Finset ι) := Circuit.ofLayer (parallelLayer D)

/-- Parallel update of every answer bit. -/
def parallelPerm (D : Finset ι) (b : ι → Bool) : Equiv.Perm (Config (registers D)) :=
  Equiv.piCongrRight fun _ ↦ xorPerm b

variable (D : Finset ι)

/-- Parallel calls are counted separately. -/
theorem queryCount_parallel : (parallel D).queryCount = D.card := by
  unfold parallel Circuit.queryCount Circuit.ofLayer
  rw [Circuit.total]
  have he : (Finset.univ.sup fun _ : (parallelLayer D).Index ↦ 0) = (0 : ℕ) :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ ↦ le_rfl)
  simp only [Circuit.total_done, he, add_zero, Layer.cellCost]
  change (∑ _ : ↥(Finset.univ : Finset ↥D), (1 : ℕ)) = D.card
  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_coe,
    Finset.card_univ, Fintype.card_coe]

omit [Fintype ι] in
private theorem no_free : IsEmpty (parallelLayer D).Free :=
  ⟨fun i ↦ i.property (Finset.mem_biUnion.mpr
    ⟨i.val,Finset.mem_univ _,Finset.mem_singleton_self _⟩)⟩

private theorem parallel_entry (b : ι → Bool) (i : (parallelLayer D).Index)
    (x y : Config (registers D)) :
    (parallelLayer D).kraus (KrausGate.ev.sum (Oracle.ev (bitQuery b))) i x y =
      (parallelPerm D b).permMatrix ℂ x y := by
  have := no_free D
  rw [Layer.kraus_apply, Fintype.prod_empty (ι := (parallelLayer D).Free), mul_one]
  change (∏ a : ↥(Finset.univ : Finset ↥D), bitQuery b (x a.val) (y a.val)) = _
  simp only [bitQuery, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, Fintype.prod_ite_zero, Finset.prod_const_one]
  refine if_congr ⟨fun h ↦ funext fun j ↦ h ⟨j,Finset.mem_univ _⟩,
    fun h j ↦ congrFun h j.val⟩ rfl rfl

/-- The circuit acts by a unitary permutation on the entire register,
including arbitrary superpositions of addresses. -/
theorem parallel_map (b : ι → Bool) (ρ : Matrix (Config (registers D)) (Config (registers D)) ℂ) :
    (parallel D).map (KrausGate.ev.sum (Oracle.ev (bitQuery b))) ρ =
      (parallelPerm D b).permMatrix ℂ * ρ * ((parallelPerm D b).permMatrix ℂ)ᴴ := by
  have := no_free D
  let : Unique (parallelLayer D).Index := {
    default := (fun _ ↦ (), fun j ↦ isEmptyElim j)
    uniq := fun i ↦ Prod.ext (funext fun j ↦ Subsingleton.elim (α := Unit) (i.1 j) ())
      (funext fun j ↦ isEmptyElim j) }
  rw [parallel, Circuit.map_ofLayer, KrausFamily.map_apply]
  change ∑ i : (parallelLayer D).Index, _ = _
  rw [Fintype.sum_unique]
  simp only [Layer.krausFamily]
  rw [Matrix.ext (parallel_entry D b default)]

/-- Basis state storing the requested addresses and their answers. -/
def answer (b : ι → Bool) : Config (registers D) → ℂ :=
  Pi.single (fun i : ↥D ↦ (i.val,b i.val)) 1

private theorem parallel_answer (b : ι → Bool) :
    (parallelPerm D b).permMatrix ℂ *ᵥ answer D (fun _ ↦ false) = answer D b := by
  rw [permMatrix_mulVec]
  funext x
  simp only [answer, Function.comp_apply, Pi.single_apply]
  refine if_congr ?_ rfl rfl
  rw [← Equiv.eq_symm_apply]
  change (x = fun i ↦ (i.val,false ^^ b i.val)) ↔ _
  simp

/-- Reading the second component of each output register. -/
def extract (x : Config (registers D)) (i : ι) : Bool :=
  if hi : i ∈ D then (x ⟨i,hi⟩).2 else false

end Oracle

open Oracle

/-- A nonadaptive readout is attained by a parallel quantum query circuit,
a fixed basis state and a norm-bounded Hermitian diagonal observable. -/
theorem Readout.parallel {D : Finset ι} [DecidableEq ι] (h : Readout D f) :
    let c := Oracle.parallel D
    let ψ := answer D (fun _ ↦ false)
    let ρ := vecMulVec ψ (star ψ)
    let A := diagonal (fun z ↦ f (extract D z))
    c.queryCount = D.card ∧ ρ.PosSemidef ∧ ρ.trace = 1 ∧ A.IsHermitian ∧ ‖A‖ ≤ 1 ∧
      ∀ b, (c.map (KrausGate.ev.sum (Oracle.ev (bitQuery b))) ρ * A).trace = f b := by
  intro c ψ ρ A
  refine ⟨queryCount_parallel D, Matrix.posSemidef_vecMulVec_self_star _, ?_,
    Matrix.isHermitian_diagonal_iff.mpr (fun z ↦ (h.1 _).1), ?_, fun b ↦ ?_⟩
  · unfold ρ ψ
    rw [trace_vecMulVec, answer, Pi.star_single, star_one,
      dotProduct_single, Pi.single_eq_same, mul_one]
  · rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i ↦ (h.1 _).2
  unfold c ρ ψ A
  rw [parallel_map, mul_vecMulVec, vecMulVec_mul, ← star_mulVec, parallel_answer,
    trace_vecMulVec_mul, answer, Pi.star_single, star_one, single_dotProduct, one_mul,
    mulVec_diagonal, Pi.single_eq_same, mul_one]
  exact h.2 _ _ (fun i hi ↦ by simp [extract, hi])

end QuantumCircuit
