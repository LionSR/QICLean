/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.OptimalSignal

/-!
# Cooperative signalling across weighted layers

Crossing edges of arbitrary strengths can implement a single logical pulse
at the *sum* of their strengths, including on nonsymmetric networks. Each
layer is coordinated by preparing an encoded Pauli axis from initialized
qubits. The inverse schedule restores them, so costs add over cuts. We
charge for every operation used to encode or decode. No instantaneous
local rotations, prior shared correlations or measurements are assumed.

## Main results

* `isEvolution` proves the universal bound using the total strength at each cut.
* `covers_of_depth` bounds the charge by parallel depth, including shared parents.
* `Covers.simulate_product` implements any product of Hermitian unitary axes as a pulse on
  the initialized subspace. The two root axes are independent of the auxiliary frame.
* `simulate_sweep` composes these physical schedules without accumulating error.
* `exists_dominating_broadcast` gives a comparison for every signal threshold.
* `copies_of_covers` encodes one axis coherently on every distinguished site.
* `broadcast_one` achieves simultaneous perfect readout in the stated time.

## References

* Z. Eldredge et al., arXiv:1612.02442, for coherent fanout by two-body interactions.
* M. C. Tran et al., arXiv:2010.02930, (6), for phase accumulation across encoded blocks.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody.WeakLink

/-- An undirected finite network presented with its edges oriented in
nondecreasing column order. A pair may occur more than once. -/
structure LayeredGraph (V E : Type*) where
  /-- Column of each vertex. -/
  col : V → ℕ
  /-- The first endpoint. -/
  src : E → V
  /-- The other endpoint. -/
  dst : E → V
  /-- Available interaction norm per edge. -/
  weight : E → ℝ
  /-- Nonnegative strengths. -/
  nonneg : ∀ e, 0 ≤ weight e
  /-- Edges within a column or crossing one cut. -/
  order : ∀ e, col (src e) ≤ col (dst e)
  /-- There are no jumps across a column. -/
  range : ∀ e, col (dst e) ≤ col (src e) + 1

namespace LayeredGraph

universe l

variable {V : Type l} {E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
  (G : LayeredGraph V E) {a b i : ℕ}

/-- The support of one interaction. -/
def pair (e : E) : Finset V := {G.src e, G.dst e}

/-- Edges crossing the cut at column i. -/
noncomputable def cut (i : ℕ) : Finset E := crossingTerms G.pair (left G.col i)

/-- Total interaction strength available across a cut. -/
noncomputable def capacity (i : ℕ) : ℝ := ∑ e ∈ G.cut i, G.weight e

/-- Each instantaneous Hamiltonian is a sum of two-site terms within the
individual edge budgets. Edges are allowed to operate simultaneously. -/
def Allowed {Y : V → Type*} [∀ x, Fintype (Y x)] [∀ x, DecidableEq (Y x)]
    (H : Matrix (Config Y) (Config Y) ℂ) : Prop :=
  ∃ A : E → Matrix (Config Y) (Config Y) ℂ, H = ∑ e, A e ∧
    ∀ e, (A e).IsHermitian ∧ A e ∈ supportedOperators Y (G.pair e) ∧ ‖A e‖ ≤ G.weight e

/-- Every crossing edge goes from column i−1 to column i. -/
theorem mem_cut {e : E} :
    e ∈ G.cut i ↔ G.col (G.src e) + 1 = i ∧ G.col (G.dst e) = i := by
  have h := G.order e
  have h' := G.range e
  rw [cut, mem_crossingTerms]
  simp only [pair, Finset.mem_insert, Finset.mem_singleton, left,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
  · rintro ⟨hx, hy⟩
    exact ⟨⟨_, Or.inl rfl, by omega⟩, _, Or.inr rfl, by omega⟩

/-- All capacities are nonnegative. -/
theorem capacity_nonneg (i : ℕ) : 0 ≤ G.capacity i :=
  Finset.sum_nonneg fun e _ ↦ G.nonneg e

section Controls

variable {Y : V → Type*} [∀ x, Fintype (Y x)] [∀ x, DecidableEq (Y x)]
  {G : LayeredGraph V E} {H : Matrix (Config Y) (Config Y) ℂ}

/-- Terms can be turned off independently. -/
theorem allowed_sum (D : Finset E) (A : E → Matrix (Config Y) (Config Y) ℂ)
    (h : ∀ e ∈ D, (A e).IsHermitian ∧ A e ∈ supportedOperators Y (G.pair e) ∧
      ‖A e‖ ≤ G.weight e) : G.Allowed (∑ e ∈ D, A e) := by
  classical
  refine ⟨fun e ↦ if e ∈ D then A e else 0, ?_, fun e ↦ ?_⟩
  · rw [← Finset.sum_filter]
    simp
  by_cases he : e ∈ D
  · simpa [he] using h e he
  simp [he, G.nonneg e, Matrix.IsHermitian]

/-- The sum is Hermitian. -/
theorem Allowed.hermitian (h : G.Allowed H) : H.IsHermitian := by
  obtain ⟨A, rfl, ha⟩ := h
  rw [Matrix.IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun e _ ↦ (ha e).1.eq

/-- Sign reversal preserves the individual budgets. -/
theorem Allowed.neg (h : G.Allowed H) : G.Allowed (-H) := by
  obtain ⟨A, rfl, ha⟩ := h
  refine ⟨fun e ↦ -A e, by rw [Finset.sum_neg_distrib], fun e ↦ ?_⟩
  exact ⟨(ha e).1.neg, neg_mem (ha e).2.1, (norm_neg _).le.trans (ha e).2.2⟩

/-- The cut constraints hold with the sum of edge capacities, for arbitrary
site dimensions and an arbitrary time dependence of the allowed Hamiltonians. -/
theorem isEvolution {T : ℝ} {U : ℝ → Matrix (Config Y) (Config Y) ℂ}
    (h : PulseControl G.Allowed T U) (ht : 0 ≤ T) :
    IsEvolution G.col G.capacity T U := by
  refine PulseControl.isEvolution h ht ?_
  rintro _ ⟨A, rfl, hA⟩
  let Φ : Interaction Y G.pair := ⟨A, fun e ↦ (hA e).2.1⟩
  have hh : ∀ e, (Φ.term e).IsHermitian := fun e ↦ (hA e).1
  refine ⟨Interaction.isHermitian_hamiltonian hh, fun i _ ↦ HasBond.of_interaction hh ?_ ?_⟩
  · intro e x hx y hy
    have h₁ := G.order e
    have h₂ := G.range e
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
  · exact (norm_sum_le (G.cut i) A).trans (Finset.sum_le_sum fun e _ ↦ (hA e).2.2)

/-- Increasing any edge budgets preserves every admissible evolution. -/
theorem control_mono {G' : LayeredGraph V E} {T : ℝ}
    {U : ℝ → Matrix (Config Y) (Config Y) ℂ} (hu : PulseControl G.Allowed T U)
    (hp : ∀ e, G.pair e = G'.pair e) (hw : ∀ e, G.weight e ≤ G'.weight e) :
    PulseControl G'.Allowed T U := by
  refine ⟨hu.start, hu.lip, hu.unitary, ?_⟩
  filter_upwards [hu.generator] with s hs hst
  obtain ⟨H, ⟨A, rfl, ha⟩, hd⟩ := hs hst
  refine ⟨_, ⟨A, rfl, fun e ↦ ?_⟩, hd⟩
  exact ⟨(ha e).1, hp e ▸ (ha e).2.1, (ha e).2.2.trans (hw e)⟩

end Controls

/-- One distinguished site per occupied layer. Values of v on unused
columns do not matter. -/
def roots (v : ℕ → V) : Finset V :=
  Finset.univ.filter fun x ↦ x = v (G.col x)

/-- Grow a forest from the distinguished sites in rounds. Each new site
in the round chooses one parent already present in the same column.
Parents may be shared. A round costs π/(4j) if every chosen edge can
supply strength j. -/
inductive Grow (v : ℕ → V) : Finset V → ℝ → Prop
  | roots : Grow v (G.roots v) 0
  | spread {S T : Finset V} {t j : ℝ} : Grow v S t → 0 < j →
      (∀ y ∈ T, y ∉ S ∧ ∃ x ∈ S, G.col x = G.col y ∧ ∃ e, G.pair e = {x, y} ∧
        j ≤ G.weight e) → Grow v (T ∪ S) (t + Real.pi / 4 * j⁻¹)

/-- A forest reaching both endpoints of every positive edge across cut i. -/
def Covers (v : ℕ → V) (i : ℕ) (C : ℝ) : Prop :=
  ∃ S : Finset V, G.Grow v S C ∧
    ∀ e ∈ G.cut i, 0 < G.weight e → G.src e ∈ S ∧ G.dst e ∈ S

variable {G} {v : ℕ → V} {S : Finset V} {t : ℝ} {x y : V}

omit [Fintype E] in
/-- All roots remain covered. -/
theorem Grow.subset (h : G.Grow v S t) : G.roots v ⊆ S := by
  induction h with
  | roots => exact Finset.Subset.refl _
  | spread _ _ _ ih => exact ih.trans Finset.subset_union_right

omit [Fintype E] in
/-- The internal coordination cost is nonnegative. -/
theorem Grow.nonneg (h : G.Grow v S t) : 0 ≤ t := by
  induction h with
  | roots => exact le_refl _
  | spread _ _ _ ih => positivity

omit [Fintype E] in
/-- A serial step is a round with a single child. -/
theorem Grow.step {e : E} (h : G.Grow v S t) (hx : x ∈ S) (hy : y ∉ S)
    (he : G.pair e = {x, y}) (hc : G.col x = G.col y) (hj : 0 < G.weight e) :
    G.Grow v (insert y S) (t + Real.pi / 4 * (G.weight e)⁻¹) := by
  rw [← Finset.singleton_union]
  refine h.spread hj ?_
  intro z hz
  obtain rfl := Finset.mem_singleton.mp hz
  exact ⟨hy, x, hx, hc, e, he, le_rfl⟩

local notation "Q" => (fun _ : V ↦ Fin 2)
local notation "Op" => Matrix (Config Q) (Config Q) ℂ
local notation "QubitOp" => Matrix (Fin 2) (Fin 2) ℂ

/-- Two anticommuting Pauli axes, independent of the choice of basis. -/
structure Frame (X Z : QubitOp) : Prop where
  /-- X is unitary. -/
  ux : X ∈ unitaryGroup (Fin 2) ℂ
  /-- Z is unitary. -/
  uz : Z ∈ unitaryGroup (Fin 2) ℂ
  /-- X is Hermitian. -/
  hx : X.IsHermitian
  /-- Z is Hermitian. -/
  hz : Z.IsHermitian
  /-- The axes anticommute. -/
  anti : Z * X = -(X * Z)

variable {X Z : QubitOp}

private structure Axes (G : LayeredGraph V E) (v : ℕ → V) (Z : QubitOp)
    (D : V → QubitOp) : Prop where
  gate : ∀ x, (D x).IsHermitian ∧ D x ∈ unitaryGroup (Fin 2) ℂ
  aux : ∀ x ∉ G.roots v, D x = Z

variable {D : V → QubitOp}

private noncomputable def axis (D : V → QubitOp) (x : V) : Op :=
  placeAt x (D x)

private theorem axis_mem (D : V → QubitOp) (x : V) :
    axis D x ∈ supportedOperators Q {x} :=
  placeAt_mem_supportedOperators _ _

omit [Fintype E] in
private theorem Axes.unitary (h : G.Axes v Z D) (x : V) :
    (axis D x).IsHermitian ∧ axis D x ∈ unitary Op :=
  ⟨isHermitian_placeAt (h.gate x).1, placeAt_mem_unitaryGroup (h.gate x).2⟩

/-- A product of Hermitian unitary operators at two distinct sites is
a supported Hermitian involution of norm at most one. -/
theorem pauli_product {A B : Op}
    (ha : A.IsHermitian ∧ A ∈ unitary Op) (hb : B.IsHermitian ∧ B ∈ unitary Op)
    (hA : A ∈ supportedOperators Q {x}) (hB : B ∈ supportedOperators Q {y}) (hxy : x ≠ y) :
    (A * B).IsHermitian ∧ A * B * (A * B) = 1 ∧ A * B ∈ supportedOperators Q {x, y} ∧
      ‖A * B‖ ≤ 1 := by
  have hu : A * B ∈ unitary Op := mul_mem ha.2 hb.2
  have hh : (A * B).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_mul, hb.1.eq, ha.1.eq]
    exact (commute_of_mem_supportedOperators_of_disjoint hA hB
      (Finset.disjoint_singleton.mpr hxy)).eq.symm
  refine ⟨hh, ?_, mul_mem (supportedOperators_mono (by simp) hA)
    (supportedOperators_mono (by simp) hB), CStarRing.norm_le_one_of_mem_unitary hu⟩
  simpa only [star_eq_conjTranspose, hh.eq] using Unitary.mul_star_self_of_mem hu

private theorem Frame.gate (f : Frame X Z) (y : V) :
    (placeAt (X := Q) y X).IsHermitian ∧ placeAt y X ∈ unitary Op :=
  ⟨isHermitian_placeAt f.hx, placeAt_mem_unitaryGroup f.ux⟩

omit [Fintype E] in
private theorem copy_term (f : Frame X Z) (d : G.Axes v Z D) (hxy : x ≠ y) :
    let A := axis D x * placeAt y X
    A.IsHermitian ∧ A * A = 1 ∧ A ∈ supportedOperators Q {x, y} ∧ ‖A‖ ≤ 1 := by
  have h := pauli_product (d.unitary x) (f.gate y) (axis_mem D x)
    (placeAt_mem_supportedOperators (X := Q) y X) hxy
  exact h

omit [Fintype E] in
private theorem weighted {e : E} {A : Op} (ha : A.IsHermitian)
    (hA : A ∈ supportedOperators Q (G.pair e)) (hn : ‖A‖ ≤ 1) :
    (G.weight e • A).IsHermitian ∧ G.weight e • A ∈ supportedOperators Q (G.pair e) ∧
      ‖G.weight e • A‖ ≤ G.weight e := by
  refine ⟨ha.smul (IsSelfAdjoint.all _), ?_, ?_⟩
  · rw [← Complex.coe_smul]
    exact (supportedOperators Q _).smul_mem hA _
  · rw [norm_smul, Real.norm_of_nonneg (G.nonneg e)]
    exact mul_le_of_le_one_right (G.nonneg e) hn

/-- Each auxiliary vertex is initialized in the +1 eigenspace of i Z X.
The distinguished sites are unrestricted. -/
def Ready (G : LayeredGraph V E) (v : ℕ → V) (X Z : QubitOp) (φ : Config Q → ℂ) : Prop :=
  ∀ z ∉ G.roots v, placeAt (X := Q) z (Complex.I • (Z * X)) *ᵥ φ = φ

omit [Fintype E] in
/-- Any operation on the distinguished sites preserves the initialization. -/
theorem Ready.apply {φ : Config Q → ℂ} (h : G.Ready v X Z φ) {A : Op}
    (ha : A ∈ supportedOperators Q (G.roots v)) :
    G.Ready v X Z (A *ᵥ φ) := by
  intro z hz
  have hc := commute_of_mem_supportedOperators_of_disjoint ha
    (placeAt_mem_supportedOperators z (Complex.I • (Z * X)))
    (Finset.disjoint_singleton_right.mpr hz)
  rw [mulVec_mulVec, ← hc.eq, ← mulVec_mulVec, h z hz]

private def Encodes (G : LayeredGraph V E) (v : ℕ → V) (X Z : QubitOp)
    (D : V → QubitOp) (S : Finset V) (F : Op) : Prop :=
  ∀ φ, G.Ready v X Z φ → ∀ z ∈ S,
    axis D z *ᵥ (F *ᵥ φ) = F *ᵥ (axis D (v (G.col z)) *ᵥ φ)

private theorem axis_comm (D : V → QubitOp) (z x : V) :
    Commute (axis D z) (axis D x) := by
  by_cases h : z = x
  · rw [h]
  exact commute_of_mem_supportedOperators_of_disjoint (axis_mem _ _) (axis_mem _ _)
    (Finset.disjoint_singleton.mpr h)

private theorem copy_generator_anti (f : Frame X Z) {A : Op}
    (h : Commute A (placeAt y Z)) :
    A * placeAt y X * placeAt y Z = -(placeAt y Z * (A * placeAt y X)) := by
  rw [← mul_assoc (placeAt (X := Q) y Z), ← h.eq, mul_assoc, mul_assoc,
    ← placeAt_mul, ← placeAt_mul, f.anti, placeAt_neg, mul_neg, neg_neg]

private theorem copy_pulse (f : Frame X Z) {A : Op} {j : ℝ} (hj : 0 < j)
    (hc : Commute A (placeAt y Z))
    (hh : (A * placeAt y X).IsHermitian) (hs : A * placeAt y X * (A * placeAt y X) = 1) :
    let P := involutionPulse (A * placeAt y X) j (Real.pi / 4 * j⁻¹)
    placeAt y Z * P = P * A * placeAt y (Complex.I • (Z * X)) := by
  let P := involutionPulse (A * placeAt y X) j (Real.pi / 4 * j⁻¹)
  have hp : P * Pᴴ = 1 := Unitary.mul_star_self_of_mem
    (involutionPulse_mem_unitary hh hs _ _)
  have he : Pᴴ * placeAt y Z * P = A * placeAt y (Complex.I • (Z * X)) := by
    unfold P
    rw [conjugate_pulse hh hs (copy_generator_anti f hc),
      show 2 * (j * (Real.pi / 4 * j⁻¹)) = Real.pi / 2 by field_simp; ring,
      Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, zero_add, one_smul,
      placeAt_smul, placeAt_mul, mul_smul_comm, ← mul_assoc (placeAt (X := Q) y Z),
      ← hc.eq, mul_assoc]
  change placeAt y Z * P = P * A * placeAt y (Complex.I • (Z * X))
  rw [mul_assoc P A, ← he, ← mul_assoc, ← mul_assoc, hp, one_mul]

omit [Fintype E] in
private theorem encodes_step (f : Frame X Z) (d : G.Axes v Z D)
    {F : Op} (hF : F ∈ supportedOperators Q S) (hf : G.Encodes v X Z D S F)
    (hS : G.roots v ⊆ S) (hx : x ∈ S) (hy : y ∉ S) (hc : G.col x = G.col y)
    {j : ℝ} (hj : 0 < j) :
    let A := axis D x
    let P := involutionPulse (A * placeAt y X) j (Real.pi / 4 * j⁻¹)
    G.Encodes v X Z D (insert y S) (P * F) := by
  let A := axis D x
  let P := involutionPulse (A * placeAt y X) j (Real.pi / 4 * j⁻¹)
  have hxy : x ≠ y := by rintro rfl; exact hy hx
  dsimp only
  intro φ hφ z hz
  change axis D z *ᵥ ((P * F) *ᵥ φ) = (P * F) *ᵥ _
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  rcases Finset.mem_insert.mp hz with hyz | hzS
  · subst z
    obtain ⟨hh, hs, _, _⟩ := copy_term f d hxy
    have h₁ := commute_of_mem_supportedOperators_of_disjoint (axis_mem D x)
      (placeAt_mem_supportedOperators (X := Q) y Z) (Finset.disjoint_singleton.mpr hxy)
    have h₂ := commute_of_mem_supportedOperators_of_disjoint hF
      (placeAt_mem_supportedOperators (X := Q) y (Complex.I • (Z * X)))
      (Finset.disjoint_singleton_right.mpr hy)
    have hZ : axis D y = placeAt y Z := by simp [axis, d.aux y (fun h ↦ hy (hS h))]
    rw [hZ, mulVec_mulVec, copy_pulse f hj h₁ hh hs, ← mulVec_mulVec,
      mulVec_mulVec φ, ← h₂.eq, ← mulVec_mulVec, ← mulVec_mulVec, hφ y (fun h ↦ hy (hS h)),
      hf φ hφ x hx, hc]
  · have hzy : z ≠ y := fun h ↦ hy (h ▸ hzS)
    have h := (axis_comm D z x).mul_right
      (commute_of_mem_supportedOperators_of_disjoint (axis_mem _ _)
        (placeAt_mem_supportedOperators (X := Q) y X) (Finset.disjoint_singleton.mpr hzy))
    have hp : Commute (axis D z) P := by
      unfold P A Commute SemiconjBy involutionPulse
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, h.eq]
    rw [mulVec_mulVec, hp.eq, ← mulVec_mulVec, hf φ hφ z hzS]

variable {j : ℝ} {T : Finset V} {p : V → V}

/-- Children outside S can all interact with their parents in S at the
same time. Parents may be shared and may use different local axes. -/
theorem fan_allowed [Nonempty V]
    (hX : X.IsHermitian ∧ X ∈ unitaryGroup (Fin 2) ℂ)
    (hD : ∀ x, (D x).IsHermitian ∧ D x ∈ unitaryGroup (Fin 2) ℂ) (hj : 0 < j)
    (hx : ∀ y ∈ T, p y ∈ S) (hy : ∀ y ∈ T, y ∉ S)
    (h : ∀ y ∈ T, ∃ e, G.pair e = {p y, y} ∧ j ≤ G.weight e) :
    G.Allowed (∑ y ∈ T, j • (placeAt (X := Q) (p y) (D (p y)) * placeAt y X)) := by
  classical
  rcases T.eq_empty_or_nonempty with he | ⟨z, hz⟩
  · subst T
    refine ⟨fun _ ↦ 0, by simp, fun e ↦ ?_⟩
    simp [G.nonneg e, Matrix.IsHermitian]
  obtain ⟨e₀, _⟩ := h z hz
  have : Nonempty E := ⟨e₀⟩
  choose! e he hw using h
  have hinj : Set.InjOn e T := by
    intro y hy' z hz' heq
    have hm : y ∈ G.pair (e z) := by rw [← heq, he y hy']; simp
    rw [he z hz', Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.resolve_left (fun hyz ↦ hy _ hy' (hyz.symm ▸ hx z hz'))
  let A := fun y ↦ j • (axis D (p y) * placeAt y X)
  let B := A ∘ Function.invFunOn e T
  have he' (y : V) (hy : y ∈ T) : B (e y) = A y := by
    exact congrArg A (hinj.leftInvOn_invFunOn hy)
  have ha : G.Allowed (∑ l ∈ T.image e, B l) := by
    apply allowed_sum
    intro l hl
    obtain ⟨y, hy', rfl⟩ := Finset.mem_image.mp hl
    have hn : p y ≠ y := fun h ↦ hy y hy' (h ▸ hx y hy')
    obtain ⟨hh, _, hm, ht⟩ := pauli_product
      ⟨isHermitian_placeAt (hD (p y)).1, placeAt_mem_unitaryGroup (hD (p y)).2⟩
      ⟨isHermitian_placeAt hX.1, placeAt_mem_unitaryGroup hX.2⟩
      (placeAt_mem_supportedOperators (X := Q) (p y) _) (placeAt_mem_supportedOperators y _) hn
    rw [he', he _ hy']
    · unfold A
      refine ⟨hh.smul (IsSelfAdjoint.all _), ?_, ?_⟩
      · rw [← Complex.coe_smul]
        exact (supportedOperators Q _).smul_mem hm _
      · rw [norm_smul, Real.norm_of_nonneg hj.le]
        exact (mul_le_of_le_one_right hj.le ht).trans (hw y hy')
    exact hy'
  rw [Finset.sum_image hinj, Finset.sum_congr rfl he'] at ha
  exact ha

/-- Two generators of the same fan commute, even with the same parent. -/
theorem copy_comm (D : V → QubitOp) (X : QubitOp) (p : V → V)
    (h₁ : p x ≠ y) (h₂ : x ≠ p y) (h₃ : x ≠ y) :
    Commute (placeAt (X := Q) (p x) (D (p x)) * placeAt x X)
      (placeAt (p y) (D (p y)) * placeAt y X) := by
  have ha := commute_of_mem_supportedOperators_of_disjoint (axis_mem D (p x))
    (placeAt_mem_supportedOperators (X := Q) y X) (Finset.disjoint_singleton.mpr h₁)
  have hb := commute_of_mem_supportedOperators_of_disjoint
    (placeAt_mem_supportedOperators (X := Q) x X)
    (axis_mem D (p y)) (Finset.disjoint_singleton.mpr h₂)
  have hc := commute_of_mem_supportedOperators_of_disjoint
    (placeAt_mem_supportedOperators (X := Q) x X)
    (placeAt_mem_supportedOperators (X := Q) y X) (Finset.disjoint_singleton.mpr h₃)
  exact ((axis_comm D (p x) (p y)).mul_right ha).mul_left (hb.mul_right hc)

omit [Fintype E] in
private theorem encodes_round (f : Frame X Z) (d : G.Axes v Z D) (hj : 0 < j)
    {F : Op} (hF : F ∈ supportedOperators Q S) (hf : G.Encodes v X Z D S F)
    (hS : G.roots v ⊆ S) (hx : ∀ y ∈ T, p y ∈ S) (hy : ∀ y ∈ T, y ∉ S)
    (hc : ∀ y ∈ T, G.col (p y) = G.col y) :
    let H := ∑ y ∈ T, j • (axis D (p y) * placeAt y X)
    let K := H.hermitianUnitaryPath (Real.pi / 4 * j⁻¹) * F
    K ∈ supportedOperators Q (T ∪ S) ∧ G.Encodes v X Z D (T ∪ S) K := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, hermitianUnitaryPath, smul_zero, NormedSpace.exp_zero,
      one_mul, Finset.empty_union]
    exact ⟨hF, hf⟩
  | @insert y T hyt ih =>
    obtain ⟨hh, he⟩ := ih (fun z hz ↦ hx _ (Finset.mem_insert_of_mem hz))
      (fun z hz ↦ hy _ (Finset.mem_insert_of_mem hz))
      (fun z hz ↦ hc _ (Finset.mem_insert_of_mem hz))
    have hyy := Finset.mem_insert_self y T
    have hu := hx _ hyy
    have hv := hy _ hyy
    have hp : p y ≠ y := fun h ↦ hv (h ▸ hu)
    obtain ⟨_, hs, hm, _⟩ := copy_term f d hp
    have hcomm : Commute (j • (axis D (p y) * placeAt y X))
        (∑ z ∈ T, j • (axis D (p z) * placeAt z X)) := by
      refine Commute.sum_right _ _ _ fun z hz ↦ ?_
      have h₁ : p y ≠ z := fun h ↦ hy _ (Finset.mem_insert_of_mem hz) (h ▸ hu)
      have h₂ : y ≠ p z := fun h ↦ hv (h.symm ▸ hx _ (Finset.mem_insert_of_mem hz))
      have h₃ : y ≠ z := fun h ↦ hyt (h.symm ▸ hz)
      exact ((copy_comm D X p h₁ h₂ h₃).smul_left j).smul_right j
    have hp' : p y ∈ T ∪ S := Finset.mem_union_right _ hu
    have hy' : y ∉ T ∪ S := by simp [hyt, hv]
    dsimp only
    rw [Finset.sum_insert hyt, hermitianUnitaryPath_add_of_commute _ _ hcomm,
      path_involution hs, mul_assoc, Finset.insert_union]
    refine ⟨?_, encodes_step f d hh he (hS.trans Finset.subset_union_right) hp' hy' (hc _ hyy) hj⟩
    refine mul_mem (pulse_supported (supportedOperators_mono ?_ hm) _ _)
      (supportedOperators_mono (Finset.subset_insert _ _) hh)
    simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, hu]

private theorem Grow.encoder (h : G.Grow v S t) (f : Frame X Z) (d : G.Axes v Z D) :
    ∃ F : Op, Schedule G.Allowed t F ∧ F ∈ supportedOperators Q S ∧
      G.Encodes v X Z D S F := by
  classical
  induction h with
  | roots =>
    refine ⟨1, .nil, one_mem _, fun φ _ z hz ↦ ?_⟩
    have h : z = v (G.col z) := (Finset.mem_filter.mp hz).2
    rw [one_mulVec, one_mulVec, ← h]
  | @spread S T t j h hj ht ih =>
    obtain ⟨F, hF, hf, he⟩ := ih
    have : Nonempty V := ⟨v 0⟩
    choose! p hx hc hw using fun y hy ↦ (ht y hy).2
    have hy (y : V) (hy : y ∈ T) := (ht y hy).1
    have ha := fan_allowed (G := G) ⟨f.hx,f.ux⟩ d.gate hj hx hy hw
    have hr := encodes_round f d hj hf he h.subset hx hy hc
    exact ⟨_, hF.step ha ha.hermitian (by positivity), hr⟩

/-- Starting from arbitrary root states and initialized auxiliaries,
one schedule copies the Z axis of each root to its entire tree. -/
theorem Grow.copy (h : G.Grow v S t) (f : Frame X Z) :
    ∃ F : Op, Schedule G.Allowed t F ∧ ∀ φ, G.Ready v X Z φ → ∀ y ∈ S,
      placeAt y Z *ᵥ (F *ᵥ φ) = F *ᵥ (placeAt (v (G.col y)) Z *ᵥ φ) := by
  have hd : G.Axes v Z (fun _ ↦ Z) := ⟨fun _ ↦ ⟨f.hz,f.uz⟩, fun _ _ ↦ rfl⟩
  obtain ⟨F,hs,_,he⟩ := h.encoder f hd
  exact ⟨F,hs,he⟩

omit [Fintype E] in
/-- Each target at depth at most k has a parent at a strictly smaller
depth joined by an internal edge meeting the budget for its round,
unless already a root. Thus k parallel rounds suffice regardless of the
branching. Round m adds sites at depth m+1. -/
theorem grow_of_depth {k : ℕ} (depth : V → ℕ) {rate : ℕ → ℝ}
    (hj : ∀ m < k, 0 < rate m)
    (hp : ∀ y, depth y ≤ k → y ∉ G.roots v →
      ∃ x, depth x < depth y ∧ G.col x = G.col y ∧
        ∃ e, G.pair e = {x, y} ∧ rate (depth y - 1) ≤ G.weight e) :
    G.Grow v (G.roots v ∪ Finset.univ.filter fun y ↦ depth y ≤ k)
      (∑ m ∈ Finset.range k, Real.pi / 4 * (rate m)⁻¹) := by
  let D (n : ℕ) := G.roots v ∪ Finset.univ.filter fun y ↦ depth y ≤ n
  have hd (n : ℕ) (z : V) : z ∈ D n ↔ z ∈ G.roots v ∨ depth z ≤ n := by simp [D]
  have h (n : ℕ) (hn : n ≤ k) :
      G.Grow v (D n) (∑ m ∈ Finset.range n, Real.pi / 4 * (rate m)⁻¹) := by
    induction n with
    | zero =>
      have he : D 0 = G.roots v := by
        ext z
        rw [hd]
        refine or_iff_left_of_imp ?_
        intro h
        by_contra hz
        obtain ⟨x, hx, _⟩ := hp z (h.trans hn) hz
        omega
      rw [he, Finset.range_zero, Finset.sum_empty]
      exact .roots
    | succ n ih =>
      have hs : D n ⊆ D (n + 1) := by
        intro z hz
        exact (hd _ z).mpr (((hd _ z).mp hz).imp_right Nat.le_succ_of_le)
      have he : D (n + 1) = D (n + 1) \ D n ∪ D n := (Finset.sdiff_union_of_subset hs).symm
      rw [he, Finset.sum_range_succ]
      apply (ih (by omega)).spread (hj n hn)
      intro y hy
      obtain ⟨hy, hn'⟩ := Finset.mem_sdiff.mp hy
      have hy' : y ∉ G.roots v := fun h ↦ hn' ((hd _ _).mpr (.inl h))
      have hi := ((hd _ _).mp hy).resolve_left hy'
      obtain ⟨x, hx, he⟩ := hp _ (hi.trans hn) hy'
      have hy'' : n < depth y := lt_of_not_ge fun hy ↦ hn' ((hd _ _).mpr (.inr hy))
      rw [show depth y - 1 = n by omega] at he
      exact ⟨hn', x, (hd _ x).mpr (.inr (by omega)), he⟩
  exact h k le_rfl

/-- Reach all endpoints of a crossing by growing the same forest. -/
theorem covers_of_depth {k : ℕ} (depth : V → ℕ) {rate : ℕ → ℝ}
    (hj : ∀ m < k, 0 < rate m)
    (hp : ∀ y, depth y ≤ k → y ∉ G.roots v →
      ∃ x, depth x < depth y ∧ G.col x = G.col y ∧
        ∃ e, G.pair e = {x, y} ∧ rate (depth y - 1) ≤ G.weight e)
    (hc : ∀ e ∈ G.cut i, 0 < G.weight e → depth (G.src e) ≤ k ∧ depth (G.dst e) ≤ k) :
    G.Covers v i (∑ m ∈ Finset.range k, Real.pi / 4 * (rate m)⁻¹) := by
  refine ⟨_, grow_of_depth depth hj hp, fun e he hj' ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hc e he hj'
  exact ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩),
    Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂⟩)⟩

private noncomputable def cross (G : LayeredGraph V E) (D : V → QubitOp) (i : ℕ) : Op :=
  ∑ e ∈ G.cut i, G.weight e • (axis D (G.src e) * axis D (G.dst e))

private theorem cross_allowed (d : G.Axes v Z D) : G.Allowed (G.cross D i) := by
  refine allowed_sum _ _ ?_
  intro e he
  obtain ⟨hx, hy⟩ := (G.mem_cut).mp he
  have hxy : G.src e ≠ G.dst e := by
    intro h
    rw [h] at hx
    omega
  obtain ⟨hh, _, hD, hn⟩ := pauli_product (d.unitary (G.src e)) (d.unitary (G.dst e))
    (axis_mem _ _) (axis_mem _ _) hxy
  exact weighted hh hD hn

omit [Fintype E] in
private theorem root_mem (hi : G.col (v i) = i) : v i ∈ G.roots v := by simp [roots, hi]

private theorem Encodes.exchange {F : Op} (hf : G.Encodes v X Z D S F)
    (hs : ∀ e ∈ G.cut (i + 1), 0 < G.weight e → G.src e ∈ S ∧ G.dst e ∈ S)
    (hy : G.col (v (i + 1)) = i + 1) {φ : Config Q → ℂ} (hφ : G.Ready v X Z φ) :
    G.cross D (i + 1) *ᵥ (F *ᵥ φ) =
      G.capacity (i + 1) • (F *ᵥ ((axis D (v i) * axis D (v (i + 1))) *ᵥ φ)) := by
  rw [cross, sum_mulVec, capacity, Finset.sum_smul]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rcases (G.nonneg e).eq_or_lt with h | h
  · rw [← h, zero_smul, zero_mulVec, zero_smul]
  obtain ⟨hx', hy'⟩ := (G.mem_cut).mp he
  have hr := hφ.apply (supportedOperators_mono
    (Finset.singleton_subset_iff.mpr (root_mem hy)) (axis_mem D (v (i + 1))))
  rw [smul_mulVec, ← mulVec_mulVec, hf _ hφ _ (hs e he h).2, hy',
    hf _ hr _ (hs e he h).1, Nat.succ.inj hx', ← mulVec_mulVec]

omit [Fintype E] in
private theorem coupling_root (d : G.Axes v Z D) (hx : G.col (v i) = i)
    (hy : G.col (v (i + 1)) = i + 1) :
    let K := axis D (v i) * axis D (v (i + 1))
    K * K = 1 ∧ K ∈ supportedOperators Q (G.roots v) := by
  have hn : v i ≠ v (i + 1) := by
    intro h
    rw [h] at hx
    omega
  have h := pauli_product (d.unitary (v i)) (d.unitary (v (i + 1))) (axis_mem _ _) (axis_mem _ _) hn
  refine ⟨h.2.1, supportedOperators_mono ?_ h.2.2.1⟩
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨root_mem hx, root_mem hy⟩

/-- A pulse on arbitrary Hermitian unitary axes at the two distinguished sites.
Only the auxiliary qubits use the common anticommuting frame. Thus changing the
logical axes between pulses requires no local gates or reinitialization. -/
theorem Covers.simulate_product {C : ℝ} (h : G.Covers v (i + 1) C)
    (f : Frame X Z) {L R : QubitOp}
    (hl : L.IsHermitian ∧ L ∈ unitaryGroup (Fin 2) ℂ)
    (hr : R.IsHermitian ∧ R ∈ unitaryGroup (Fin 2) ℂ)
    (hx : G.col (v i) = i) (hy : G.col (v (i + 1)) = i + 1) (ht : 0 ≤ t) :
    let P := involutionPulse (directedCoupling R L (v i) (v (i + 1))) (G.capacity (i + 1)) t
    ∃ W : Op, Schedule G.Allowed (t + 2 * C) W ∧
      ∀ φ, G.Ready v X Z φ → W *ᵥ φ = P *ᵥ φ ∧ G.Ready v X Z (P *ᵥ φ) := by
  let D := fun z ↦ if z = v i then L else if z = v (i + 1) then R else Z
  have d : G.Axes v Z D := by
    constructor
    · intro z
      unfold D
      split
      · exact hl
      split
      · exact hr
      exact ⟨f.hz, f.uz⟩
    · intro z hz
      have hn (k : ℕ) (hk : G.col (v k) = k) : z ≠ v k := by
        rintro rfl
        exact hz (root_mem hk)
      simp [D, hn _ hx, hn _ hy]
  obtain ⟨S, hg, hs⟩ := h
  obtain ⟨F, hF, _, hf⟩ := hg.encoder f d
  let K := axis D (v i) * axis D (v (i + 1))
  have hn : v (i + 1) ≠ v i := by
    intro h
    rw [h] at hy
    omega
  have hK : directedCoupling R L (v i) (v (i + 1)) = K := by
    simp [directedCoupling, K, axis, D, hn]
  let H := G.cross D (i + 1)
  have hH : G.Allowed H := cross_allowed d
  have h' := (hF.step hH hH.hermitian ht).trans (hF.adjoint (fun _ ha ↦ ha.neg))
  rw [show C + t + C = t + 2 * C by ring] at h'
  rw [hK]
  refine ⟨_, h', fun φ hφ ↦ ?_⟩
  obtain ⟨hk, hm⟩ := coupling_root d hx hy
  refine ⟨?_, hφ.apply (pulse_supported hm _ _)⟩
  have h₁ := hf.exchange hs hy hφ
  have h₂ := hf.exchange hs hy (hφ.apply hm)
  rw [mulVec_mulVec φ K K, hk, one_mulVec] at h₂
  have hF' : Fᴴ * F = 1 := Unitary.star_mul_self_of_mem hF.unitary
  rw [← mulVec_mulVec, ← mulVec_mulVec, pulse_on_pair h₁ h₂, mulVec_add]
  simp only [mulVec_smul, mulVec_mulVec _ Fᴴ F, hF', one_mulVec, involutionPulse, K,
    add_mulVec, smul_mulVec]

/-- Simulate a directed pulse at the full sum of the available strengths.
The same physical schedule acts correctly on every input to the distinguished
sites and restores all initialized auxiliaries. -/
theorem Covers.simulate {C : ℝ} (h : G.Covers v (i + 1) C)
    (f : Frame X Z) (hx : G.col (v i) = i)
    (hy : G.col (v (i + 1)) = i + 1) (ht : 0 ≤ t) :
    let P := involutionPulse (directedCoupling X Z (v i) (v (i + 1))) (G.capacity (i + 1)) t
    ∃ R : Op, Schedule G.Allowed (t + 2 * C) R ∧
      ∀ φ, G.Ready v X Z φ → R *ᵥ φ = P *ᵥ φ ∧ G.Ready v X Z (P *ᵥ φ) :=
  h.simulate_product f ⟨f.hz, f.uz⟩ ⟨f.hx, f.ux⟩ hx hy ht

private theorem le_of_sweep {J τ : ℕ → ℝ} {W : Op} (h : Sweep X Z v J τ a b W) : a ≤ b := by
  induction h with
  | nil => exact le_rfl
  | step _ ih => exact Nat.le_succ_of_le ih

/-- A sweep on the distinguished sites can be implemented by physical
two-body interactions. The extra time explicitly pays for each encoding
and decoding. The identity on initialized auxiliaries allows composition. -/
theorem simulate_sweep {τ C : ℕ → ℝ} {W : Op} (h : Sweep X Z v G.capacity τ a b W)
    (f : Frame X Z) (hv : ∀ k ∈ Finset.Icc a b, G.col (v k) = k)
    (hc : ∀ k ∈ Finset.Ioc a b, G.Covers v k (C k))
    (ht : ∀ k ∈ Finset.Ioc a b, 0 ≤ τ k) :
    ∃ R : Op, Schedule G.Allowed (∑ k ∈ Finset.Ioc a b, (τ k + 2 * C k)) R ∧
      ∀ φ, G.Ready v X Z φ → R *ᵥ φ = W *ᵥ φ ∧ G.Ready v X Z (W *ᵥ φ) := by
  induction h with
  | nil =>
    simp only [Finset.Ioc_self, Finset.sum_empty]
    exact ⟨1, .nil, fun _ hφ ↦ ⟨rfl, by simpa only [one_mulVec]⟩⟩
  | @step i W h ih =>
    have hai := le_of_sweep h
    have hi : i + 1 ∈ Finset.Ioc a (i + 1) := Finset.mem_Ioc.mpr ⟨Nat.lt_succ_of_le hai, le_rfl⟩
    have hs : Finset.Ioc a i ⊆ Finset.Ioc a (i + 1) :=
      Finset.Ioc_subset_Ioc_right (Nat.le_succ _)
    obtain ⟨R, hR, he⟩ := ih
      (fun k hk ↦ hv k (Finset.Icc_subset_Icc_right (Nat.le_succ _) hk))
      (fun k hk ↦ hc k (hs hk)) (fun k hk ↦ ht k (hs hk))
    obtain ⟨R', hR', he'⟩ := (hc _ hi).simulate f
      (hv _ (Finset.mem_Icc.mpr ⟨hai, Nat.le_succ _⟩))
      (hv _ (Finset.Ioc_subset_Icc_self hi)) (ht _ hi)
    rw [Finset.sum_Ioc_succ_top hai]
    refine ⟨_, hR.trans hR', fun φ hφ ↦ ?_⟩
    obtain ⟨he₁, hφ'⟩ := he φ hφ
    rw [← mulVec_mulVec, ← mulVec_mulVec, he₁]
    exact he' _ hφ'

open QuantumCircuit

/-- A single product input with a local choice at v(a) and simultaneous
readouts at all v(k). The signed means at receiver k have magnitude at
least r(k). The dynamics obey every individual edge budget. -/
def Broadcast (G : LayeredGraph V E) (v : ℕ → V) (a b : ℕ) (t : ℝ) (r : ℕ → ℝ) : Prop :=
  0 ≤ t ∧ ∃ (U : ℝ → Op) (X Z : QubitOp) (f : V → Fin 2 → ℂ),
    PulseControl G.Allowed t U ∧ Frame X Z ∧ (∀ z, star (f z) ⬝ᵥ f z = 1) ∧
      ∀ k ∈ Finset.Icc a b, ∃ s : ℝ, r k ≤ s ∧
        meanIn (placeAt (v k) Z) (U t *ᵥ productVector f) = s ∧
        meanIn (placeAt (v k) Z) (U t *ᵥ (placeAt (v a) X *ᵥ productVector f)) = -s

/-- Leaving part of the available edge strengths unused preserves realizability. -/
theorem Broadcast.mono {G' : LayeredGraph V E} {r : ℕ → ℝ}
    (h : G.Broadcast v a b t r) (hp : ∀ e, G.pair e = G'.pair e)
    (hw : ∀ e, G.weight e ≤ G'.weight e) : G'.Broadcast v a b t r := by
  obtain ⟨ht, U, X, Z, f, hu, hF, hf, he⟩ := h
  exact ⟨ht, U, X, Z, f, control_mono hu hp hw, hF, hf, he⟩

variable {C : ℕ → ℝ} {M : ℝ}

/-- One simultaneous readout experiment attaining at least the capped profile
on every prefix, with an explicit extra time for in-layer operations. -/
theorem broadcast_profile (hab : a ≤ b)
    (hv : ∀ k ∈ Finset.Icc a b, G.col (v k) = k)
    (hc : ∀ k ∈ Finset.Ioc a b, G.Covers v k (C k))
    (hj : ∀ k ∈ Finset.Ioc a b, 0 < G.capacity k) (hM : 0 ≤ M) :
    G.Broadcast v a b
      (Real.pi / 4 * cappedTime G.capacity a b M + 2 * ∑ k ∈ Finset.Ioc a b, C k)
      (fun k ↦ signalProfile G.capacity a k M) := by
  obtain ⟨U, X, Z, f, _, _, hX, hZ, hx, hz, hanti, hf, hW, haux, hread⟩ :=
    exists_profile_signal v hab hv G.capacity_nonneg hj hM
  have hF : Frame X Z := ⟨hX, hZ, hx, hz, hanti⟩
  obtain ⟨R, hR, he⟩ := simulate_sweep hW hF hv hc (fun k _ ↦
    mul_nonneg (by positivity) (le_min hM (inv_nonneg.mpr (G.capacity_nonneg k))))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hR
  have ha := root_mem (hv a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩))
  have hφ : G.Ready v X Z (productVector f) :=
    fun z hz' ↦ haux z (by rintro rfl; exact hz' ha)
  have hψ := hφ.apply (supportedOperators_mono (Finset.singleton_subset_iff.mpr ha)
    (placeAt_mem_supportedOperators (X := Q) (v a) X))
  obtain ⟨V', hV, hV'⟩ := hR.exists_control
  refine ⟨hR.nonneg, V', X, Z, f, hV, hF, hf, fun k hk ↦ ?_⟩
  obtain ⟨s, hs, h₁, h₂, _⟩ := hread k hk
  refine ⟨s, hs, ?_, ?_⟩
  · unfold cappedTime
    rw [hV', (he _ hφ).1]
    exact h₁
  · unfold cappedTime
    rw [hV', (he _ hψ).1]
    exact h₂

universe u w

/-- **Time comparison for a physical network.** Even with arbitrary controls
on the whole columns and at arbitrarily small target signal, the relaxed
cut constraints can buy at most a factor 4πe in time plus the displayed
cost of coordinating the physical layers. -/
theorem exists_dominating_broadcast (hab : a ≤ b)
    (hv : ∀ k ∈ Finset.Icc a b, G.col (v k) = k)
    (hc : ∀ k ∈ Finset.Ioc a b, G.Covers v k (C k))
    (hj : ∀ k ∈ Finset.Ioc a b, 0 < G.capacity k) (ht : 0 ≤ t) :
    ∃ s r, s ≤ 4 * Real.pi * Real.exp 1 * t + 2 * ∑ k ∈ Finset.Ioc a b, C k ∧
      G.Broadcast v a b s r ∧ SignalBound.{u, w} G.capacity a (b + 1) t (r b) := by
  obtain ⟨M, hM, hs, hb⟩ := exists_signalProfile.{u, w} G.capacity_nonneg hj ht
  refine ⟨_, _, add_le_add_left ?_ _, broadcast_profile hab hv hc hj hM, hb⟩
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ Real.pi / 4)).trans_eq ?_
  ring

/-- A single use of a qubit network. Allow an arbitrary initial vector,
a unitary encoder at x and a Hermitian test of norm one at y. The bias
is half the difference between the final mean values. -/
def Sends (G : LayeredGraph V E) (x y : V) (t r : ℝ) : Prop :=
  0 ≤ t ∧ ∃ (U : ℝ → Op) (A B : Op) (φ : Config Q → ℂ), PulseControl G.Allowed t U ∧
    A ∈ unitary Op ∧ A ∈ supportedOperators Q {x} ∧ B.IsHermitian ∧ ‖B‖ = 1 ∧
    B ∈ supportedOperators Q {y} ∧ star φ ⬝ᵥ φ = 1 ∧
      2 * r ≤ ‖meanIn B (U t *ᵥ (A *ᵥ φ)) - meanIn B (U t *ᵥ φ)‖

variable {r s : ℝ}

/-- A single-use bias r requires a commutator of norm at least 2r. -/
theorem Sends.exists_comm (h : G.Sends x y t r) :
    0 ≤ t ∧ ∃ (U : ℝ → Op) (A B : Op), PulseControl G.Allowed t U ∧
      A ∈ supportedOperators Q {x} ∧ B ∈ supportedOperators Q {y} ∧ ‖A‖ = 1 ∧ ‖B‖ = 1 ∧
      2 * r ≤ ‖evolve U A t * B - B * evolve U A t‖ := by
  obtain ⟨ht, U, A, B, φ, hu, ha, hx, _, hb, hy, hφ, he⟩ := h
  exact ⟨ht, U, A, B, hu, hx, hy, CStarRing.norm_of_mem_unitary ha, hb,
    he.trans (mean_change_le_comm (hu.unitary t ⟨ht, le_rfl⟩) ha hφ B)⟩

/-- Every cut bound constrains the single-use bias. -/
theorem Sends.le {ε : ℝ} (h : G.Sends x y s r) (hst : s ≤ t)
    (hsig : SignalBound.{l, 0} G.capacity (G.col x) (G.col y + 1) t ε) : r ≤ ε := by
  obtain ⟨hs, U, A, B, hu, hx, hy, ha, hb, he⟩ := h.exists_comm
  have h₁ : ({x} : Finset V) ⊆ left G.col (G.col x + 1) := by simp [left]
  have h₂ : ({y} : Finset V) ⊆ (left G.col (G.col y + 1 - 1))ᶜ := by simp [left]
  have h' := hsig (isEvolution hu hs) hu.start s ⟨hs, le_rfl⟩ hst A B
    (supportedOperators_mono h₁ hx) (supportedOperators_mono h₂ hy)
  rw [ha, hb, mul_one, mul_one] at h'
  exact le_of_mul_le_mul_left (he.trans h') (by norm_num)

/-- A broadcast realizes a single-use experiment at each receiver. -/
theorem Broadcast.sends {q : ℕ → ℝ} (h : G.Broadcast v a b t q) (hi : i ∈ Finset.Icc a b) :
    G.Sends (v a) (v i) t (q i) := by
  obtain ⟨ht, U, X, Z, f, hu, hF, hf, he⟩ := h
  obtain ⟨m, hm, h₁, h₂⟩ := he i hi
  have hφ : star (productVector (X := Q) f) ⬝ᵥ productVector f = 1 :=
    (star_productVector_dotProduct (X := Q) f f).trans (Finset.prod_eq_one fun z _ ↦ hf z)
  have hz : placeAt (X := Q) (v i) Z ∈ unitary Op := placeAt_mem_unitaryGroup hF.uz
  refine ⟨ht, U, placeAt (v a) X, placeAt (v i) Z, _, hu, placeAt_mem_unitaryGroup hF.ux,
    placeAt_mem_supportedOperators _ _, isHermitian_placeAt hF.hz,
    CStarRing.norm_of_mem_unitary hz, placeAt_mem_supportedOperators _ _, hφ, ?_⟩
  rw [h₁, h₂, neg_sub_left, norm_neg, ← two_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_two]
  exact mul_le_mul_of_nonneg_left (hm.trans (le_abs_self _)) (by norm_num)

/-- A simultaneous broadcast must obey every signal bound, even at a prefix. -/
theorem Broadcast.le {s ε : ℝ} {r : ℕ → ℝ} (h : G.Broadcast v a b s r)
    (hv : ∀ k ∈ Finset.Icc a b, G.col (v k) = k)
    (hi : i ∈ Finset.Icc a b) (hst : s ≤ t)
    (hsig : SignalBound.{l, 0} G.capacity a (i + 1) t ε) : r i ≤ ε := by
  have hab := (Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hi).2
  apply (h.sends hi).le hst
  rwa [hv a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩), hv i hi]

/-- A single data qubit at x, all other sites initialized on the
third axis. This condition places no restriction on the data qubit. -/
def Initialized (x : V) (X Z : QubitOp) (φ : Config Q → ℂ) : Prop :=
  ∀ z ≠ x, placeAt (X := Q) z (Complex.I • (Z * X)) *ᵥ φ = φ

/-- Coherent broadcast of a Pauli axis. The schedule works on all
initialized inputs and returns off-line auxiliaries to readiness. -/
def Copies (G : LayeredGraph V E) (v : ℕ → V) (a b : ℕ) (t : ℝ) : Prop :=
  ∀ X Z : QubitOp, Frame X Z → ∃ W : Op, Schedule G.Allowed t W ∧
    ∀ φ, Initialized (v a) X Z φ → G.Ready v X Z (W *ᵥ φ) ∧
      ∀ k ∈ Finset.Icc a b, placeAt (v k) Z *ᵥ (W *ᵥ φ) = W *ᵥ (placeAt (v a) Z *ᵥ φ)

private theorem ideal_copy (hab : a ≤ b)
    (hv : ∀ k ∈ Finset.Icc a b, G.col (v k) = k)
    (hj : ∀ k ∈ Finset.Ioc a b, 0 < G.capacity k) (f : Frame X Z) :
    ∃ W : Op, Sweep X Z v G.capacity (fun i ↦ Real.pi / 4 * (G.capacity i)⁻¹) a b W ∧
      ∀ φ, Initialized (v a) X Z φ → ∀ k ∈ Finset.Icc a b,
        placeAt (v k) Z *ᵥ (W *ᵥ φ) = W *ᵥ (placeAt (v a) Z *ᵥ φ) := by
  let L : LayeredGraph V E := { G with
    col := fun _ ↦ 0
    order := fun _ ↦ le_rfl
    range := fun _ ↦ Nat.le_succ _ }
  let p := fun _ : ℕ ↦ v a
  let D := fun _ : V ↦ Z
  have hd : L.Axes p Z D := ⟨fun _ ↦ ⟨f.hz,f.uz⟩, fun _ _ ↦ rfl⟩
  let S := fun m ↦ (Finset.Icc a m).image v
  have hs : L.roots p = {v a} := by ext z; simp [roots, p]
  have h (m : ℕ) (hm : a ≤ m) (hu : m ≤ b) :
      ∃ W : Op, Sweep X Z v G.capacity (fun i ↦ Real.pi / 4 * (G.capacity i)⁻¹) a m W ∧
        W ∈ supportedOperators Q (S m) ∧ L.Encodes p X Z D (S m) W := by
    induction m, hm using Nat.le_induction with
    | base =>
      refine ⟨1, .nil, one_mem _, fun φ _ z hz ↦ ?_⟩
      have he : z = v a := by simpa [S] using hz
      rw [he, one_mulVec, one_mulVec]
    | succ m hm ih =>
      obtain ⟨W, hw, hW, he⟩ := ih (by omega)
      have h₁ : L.roots p ⊆ S m := by
        rw [hs, Finset.singleton_subset_iff]
        exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl,hm⟩)
      have h₂ : v m ∈ S m := Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hm,le_rfl⟩)
      have h₃ : v (m+1) ∉ S m := by
        intro hz
        obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hz
        obtain ⟨hk,hk'⟩ := Finset.mem_Icc.mp hk
        have h' := hv k (Finset.mem_Icc.mpr ⟨hk,by omega⟩)
        rw [he, hv _ (Finset.mem_Icc.mpr ⟨by omega,hu⟩)] at h'
        omega
      have hu' : S (m+1) = insert (v (m+1)) (S m) := by
        have h' : Finset.Icc a (m+1) = insert (m+1) (Finset.Icc a m) := by
          ext z
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        simp only [S, h', Finset.image_insert]
      have hj' := hj (m+1) (Finset.mem_Ioc.mpr ⟨by omega,hu⟩)
      have hu'' := encodes_step f hd hW he h₁ h₂ h₃ rfl hj'
      refine ⟨_, hw.step, ?_, by rw [hu']; exact hu''⟩
      have ht := (copy_term f hd (show v m ≠ v (m+1) by intro he; exact h₃ (he ▸ h₂))).2.2.1
      rw [hu']
      refine mul_mem (pulse_supported (supportedOperators_mono ?_ ht) _ _)
        (supportedOperators_mono (Finset.subset_insert _ _) hW)
      simp [Finset.insert_subset_iff, h₂]
  obtain ⟨W, hw, _, he⟩ := h b hab le_rfl
  refine ⟨W, hw, fun φ hφ k hk ↦ he φ ?_ _ (Finset.mem_image_of_mem v hk)⟩
  intro z hz
  rw [hs, Finset.mem_singleton] at hz
  exact hφ z hz

/-- Monotonicity of a schedule under stronger edge budgets. -/
theorem schedule_mono {G' : LayeredGraph V E} {W : Op} (h : Schedule G.Allowed t W)
    (hp : ∀ e, G.pair e = G'.pair e) (hw : ∀ e, G.weight e ≤ G'.weight e) :
    Schedule G'.Allowed t W := by
  induction h with
  | nil => exact .nil
  | step _ hA hh ht ih =>
    refine ih.step ?_ hh ht
    obtain ⟨A, rfl, ha⟩ := hA
    exact ⟨A, rfl, fun e ↦ ⟨(ha e).1, hp e ▸ (ha e).2.1, (ha e).2.2.trans (hw e)⟩⟩

/-- Every covered chain of columns supports coherent broadcast. -/
theorem copies_of_covers (hab : a ≤ b)
    (hv : ∀ k ∈ Finset.Icc a b, G.col (v k) = k)
    (hc : ∀ k ∈ Finset.Ioc a b, G.Covers v k (C k))
    (hj : ∀ k ∈ Finset.Ioc a b, 0 < G.capacity k) :
    G.Copies v a b
      (Real.pi / 4 * (∑ k ∈ Finset.Ioc a b, (G.capacity k)⁻¹) +
        2 * ∑ k ∈ Finset.Ioc a b, C k) := by
  intro X Z f
  obtain ⟨W, hw, he⟩ := ideal_copy hab hv hj f
  obtain ⟨R, hR, h⟩ := simulate_sweep hw f hv hc
    (fun k hk ↦ mul_nonneg (by positivity) (inv_nonneg.mpr (hj k hk).le))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hR
  refine ⟨R, hR, fun φ hφ ↦ ?_⟩
  have ha := root_mem (hv a (Finset.mem_Icc.mpr ⟨le_rfl,hab⟩))
  have hr : G.Ready v X Z φ := fun z hz ↦ hφ z (fun h ↦ hz (h.symm ▸ ha))
  have hz := hr.apply (supportedOperators_mono (Finset.singleton_subset_iff.mpr ha)
    (placeAt_mem_supportedOperators (X := Q) (v a) Z))
  rw [(h _ hr).1]
  exact ⟨(h _ hr).2, fun k hk ↦ (he φ hφ k hk).trans (h _ hz).1.symm⟩

/-- The coherent guarantee implies perfect readout on two product inputs. -/
theorem Copies.broadcast (h : G.Copies v a b t) : G.Broadcast v a b t (fun _ ↦ 1) := by
  obtain ⟨X, Z, hX, hZ, ha, hx, hz⟩ := anticommuting_paulis
  have f : Frame X Z := ⟨hX,hZ,hx,hz,ha⟩
  obtain ⟨W, hW, he⟩ := h X Z f
  obtain ⟨U, hu, ht⟩ := hW.exists_control
  obtain ⟨g, hg, _, _, h₁, h₂, hi⟩ := exists_product_inputs (v a) hX hZ hx hz ha
  refine ⟨hW.nonneg, U, X, Z, g, hu, f, hg, fun k hk ↦ ?_⟩
  have hw : Wᴴ * W = 1 := Unitary.star_mul_self_of_mem hW.unitary
  have hm (φ) (hφ : Initialized (v a) X Z φ) :
      meanIn (placeAt (v k) Z) (U t *ᵥ φ) = meanIn (placeAt (v a) Z) φ := by
    rw [ht, meanIn, (he _ hφ).2 k hk, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
      hw, one_mulVec]
    rfl
  exact ⟨1, le_rfl, (hm _ (fun y hy ↦ (hi y hy).1)).trans (by simpa using h₁),
    (hm _ (fun y hy ↦ (hi y hy).2)).trans (by simpa using h₂)⟩

/-- Simultaneous perfect readout at all distinguished sites. -/
theorem broadcast_one (hab : a ≤ b)
    (hv : ∀ k ∈ Finset.Icc a b, G.col (v k) = k)
    (hc : ∀ k ∈ Finset.Ioc a b, G.Covers v k (C k))
    (hj : ∀ k ∈ Finset.Ioc a b, 0 < G.capacity k) :
    G.Broadcast v a b
      (Real.pi / 4 * (∑ k ∈ Finset.Ioc a b, (G.capacity k)⁻¹) +
        2 * ∑ k ∈ Finset.Ioc a b, C k) (fun _ ↦ 1) :=
  (copies_of_covers hab hv hc hj).broadcast

/-- The coherent schedule survives increases of individual edge budgets. -/
theorem Copies.mono {G' : LayeredGraph V E} (h : G.Copies v a b t)
    (hp : ∀ e, G.pair e = G'.pair e) (hw : ∀ e, G.weight e ≤ G'.weight e)
    (hcol : G.col = G'.col) : G'.Copies v a b t := by
  intro X Z f
  obtain ⟨W, hw', he⟩ := h X Z f
  refine ⟨W, schedule_mono hw' hp hw, ?_⟩
  unfold Ready roots at he ⊢
  rwa [hcol] at he

end LayeredGraph

end ManyBody.WeakLink
