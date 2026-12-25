/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.GroupAverage
public import QICLean.Probability.Haar.UnitaryHaar
public import QICLean.Spectral.Eigenvalue.UnitaryLogarithm
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Matrix.Block
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The Schwinger–Dyson equations of a `U(N)` lattice gauge field on a finite lattice

A field configuration on a finite set `E` of links assigns a unitary matrix `U_e ∈ U(N)` to every
link. Its polynomial functions are the polynomials in the entries of the `U_e` and their complex
conjugates: the polynomial functions of the block-diagonal representation
`linkRep : (E → U(N)) →* Matrix (n × E) (n × E) ℂ`. The variation of one link along a
skew-Hermitian `X`, `U_e ↦ U_e e^{εX}`, is the derivation `linkDerivation e X`
(arXiv:2404.16925, eqs. 2.4–2.6).

`SchwingerDyson.eq_gibbs_unitaryLattice`: a linear functional `ω` with `ω 1 = 1`, with
`‖ω (f S^k)‖ ≤ C f · R^k` (for instance bounded by a nonnegative submultiplicative function,
`SchwingerDyson.norm_apply_mul_pow_le`), that satisfies the Schwinger–Dyson equations
`ω (D g + g D S) = 0` for every link variation `D`, is the Gibbs state
`ω f = ∫ f e^S / ∫ e^S` for the product of Haar measures. This is the convergence of the
lattice bootstrap on a finite lattice for the full set of polynomial functions
(`docs/conjectures/lattice_bootstrap.md`, elementary proof).

The source states no convergence theorem; this one is ours. Here the functional is defined on all
polynomial functions of the links, and the Schwinger–Dyson equations are imposed for every link
and every skew-Hermitian generator. The source imposes them on gauge-invariant Wilson loops only;
the passage to the gauge-averaged hierarchy is recorded in `docs/conjectures/lattice_bootstrap.md`.
-/

@[expose] public section

open MeasureTheory MatrixCoefficient Matrix

namespace SchwingerDyson

variable (E : Type*) [Fintype E] [DecidableEq E] (n : Type*) [Fintype n] [DecidableEq n]

/-- The links of a field configuration as one block-diagonal matrix. -/
noncomputable def linkRep : (E → unitaryGroup n ℂ) →* Matrix (n × E) (n × E) ℂ :=
  (blockDiagonalRingHom n E ℂ).toMonoidHom.comp
    (MonoidHom.pi fun e ↦ (unitaryGroup n ℂ).subtype.comp (Pi.evalMonoidHom _ e))

theorem linkRep_apply (x : E → unitaryGroup n ℂ) :
    linkRep E n x = blockDiagonal fun e ↦ (x e : Matrix n n ℂ) := rfl

theorem continuous_linkRep : Continuous (linkRep E n) :=
  Continuous.matrix_blockDiagonal (continuous_pi fun e ↦
    continuous_subtypeVal.comp (continuous_apply e))

variable {E n}

theorem exp_smul_mem_unitaryGroup {X : Matrix n n ℂ} (hX : Xᴴ = -X) (t : ℝ) :
    NormedSpace.exp (t • X) ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
    conjTranspose_smul, hX, star_trivial, smul_neg,
    ← Matrix.exp_add_of_commute (t • X) (-(t • X)) ((Commute.refl (t • X)).neg_right),
    add_neg_cancel, NormedSpace.exp_zero]

/-- The one-parameter subgroup `t ↦ e^{tX}` at the link `e`, the identity at the others. -/
noncomputable def linkCurve (e : E) (X : {X : Matrix n n ℂ // Xᴴ = -X}) (t : ℝ) :
    E → unitaryGroup n ℂ :=
  Pi.mulSingle e ⟨NormedSpace.exp (t • X.val), exp_smul_mem_unitaryGroup X.property t⟩

omit [Fintype E] in
theorem linkCurve_add (e : E) (X : {X : Matrix n n ℂ // Xᴴ = -X}) (s t : ℝ) :
    linkCurve e X (s + t) = linkCurve e X s * linkCurve e X t := by
  rw [linkCurve, linkCurve, linkCurve, ← Pi.mulSingle_mul]
  congr 1
  apply Subtype.ext
  simp only [Submonoid.coe_mul]
  rw [add_smul, Matrix.exp_add_of_commute _ _ ((Commute.refl X.val).smul_left s |>.smul_right t)]

theorem hasDerivAt_exp_smul_apply (X : Matrix n n ℂ) (a b : n) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • X) a b) ((NormedSpace.exp (t • X) * X) a b) t := by
  open scoped Matrix.Norms.Operator in
  exact HasFDerivAt.comp_hasDerivAt (x := t)
    ((Matrix.entryLinearMap ℝ ℂ a b : Matrix n n ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap.hasFDerivAt)
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) X t)

/-- The generator of `linkCurve e X` in the block-diagonal representation. -/
noncomputable def linkGenerator (e : E) (X : {X : Matrix n n ℂ // Xᴴ = -X}) :
    Matrix (n × E) (n × E) ℂ :=
  blockDiagonal (Pi.single e X.val)

theorem hasDerivAt_linkRep_linkCurve (i : E × {X : Matrix n n ℂ // Xᴴ = -X}) (a b : n × E)
    (t : ℝ) : HasDerivAt (fun s ↦ linkRep E n (linkCurve i.1 i.2 s) a b)
      ((linkRep E n (linkCurve i.1 i.2 t) * linkGenerator i.1 i.2) a b) t := by
  obtain ⟨e, X⟩ := i
  rw [linkRep_apply, linkGenerator, ← blockDiagonal_mul]
  simp only [linkRep_apply, blockDiagonal_apply]
  by_cases hab : a.2 = b.2
  · simp only [hab, ite_true]
    by_cases he : b.2 = e
    · subst he
      simpa [linkCurve] using hasDerivAt_exp_smul_apply X.val a.1 b.1 t
    · simpa [linkCurve, he, Pi.mulSingle_eq_of_ne, Pi.single_eq_of_ne] using
        hasDerivAt_const t ((1 : Matrix n n ℂ) a.1 b.1)
  · simpa [hab] using hasDerivAt_const t (0 : ℂ)

/-- The variation `U_e ↦ U_e e^{εX}` of the link `e` along a skew-Hermitian `X`, as a derivation
of the polynomial functions of the links (arXiv:2404.16925, eq. 2.6). -/
noncomputable def linkDerivation (i : E × {X : Matrix n n ℂ // Xᴴ = -X}) :
    Derivation ℂ (polynomialFunctions (linkRep E n)) (polynomialFunctions (linkRep E n)) :=
  derivation (γ := linkCurve i.1 i.2) (X := linkGenerator i.1 i.2)
    (hasDerivAt_linkRep_linkCurve i) (map_zero_of_map_add (linkCurve_add i.1 i.2))

omit [Fintype E] in
theorem closure_linkCurve [Finite E] :
    Subgroup.closure (⋃ i : E × {X : Matrix n n ℂ // Xᴴ = -X},
      Set.range (linkCurve i.1 i.2)) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ Subgroup.pi_mem_of_mulSingle_mem x fun e ↦ ?_
  obtain ⟨X, hX, hexp⟩ := exists_skewHermitian_exp_eq (x e).property
  refine Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨(e, ⟨X, hX⟩), 1, ?_⟩)
  simp only [linkCurve, one_smul]
  congr 1
  exact Subtype.ext hexp

/-- **Bounded solutions of the Schwinger–Dyson equations of a `U(N)` lattice gauge field on a
finite lattice are Gibbs states** (arXiv:2404.16925, Sec. 2, for the full set of polynomial
functions of the links, not only Wilson loops; see the module docstring). -/
theorem eq_gibbs_unitaryLattice (S : polynomialFunctions (linkRep E n))
    (ω : polynomialFunctions (linkRep E n) →ₗ[ℂ] ℂ) (hω1 : ω 1 = 1)
    (R : ℝ) (C : polynomialFunctions (linkRep E n) → ℝ) (hR : 0 ≤ R)
    (hC : ∀ f k, ‖ω (f * S ^ k)‖ ≤ C f * R ^ k)
    (hSD : ∀ i g, ω (linkDerivation i g + g * linkDerivation i S) = 0) :
    ∫ x, Complex.exp ((S : (E → unitaryGroup n ℂ) → ℂ) x)
        ∂(Measure.pi fun _ ↦ unitaryHaar n) ≠ 0 ∧ ∀ f : polynomialFunctions (linkRep E n),
      ω f = (∫ x, (f : (E → unitaryGroup n ℂ) → ℂ) x * Complex.exp ((S : _ → ℂ) x)
          ∂(Measure.pi fun _ ↦ unitaryHaar n)) /
        ∫ x, Complex.exp ((S : (E → unitaryGroup n ℂ) → ℂ) x)
          ∂(Measure.pi fun _ ↦ unitaryHaar n) := by
  refine eq_gibbs (ρ := linkRep E n) (Measure.pi fun _ : E ↦ unitaryHaar n)
    (ι := E × {X : Matrix n n ℂ // Xᴴ = -X})
    (γ := fun i ↦ linkCurve i.1 i.2) (hγ := fun i ↦ linkCurve_add i.1 i.2)
    (X := fun i ↦ linkGenerator i.1 i.2) (hX := hasDerivAt_linkRep_linkCurve)
    (continuous_linkRep E n) ?_ S ω hω1 R C hR hC hSD
  exact closure_linkCurve

/-! ### Gauge-invariant functionals -/

section Gauge

variable {V : Type*} [Fintype V] (src tgt : E → V)

/-- The gauge transformation `U_e ↦ h_{s(e)}⁻¹ U_e h_{t(e)}` of the links, a right action of the
gauge group `V → U(N)`. -/
def gaugeAct (x : E → unitaryGroup n ℂ) (h : V → unitaryGroup n ℂ) : E → unitaryGroup n ℂ :=
  fun e ↦ (h (src e))⁻¹ * x e * h (tgt e)

omit [Fintype E] [DecidableEq E] [Fintype V] in
theorem gaugeAct_gaugeAct (x : E → unitaryGroup n ℂ) (h h' : V → unitaryGroup n ℂ) :
    gaugeAct src tgt (gaugeAct src tgt x h') h = gaugeAct src tgt x (h' * h) := by
  funext e; simp only [gaugeAct, Pi.mul_apply, _root_.mul_inv_rev]; group

omit [Fintype E] [DecidableEq E] [Fintype V] in
theorem continuous_gaugeAct (x : E → unitaryGroup n ℂ) : Continuous (gaugeAct src tgt x) :=
  continuous_pi fun e ↦ ((continuous_apply (src e)).inv.mul continuous_const).mul
    (continuous_apply (tgt e))

omit [Fintype V] in
theorem linkRep_gaugeAct (x : E → unitaryGroup n ℂ) (h : V → unitaryGroup n ℂ) :
    linkRep E n (gaugeAct src tgt x h) =
      blockDiagonal (fun e ↦ ((h (src e))⁻¹ : unitaryGroup n ℂ).val) * linkRep E n x *
        blockDiagonal (fun e ↦ (h (tgt e)).val) := by
  simp only [linkRep_apply, ← blockDiagonal_mul]
  rfl

/-- **The gauge average**, the conditional expectation of the polynomial functions of the links
onto the gauge-invariant ones. -/
noncomputable def gaugeExpectation :
    polynomialFunctions (linkRep E n) →ₗ[ℂ]
      GroupAverage.invariants (linkRep E n) (gaugeAct src tgt) :=
  GroupAverage.conditionalExpectation (Measure.pi fun _ : V ↦ unitaryHaar n)
    (continuous_linkRep E n) (continuous_gaugeAct src tgt) (gaugeAct_gaugeAct src tgt)
    _ _ (linkRep_gaugeAct src tgt)

/-- **Gauge-invariant bounded solutions of the gauge-averaged Schwinger–Dyson equations of a
`U(N)` lattice gauge field on a finite lattice are Gibbs states.** The functional `ω` is defined
on the gauge-invariant polynomial functions only, as in the lattice bootstrap
(arXiv:2404.16925, Sec. 2), and satisfies the Schwinger–Dyson equations averaged over gauge
transformations, `ω (P (D g + g D S)) = 0` for every link variation `D` and every polynomial
function `g`. Identifying the span of these equations with that of the loop equations of the
source uses the first fundamental theorem of invariant theory; that step is on paper
(`docs/conjectures/lattice_bootstrap.md`). -/
theorem eq_gibbs_unitaryLattice_gaugeInvariant (S : polynomialFunctions (linkRep E n))
    (hS : S ∈ GroupAverage.invariants (linkRep E n) (gaugeAct src tgt))
    (ω : GroupAverage.invariants (linkRep E n) (gaugeAct src tgt) →ₗ[ℂ] ℂ) (hω1 : ω 1 = 1)
    (R : ℝ) (C : GroupAverage.invariants (linkRep E n) (gaugeAct src tgt) → ℝ) (hR : 0 ≤ R)
    (hC : ∀ f k, ‖ω (f * ⟨S, hS⟩ ^ k)‖ ≤ C f * R ^ k)
    (hSD : ∀ i g, ω (gaugeExpectation src tgt (linkDerivation i g + g * linkDerivation i S)) = 0) :
    ∫ x, Complex.exp ((S : (E → unitaryGroup n ℂ) → ℂ) x)
        ∂(Measure.pi fun _ ↦ unitaryHaar n) ≠ 0 ∧
      ∀ f : GroupAverage.invariants (linkRep E n) (gaugeAct src tgt),
      ω f = (∫ x, ((f : polynomialFunctions (linkRep E n)) : (E → unitaryGroup n ℂ) → ℂ) x *
          Complex.exp ((S : _ → ℂ) x) ∂(Measure.pi fun _ ↦ unitaryHaar n)) /
        ∫ x, Complex.exp ((S : (E → unitaryGroup n ℂ) → ℂ) x)
          ∂(Measure.pi fun _ ↦ unitaryHaar n) := by
  refine eq_gibbs_of_conditionalExpectation (ρ := linkRep E n)
    (Measure.pi fun _ : E ↦ unitaryHaar n)
    (ι := E × {X : Matrix n n ℂ // Xᴴ = -X})
    (γ := fun i ↦ linkCurve i.1 i.2) (hγ := fun i ↦ linkCurve_add i.1 i.2)
    (X := fun i ↦ linkGenerator i.1 i.2) (hX := hasDerivAt_linkRep_linkCurve)
    (continuous_linkRep E n) ?_ _ (gaugeExpectation src tgt)
    (GroupAverage.conditionalExpectation_of_mem _ _ _ _ _ _ _)
    (GroupAverage.conditionalExpectation_mul _ _ _ _ _ _ _) S hS ω hω1 R C hR hC hSD
  exact closure_linkCurve

end Gauge

/-! ### `SU(N)` links -/

variable (E n) in
/-- The links of an `SU(N)` field configuration as one block-diagonal matrix. -/
noncomputable def linkRepSU : (E → specialUnitaryGroup n ℂ) →* Matrix (n × E) (n × E) ℂ :=
  (blockDiagonalRingHom n E ℂ).toMonoidHom.comp
    (MonoidHom.pi fun e ↦ (specialUnitaryGroup n ℂ).subtype.comp (Pi.evalMonoidHom _ e))

variable (E n) in
theorem continuous_linkRepSU : Continuous (linkRepSU E n) :=
  Continuous.matrix_blockDiagonal (continuous_pi fun e ↦
    continuous_subtypeVal.comp (continuous_apply e))

/-- The one-parameter subgroup `t ↦ e^{tX}` of `SU(N)` at the link `e`, the identity at the
others. -/
noncomputable def linkCurveSU (e : E) (X : {X : Matrix n n ℂ // Xᴴ = -X ∧ X.trace = 0})
    (t : ℝ) : E → specialUnitaryGroup n ℂ :=
  Pi.mulSingle e ⟨NormedSpace.exp (t • X.val),
    exp_smul_mem_specialUnitaryGroup X.property.1 X.property.2 t⟩

omit [Fintype E] in
theorem linkCurveSU_add (e : E) (X : {X : Matrix n n ℂ // Xᴴ = -X ∧ X.trace = 0}) (s t : ℝ) :
    linkCurveSU e X (s + t) = linkCurveSU e X s * linkCurveSU e X t := by
  rw [linkCurveSU, linkCurveSU, linkCurveSU, ← Pi.mulSingle_mul]
  congr 1
  apply Subtype.ext
  simp only [Submonoid.coe_mul]
  rw [add_smul, Matrix.exp_add_of_commute _ _
    ((Commute.refl X.val).smul_left s |>.smul_right t)]

theorem hasDerivAt_linkRepSU_linkCurveSU
    (i : E × {X : Matrix n n ℂ // Xᴴ = -X ∧ X.trace = 0}) (a b : n × E) (t : ℝ) :
    HasDerivAt (fun s ↦ linkRepSU E n (linkCurveSU i.1 i.2 s) a b)
      ((linkRepSU E n (linkCurveSU i.1 i.2 t) * blockDiagonal (Pi.single i.1 i.2.val)) a b) t := by
  obtain ⟨e, X⟩ := i
  rw [show linkRepSU E n (linkCurveSU e X t) = blockDiagonal fun e' ↦
    (linkCurveSU e X t e' : Matrix n n ℂ) from rfl, ← blockDiagonal_mul]
  simp only [show ∀ s, linkRepSU E n (linkCurveSU e X s) = blockDiagonal fun e' ↦
    (linkCurveSU e X s e' : Matrix n n ℂ) from fun _ ↦ rfl, blockDiagonal_apply]
  by_cases hab : a.2 = b.2
  · simp only [hab, ite_true]
    by_cases he : b.2 = e
    · subst he
      simpa [linkCurveSU] using hasDerivAt_exp_smul_apply X.val a.1 b.1 t
    · simpa [linkCurveSU, he, Pi.mulSingle_eq_of_ne, Pi.single_eq_of_ne] using
        hasDerivAt_const t ((1 : Matrix n n ℂ) a.1 b.1)
  · simpa [hab] using hasDerivAt_const t (0 : ℂ)

/-- The variation `U_e ↦ U_e e^{εX}` of an `SU(N)` link along a traceless skew-Hermitian `X`
(arXiv:2404.16925, eq. 2.6). -/
noncomputable def linkDerivationSU (i : E × {X : Matrix n n ℂ // Xᴴ = -X ∧ X.trace = 0}) :
    Derivation ℂ (polynomialFunctions (linkRepSU E n)) (polynomialFunctions (linkRepSU E n)) :=
  derivation (γ := linkCurveSU i.1 i.2) (X := blockDiagonal (Pi.single i.1 i.2.val))
    (hasDerivAt_linkRepSU_linkCurveSU i) (map_zero_of_map_add (linkCurveSU_add i.1 i.2))

omit [Fintype E] in
theorem closure_linkCurveSU [Finite E] [Nonempty n] :
    Subgroup.closure (⋃ i : E × {X : Matrix n n ℂ // Xᴴ = -X ∧ X.trace = 0},
      Set.range (linkCurveSU i.1 i.2)) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ Subgroup.pi_mem_of_mulSingle_mem x fun e ↦ ?_
  obtain ⟨hU, hdet⟩ := mem_specialUnitaryGroup_iff.mp (x e).property
  obtain ⟨X, hX, htr, hexp⟩ := exists_skewHermitian_trace_zero_exp_eq hU hdet
  refine Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨(e, ⟨X, hX, htr⟩), 1, ?_⟩)
  simp only [linkCurveSU, one_smul]
  congr 1
  exact Subtype.ext hexp

/-- **Bounded solutions of the Schwinger–Dyson equations of an `SU(N)` lattice gauge field on a
finite lattice are Gibbs states** (arXiv:2404.16925, Sec. 2, for the full set of polynomial
functions of the links, not only Wilson loops; see the module docstring). -/
theorem eq_gibbs_specialUnitaryLattice [Nonempty n] (S : polynomialFunctions (linkRepSU E n))
    (ω : polynomialFunctions (linkRepSU E n) →ₗ[ℂ] ℂ) (hω1 : ω 1 = 1)
    (R : ℝ) (C : polynomialFunctions (linkRepSU E n) → ℝ) (hR : 0 ≤ R)
    (hC : ∀ f k, ‖ω (f * S ^ k)‖ ≤ C f * R ^ k)
    (hSD : ∀ i g, ω (linkDerivationSU i g + g * linkDerivationSU i S) = 0) :
    ∫ x, Complex.exp ((S : (E → specialUnitaryGroup n ℂ) → ℂ) x)
        ∂(Measure.pi fun _ ↦ specialUnitaryHaar n) ≠ 0 ∧
      ∀ f : polynomialFunctions (linkRepSU E n),
      ω f = (∫ x, (f : (E → specialUnitaryGroup n ℂ) → ℂ) x * Complex.exp ((S : _ → ℂ) x)
          ∂(Measure.pi fun _ ↦ specialUnitaryHaar n)) /
        ∫ x, Complex.exp ((S : (E → specialUnitaryGroup n ℂ) → ℂ) x)
          ∂(Measure.pi fun _ ↦ specialUnitaryHaar n) := by
  refine eq_gibbs (ρ := linkRepSU E n) (Measure.pi fun _ : E ↦ specialUnitaryHaar n)
    (ι := E × {X : Matrix n n ℂ // Xᴴ = -X ∧ X.trace = 0})
    (γ := fun i ↦ linkCurveSU i.1 i.2) (hγ := fun i ↦ linkCurveSU_add i.1 i.2)
    (X := fun i ↦ blockDiagonal (Pi.single i.1 i.2.val))
    (hX := hasDerivAt_linkRepSU_linkCurveSU)
    (continuous_linkRepSU E n) ?_ S ω hω1 R C hR hC hSD
  exact closure_linkCurveSU

end SchwingerDyson
