/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Replica.Configuration.RegionalPhysicalMarginals
public import QICLean.ManyBody.Replica.LowDefect.RegionalLowDefectProjection
public import QICLean.ManyBody.Replica.Configuration.RegionalReplicaMetric
public import QICLean.ManyBody.Replica.Configuration.RegionalFiveFactorCoordinates
public import QICLean.Representation.Replica.LowDefectProjection
import QICLean.Analysis.Order.InverseCompressionLowerPin
import QICLean.ManyBody.Replica.LowDefect.LowDefectSymmetricCoordinates
import QICLean.ManyBody.Replica.LowDefect.ComponentInverseSharp
import QICLean.ManyBody.Replica.Configuration.GoodConfigurationExpectation
import QICLean.ManyBody.Replica.Configuration.GoodPhysicalExponential
import QICLean.Analysis.Real.ExcitationSubsetCounts
import QICLean.Analysis.Order.ProjectionQuadraticBound
import QICLean.ManyBody.Replica.Metric.DisjointMetricPositivity

/-!
# Uniform regional lower bounds in one symmetric coordinate space

The original physical vector and auxiliary labels determine one global
low-defect projection. Each regional estimate is transported to this
projection by the actual grouping equivalence. The polynomial constant is
then replaced by a maximum over the finite set of physical cuts, before
the copy number, vector, labels, cutoffs or symmetric coordinates are chosen.

The rough estimate requires no marginal moment hypothesis. The sharp estimate
uses the surprisal moments of the three reductions of the original vector.
The projection transport and inverse-compression bounds are derived from
the original definitions and the regional comparisons.

Source: *A two-dimensional area law from a global spectral gap*, September 24,
2026, `07-comparators.tex`, lines 421--456 and 585--615,
`comparator:lower-pin`, revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

It also contains the following results.

* `Matrix.exists_replicaLowDefectProjection_rough_lower_pin`: the actual rough lower bound in fixed
  symmetric coordinates.
* `Matrix.exists_replicaLowDefectProjection_sharp_lower_pin`: the sharp lower bound in fixed
  symmetric coordinates.

## Main results

* `Matrix.exists_replicaExcitationComponent_inverse_rough_le`: the rough inverse estimate on each
  actual excitation component.
* `Matrix.exists_replicaExcitationComponent_inverse_rough_uniform_le`: A rough component rate
  uniform over the excitation subset.
-/

@[expose] public section

noncomputable section
open TensorPower PermutationRepresentation
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

section FiveFactors

variable (ι : Fin 5 → Type*) [∀ f, Fintype (ι f)] [∀ f, DecidableEq (ι f)]
variable [∀ f, Nonempty (ι f)]

/-!
## The rough inverse estimate on each actual excitation component

The inverse metric is evaluated on the component defined by the original
excitation projection. The good-copy expectation equals the trace against
its actual reduced density. Removing the physical deficit there and using
the two merge moments gives the rough estimate, with all polynomial and
binomial factors explicit. No component normalization is necessary.

Source: *A two-dimensional area law from a global spectral gap*, September 24,
2026, `07-comparators.tex`, lines 441–576, `comparator:component-inverse`,
revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

/-- The actual inverse squared band metric obeys the rough component
estimate under the original symmetry and two auxiliary label conditions.
The polynomial constant is chosen before the copy number and vector.
Source: `07-comparators.tex`, lines 441–576, `comparator:component-inverse`.
-/
theorem exists_replicaExcitationComponent_inverse_rough_le
    {t : ℝ} (ht : 0 < t) (htsmall : 4 * t ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (B : Finset (Fin k))
      (Ω : ι 0 × (ι 1 × ι 2) → ℂ), ‖WithLp.toLp 2 Ω‖ = 1 →
      ∀ (ellC ellR : IrrepLabel (Equiv.Perm (Fin k)))
      (u : (Fin k → ι 0 × (ι 1 × ι 2)) ×
        ((Fin k → ι 3) × (Fin k → ι 4)) → ℂ),
      IsReplicaLabelSector ellC ellR u →
      let m := Bᶜ.card
      let w := (replicaExcitationProjection Ω k B ⊗ₖ
        (1 : Matrix ((Fin k → ι 3) × (Fin k → ι 4))
          ((Fin k → ι 3) × (Fin k → ι 4)) ℂ)) *ᵥ u
      let f := w ∘ fiveFactorCopiesEquiv ι k
      let W := replicaMetric ι t k
      let b := Real.log ellC.dim + Real.log ellR.dim -
        (B.card : ℝ) * (Real.log (Fintype.card (ι 3)) + Real.log (Fintype.card (ι 4))) -
          2 * Real.log (k.choose B.card)
      let q := ((((m + 1) ^ ((Fintype.card (ι 0) * Fintype.card (ι 3)) ^ 2) : ℕ) : ℝ) +
        (((m + 1) ^ ((Fintype.card (ι 2) * Fintype.card (ι 4)) ^ 2) : ℕ) : ℝ)) / 2
      (star f ⬝ᵥ ((((W {0, 3})⁻¹ * (W {2, 4})⁻¹ * W {1}) ^ 2)⁻¹ *ᵥ f)).re ≤
        (((k : ℝ) + 2) ^ C * (k.choose B.card : ℝ) ^ (2 * t) *
          Real.exp (-(2 * t) * b) * q) * ‖WithLp.toLp 2 w‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_replicaExcitationComponent_inverse_le_good_expectation ι ht
  refine ⟨C, hC, ?_⟩
  intro k B Ω hΩ ellC ellR u hu m w f W b q
  have h := hbound k B Ω ellC ellR u hu
  dsimp only at h
  rw [replicaExcitationComponent_exp_good_without_auxiliary_eq_trace
    ι Ω k B u (2 * t)] at h
  have hm := replicaGoodConfigurationMarginal_exp_merge_sub_physical_le
    ι Ω hΩ k B u hu.symm (show 0 ≤ 2 * t by positivity)
      (show 2 * (2 * t) ≤ 1 by linarith only [htsmall])
  have hp : 0 ≤ ((k : ℝ) + 2) ^ C * (k.choose B.card : ℝ) ^ (2 * t) *
      Real.exp (-(2 * t) * b) := by positivity
  simpa only [mul_assoc] using h.trans (mul_le_mul_of_nonneg_left hm hp)

/-!
## A rough component rate uniform over the excitation subset

The arithmetic mean of the two merge-moment polynomial losses is bounded
by their larger degree. The summed original auxiliary label bound and
the upper bound on the number of bad copies then give one uniform rough
rate. All three binomial corrections are retained.

The original vector, auxiliary labels and actual excitation component
are unchanged. No one-copy moment hypothesis is required. The fixed
polynomial constant precedes the copy number, state, labels, vector and
cutoff parameters.

Source: *A two-dimensional area law from a global spectral gap*, September 24,
2026, `07-comparators.tex`, lines 550--590, `comparator:component-inverse`
and `comparator:inverse-compression`, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

/-- The rough inverse estimate is uniform over all actual excitation
subsets of size at most the prescribed fraction. The original symmetry
and two label equations are retained. The only scalar label assumption
is the summed lower bound for their original logarithmic dimensions;
there is no marginal moment hypothesis.
Source: `07-comparators.tex`, lines 550--590. -/
theorem exists_replicaExcitationComponent_inverse_rough_uniform_le
    {t : ℝ} (ht : 0 < t) (htsmall : 4 * t ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (B : Finset (Fin k))
      (Ω : ι 0 × (ι 1 × ι 2) → ℂ), ‖WithLp.toLp 2 Ω‖ = 1 →
      ∀ (ellC ellR : IrrepLabel (Equiv.Perm (Fin k)))
      (u : (Fin k → ι 0 × (ι 1 × ι 2)) ×
        ((Fin k → ι 3) × (Fin k → ι 4)) → ℂ),
      IsReplicaLabelSector ellC ellR u →
      ∀ (τ S ε : ℝ), 0 ≤ τ → τ ≤ 1 / 2 → (B.card : ℝ) ≤ τ * k →
      2 * (k : ℝ) * S - ε ≤ Real.log ellC.dim + Real.log ellR.dim →
      let w := (replicaExcitationProjection Ω k B ⊗ₖ
        (1 : Matrix ((Fin k → ι 3) × (Fin k → ι 4))
          ((Fin k → ι 3) × (Fin k → ι 4)) ℂ)) *ᵥ u
      let f := w ∘ fiveFactorCopiesEquiv ι k
      let W := replicaMetric ι t k
      let d := Real.log (Fintype.card (ι 3)) + Real.log (Fintype.card (ι 4))
      let D := max ((Fintype.card (ι 0) * Fintype.card (ι 3)) ^ 2)
        ((Fintype.card (ι 2) * Fintype.card (ι 4)) ^ 2)
      (star f ⬝ᵥ ((((W {0, 3})⁻¹ * (W {2, 4})⁻¹ * W {1}) ^ 2)⁻¹ *ᵥ f)).re ≤
        (((k : ℝ) + 2) ^ (C + (D : ℝ)) * Real.exp
          (-(k : ℝ) * (2 * t) * (2 * S - τ * d - 3 * Real.binEntropy τ) +
            (2 * t) * ε)) * ‖WithLp.toLp 2 w‖ ^ 2 := by
  obtain ⟨C, hC, hrough⟩ :=
    exists_replicaExcitationComponent_inverse_rough_le ι ht htsmall
  refine ⟨C, hC, ?_⟩
  intro k B Ω hΩ ellC ellR u hu τ S ε hτ hτhalf hB hlabel w f W d D
  let m := Bᶜ.card
  let nQ := (Fintype.card (ι 0) * Fintype.card (ι 3)) ^ 2
  let nV := (Fintype.card (ι 2) * Fintype.card (ι 4)) ^ 2
  let q := ((((m + 1) ^ nQ : ℕ) : ℝ) + (((m + 1) ^ nV : ℕ) : ℝ)) / 2
  let b := Real.log ellC.dim + Real.log ellR.dim - (B.card : ℝ) * d -
    2 * Real.log (k.choose B.card)
  let p := ((k : ℝ) + 2) ^ C * (k.choose B.card : ℝ) ^ (2 * t) *
    Real.exp (-(2 * t) * b)
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hpoly : q ≤ Real.exp ((D : ℝ) * Real.log ((m : ℝ) + 1)) := by
    have hQ : ((m : ℝ) + 1) ^ nQ ≤ ((m : ℝ) + 1) ^ D :=
      pow_le_pow_right₀ (by linarith only [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
        (le_max_left nQ nV)
    have hV : ((m : ℝ) + 1) ^ nV ≤ ((m : ℝ) + 1) ^ D :=
      pow_le_pow_right₀ (by linarith only [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
        (le_max_right nQ nV)
    have hexp : ((m : ℝ) + 1) ^ D =
        Real.exp ((D : ℝ) * Real.log ((m : ℝ) + 1)) := by
      rw [← Real.rpow_natCast,
        Real.rpow_def_of_pos (by positivity : 0 < (m : ℝ) + 1)]
      congr 1
      ring
    rw [← hexp]
    dsimp only [q]
    push_cast
    linarith only [hQ, hV]
  have hdim (j : Fin 5) : 0 ≤ Real.log (Fintype.card (ι j)) :=
    Real.log_natCast_nonneg _
  have hd : 0 ≤ d := add_nonneg (hdim 3) (hdim 4)
  have hBk : B.card ≤ k := by
    simpa only [Fintype.card_fin] using B.card_le_univ
  have hm : m = k - B.card := by
    dsimp only [m]
    simp only [Finset.card_compl, Fintype.card_fin]
  have hfactor := Real.replica_component_prefactor_le_uniform
    (g := 0) (K := 0) (Λ := (D : ℝ)) hBk hτ hτhalf hB
    (show 0 ≤ 2 * t by positivity) hd le_rfl le_rfl (Nat.cast_nonneg D)
    C S ε (Real.log ellC.dim + Real.log ellR.dim) hlabel
  have hunif : p * Real.exp ((D : ℝ) * Real.log ((m : ℝ) + 1)) ≤
      ((k : ℝ) + 2) ^ (C + (D : ℝ)) * Real.exp
        (-(k : ℝ) * (2 * t) * (2 * S - τ * d - 3 * Real.binEntropy τ) +
          (2 * t) * ε) := by
    simpa only [← hm, mul_zero, zero_mul, zero_add, add_zero] using hfactor
  have h := hrough k B Ω hΩ ellC ellR u hu
  change (star f ⬝ᵥ ((((W {0, 3})⁻¹ * (W {2, 4})⁻¹ * W {1}) ^ 2)⁻¹ *ᵥ f)).re ≤
    (p * q) * ‖WithLp.toLp 2 w‖ ^ 2 at h
  exact h.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hpoly hp).trans hunif) (sq_nonneg ‖WithLp.toLp 2 w‖))

/-!
## Inverse compression and lower bounds in fixed symmetric coordinates

A uniform bound for the inverse squared metric on the excitation components
gives an operator bound after compression to simultaneous symmetry, the two
original auxiliary labels and the physical low-defect cutoff, since the number
of retained subsets is bounded by binary entropy. The compressed inverse bound
gives a lower bound on the squared metric itself, also after compression by any
fixed coordinates for the symmetric space. The metric need not commute with
any excitation projection.

Source: *A two-dimensional area law from a global spectral gap*, September 24,
2026, `07-comparators.tex`, lines 550--615, `comparator:inverse-compression`
and `comparator:lower-pin`, revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

variable {ι} in
private theorem compression_and_lower_pin_of_component_bounds
    {t : ℝ} (ht : 0 < t) {k : ℕ} {Ω : ι 0 × (ι 1 × ι 2) → ℂ} (hΩ : ‖WithLp.toLp 2 Ω‖ = 1)
    {ellC ellR : IrrepLabel (Equiv.Perm (Fin k))} {τ : ℝ} (hτ : 0 ≤ τ) (hτhalf : τ ≤ 1 / 2)
    {c : ℝ} (hc : 0 < c) :
    let e := fiveFactorCopiesEquiv ι k
    let W := replicaMetric ι t k
    let A := ((W {0, 3})⁻¹ * (W {2, 4})⁻¹ * W {1}) ^ 2
    let P := replicaLowDefectProjection (C := ι 3) (R := ι 4) Ω k ellC ellR τ
    let b := ((k : ℝ) + 1) * Real.exp (k * Real.binEntropy τ) * c
    (∀ u : (Fin k → ι 0 × (ι 1 × ι 2)) × ((Fin k → ι 3) × (Fin k → ι 4)) → ℂ,
      IsReplicaLabelSector ellC ellR u → ∀ B : Finset (Fin k), (B.card : ℝ) ≤ τ * k →
      let w := (replicaExcitationProjection Ω k B ⊗ₖ
        (1 : Matrix ((Fin k → ι 3) × (Fin k → ι 4)) ((Fin k → ι 3) × (Fin k → ι 4)) ℂ)) *ᵥ u
      (star (w ∘ e) ⬝ᵥ (A⁻¹ *ᵥ (w ∘ e))).re ≤ c * ‖WithLp.toLp 2 w‖ ^ 2) →
    P * (A⁻¹).submatrix e.symm e.symm * P ≤ b • P ∧ b⁻¹ • P.submatrix e e ≤ A ∧
      ∀ (n : ℕ) (Z : Matrix (Config k ι) (Fin n) ℂ),
        Z * Zᴴ = symProj (copyPerm ((f : Fin 5) → ι f) k) →
        IsStarProjection (Zᴴ * P.submatrix e e * Z) ∧
          b⁻¹ • (Zᴴ * P.submatrix e e * Z) ≤ Zᴴ * A * Z := by
  intro e W A P b hcomponent
  have hA : A.PosDef := posDef_replicaMetric_disjoint_inv_mul_inv_mul_sq ι ht.le k
    (by decide) (by decide) (by decide)
  have hP : IsStarProjection P := isStarProjection_replicaLowDefectProjection Ω hΩ k ellC ellR τ
  have hinv : P * (A⁻¹).submatrix e.symm e.symm * P ≤ b • P := by
    refine replicaLowDefectProjection_compression_le_of_component_bounds
      Ω hΩ k ellC ellR hτ hτhalf hc.le (hA.inv.posSemidef.submatrix e.symm) fun u hu B hB => ?_
    dsimp only
    rw [star_dotProduct_submatrix_equiv]
    exact hcomponent u hu B hB
  have hb : 0 < b := by positivity
  refine ⟨hinv, ?_, fun n Z hZ =>
    ⟨isStarProjection_compressed_replicaLowDefectProjection ι Ω hΩ k ellC ellR τ Z hZ,
      hA.lower_pin_of_reindexed_inverse_compression e hP hb hinv Z⟩⟩
  simpa only [conjTranspose_one, one_mul, mul_one] using
    hA.lower_pin_of_reindexed_inverse_compression e hP hb hinv
      (1 : Matrix (Config k ι) (Config k ι) ℂ)

/-- The actual rough inverse compression, the resulting lower pin and its
compression in the same symmetric coordinates, with the exact subset-counting
and polynomial losses. No marginal moment hypothesis is needed. Source: `07-comparators.tex`,
`comparator:inverse-compression` and `comparator:lower-pin`, lines 550--615. -/
theorem exists_replicaLowDefectProjection_rough_lower_pin
    {t : ℝ} (ht : 0 < t) (htsmall : 4 * t ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (Ω : ι 0 × (ι 1 × ι 2) → ℂ),
      ‖WithLp.toLp 2 Ω‖ = 1 →
      ∀ (ellC ellR : IrrepLabel (Equiv.Perm (Fin k))) (τ S ε : ℝ),
      0 ≤ τ → τ ≤ 1 / 2 →
      2 * (k : ℝ) * S - ε ≤ Real.log ellC.dim + Real.log ellR.dim →
      let e := fiveFactorCopiesEquiv ι k
      let W := replicaMetric ι t k
      let A := ((W {0, 3})⁻¹ * (W {2, 4})⁻¹ * W {1}) ^ 2
      let P := replicaLowDefectProjection (C := ι 3) (R := ι 4) Ω k ellC ellR τ
      let d := Real.log (Fintype.card (ι 3)) + Real.log (Fintype.card (ι 4))
      let D := max ((Fintype.card (ι 0) * Fintype.card (ι 3)) ^ 2)
        ((Fintype.card (ι 2) * Fintype.card (ι 4)) ^ 2)
      let c := ((k : ℝ) + 2) ^ (C + (D : ℝ)) * Real.exp
        (-(k : ℝ) * (2 * t) * (2 * S - τ * d - 3 * Real.binEntropy τ) +
          (2 * t) * ε)
      let b := ((k : ℝ) + 1) * Real.exp (k * Real.binEntropy τ) * c
      P * (A⁻¹).submatrix e.symm e.symm * P ≤ b • P ∧ b⁻¹ • P.submatrix e e ≤ A ∧
        ∀ (n : ℕ) (Z : Matrix (Config k ι) (Fin n) ℂ),
          Z * Zᴴ = symProj (copyPerm ((f : Fin 5) → ι f) k) →
          IsStarProjection (Zᴴ * P.submatrix e e * Z) ∧
            b⁻¹ • (Zᴴ * P.submatrix e e * Z) ≤ Zᴴ * A * Z := by
  obtain ⟨C, hC, hcomponent⟩ :=
    exists_replicaExcitationComponent_inverse_rough_uniform_le ι ht htsmall
  refine ⟨C, hC, ?_⟩
  intro k Ω hΩ ellC ellR τ S ε hτ hτhalf hlabel e W A P d D c b
  exact compression_and_lower_pin_of_component_bounds ht hΩ hτ hτhalf (by positivity)
    fun u hu B hB => hcomponent k B Ω hΩ ellC ellR u hu τ S ε hτ hτhalf hB hlabel

/-- The actual sharp inverse compression, the resulting lower pin and its
compression in the same symmetric coordinates. The moment bounds concern the
original three physical marginals, and the labels are the two original
auxiliary labels. Source:
`07-comparators.tex`, `comparator:inverse-compression` and `comparator:lower-pin`,
lines 550--615. -/
theorem exists_replicaLowDefectProjection_sharp_lower_pin
    {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ)
      (Ω : ι 0 × (ι 1 × ι 2) → ℂ), ‖WithLp.toLp 2 Ω‖ = 1 →
      ∀ (ellC ellR : IrrepLabel (Equiv.Perm (Fin k))) (K r : ℝ),
      (∀ j : Fin 3, ∀ v : ℝ, |v| ≤ r →
        Real.log (Entropy.surprisalMoment
          (posSemidef_physicalSingletonDensity ι Ω j).isHermitian.eigenvalues v) ≤
        v * vonNeumannEntropy (physicalSingletonDensity ι Ω j)
          (posSemidef_physicalSingletonDensity ι Ω j).isHermitian + K * v ^ 2) →
      20 * t ≤ r → 20 * t ≤ 1 → 0 ≤ K →
      ∀ (τ S ε : ℝ), 0 ≤ τ → τ ≤ 1 / 2 →
      2 * (k : ℝ) * S - ε ≤ Real.log ellC.dim + Real.log ellR.dim →
      let P := replicaLowDefectProjection (C := ι 3) (R := ι 4) Ω k ellC ellR τ
      let W := replicaMetric ι t k
      let A := ((W {0, 3})⁻¹ * (W {2, 4})⁻¹ * W {1}) ^ 2
      let η := fiveFactorCopiesEquiv ι k
      let Sj := fun j => vonNeumannEntropy (physicalSingletonDensity ι Ω j)
        (posSemidef_physicalSingletonDensity ι Ω j).isHermitian
      let g := Sj 0 + Sj 2 - Sj 1
      let d := Real.log (Fintype.card (ι 3)) + Real.log (Fintype.card (ι 4))
      let D := fun j : Fin 5 => Fintype.card (ι j)
      let Λ := ((((D 0 * D 3) ^ 2 : ℕ) : ℝ) + (((D 2 * D 4) ^ 2 : ℕ) : ℝ) +
        ((D 0 ^ 2 : ℕ) : ℝ) / 2 + ((D 2 ^ 2 : ℕ) : ℝ) / 2) / 5
      let c := ((k : ℝ) + 2) ^ (C + Λ) * Real.exp
        (-(k : ℝ) * (2 * t) *
          (2 * S + (1 - τ) * g - τ * d - 3 * Real.binEntropy τ) +
          (2 * t) * ε + 25 * (k : ℝ) * K * (2 * t) ^ 2)
      let b := ((k : ℝ) + 1) * Real.exp (k * Real.binEntropy τ) * c
      P * (A⁻¹).submatrix η.symm η.symm * P ≤ b • P ∧ b⁻¹ • P.submatrix η η ≤ A ∧
        ∀ (n : ℕ) (Z : Matrix (Config k ι) (Fin n) ℂ),
          Z * Zᴴ = symProj (copyPerm ((f : Fin 5) → ι f) k) →
          IsStarProjection (Zᴴ * P.submatrix η η * Z) ∧
            b⁻¹ • (Zᴴ * P.submatrix η η * Z) ≤ Zᴴ * A * Z := by
  obtain ⟨C, hC, hcomponent⟩ := exists_replicaExcitationComponent_inverse_sharp_uniform_le ι ht
  refine ⟨C, hC, ?_⟩
  intro k Ω hΩ ellC ellR K r hmoment htr htone hK τ S ε hτ hτhalf hlabel
    P W A η Sj g d D Λ c b
  exact compression_and_lower_pin_of_component_bounds ht hΩ hτ hτhalf (by positivity)
    fun u hu B hB => hcomponent k B Ω hΩ ellC ellR u hu K r hmoment htr htone hK
      τ S ε hτ hτhalf hB hlabel

end FiveFactors

section Regional

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (β : V → Type u) (C R : Type u)
variable [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
variable [Fintype C] [DecidableEq C] [Fintype R] [DecidableEq R]

private theorem regional_lower_pin_pullback
    (Ω : ((v : V) → β v) → ℂ) (hΩ : ‖WithLp.toLp 2 Ω‖ = 1)
    (Q Y : Finset V) (hQY : Disjoint Q Y) (t : ℝ) (k : ℕ)
    (ellC ellR : IrrepLabel (Equiv.Perm (Fin k))) (τ : ℝ)
    {c₀ c : ℝ} (hc : c₀ ≤ c) (E : ℝ)
    (hpin :
      let b₀ := ((k : ℝ) + 1) * Real.exp (k * Real.binEntropy τ) *
        (((k : ℝ) + 2) ^ c₀ * Real.exp E)
      let ι := regionalFiveFactorSpace β C R Q Y
      let ψ := Ω ∘ (ManyBody.regionalPhysicalEquiv β Q Y hQY).symm
      let η := fiveFactorCopiesEquiv ι k
      let P := (replicaLowDefectProjection (C := C) (R := R)
        ψ k ellC ellR τ).submatrix η η
      let W := replicaMetric ι t k
      b₀⁻¹ • P ≤ ((W {0, 3})⁻¹ * (W {2, 4})⁻¹ * W {1}) ^ 2)
    (n : ℕ) (Z : Matrix (Config k (addedSiteSpace (addedSiteSpace β C) R)) (Fin n) ℂ) :
    let b := ((k : ℝ) + 1) * Real.exp (k * Real.binEntropy τ) * (((k : ℝ) + 2) ^ c * Real.exp E)
    let P := globalReplicaLowDefectProjection β C R Ω k ellC ellR τ
    let W := replicaMetric (addedSiteSpace (addedSiteSpace β C) R) t k
    let A := ((W (regionalOriginalRegion Q Y {0, 3}))⁻¹ *
      (W (regionalOriginalRegion Q Y {2, 4}))⁻¹ *
        W (regionalOriginalRegion Q Y {1})) ^ 2
    b⁻¹ • (Zᴴ * P * Z) ≤ Zᴴ * A * Z := by
  intro b P W A
  let b₀ := ((k : ℝ) + 1) * Real.exp (k * Real.binEntropy τ) *
    (((k : ℝ) + 2) ^ c₀ * Real.exp E)
  have hb₀ : 0 < b₀ := by positivity
  have hbb : b₀ ≤ b := by
    dsimp only [b₀, b]
    gcongr
    linarith only [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  let ι := regionalFiveFactorSpace β C R Q Y
  let ψ := Ω ∘ (ManyBody.regionalPhysicalEquiv β Q Y hQY).symm
  let η := fiveFactorCopiesEquiv ι k
  let e := regionalFiveFactorCopyEquiv β C R Q Y hQY k
  let Pc := (replicaLowDefectProjection (C := C) (R := R)
    ψ k ellC ellR τ).submatrix η η
  have hψ : ‖WithLp.toLp 2 ψ‖ = 1 :=
    (ManyBody.norm_regionalPhysicalVector β Ω Q Y hQY).trans hΩ
  have hPc : 0 ≤ Pc := by
    exact ((Matrix.nonneg_iff_posSemidef.mp
      (isStarProjection_replicaLowDefectProjection ψ hψ k ellC ellR τ).nonneg).submatrix η).nonneg
  have hb : 0 < b := hb₀.trans_le hbb
  have hweak : b⁻¹ • Pc ≤
      ((replicaMetric ι t k {0, 3})⁻¹ *
        (replicaMetric ι t k {2, 4})⁻¹ * replicaMetric ι t k {1}) ^ 2 :=
    (smul_le_smul_of_nonneg_right ((inv_le_inv₀ hb hb₀).mpr hbb) hPc).trans hpin
  have hP : Pc.submatrix e e = P :=
    regionalFiveFactor_lowDefectProjection_eq_global β C R Ω hΩ Q Y hQY k ellC ellR τ
  have hA := replicaMetric_inv_mul_inv_mul_sq_submatrix_regionalFiveFactorCopyEquiv
    β C R Q Y hQY t k {0, 3} {2, 4} {1}
  change ((replicaMetric ι t k {0, 3})⁻¹ *
    (replicaMetric ι t k {2, 4})⁻¹ * replicaMetric ι t k {1}) ^ 2 =
      A.submatrix e.symm e.symm at hA
  have hpull : b⁻¹ • P ≤ A := by
    apply Matrix.le_iff.mpr
    simpa only [hA, Matrix.submatrix_sub, Matrix.submatrix_smul,
      Pi.sub_apply, Pi.smul_apply, hP, Matrix.submatrix_submatrix,
      Equiv.symm_comp_self, Matrix.submatrix_id_id] using
        (Matrix.le_iff.mp hweak).submatrix e
  apply Matrix.le_iff.mpr
  simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] using
    (Matrix.le_iff.mp hpull).conjTranspose_mul_mul_same Z

variable [∀ v, Nonempty (β v)]

/-- One rough polynomial constant works for all regional cuts, with the
same global low-defect projection and any fixed symmetric coordinates.
Only the original unit vector and original auxiliary-label bound enter;
no marginal moment assumption is imposed. Source: `07-comparators.tex`,
`comparator:lower-pin`, lines 585--615. -/
theorem exists_globalReplicaLowDefectProjection_rough_lower_pin [Nonempty R] [Nonempty C]
    {t : ℝ} (ht : 0 < t) (htsmall : 4 * t ≤ 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (k : ℕ) (Ω : ((v : V) → β v) → ℂ),
      ‖WithLp.toLp 2 Ω‖ = 1 →
      ∀ (ellC ellR : IrrepLabel (Equiv.Perm (Fin k))) (τ S ε : ℝ),
      0 ≤ τ → τ ≤ 1 / 2 →
      2 * (k : ℝ) * S - ε ≤ Real.log ellC.dim + Real.log ellR.dim →
      let P := globalReplicaLowDefectProjection β C R Ω k ellC ellR τ
      let d := Real.log (Fintype.card C) + Real.log (Fintype.card R)
      let b := ((k : ℝ) + 1) * Real.exp (k * Real.binEntropy τ) *
        (((k : ℝ) + 2) ^ c * Real.exp
          (-(k : ℝ) * (2 * t) * (2 * S - τ * d - 3 * Real.binEntropy τ) + (2 * t) * ε))
      ∀ (n : ℕ) (Z : Matrix (Config k (addedSiteSpace (addedSiteSpace β C) R)) (Fin n) ℂ),
        Z * Zᴴ = symProj (copyPerm ((v : Option (Option V)) →
          addedSiteSpace (addedSiteSpace β C) R v) k) →
        IsStarProjection (Zᴴ * P * Z) ∧
          ∀ (Q Y : Finset V), Disjoint Q Y →
            let W := replicaMetric (addedSiteSpace (addedSiteSpace β C) R) t k
            let A := ((W (regionalOriginalRegion Q Y {0, 3}))⁻¹ *
              (W (regionalOriginalRegion Q Y {2, 4}))⁻¹ *
                W (regionalOriginalRegion Q Y {1})) ^ 2
            b⁻¹ • (Zᴴ * P * Z) ≤ Zᴴ * A * Z := by
  classical
  let ι := fun p : Finset V × Finset V => regionalFiveFactorSpace β C R p.1 p.2
  choose c₀ _hc₀ hlocal using fun p : Finset V × Finset V =>
    exists_replicaLowDefectProjection_rough_lower_pin (ι p) ht htsmall
  let D := fun p : Finset V × Finset V =>
    max ((Fintype.card (ι p 0) * Fintype.card C) ^ 2)
      ((Fintype.card (ι p 2) * Fintype.card R) ^ 2)
  let f := fun p : Finset V × Finset V => c₀ p + (D p : ℝ)
  let c := max 0 ((Finset.univ : Finset (Finset V × Finset V)).sup'
    Finset.univ_nonempty f)
  have hfc (p : Finset V × Finset V) : f p ≤ c :=
    (Finset.le_sup' f (Finset.mem_univ p)).trans (le_max_right _ _)
  refine ⟨c, le_max_left _ _, ?_⟩
  intro k Ω hΩ ellC ellR τ S ε hτ hτhalf hlabel P d b n Z hZZ
  refine ⟨(globalReplicaLowDefectProjection_properties β C R Ω hΩ k ellC ellR τ).2.2
    n Z hZZ, ?_⟩
  intro Q Y hQY W A
  let ψ := Ω ∘ (ManyBody.regionalPhysicalEquiv β Q Y hQY).symm
  have hψ : ‖WithLp.toLp 2 ψ‖ = 1 :=
    (ManyBody.norm_regionalPhysicalVector β Ω Q Y hQY).trans hΩ
  exact regional_lower_pin_pullback β C R Ω hΩ Q Y hQY t k ellC ellR τ
    (hfc (Q, Y)) _ (hlocal (Q, Y) k ψ hψ ellC ellR τ S ε hτ hτhalf hlabel).2.1 n Z

/-- One sharp polynomial constant works for all regional cuts. The moment
hypotheses concern the three reductions of the original vector, while the
same global projection and the same symmetric coordinates are used for
every cut. Source: `07-comparators.tex`, `comparator:lower-pin`, lines 585--615. -/
theorem exists_globalReplicaLowDefectProjection_sharp_lower_pin [Nonempty R] [Nonempty C]
    {t : ℝ} (ht : 0 < t) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (k : ℕ) (Ω : ((v : V) → β v) → ℂ),
      ‖WithLp.toLp 2 Ω‖ = 1 →
      ∀ (ellC ellR : IrrepLabel (Equiv.Perm (Fin k))) (τ S ε : ℝ),
      0 ≤ τ → τ ≤ 1 / 2 →
      2 * (k : ℝ) * S - ε ≤ Real.log ellC.dim + Real.log ellR.dim →
      let P := globalReplicaLowDefectProjection β C R Ω k ellC ellR τ
      let d := Real.log (Fintype.card C) + Real.log (Fintype.card R)
      ∀ (n : ℕ) (Z : Matrix (Config k (addedSiteSpace (addedSiteSpace β C) R)) (Fin n) ℂ),
        Z * Zᴴ = symProj (copyPerm ((v : Option (Option V)) →
          addedSiteSpace (addedSiteSpace β C) R v) k) →
        IsStarProjection (Zᴴ * P * Z) ∧
          ∀ (Q Y : Finset V), Disjoint Q Y → ∀ (K r : ℝ),
            (∀ j : Fin 3, ∀ v : ℝ, |v| ≤ r →
              let T := ManyBody.regionalPhysicalRegion Q Y j
              Real.log (Entropy.surprisalMoment
                (ManyBody.regionState_posSemidef T (WithLp.toLp 2 Ω)).isHermitian.eigenvalues
                v) ≤
                  v * ManyBody.regionEntropy (WithLp.toLp 2 Ω) T + K * v ^ 2) →
            20 * t ≤ r → 20 * t ≤ 1 → 0 ≤ K →
            let g := ManyBody.regionEntropy (WithLp.toLp 2 Ω) Q +
              ManyBody.regionEntropy (WithLp.toLp 2 Ω) (Q ∪ Y)ᶜ -
              ManyBody.regionEntropy (WithLp.toLp 2 Ω) Y
            let b := ((k : ℝ) + 1) * Real.exp (k * Real.binEntropy τ) *
              (((k : ℝ) + 2) ^ c * Real.exp
                (-(k : ℝ) * (2 * t) *
                  (2 * S + (1 - τ) * g - τ * d - 3 * Real.binEntropy τ) +
                    (2 * t) * ε + 25 * (k : ℝ) * K * (2 * t) ^ 2))
            let W := replicaMetric (addedSiteSpace (addedSiteSpace β C) R) t k
            let A := ((W (regionalOriginalRegion Q Y {0, 3}))⁻¹ *
              (W (regionalOriginalRegion Q Y {2, 4}))⁻¹ *
                W (regionalOriginalRegion Q Y {1})) ^ 2
            b⁻¹ • (Zᴴ * P * Z) ≤ Zᴴ * A * Z := by
  classical
  let ι := fun p : Finset V × Finset V => regionalFiveFactorSpace β C R p.1 p.2
  choose c₀ _hc₀ hlocal using fun p : Finset V × Finset V =>
    exists_replicaLowDefectProjection_sharp_lower_pin (ι p) ht
  let D := fun (p : Finset V × Finset V) (j : Fin 5) => Fintype.card (ι p j)
  let Λ := fun p : Finset V × Finset V =>
    ((((D p 0 * D p 3) ^ 2 : ℕ) : ℝ) + (((D p 2 * D p 4) ^ 2 : ℕ) : ℝ) +
      ((D p 0 ^ 2 : ℕ) : ℝ) / 2 + ((D p 2 ^ 2 : ℕ) : ℝ) / 2) / 5
  let f := fun p : Finset V × Finset V => c₀ p + Λ p
  let c := max 0 ((Finset.univ : Finset (Finset V × Finset V)).sup'
    Finset.univ_nonempty f)
  have hfc (p : Finset V × Finset V) : f p ≤ c :=
    (Finset.le_sup' f (Finset.mem_univ p)).trans (le_max_right _ _)
  refine ⟨c, le_max_left _ _, ?_⟩
  intro k Ω hΩ ellC ellR τ S ε hτ hτhalf hlabel P d n Z hZZ
  refine ⟨(globalReplicaLowDefectProjection_properties β C R Ω hΩ k ellC ellR τ).2.2
    n Z hZZ, ?_⟩
  intro Q Y hQY K r hmoment htr htone hK g b W A
  let ψ := Ω ∘ (ManyBody.regionalPhysicalEquiv β Q Y hQY).symm
  have hψ : ‖WithLp.toLp 2 ψ‖ = 1 :=
    (ManyBody.norm_regionalPhysicalVector β Ω Q Y hQY).trans hΩ
  have hstats := regional_physicalSingleton_spectral_statistics β C R Ω Q Y hQY
  have hmoment' (j : Fin 3) (v : ℝ) (hv : |v| ≤ r) :
      Real.log (Entropy.surprisalMoment
        (posSemidef_physicalSingletonDensity (ι (Q, Y)) ψ j).isHermitian.eigenvalues v) ≤
      v * vonNeumannEntropy (physicalSingletonDensity (ι (Q, Y)) ψ j)
        (posSemidef_physicalSingletonDensity (ι (Q, Y)) ψ j).isHermitian + K * v ^ 2 := by
    rw [(hstats j).2 v, (hstats j).1]
    exact hmoment j v hv
  have hg :
      vonNeumannEntropy (physicalSingletonDensity (ι (Q, Y)) ψ 0)
          (posSemidef_physicalSingletonDensity (ι (Q, Y)) ψ 0).isHermitian +
        vonNeumannEntropy (physicalSingletonDensity (ι (Q, Y)) ψ 2)
          (posSemidef_physicalSingletonDensity (ι (Q, Y)) ψ 2).isHermitian -
        vonNeumannEntropy (physicalSingletonDensity (ι (Q, Y)) ψ 1)
          (posSemidef_physicalSingletonDensity (ι (Q, Y)) ψ 1).isHermitian = g := by
    rw [(hstats 0).1, (hstats 2).1, (hstats 1).1]
    rfl
  apply regional_lower_pin_pullback β C R Ω hΩ Q Y hQY t k ellC ellR τ (hfc (Q, Y)) _ _ n Z
  have h := (hlocal (Q, Y) k ψ hψ ellC ellR K r hmoment' htr htone hK
    τ S ε hτ hτhalf hlabel).2.1
  dsimp +instances only [ι, regionalFiveFactorSpaceFintype,
    regionalFiveFactorSpaceDecidableEq] at h ⊢
  simpa only [hg, f, Λ, D, ψ, ι,
    (show Real.log (Fintype.card (ι (Q, Y) 3)) +
      Real.log (Fintype.card (ι (Q, Y) 4)) = d from rfl)] using! h

end Regional

end Matrix
