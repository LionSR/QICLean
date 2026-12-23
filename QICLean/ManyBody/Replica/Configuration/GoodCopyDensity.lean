/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Replica.Configuration.GoodCopyFactorization
public import QICLean.Algebra.PartialTrace
public import QICLean.Analysis.TraceNorm.TraceDistance
public import QICLean.Analysis.Exponential.KroneckerExponential
public import QICLean.Representation.Permutation.LabelProjectors
public import QICLean.Representation.TensorPower.Action

/-!
# Product densities of the good physical copies and auxiliary systems

An actual excitation component factors into the prescribed ground states on
its good copies and a partial contraction on the remaining registers. Taking
partial traces gives a product density on the good physical copies and the
entire auxiliary register. The auxiliary factor is the literal marginal of
the same component, rather than a separately supplied state.

These identities supply the product step in *A two-dimensional area law from
a global spectral gap*, `07-comparators.tex`, lines 520–549, equation
`comparator:merge-moments`. Only normalization of the one-copy ground vector
is used. Zero components and zero copies are included. Regional restriction,
independent-copy physical moments, auxiliary permutation invariance and the
merge-moment bound are further assertions.

Independently formalized from the manuscript; no upstream Lean proof text is
reused.

## Main results

* `Matrix.trace_exp_labelEntropy_replicaExcitationComponent_eq`: physical label moments of an
  excitation component.
-/

@[expose] public section

open scoped BigOperators Matrix Kronecker

section GoodCopyDensity

namespace Matrix

variable {A C : Type*} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
private theorem goodAuxiliary_density_factorization_with_remainder
    (Ω : A → ℂ) (hΩ : ‖WithLp.toLp 2 Ω‖ = 1) {k : ℕ} (B : Finset (Fin k))
    (u : (Fin k → A) × C → ℂ) :
    let w := (replicaExcitationProjection Ω k B ⊗ₖ (1 : Matrix C C ℂ)) *ᵥ u
    let φ : ManyBody.ComplConfig (fun _ : Fin k => A) B → ℂ :=
      fun g => ∏ i : {i // i ∉ B}, Ω (g i)
    let f := fun x : (ManyBody.ComplConfig (fun _ : Fin k => A) B × C) ×
        ManyBody.RegionConfig (fun _ : Fin k => A) B =>
      w ((ManyBody.cutEquiv (fun _ : Fin k => A) B).symm (x.2, x.1.1), x.1.2)
    partialTraceRight (vecMulVec f (star f)) =
      vecMulVec φ (star φ) ⊗ₖ
        partialTraceLeft (vecMulVec (replicaGoodCopyRemainder Ω B w)
          (star (replicaGoodCopyRemainder Ω B w))) := by
  classical
  dsimp only
  ext ⟨g, c⟩ ⟨g', c'⟩
  simp only [partialTraceRight_apply, vecMulVec_apply, Pi.star_apply,
    replicaExcitationProjection_mulVec_factorization Ω hΩ B u,
    kroneckerMap_apply, partialTraceLeft_apply, star_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

/-
Original formalization, no upstream Lean proof text reused.
Manuscript: September 24, 2026, comparator:merge-moments, lines 520–549.
-/

/-- The actual auxiliary marginal is unchanged by contracting the unit ground
state on every good physical copy. *A two-dimensional area law from a global
spectral gap*, `07-comparators.tex`, lines 520–549, equation
`comparator:merge-moments`. The component need not be normalized or nonzero. -/
theorem partialTraceLeft_replicaExcitationComponent_eq_remainder
    (Ω : A → ℂ) (hΩ : ‖WithLp.toLp 2 Ω‖ = 1) {k : ℕ} (B : Finset (Fin k))
    (u : (Fin k → A) × C → ℂ) :
    let w := (replicaExcitationProjection Ω k B ⊗ₖ (1 : Matrix C C ℂ)) *ᵥ u
    partialTraceLeft (vecMulVec w (star w)) =
      partialTraceLeft (vecMulVec (replicaGoodCopyRemainder Ω B w)
        (star (replicaGoodCopyRemainder Ω B w))) := by
  classical
  dsimp only
  have hdot : (∑ a : A, Ω a * star (Ω a)) = 1 := by
    simpa only [EuclideanSpace.inner_toLp_toLp, dotProduct, Pi.star_apply, hΩ,
      RCLike.ofReal_one, one_pow] using
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 Ω))
  have hgood : (∑ g : ManyBody.ComplConfig (fun _ : Fin k => A) B,
      (∏ i : {i // i ∉ B}, Ω (g i)) * star (∏ i : {i // i ∉ B}, Ω (g i))) = 1 := by
    simp only [star_prod, ← Finset.prod_mul_distrib]
    simpa only [hdot, Finset.prod_const_one] using
      (Fintype.prod_sum (fun (_ : {i // i ∉ B}) (a : A) => Ω a * star (Ω a))).symm
  ext c c'
  rw [partialTraceLeft_apply]
  rw [← (ManyBody.cutEquiv (fun _ : Fin k => A) B).symm.sum_comp]
  simp only [Fintype.sum_prod_type, vecMulVec_apply, Pi.star_apply,
    replicaExcitationProjection_mulVec_factorization Ω hΩ B u,
    partialTraceLeft_apply, star_mul]
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = (∑ g : ManyBody.ComplConfig (fun _ : Fin k => A) B,
        (∏ i : {i // i ∉ B}, Ω (g i)) * star (∏ i : {i // i ∉ B}, Ω (g i))) *
        (replicaGoodCopyRemainder Ω B
          ((replicaExcitationProjection Ω k B ⊗ₖ (1 : Matrix C C ℂ)) *ᵥ u) (b,c) *
        star (replicaGoodCopyRemainder Ω B
          ((replicaExcitationProjection Ω k B ⊗ₖ (1 : Matrix C C ℂ)) *ᵥ u) (b,c'))) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro g _
      ring
    _ = _ := by rw [hgood, one_mul]

/-
Original formalization, no upstream Lean proof text reused.
Manuscript: September 24, 2026, comparator:merge-moments, lines 520–549.
-/

/-- Tracing the bad physical copies of an actual excitation component gives
exactly the tensor product of the good ground-state density and that component's
actual auxiliary marginal. *A two-dimensional area law from a global spectral
gap*, `07-comparators.tex`, lines 520–549, equation `comparator:merge-moments`.
No product-state or independence hypothesis is supplied. -/
theorem partialTraceRight_replicaExcitationComponent_goodAuxiliary_density
    (Ω : A → ℂ) (hΩ : ‖WithLp.toLp 2 Ω‖ = 1) {k : ℕ} (B : Finset (Fin k))
    (u : (Fin k → A) × C → ℂ) :
    let w := (replicaExcitationProjection Ω k B ⊗ₖ (1 : Matrix C C ℂ)) *ᵥ u
    let φ : ManyBody.ComplConfig (fun _ : Fin k => A) B → ℂ :=
      fun g => ∏ i : {i // i ∉ B}, Ω (g i)
    let f := fun x : (ManyBody.ComplConfig (fun _ : Fin k => A) B × C) ×
        ManyBody.RegionConfig (fun _ : Fin k => A) B =>
      w ((ManyBody.cutEquiv (fun _ : Fin k => A) B).symm (x.2, x.1.1), x.1.2)
    partialTraceRight (vecMulVec f (star f)) =
      vecMulVec φ (star φ) ⊗ₖ partialTraceLeft (vecMulVec w (star w)) := by
  dsimp only
  rw [partialTraceLeft_replicaExcitationComponent_eq_remainder Ω hΩ B u]
  exact goodAuxiliary_density_factorization_with_remainder Ω hΩ B u

end Matrix

section ReplicaRegionalDensity

/-!
# Regional product density of the good physical copies

For a bipartite one-copy ground vector, the actual excitation component has
that ground vector on every good copy. Tracing the complementary physical
region on those copies, together with all bad physical copies, gives the
tensor power of the original regional density, tensored with the literal
auxiliary marginal of the same component. The good coordinates are enumerated
by the chosen finite-set equivalence.

This is the regional product step in *A two-dimensional area law from a
global spectral gap*, `07-comparators.tex`, lines 520–549, equation
`comparator:merge-moments`. Only the one-copy ground vector is unit. The
original vector and component may be unnormalized or zero; zero copies and
empty good sets are included. Restriction to the good auxiliary register,
its permutation symmetry and the merge-moment estimate remain further steps.

Independently formalized from the manuscript; no upstream Lean proof text is
reused.
-/

open scoped BigOperators Matrix Kronecker
namespace Matrix
variable {Q T C : Type*} [Fintype Q] [DecidableEq Q]
  [Fintype T] [DecidableEq T] [Fintype C] [DecidableEq C]

/-
Original formalization, no upstream Lean proof text reused.
Manuscript: September 24, 2026, comparator:merge-moments, lines 520–549.
-/

/-- The actual marginal on the good copies of a physical region and the whole
auxiliary register is the tensor product of the original regional density
power and the auxiliary marginal of the same component. *A two-dimensional
area law from a global spectral gap*, `07-comparators.tex`, lines 520–549,
equation `comparator:merge-moments`. No regional product hypothesis is supplied. -/
theorem partialTraceRight_replicaExcitationComponent_goodRegional_density
    (Ω : Q × T → ℂ) (hΩ : ‖WithLp.toLp 2 Ω‖ = 1)
    {k : ℕ} (B : Finset (Fin k)) (u : (Fin k → Q × T) × C → ℂ) :
    let w := (replicaExcitationProjection Ω k B ⊗ₖ (1 : Matrix C C ℂ)) *ᵥ u
    let f := fun x : ((Fin (Bᶜ.card) → Q) × C) ×
        ((Fin (Bᶜ.card) → T) × (↥B → Q × T)) =>
      w ((ManyBody.cutEquiv (fun _ : Fin k => Q × T) B).symm
        (x.2.2, fun i => (x.1.1 ((Finset.equivFin Bᶜ) (Finset.complSubtypeEquiv B i)),
          x.2.1 ((Finset.equivFin Bᶜ) (Finset.complSubtypeEquiv B i)))), x.1.2)
    partialTraceRight (vecMulVec f (star f)) =
      piKronecker (fun _ : Fin (Bᶜ.card) => partialTraceRight (vecMulVec Ω (star Ω))) ⊗ₖ
        partialTraceLeft (vecMulVec w (star w)) := by
  classical
  dsimp only
  rw [partialTraceLeft_replicaExcitationComponent_eq_remainder Ω hΩ B u]
  have hprod (a : Fin (Bᶜ.card) → Q) (b : Fin (Bᶜ.card) → T) :
      (∏ i : {i // i ∉ B}, Ω (a ((Finset.equivFin Bᶜ) (Finset.complSubtypeEquiv B i)),
        b ((Finset.equivFin Bᶜ) (Finset.complSubtypeEquiv B i)))) = ∏ i, Ω (a i, b i) :=
    ((Finset.complSubtypeEquiv B).trans
      (Finset.equivFin Bᶜ)).prod_comp (fun i => Ω (a i, b i))
  ext ⟨q, c⟩ ⟨q', c'⟩
  simp only [partialTraceRight_apply, vecMulVec_apply, Pi.star_apply,
    Fintype.sum_prod_type, replicaExcitationProjection_mulVec_factorization Ω hΩ B u,
    kroneckerMap_apply, partialTraceLeft_apply, piKronecker_apply, star_mul]
  simp_rw [hprod]
  let R := replicaGoodCopyRemainder Ω B
    ((replicaExcitationProjection Ω k B ⊗ₖ (1 : Matrix C C ℂ)) *ᵥ u)
  change (∑ t : Fin (Bᶜ.card) → T, ∑ b : ↥B → Q × T,
      (∏ i, Ω (q i, t i)) * R (b, c) *
      (star (R (b, c')) * star (∏ i, Ω (q' i, t i)))) =
    (∏ i, ∑ t, Ω (q i, t) * star (Ω (q' i, t))) *
      ∑ b : ↥B → Q × T, R (b, c) * star (R (b, c'))
  calc
    _ = (∑ t : Fin (Bᶜ.card) → T,
        (∏ i, Ω (q i, t i)) * star (∏ i, Ω (q' i, t i))) *
        ∑ b : ↥B → Q × T, R (b, c) * star (R (b, c')) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by
      congr 1
      simp only [star_prod, ← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum (fun (i : Fin (Bᶜ.card)) (t : T) =>
        Ω (q i, t) * star (Ω (q' i, t)))).symm
end Matrix

end ReplicaRegionalDensity

end GoodCopyDensity

section PhysicalLabelMoment

/-!
## Physical label moments of an excitation component

The actual excitation component has the unit ground vector on every good copy.
For any physical region, its exponential label moment therefore equals the iid
regional moment multiplied by the squared norm of the same component. The left
side retains every complementary physical and exterior coordinate in its literal
rank-one trace pairing; no marginal or independence premise is supplied.

This is the exact iid evaluation used in OpenAI, *A two-dimensional area law from
a global spectral gap*, September 24, 2026, `07-comparators.tex`, lines 556–560,
following the regional product argument at lines 520–549. The exponent is any real
number, so both physical signs are included. Zero copies and zero components are
included. This identity does not prove the signed centred label-moment rate at
lines 227–237, equation `comparator:signed-label-moments`, or the sharp comparison.

Independently formalized from the manuscript; no upstream Lean proof text is
reused.
-/

namespace Matrix

variable {Q T K : Type*} [Fintype Q] [DecidableEq Q]
  [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]

/-
Original formalization, no upstream Lean proof text reused.
Manuscript: September 24, 2026, comparator:component-inverse, lines 520–549 and 556–560.
-/

/-- The exponential label trace pairing of the actual excitation component is
its squared norm times the iid one-region label moment, for every real exponent.
The chosen good-copy enumeration is the same on the retained region and its
complement, and every exterior coordinate remains in the original rank-one
pairing. OpenAI, *A two-dimensional area law from a global spectral gap*,
September 24, 2026, `07-comparators.tex`, lines 520–549 and 556–560, equation
`comparator:component-inverse`. Only the one-copy ground vector is unit; no
symmetry, marginal identity, component normalization or nonzero premise is used. -/
theorem trace_exp_labelEntropy_replicaExcitationComponent_eq
    (Ω : Q × T → ℂ) (hΩ : ‖WithLp.toLp 2 Ω‖ = 1)
    {k : ℕ} (B : Finset (Fin k)) (u : (Fin k → Q × T) × K → ℂ) (a : ℝ) :
    let m := Bᶜ.card
    let w := (replicaExcitationProjection Ω k B ⊗ₖ (1 : Matrix K K ℂ)) *ᵥ u
    let f := fun x : ((Fin m → Q) × K) × ((Fin m → T) × (↥B → Q × T)) =>
      w ((ManyBody.cutEquiv (fun _ : Fin k => Q × T) B).symm
        (x.2.2, fun i => (x.1.1 ((Finset.equivFin Bᶜ) (Finset.complSubtypeEquiv B i)),
          x.2.1 ((Finset.equivFin Bᶜ) (Finset.complSubtypeEquiv B i)))), x.1.2)
    let F := PermutationRepresentation.labelEntropy (TensorPower.copyPerm Q m)
    let ρ := piKronecker (fun _ : Fin m => partialTraceRight (vecMulVec Ω (star Ω)))
    (vecMulVec f (star f) * NormedSpace.exp ((a : ℂ) •
      ((F ⊗ₖ (1 : Matrix K K ℂ)) ⊗ₖ
        (1 : Matrix ((Fin m → T) × (↥B → Q × T))
          ((Fin m → T) × (↥B → Q × T)) ℂ)))).trace =
      (‖WithLp.toLp 2 w‖ ^ 2 : ℂ) * (ρ * NormedSpace.exp ((a : ℂ) • F)).trace := by
  intro m w f F ρ
  rw [← Matrix.smul_kronecker, Matrix.exp_kronecker_one,
    ← trace_partialTraceRight_mul]
  rw [partialTraceRight_replicaExcitationComponent_goodRegional_density Ω hΩ B u]
  rw [← Matrix.smul_kronecker, Matrix.exp_kronecker_one,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.trace_kronecker,
    trace_partialTraceLeft]
  rw [trace_vecMulVec, ← EuclideanSpace.inner_eq_star_dotProduct
    (WithLp.toLp 2 w) (WithLp.toLp 2 w), inner_self_eq_norm_sq_to_K]
  exact mul_comm _ _
end Matrix

end PhysicalLabelMoment
