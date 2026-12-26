/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.RegionEntropy
public import QICLean.ManyBody.Sites.Template.Defs
import QICLean.ManyBody.Entropy.Template.TwoFamilies
import QICLean.ManyBody.Entropy.RegionStrongSubadditivity
import QICLean.ManyBody.Entropy.RegionEntropyInequalities

/-!
# The numerical entropy estimate for an ordered decomposition

The two-family entropy bound and the regional dimension bound imply an entropy
estimate linear in the number of cut edges whenever the residual site count and
the sum of the mutual-information errors have linear bounds. The constants in
the conclusion are computed from those two supplied estimates.

This proves only the final numerical implication. Construction of the ordered
decomposition and derivation of its residual and information estimates remain
necessary to establish the uniform ground-state area law.

## References

OpenAI, *A two-dimensional area law from a global spectral gap* (2026), proof of
Theorem 1.1, `10-geometry.tex`, lines 846–857, immutable source
`openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

Independently formalized; no OpenAI Lean proof text is reused.

## A boundary entropy estimate from information on birth targets

For an ordered two-family partition, each retained piece is contained in a
larger birth target. A mutual-information estimate for the target against the
whole union of the exterior and the earlier pieces of the same family passes
to the retained piece by discarding part of the first system. The existing
two-family entropy cancellation then gives the boundary estimate.

The ordered partition, target information estimates, residual-size estimate
and summable scale losses are explicit premises. Their geometric construction
and uniform dependence on the Hamiltonian parameters remain separate steps.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*, proof
of Theorem 1.1, `10-geometry.tex`, lines 838–852, immutable revision
`openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Independently formalized; no OpenAI Lean proof text is reused.

## Boundary entropy from amplification-neighborhood information

Information about a birth target and the complement of its amplification
neighborhood bounds information about the whole union of the exterior and the
earlier actual pieces of the same geometric family. Discarding part of the
second system and applying the existing birth-target entropy bound gives the
boundary coefficient for the same original normalized vector.

The ordered partition, target containments, whole-union exclusion, information
estimates, residual-size bound and summable scale losses are explicit premises.
Their geometric construction and uniform dependence on the Hamiltonian
parameters remain separate steps in the full ground-state area law.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*, proof
of Theorem 1.1, `10-geometry.tex`, lines 815–852, immutable revision
`openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Independently formalized from the manuscript; no upstream Lean proof text is reused.
-/

@[expose] public section

section

open scoped BigOperators
open ManyBody (planeDomainGraph edgeBoundary)

namespace ManyBody

/-- The final numerical implication in the proof of the area law. Source:
proof of Theorem 1.1, `10-geometry.tex`, lines 846–857. The partition, its residual
site bound, and the total information-error bound are inputs; this theorem does
not assert their existence or prove the uniform ground-state area law. -/
theorem regionEntropy_le_boundary_of_partition_estimates
    (Λ : Finset (ℤ × ℤ)) (q : ℕ) (hq : 1 ≤ q)
    (Ω : EuclideanSpace ℂ (↥Λ → Fin q)) (hΩ : ‖Ω‖ = 1) (A : Finset ↥Λ)
    (P : ManyBody.OrderedTwoFamilyPartition A) (ε : Fin P.pieceCount → ℝ)
    (hε : ∀ i, ManyBody.regionMutualInformation Ω (P.piece i)
      (Aᶜ ∪ P.earlierSameFamily i) ≤ ε i)
    (cD cE : ℝ)
    (hD : (P.residual.card : ℝ) ≤ cD * (edgeBoundary (planeDomainGraph Λ) A).card)
    (hE : (∑ i, ε i) ≤ cE * (edgeBoundary (planeDomainGraph Λ) A).card) :
    ManyBody.regionEntropy Ω A ≤
      (cD * Real.log q + cE / 2) * (edgeBoundary (planeDomainGraph Λ) A).card := by
  have h := P.entropy_le_residual_add_half_sum _ Ω hΩ ε hε
  have hdim := ManyBody.regionEntropy_le_card_mul_log hΩ P.residual
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hD' := mul_le_mul_of_nonneg_right hD hlog
  have hE' := mul_le_mul_of_nonneg_left hE (by norm_num : (0 : ℝ) ≤ 1 / 2)
  linarith only [h, hdim, hD', hE']

end ManyBody

end
