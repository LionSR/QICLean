/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Entropy.Surprisal.RankMass
import QICLean.ManyBody.Entropy.SupportedMarginalTails
import QICLean.ManyBody.Sites.CutMatrix
import QICLean.Spectral.Eigenvalue.TailTraceNorm

/-!
# Regional entropy from leading spectral mass

Let a unit vector of cut rank `D` have squared overlap at least `p > 0` with
a unique gapped ground vector. The entropy of its ground-state marginal is at
most `log (2 * D / p)` plus a term of order `sqrt ℬ * (1 + log (1 / p))`,
where `ℬ` is the logarithmic budget of the crossing interactions and the norm
bound and the gap are fixed.

A nearby marginal purified on a space of dimension `D` is another source of
leading spectral mass. These estimates combine the marginal tail of OpenAI,
*A two-dimensional area law from a global spectral gap*, Lemma 3.1, with the
Ky Fan variational principle. The site set and the cut are arbitrary.
-/

open scoped ComplexOrder

namespace ManyBody

open Matrix Entropy
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable
    {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {n : V → ℕ}
    {h : ι → Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ} {D : ι → Finset V}
    {J E₀ Δ : ℝ} {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))} (A : Finset V)
    (hsupp : ∀ i, IsSupportedOn (h i) (D i)) (hherm : ∀ i, (h i).IsHermitian)
    (hJ : 0 ≤ J) (hnorm : ∀ i, ‖h i‖ ≤ J) (hΩ : ‖Ω‖ = 1) (hΔ : 0 < Δ)
    (heig : toEuclideanLin (∑ i, h i) Ω = (E₀ : ℂ) • Ω)
    (hgap : ((∑ i, h i) - (E₀ : ℂ) • 1 -
      (Δ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef)

include hsupp hherm hJ hnorm hΩ hΔ heig hgap

/-- A lower bound on the mass of the leading marginal eigenvalues controls the entropy
of a unique gapped ground state by the crossing budget and the number of eigenvalues. -/
theorem regionEntropy_le_of_kyFanMass {k : ℕ} {p : ℝ} (hp : 0 < p)
    (hmass : p ≤ (regionState_isHermitian A Ω).kyFanNorm k) :
    regionEntropy Ω A ≤ Real.log (2 * k / p) +
      32 * Real.sqrt ((1 + J / Δ) * ManyBody.cutLogBudget D n A) *
        (Real.exp 1 / 2 + Real.log (4 / p)) := by
  classical
  let b := 32 * Real.sqrt ((1 + J / Δ) * ManyBody.cutLogBudget D n A)
  let w := b * (Real.exp 1 / 2 + Real.log (4 / p))
  let S := regionEntropy Ω A
  let hρ := regionState_posSemidef A Ω
  have hb : 0 < b := by
    have hbud : 1 ≤ ManyBody.cutLogBudget D n A := Entropy.one_le_cutLogBudget _ _
    dsimp [b]
    positivity
  have htail := surprisalTail_cut_le hsupp hherm hJ hnorm hΩ hΔ heig hgap
    (regionState_eq_partialTraceRight_cutVector A Ω).symm hρ.isHermitian w
  have htail' : surprisalTail hρ.isHermitian.eigenvalues S w ≤ p / 2 := by
    apply le_trans (htail.trans (min_le_right _ _))
    change 2 * Real.exp (Real.exp 1 / 2) * Real.exp (-(w / b)) ≤ _
    rw [show w / b = Real.exp 1 / 2 + Real.log (4 / p) from
      mul_div_cancel_left₀ _ hb.ne', neg_add, Real.exp_add,
      Real.exp_neg, Real.exp_neg, Real.exp_log (by positivity : 0 < 4 / p)]
    field_simp
    norm_num
  have h := hmass.trans (hρ.kyFanNorm_le_surprisalTail_add_mul_exp k S w)
  have hme : p / 2 ≤ (k : ℝ) * Real.exp (w - S) := by linarith
  have hcancel : Real.exp (w - S) * Real.exp (S - w) = 1 := by
    rw [← Real.exp_add, show w - S + (S - w) = 0 by ring, Real.exp_zero]
  have he : Real.exp (S - w) ≤ 2 * (k : ℝ) / p := by
    apply (le_div_iff₀ hp).mpr
    have hx := mul_le_mul_of_nonneg_right hme (Real.exp_pos (S - w)).le
    rw [mul_assoc, hcancel, mul_one] at hx
    linarith
  have hh := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp] at hh
  change S ≤ _ + w
  linarith

/-- For a unique gapped ground state, any unit vector with a lower bound
on squared overlap gives a regional entropy bound in terms of its cut rank
and the logarithmic budget of the interactions crossing that cut. -/
theorem regionEntropy_le_of_cutRank_overlap
    {φ : EuclideanSpace ℂ (∀ v, Fin (n v))} (hφ : ‖φ‖ = 1)
    {p : ℝ} (hp : 0 < p) (hoverlap : p ≤ ‖⟪Ω, φ⟫_ℂ‖ ^ 2) :
    regionEntropy Ω A ≤ Real.log (2 * cutRank A φ / p) +
      32 * Real.sqrt ((1 + J / Δ) * ManyBody.cutLogBudget D n A) *
        (Real.exp 1 / 2 + Real.log (4 / p)) := by
  apply regionEntropy_le_of_kyFanMass A hsupp hherm hJ hnorm hΩ hΔ heig hgap hp
  have hky := Matrix.normSq_inner_le_kyFanNorm (cutVector A Ω) (cutVector A φ)
    ((ManyBody.norm_cutVector A φ).trans hφ) (cutRank A φ) (by rfl)
  have hinner : ⟪cutVector A Ω, cutVector A φ⟫_ℂ = ⟪Ω, φ⟫_ℂ :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (cutEquiv (fun v ↦ Fin (n v)) A)).inner_map_map Ω φ
  rw [← hinner] at hoverlap
  apply hoverlap.trans
  convert! hky using 2

/-- A nearby regional state purified on a finite auxiliary space has at most that
space's dimension of occupied eigenvalues. At fixed trace error below one this
gives a regional entropy bound. The local-ground-state comparison of Michalakis
and Zwolak, arXiv:1109.1588, Corollaries 3–4, supplies such a marginal. -/
theorem regionEntropy_le_of_nearby_purification {κ : Type*} [Fintype κ]
    (χ : EuclideanSpace ℂ (RegionConfig (fun v ↦ Fin (n v)) A × κ)) (hχ : ‖χ‖ = 1)
    {δ : ℝ} (hδ : δ < 1)
    (hclose : traceDistance (regionState Ω A)
      (partialTraceRight (vecMulVec (WithLp.ofLp χ) (star (WithLp.ofLp χ)))) ≤ δ) :
    regionEntropy Ω A ≤ Real.log (2 * Fintype.card κ / (1 - δ)) +
      32 * Real.sqrt ((1 + J / Δ) * ManyBody.cutLogBudget D n A) *
        (Real.exp 1 / 2 + Real.log (4 / (1 - δ))) := by
  classical
  let σ := partialTraceRight (vecMulVec (WithLp.ofLp χ) (star (WithLp.ofLp χ)))
  have hσ : σ.PosSemidef := (posSemidef_vecMulVec_self_star _).partialTraceRight
  have hσtr : σ.trace = 1 := by
    dsimp [σ]
    rw [trace_partialTraceRight, trace_vecMulVec,
      ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, hχ]
    norm_num
  have hρtr : (regionState Ω A).trace = 1 := trace_regionState_eq_one hΩ
  have hnear := (regionState_isHermitian A Ω).trace_sub_kyFanNorm_le_add_traceDistance
    hσ.isHermitian (hρtr.trans hσtr.symm) (Fintype.card κ)
  have hself := normSq_inner_le_kyFanNorm χ χ hχ (Fintype.card κ)
    (schmidtRank_le_right (WithLp.ofLp χ))
  have hmass : 1 ≤ hσ.isHermitian.kyFanNorm (Fintype.card κ) := by
    rw [inner_self_eq_norm_sq_to_K, hχ] at hself
    simpa [σ, partialTraceRight_vecMulVec_eq] using hself
  apply regionEntropy_le_of_kyFanMass A hsupp hherm hJ hnorm hΩ hΔ heig hgap (sub_pos.mpr hδ)
  change traceDistance (regionState Ω A) σ ≤ δ at hclose
  rw [hρtr, hσtr] at hnear
  linarith

end ManyBody
