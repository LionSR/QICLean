/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Entropy.Surprisal.RankMass
import QICLean.ManyBody.Entropy.SupportedMarginalTails
import QICLean.ManyBody.Sites.CutMatrix

/-!
# Regional entropy from cut rank and overlap

Let a unit vector of cut rank `D` have squared overlap at least `p > 0` with
a unique gapped ground vector. The entropy of its ground-state marginal is at
most `log (2 * D / p)` plus a term of order `sqrt ℬ * (1 + log (1 / p))`,
where `ℬ` is the logarithmic budget of the crossing interactions and the norm
bound and the gap are fixed.

This corollary combines the marginal tail of OpenAI, *A two-dimensional area
law from a global spectral gap*, Lemma 3.1, with the Ky Fan bound for Schmidt
overlap. The site set and the cut are arbitrary.
-/

open scoped ComplexOrder

namespace ManyBody

open Matrix Entropy
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-- For a unique gapped ground state, any unit vector with a lower bound
on squared overlap gives a regional entropy bound in terms of its cut rank
and the logarithmic budget of the interactions crossing that cut. -/
theorem regionEntropy_le_of_cutRank_overlap
    {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {n : V → ℕ}
    {h : ι → Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ} {D : ι → Finset V}
    {J E₀ Δ : ℝ} {Ω φ : EuclideanSpace ℂ (∀ v, Fin (n v))} (A : Finset V)
    (hsupp : ∀ i, IsSupportedOn (h i) (D i)) (hherm : ∀ i, (h i).IsHermitian)
    (hJ : 0 ≤ J) (hnorm : ∀ i, ‖h i‖ ≤ J) (hΩ : ‖Ω‖ = 1) (hΔ : 0 < Δ)
    (heig : toEuclideanLin (∑ i, h i) Ω = (E₀ : ℂ) • Ω)
    (hgap : ((∑ i, h i) - (E₀ : ℂ) • 1 -
      (Δ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef)
    (hφ : ‖φ‖ = 1) {p : ℝ} (hp : 0 < p) (hoverlap : p ≤ ‖⟪Ω, φ⟫_ℂ‖ ^ 2) :
    regionEntropy Ω A ≤ Real.log (2 * cutRank A φ / p) +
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
  have hky := Matrix.normSq_inner_le_kyFanNorm (cutVector A Ω) (cutVector A φ)
    ((ManyBody.norm_cutVector A φ).trans hφ) (cutRank A φ) (by rfl)
  have hinner : ⟪cutVector A Ω, cutVector A φ⟫_ℂ = ⟪Ω, φ⟫_ℂ :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (cutEquiv (fun v ↦ Fin (n v)) A)).inner_map_map Ω φ
  have hmass : p ≤ hρ.isHermitian.kyFanNorm (cutRank A φ) := by
    rw [← hinner] at hoverlap
    apply hoverlap.trans
    convert! hky using 2
  have h := hmass.trans (hρ.kyFanNorm_le_surprisalTail_add_mul_exp (cutRank A φ) S w)
  have hme : p / 2 ≤ (cutRank A φ : ℝ) * Real.exp (w - S) := by linarith
  have hcancel : Real.exp (w - S) * Real.exp (S - w) = 1 := by
    rw [← Real.exp_add, show w - S + (S - w) = 0 by ring, Real.exp_zero]
  have he : Real.exp (S - w) ≤ 2 * (cutRank A φ : ℝ) / p := by
    apply (le_div_iff₀ hp).mpr
    have hx := mul_le_mul_of_nonneg_right hme (Real.exp_pos (S - w)).le
    rw [mul_assoc, hcancel, mul_one] at hx
    linarith
  have hh := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp] at hh
  change S ≤ _ + w
  linarith

end ManyBody
