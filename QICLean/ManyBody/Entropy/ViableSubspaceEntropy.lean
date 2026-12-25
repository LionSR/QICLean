/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Subspace.ViableSubspaceCoordinates
public import QICLean.ManyBody.Sites.RegionMatrix
public import QICLean.ManyBody.Sites.CutMatrix
public import QICLean.Analysis.TraceNorm.TraceDistance
public import QICLean.ManyBody.Sites.Cut
public import QICLean.Spectral.Eigenvalue.KyFanNorm
import QICLean.Channel.Schmidt.ViableSubspaceSchmidtRank
import QICLean.Channel.Schmidt.MaximalOverlap
import QICLean.ManyBody.Entropy.SupportedMarginalTails
import QICLean.Spectral.Eigenvalue.TailTraceNorm
import QICLean.Entropy.Surprisal.MarginalTails

/-!
# Regional entropy from viable subspaces

For one fixed unit vector, viable-subspace bounds control tails of a single
ordered eigenvalue distribution. The entropy of that distribution is the
von Neumann entropy of the vector's reduced state. The actual finite-product
splitting is identified with the canonical tensor-product coordinates, so
no compatibility between independently chosen coordinate maps is assumed.
The marginal identity itself requires no normalization or nonempty region.

These statements support ALVV, arXiv:1602.08828v2, the proof of Theorem
`thm:al-dg`, lines 1080–1099. The spectral interpretation of reduced states
is Wolf, Chapter 3, Lemma 3.1, and Chapter 8, Section 8.2.

The module also treats: Regional entropy from leading spectral mass.
-/

@[expose] public section

section ViableSubspaceEntropySection

open scoped BigOperators TensorProduct InnerProductSpace ComplexOrder Matrix

namespace Submodule

/-- The same unit target vector and the same cut isometry determine one
spectral probability distribution before all choices of accuracy, viable
subspace and rank. Its eigenvalue tails inherit every viable-subspace
bound. Auxiliary to ALVV, arXiv:1602.08828v2, proof of `thm:al-dg`,
lines 1080–1094, and Wolf, Chapter 3, Lemma 3.1; the entropy identity is
Wolf, Chapter 8, Section 8.2, Eq. (8.15). -/
theorem unit_cut_spectral_probability
    {E σ β : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype σ] [Fintype β] [DecidableEq σ] [DecidableEq β]
    (Tm : E ≃ₗᵢ[ℂ] (EuclideanSpace ℂ σ ⊗[ℂ] EuclideanSpace ℂ β))
    (G : Submodule ℂ E) (ψ : E) (hψG : ψ ∈ G) (hψ : ‖ψ‖ = 1) :
    let w := (euclideanTensorEquiv σ β).symm (Tm ψ)
    let C := Matrix.schmidtCoeffMatrix (WithLp.ofLp w)
    let hρ := Matrix.posSemidef_self_mul_conjTranspose C
    let p := hρ.isHermitian.eigenvalues₀
    (∀ a, 0 ≤ p a) ∧ (∑ a, p a = 1) ∧
      vonNeumannEntropy (C * Cᴴ) hρ.isHermitian = Entropy.probabilityEntropy p ∧
      ∀ (δ : ℝ) (S : Submodule ℂ (EuclideanSpace ℂ σ)) (R : ℕ),
        Module.finrank ℂ S ≤ R →
        IsViable δ S (G.map (Tm.toLinearEquiv :
          E →ₗ[ℂ] EuclideanSpace ℂ σ ⊗[ℂ] EuclideanSpace ℂ β)) →
        (∑ a ∈ Finset.univ.filter
          (fun a : Fin (Fintype.card σ) ↦ R ≤ a.val), p a) ≤ δ := by
  intro w C hρ p
  have hw : ‖w‖ = 1 := by
    simpa only [w, LinearIsometryEquiv.norm_map] using hψ
  have htrace : (C * Cᴴ).trace = 1 :=
    Matrix.trace_schmidtCoeffMatrix_mul_conjTranspose_of_norm_one w hw
  have hdesc (a : Fin (Fintype.card σ)) :
      hρ.isHermitian.descEigenvalue a.val = p a := by
    simp only [Matrix.IsHermitian.descEigenvalue, dite_eq_left a.isLt, p]
  have hp (a) : 0 ≤ p a := by
    rw [← hdesc a]
    exact hρ.descEigenvalue_nonneg a.val
  have hsum : ∑ a, p a = 1 := by
    simp_rw [← hdesc]
    rw [Fin.sum_univ_eq_sum_range, hρ.isHermitian.sum_descEigenvalue_card]
    exact posSemidef_trace_one_eigenvalues_sum_one hρ htrace
  have hmem : euclideanTensorEquiv σ β w ∈
      G.map (Tm.toLinearEquiv :
        E →ₗ[ℂ] EuclideanSpace ℂ σ ⊗[ℂ] EuclideanSpace ℂ β) := by
    dsimp only [w]
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact ⟨ψ, hψG, rfl⟩
  refine ⟨hp, hsum, vonNeumannEntropy_eq_probabilityEntropy_eigenvalues₀ hρ.isHermitian, ?_⟩
  intro δ S R hSR hV
  rcases le_or_gt 1 δ with hδ | hδ
  · exact ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun a _ _ ↦ hp a).trans_eq hsum).trans hδ
  have hmass0 := hV.one_sub_le_kyFanNorm hδ hmem hw
  have hmass : 1 - δ ≤ hρ.isHermitian.kyFanNorm R :=
    le_trans hmass0 (hρ.kyFanNorm_mono hSR)
  change (∑ a ∈ Finset.univ.filter
    (fun a : Fin (Fintype.card σ) ↦ R ≤ a.val), hρ.isHermitian.eigenvalues₀ a) ≤ δ
  rw [hρ.isHermitian.sum_eigenvalues₀_filter_le, htrace]
  simpa only [Complex.one_re] using (sub_le_comm.mp hmass)

/-- The exterior-first tensor identification followed by the tensor commutor
has exactly the region-first product coordinates of the original vector.
No compatibility between independently chosen identifications is assumed. -/
private theorem euclideanTensorEquiv_symm_actualRegionSplit
    {V : Type*} [Fintype V] [DecidableEq V]
    (siteType : V → Type*) [∀ v, Fintype (siteType v)] [∀ v, DecidableEq (siteType v)]
    (J : Finset V) (ψ : EuclideanSpace ℂ ((v : V) → siteType v)) :
    let σ := ManyBody.RegionConfig siteType J
    let β := ManyBody.ComplConfig siteType J
    let tau := (ManyBody.cutEquiv siteType J).trans (Equiv.prodComm _ _)
    let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
    let Phi := ((EuclideanSpace.basisFun β ℂ).tensorProduct
      (EuclideanSpace.basisFun σ ℂ)).repr
    let Tm := (U.trans Phi.symm).trans
      (TensorProduct.commIsometry ℂ (EuclideanSpace ℂ β) (EuclideanSpace ℂ σ))
    (euclideanTensorEquiv σ β).symm (Tm ψ) =
      WithLp.toLp 2 (fun x : σ × β ↦ ψ ((ManyBody.cutEquiv siteType J).symm x)) := by
  intro σ β tau U Phi Tm
  change (euclideanTensorEquiv σ β).symm
      (TensorProduct.commIsometry ℂ (EuclideanSpace ℂ β) (EuclideanSpace ℂ σ)
        (euclideanTensorEquiv β σ (U ψ))) = _
  rw [euclideanTensorEquiv_symm_comm]
  ext ⟨a, b⟩
  rfl

/-- In the canonical regional tensor coordinates, the coefficient Gram matrix
is the original regional state, and its von Neumann entropy is the original
regional entropy. No normalization of the vector is required. Supporting
coordinate identity for ALVV, arXiv:1602.08828v2, proof of Theorem `thm:al-dg`,
lines 1080–1094. -/
theorem actualRegionSplit_marginal_and_entropy
    {V : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ}
    (J : Finset V) (ψ : EuclideanSpace ℂ ((v : V) → Fin (n v))) :
    let siteType := fun v : V ↦ Fin (n v)
    let σ := ManyBody.RegionConfig siteType J
    let β := ManyBody.ComplConfig siteType J
    let tau := (ManyBody.cutEquiv siteType J).trans (Equiv.prodComm _ _)
    let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
    let Phi := ((EuclideanSpace.basisFun β ℂ).tensorProduct
      (EuclideanSpace.basisFun σ ℂ)).repr
    let Tm := (U.trans Phi.symm).trans
      (TensorProduct.commIsometry ℂ (EuclideanSpace ℂ β) (EuclideanSpace ℂ σ))
    let psiCoord := (euclideanTensorEquiv σ β).symm (Tm ψ)
    let C := Matrix.schmidtCoeffMatrix (WithLp.ofLp psiCoord)
    C * Cᴴ = ManyBody.regionState ψ J ∧
      vonNeumannEntropy (C * Cᴴ) (Matrix.posSemidef_self_mul_conjTranspose C).isHermitian =
        ManyBody.regionEntropy ψ J := by
  intro siteType σ β tau U Phi Tm psiCoord C
  have hsplit : psiCoord =
      WithLp.toLp 2 (fun x : σ × β ↦ ψ ((ManyBody.cutEquiv siteType J).symm x)) :=
    euclideanTensorEquiv_symm_actualRegionSplit siteType J ψ
  have hmarginal : C * Cᴴ = ManyBody.regionState ψ J := by
    rw [ManyBody.regionState_eq_partialTraceRight_cutVector,
      Matrix.partialTraceRight_vecMulVec_eq]
    exact congrArg (fun x : EuclideanSpace ℂ (σ × β) ↦
      Matrix.schmidtCoeffMatrix (WithLp.ofLp x) *
        (Matrix.schmidtCoeffMatrix (WithLp.ofLp x))ᴴ) hsplit
  exact ⟨hmarginal, vonNeumannEntropy_congr hmarginal _ _⟩

end Submodule

end ViableSubspaceEntropySection

section CutRankOverlapSection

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

end CutRankOverlapSection
