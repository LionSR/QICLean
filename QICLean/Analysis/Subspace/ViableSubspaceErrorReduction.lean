/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Subspace.ViableSubspace
public import QICLean.Analysis.Subspace.ViableSubspaceTensor
import Mathlib.Algebra.Order.Star.Real
import QICLean.Analysis.Subspace.FamilyImage

/-!
# Error reduction of close subspaces

Arad, Landau, Vazirani and Vidick, *Rigorous RG algorithms and area laws for low energy
eigenstates in 1D* (arXiv:1602.08828v2, `local_alg_arxiv_v2.tex`), improve a viable set by applying
an approximate ground state projection `K` (Lemma `l:er`, lines 597–622). The operator step of
that proof is the following. Suppose `K` maps the target `T` and its orthogonal complement into
themselves, does not shrink vectors of `T`, and shrinks squared norms on `Tᗮ` by the factor `Δ`.
If `U` is `δ`-close to `T` with `δ < 1`, then the image `K U` is `Δ / (1 - δ) ^ 2`-close to `T`.
For a spectral approximate ground state projection `K = ∑ i, L_i ⊗ A_i ⊗ R_i` and
`U = H_L ⊗ S ⊗ H_R`, the image `K U` lies in `H_L ⊗ V ⊗ H_R` with `V = span {A_i S}`, so `V` is
`Δ / (1 - δ) ^ 2`-viable by monotonicity of closeness.

The nested-target version allows arbitrary spectrum between the lower and upper cutoffs.
The tensor-product consequences are proved in `ViableSubspaceSpectralProjector.lean`.

## Main statements

* `Submodule.IsCloseTo.mono`: a larger subspace stays close.
* `Submodule.IsCloseTo.map_of_contract`: the operator step of Lemma `l:er`.
* `Submodule.IsCloseTo.map_of_nested_contract`: error reduction between nested targets.
* `Submodule.IsViable.map_of_nested_tensor_decomposition_sharp`,
  `Submodule.IsViable.map_of_tensor_decomposition_sharp`: sharp viability reduction by a finite
  tensor family.
-/

@[expose] public section

section ViableSubspaceErrorReduction

open scoped InnerProductSpace

namespace Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- Closeness to `T` passes to every larger subspace. -/
theorem IsCloseTo.mono {δ : ℝ} {U U' T : Submodule 𝕜 E} (h : IsCloseTo δ U T) (hU : U ≤ U') :
    IsCloseTo δ U' T := by
  rw [isCloseTo_iff] at h ⊢
  intro t ht
  refine (h t ht).trans ?_
  have hle : ‖U.starProjection t‖ ≤ ‖U'.starProjection t‖ := by
    have := congrArg (fun A : E →L[𝕜] E => A t) (starProjection_comp_starProjection_of_le hU)
    simp only [ContinuousLinearMap.comp_apply] at this
    rw [← this]
    exact U.norm_starProjection_apply_le _
  gcongr

/-- Error reduction between nested targets. If `U` is close to `Tplus`, an operator
that expands on `T ⊆ Tplus` and contracts `Tplusᗮ` into `Tᗮ` improves closeness to `T`.
No spectral gap between the two spaces is assumed. This is the operator step in
ALVV, arXiv:1602.08828v2, Theorem `t:aisgapless`, lines 1037–1041. -/
theorem IsCloseTo.map_of_nested_contract {δ Δ : ℝ} {U T Tplus : Submodule 𝕜 E}
    (K : E →L[𝕜] E) (hT : T ≤ Tplus)
    (h : IsCloseTo δ U Tplus) (hδ : δ < 1) (hΔ : 0 ≤ Δ)
    (hKT : ∀ t ∈ T, K t ∈ T) (hKTo : ∀ q ∈ Tplusᗮ, K q ∈ Tᗮ)
    (hlow : ∀ t ∈ T, ‖t‖ ≤ ‖K t‖)
    (hhigh : ∀ q ∈ Tplusᗮ, ‖K q‖ ^ 2 ≤ Δ * ‖q‖ ^ 2) :
    IsCloseTo (Δ / (1 - δ) ^ 2) (U.map K.toLinearMap) T := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  rw [isCloseTo_iff]
  intro t ht
  -- A preimage `r ∈ T` of `t` under `K`.
  obtain ⟨r, hrT, hKr⟩ : ∃ r ∈ T, K r = t := by
    let f : T →ₗ[𝕜] T := (K.toLinearMap ∘ₗ T.subtype).codRestrict T fun x => hKT x x.property
    have hinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have h0 : K x = 0 := congrArg Subtype.val hx
      have := hlow x x.property
      rw [h0, norm_zero] at this
      exact Subtype.ext (norm_le_zero_iff.mp this)
    obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.mp hinj ⟨t, ht⟩
    exact ⟨x, x.property, congrArg Subtype.val hx⟩
  have hr : ‖r‖ ≤ ‖t‖ := hKr ▸ hlow r hrT
  obtain ⟨u, hu, hPu, hun⟩ := h.exists_mem_starProjection_eq hδ (hT hrT)
  have h1δ : 0 < 1 - δ := by linarith
  have hut : ‖u‖ ≤ ‖t‖ / (1 - δ) := hun.trans (div_le_div_of_nonneg_right hr h1δ.le)
  -- The component `q = u - r` of `u` orthogonal to `Tplus`.
  set q := u - r with hq_def
  have hq : q ∈ Tplusᗮ := by
    rw [hq_def, ← hPu]
    exact Tplus.sub_starProjection_mem_orthogonal u
  have hqu : ‖q‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have := norm_sq_eq_add_norm_sq_starProjection u Tplus
    rw [starProjection_orthogonal_val, hPu] at this
    linarith [sq_nonneg ‖r‖]
  have hy : ‖K q‖ ^ 2 ≤ Δ / (1 - δ) ^ 2 * ‖t‖ ^ 2 := by
    calc ‖K q‖ ^ 2 ≤ Δ * ‖q‖ ^ 2 := hhigh q hq
      _ ≤ Δ * (‖t‖ / (1 - δ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (hqu.trans (pow_le_pow_left₀ (norm_nonneg _) hut 2)) hΔ
      _ = Δ / (1 - δ) ^ 2 * ‖t‖ ^ 2 := by rw [div_pow]; ring
  -- `K u = t + K q` with orthogonal summands.
  have hKu : K u = t + K q := by
    rw [hq_def, map_sub, hKr, add_sub_cancel]
  have horth : ⟪t, K q⟫_𝕜 = 0 := inner_right_of_mem_orthogonal ht (hKTo q hq)
  have hnKu : ‖K u‖ ^ 2 = ‖t‖ ^ 2 + ‖K q‖ ^ 2 := by
    rw [hKu, sq, sq, sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  -- The overlap of `K u ∈ K U` with `t`.
  set P := (U.map K.toLinearMap).starProjection
  have hmem : K u ∈ U.map K.toLinearMap := mem_map_of_mem hu
  have hinner : ⟪K u, P t⟫_𝕜 = (‖t‖ ^ 2 : 𝕜) := by
    rw [← (U.map K.toLinearMap).inner_starProjection_left_eq_right,
      (U.map K.toLinearMap).starProjection_eq_self_iff.mpr hmem, hKu, inner_add_left,
      inner_left_of_mem_orthogonal ht (hKTo q hq), add_zero, inner_self_eq_norm_sq_to_K]
  have hov : ‖t‖ ^ 2 ≤ ‖K u‖ * ‖P t‖ := by
    have := norm_inner_le_norm (𝕜 := 𝕜) (K u) (P t)
    rw [hinner, ← RCLike.ofReal_pow, RCLike.norm_ofReal, abs_of_nonneg (by positivity)] at this
    exact this
  have hsq : ‖t‖ ^ 2 * ‖t‖ ^ 2 ≤ (‖t‖ ^ 2 + ‖K q‖ ^ 2) * ‖P t‖ ^ 2 := by
    rw [← hnKu]
    have h0 : 0 ≤ ‖t‖ ^ 2 := by positivity
    linarith [mul_le_mul hov hov h0 (by positivity)]
  set x := ‖t‖ ^ 2
  set y := ‖K q‖ ^ 2
  set p := ‖P t‖ ^ 2
  have hx : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hp : 0 ≤ p := by positivity
  by_contra hcon
  push Not at hcon
  -- `p < x - y`, so `(x + y) p < x ^ 2 - y ^ 2 ≤ x ^ 2`.
  have hpxy : p < x - y := by linarith
  rcases hx.eq_or_lt with hx0 | hx0
  · rw [← hx0] at hcon
    linarith
  · nlinarith only [hsq, hy0, mul_lt_mul_of_pos_left hpxy (by linarith : 0 < x + y)]

/-- **The operator step of Lemma `l:er` (error reduction).** Let `K` map `T` and `Tᗮ` into
themselves, with `‖t‖ ≤ ‖K t‖` on `T` and `‖K q‖ ^ 2 ≤ Δ ‖q‖ ^ 2` on `Tᗮ`. If `U` is `δ`-close
to `T` with `δ < 1`, then `K U` is `Δ / (1 - δ) ^ 2`-close to `T`. Arad, Landau, Vazirani and
Vidick, arXiv:1602.08828v2, proof of Lemma `l:er` (lines 606–622). -/
theorem IsCloseTo.map_of_contract {δ Δ : ℝ} {U T : Submodule 𝕜 E} (K : E →L[𝕜] E)
    (h : IsCloseTo δ U T) (hδ : δ < 1) (hΔ : 0 ≤ Δ) (hKT : ∀ t ∈ T, K t ∈ T)
    (hKTo : ∀ q ∈ Tᗮ, K q ∈ Tᗮ) (hlow : ∀ t ∈ T, ‖t‖ ≤ ‖K t‖)
    (hhigh : ∀ q ∈ Tᗮ, ‖K q‖ ^ 2 ≤ Δ * ‖q‖ ^ 2) :
    IsCloseTo (Δ / (1 - δ) ^ 2) (U.map K.toLinearMap) T := by
  exact h.map_of_nested_contract K le_rfl hδ hΔ hKT hKTo hlow hhigh

end Submodule

section ViableSubspaceSharpErrorReduction

/-!
# Sharp error reduction for close subspaces

The projection argument in ALVV, arXiv:1602.08828v2, Lemma `l:er`, lines 597–622,
also yields a normalized error bound. Its ratio of error to success contracts by
exactly the squared-norm contraction factor. This auxiliary estimate is useful
when the filtering operator is applied repeatedly. The nested version allows
spectrum between two cutoffs, as in Theorem `t:aisgapless`, lines 1037–1041.
-/

open scoped InnerProductSpace

namespace Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- Normalized error reduction between nested targets. The stronger projection-preimage
estimate refines the argument of ALVV, arXiv:1602.08828v2, Lemma `l:er`, lines 597–622,
and Theorem `t:aisgapless`, lines 1037–1041. No gap between the targets is assumed. -/
theorem IsCloseTo.map_of_nested_contract_sharp {δ Δ : ℝ} {U T Tplus : Submodule 𝕜 E}
    (K : E →L[𝕜] E) (hT : T ≤ Tplus)
    (h : IsCloseTo δ U Tplus) (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hΔ : 0 ≤ Δ)
    (hKT : ∀ t ∈ T, K t ∈ T) (hKTo : ∀ q ∈ Tplusᗮ, K q ∈ Tᗮ)
    (hlow : ∀ t ∈ T, ‖t‖ ≤ ‖K t‖)
    (hhigh : ∀ q ∈ Tplusᗮ, ‖K q‖ ^ 2 ≤ Δ * ‖q‖ ^ 2) :
    IsCloseTo (Δ * δ / (1 - δ + Δ * δ)) (U.map K.toLinearMap) T := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have hc : 0 < 1 - δ := by linarith
  have hd : 0 < 1 - δ + Δ * δ := by positivity
  rw [isCloseTo_iff]
  intro t ht
  obtain ⟨r, hrT, hKr⟩ : ∃ r ∈ T, K r = t := by
    let f : T →ₗ[𝕜] T := (K.toLinearMap ∘ₗ T.subtype).codRestrict T fun x => hKT x x.property
    have hinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have h0 : K x = 0 := congrArg Subtype.val hx
      have := hlow x x.property
      rw [h0, norm_zero] at this
      exact Subtype.ext (norm_le_zero_iff.mp this)
    obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.mp hinj ⟨t, ht⟩
    exact ⟨x, x.property, congrArg Subtype.val hx⟩
  have hr : ‖r‖ ≤ ‖t‖ := hKr ▸ hlow r hrT
  obtain ⟨u, hu, hPu, _, hun⟩ :=
    h.exists_mem_starProjection_eq_and_norm_sq_le hδ (hT hrT)
  set q := u - r with hq_def
  have hq : q ∈ Tplusᗮ := by
    rw [hq_def, ← hPu]
    exact Tplus.sub_starProjection_mem_orthogonal u
  have hpy : ‖u‖ ^ 2 = ‖r‖ ^ 2 + ‖q‖ ^ 2 := by
    have hh := norm_sq_eq_add_norm_sq_starProjection u Tplus
    rw [starProjection_orthogonal_val, hPu] at hh
    exact hh
  have hqn : ‖q‖ ^ 2 ≤ δ / (1 - δ) * ‖r‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    have hh := (le_div_iff₀ hc).mp hun
    nlinarith only [hδ0, hpy, hh]
  have hy : ‖K q‖ ^ 2 ≤ Δ * δ / (1 - δ) * ‖t‖ ^ 2 := by
    calc
      ‖K q‖ ^ 2 ≤ Δ * ‖q‖ ^ 2 := hhigh q hq
      _ ≤ Δ * (δ / (1 - δ) * ‖r‖ ^ 2) := mul_le_mul_of_nonneg_left hqn hΔ
      _ ≤ Δ * (δ / (1 - δ) * ‖t‖ ^ 2) := by gcongr
      _ = _ := by ring
  have hKu : K u = t + K q := by rw [hq_def, map_sub, hKr, add_sub_cancel]
  have horth : ⟪t, K q⟫_𝕜 = 0 := inner_right_of_mem_orthogonal ht (hKTo q hq)
  have hnKu : ‖K u‖ ^ 2 = ‖t‖ ^ 2 + ‖K q‖ ^ 2 := by
    rw [hKu, sq, sq, sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  set P := (U.map K.toLinearMap).starProjection
  have hmem : K u ∈ U.map K.toLinearMap := mem_map_of_mem hu
  have hinner : ⟪K u, P t⟫_𝕜 = (‖t‖ ^ 2 : 𝕜) := by
    rw [← (U.map K.toLinearMap).inner_starProjection_left_eq_right,
      (U.map K.toLinearMap).starProjection_eq_self_iff.mpr hmem, hKu, inner_add_left,
      inner_left_of_mem_orthogonal ht (hKTo q hq), add_zero, inner_self_eq_norm_sq_to_K]
  have hov : ‖t‖ ^ 2 ≤ ‖K u‖ * ‖P t‖ := by
    have hh := norm_inner_le_norm (𝕜 := 𝕜) (K u) (P t)
    rw [hinner, ← RCLike.ofReal_pow, RCLike.norm_ofReal,
      abs_of_nonneg (by positivity)] at hh
    exact hh
  have hsq : ‖t‖ ^ 2 * ‖t‖ ^ 2 ≤ (‖t‖ ^ 2 + ‖K q‖ ^ 2) * ‖P t‖ ^ 2 := by
    rw [← hnKu]
    linarith [mul_le_mul hov hov (sq_nonneg ‖t‖) (by positivity)]
  have herror : 1 - Δ * δ / (1 - δ + Δ * δ) =
      1 / (1 + Δ * δ / (1 - δ)) := by
    field_simp
    ring
  rw [herror]
  rcases eq_or_lt_of_le (sq_nonneg ‖t‖) with hx | hx
  · rw [← hx, mul_zero]
    positivity
  · have hcoef : 0 < 1 + Δ * δ / (1 - δ) := by positivity
    have hbound : ‖t‖ ^ 2 * ‖t‖ ^ 2 ≤
        ((1 + Δ * δ / (1 - δ)) * ‖t‖ ^ 2) * ‖P t‖ ^ 2 := by
      calc
        _ ≤ (‖t‖ ^ 2 + ‖K q‖ ^ 2) * ‖P t‖ ^ 2 := hsq
        _ ≤ _ := by gcongr; linarith [hy]
    rw [one_div_mul_eq_div, div_le_iff₀ hcoef]
    nlinarith only [hx, hbound]

/-- Sharp error reduction for a single target. This is the coincident-cutoff case of
the normalized projection argument refining ALVV, arXiv:1602.08828v2, Lemma `l:er`,
lines 597–622. -/
theorem IsCloseTo.map_of_contract_sharp {δ Δ : ℝ} {U T : Submodule 𝕜 E}
    (K : E →L[𝕜] E) (h : IsCloseTo δ U T) (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (hΔ : 0 ≤ Δ) (hKT : ∀ t ∈ T, K t ∈ T) (hKTo : ∀ q ∈ Tᗮ, K q ∈ Tᗮ)
    (hlow : ∀ t ∈ T, ‖t‖ ≤ ‖K t‖)
    (hhigh : ∀ q ∈ Tᗮ, ‖K q‖ ^ 2 ≤ Δ * ‖q‖ ^ 2) :
    IsCloseTo (Δ * δ / (1 - δ + Δ * δ)) (U.map K.toLinearMap) T := by
  exact h.map_of_nested_contract_sharp K le_rfl hδ0 hδ hΔ hKT hKTo hlow hhigh

end Submodule

end ViableSubspaceSharpErrorReduction

end ViableSubspaceErrorReduction

section ViableSubspaceSharpTensorReduction

/-!
## Sharp viability reduction by a finite tensor family

The normalized projection estimate applies to the actual retained-factor
family in a tensor decomposition. The low target is invariant and the
filter does not decrease norms there; it need not act as the identity on
that target. The same statement allows nested low-energy targets without
assuming a spectral gap between them.

These are supporting estimates for ALVV, arXiv:1602.08828v2,
Lemma `l:er`, lines 597–622, and Theorem `t:aisgapless`, lines 1037–1041.
The physical construction and the trimming analysis remain separate.
-/

open scoped TensorProduct InnerProductSpace

namespace Submodule

variable {𝕜 M R : Type*} [RCLike 𝕜]
  [NormedAddCommGroup M] [InnerProductSpace 𝕜 M] [FiniteDimensional 𝕜 M]
  [NormedAddCommGroup R] [InnerProductSpace 𝕜 R] [FiniteDimensional 𝕜 R]

/-- A finite tensor decomposition yields sharp normalized viability for a
nested lower target. Only minimum gain one on the lower target is needed;
there is no identity-on-band hypothesis. This refines the projection
argument in ALVV, arXiv:1602.08828v2, Lemma `l:er`, lines 606–622,
and Theorem `t:aisgapless`, lines 1037–1041. -/
theorem IsViable.map_of_nested_tensor_decomposition_sharp
    {ι : Type*} [Fintype ι] {δ Δ : ℝ}
    {S : Submodule 𝕜 M} {T Tplus : Submodule 𝕜 (M ⊗[𝕜] R)}
    {K : M ⊗[𝕜] R →L[𝕜] M ⊗[𝕜] R}
    (hT : T ≤ Tplus) (hS : IsViable δ S Tplus)
    (A : ι → M →L[𝕜] M) (B : ι → R →L[𝕜] R)
    (hdec : K = ∑ i, TensorProduct.mapL (A i) (B i))
    (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hΔ : 0 ≤ Δ)
    (hKT : ∀ t ∈ T, K t ∈ T) (hKTo : ∀ q ∈ Tplusᗮ, K q ∈ Tᗮ)
    (hlow : ∀ t ∈ T, ‖t‖ ≤ ‖K t‖)
    (hhigh : ∀ q ∈ Tplusᗮ, ‖K q‖ ^ 2 ≤ Δ * ‖q‖ ^ 2) :
    Module.finrank 𝕜 ↥(⨆ i, S.map (A i : M →ₗ[𝕜] M)) ≤
        Fintype.card ι * Module.finrank 𝕜 S ∧
      IsViable (Δ * δ / (1 - δ + Δ * δ))
        (⨆ i, S.map (A i : M →ₗ[𝕜] M)) T := by
  refine ⟨finrank_iSup_map_le_card_mul S (fun i ↦ (A i).toLinearMap), ?_⟩
  exact (hS.map_of_nested_contract_sharp K hT hδ0 hδ hΔ hKT hKTo hlow hhigh).mono
    (map_tensorProd_top_le_iSup_map S A B hdec)

/-- Sharp viability reduction for one target and the actual retained-factor
family. The low-band operator need not be constant. Supporting ALVV,
arXiv:1602.08828v2, Lemma `l:er`, lines 606–622. -/
theorem IsViable.map_of_tensor_decomposition_sharp
    {ι : Type*} [Fintype ι] {δ Δ : ℝ}
    {S : Submodule 𝕜 M} {T : Submodule 𝕜 (M ⊗[𝕜] R)}
    {K : M ⊗[𝕜] R →L[𝕜] M ⊗[𝕜] R}
    (hS : IsViable δ S T)
    (A : ι → M →L[𝕜] M) (B : ι → R →L[𝕜] R)
    (hdec : K = ∑ i, TensorProduct.mapL (A i) (B i))
    (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hΔ : 0 ≤ Δ)
    (hKT : ∀ t ∈ T, K t ∈ T) (hKTo : ∀ q ∈ Tᗮ, K q ∈ Tᗮ)
    (hlow : ∀ t ∈ T, ‖t‖ ≤ ‖K t‖)
    (hhigh : ∀ q ∈ Tᗮ, ‖K q‖ ^ 2 ≤ Δ * ‖q‖ ^ 2) :
    Module.finrank 𝕜 ↥(⨆ i, S.map (A i : M →ₗ[𝕜] M)) ≤
        Fintype.card ι * Module.finrank 𝕜 S ∧
      IsViable (Δ * δ / (1 - δ + Δ * δ))
        (⨆ i, S.map (A i : M →ₗ[𝕜] M)) T := by
  exact hS.map_of_nested_tensor_decomposition_sharp le_rfl A B hdec
    hδ0 hδ hΔ hKT hKTo hlow hhigh

end Submodule

end ViableSubspaceSharpTensorReduction
