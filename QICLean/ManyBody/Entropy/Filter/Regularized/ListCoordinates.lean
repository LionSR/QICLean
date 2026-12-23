/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.Filter.Regularized.Marginal
public import QICLean.ManyBody.Entropy.Filter.PatchStationarity
public import QICLean.Analysis.FunctionalCalculus.CfcConjugation
public import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
public import QICLean.Analysis.Optimization.DensitySimplex
public import QICLean.Analysis.Convexity.LiebOperatorIntegral
public import QICLean.Analysis.Real.LogClipping

/-!
# Ordered patch outputs in canonical coordinates

The indexed regional filters give the same ordered output as the corresponding
list of patch factors after the canonical identification of full-region and
global configurations. The list places the outermost factor first and retains
every occurrence of a region. The identity holds for arbitrary regional matrices,
real exponents and real shifts, with the same convention for real matrix powers.
It includes empty lists, empty regions and zero local dimensions. The two objective
norms therefore agree, and a minimum over indexed densities gives a minimum
over all lists with the same positional regions and exponents. Normalizing the
outputs preserves this identification, including when the output vanishes.
Every regional marginal is therefore the regional state of that same normalized
patch-list output.

Source: OpenAI, *Polynomial PEPS approximation of gapped square-grid ground states*,
Proposition 4.1, `03-patches.tex`, `eq:patch-variational-problem`, lines 68–99,
revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

## Common eigenbases at regularized patch minima

At every feasible minimum of the ordered patch objective, each regional density
and the corresponding marginal of the normalized output have a common unitary
eigenbasis. Their eigenvalues satisfy the clipped formula with a positive
multiplier at most one. Regions are nested in increasing index order; repeated
regions retain separate density variables.

Source: OpenAI, *Polynomial PEPS approximation of gapped square-grid ground
states*, Proposition 4.1, `03-patches.tex`, lines 68–99 and 115–200,
`eq:patch-stationarity-commutation` and `eq:patch-clipped-eigenvalues`;
revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

## Clipped inverse-power filters at a regularized patch minimum

At a feasible minimum of the ordered patch objective, each regional inverse-power
filter commutes with the marginal of the same normalized output. Their common
unitary eigenbasis gives positive filter eigenvalues and a logarithmic estimate
with coefficient one half of the regional exponent. The estimate compares only
positive marginal coordinates. Repeated and empty regions are admitted.

Source: OpenAI, *Polynomial PEPS approximation of gapped square-grid ground
states*, Proposition 4.1, `03-patches.tex`, `eq:patch-variational-problem`,
`eq:patch-kkt`, `eq:patch-clipped-eigenvalues`, and `eq:patch-log-ratio`;
revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Independently formalized from the manuscript; no upstream Lean text is reused.
-/

@[expose] public section

section ShiftedDensityClippingModule

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

section ShiftedDensityClipping

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- If the first-order trace inequality holds against every density commuting
with `x`, then `x` and `ρ` have a common unitary eigenbasis in which
`s_i + b = max (p_i / lam) b` for one scalar `0 < lam ≤ 1`.
Both matrices have trace one; no nonsingularity of either density is required.

Source: polynomial-PEPS Proposition 4.1, `03-patches.tex`, lines 170–200,
`eq:patch-kkt` and `eq:patch-clipped-eigenvalues`. -/
theorem PosSemidef.exists_unitary_diagonal_clipped_of_forall_density
    {x ρ : Matrix k k ℂ} (hx : x.PosSemidef) (hρ : ρ.PosSemidef)
    (hxt : x.trace = 1) (hρt : ρ.trace = 1) (hxρ : Commute x ρ)
    {b : ℝ} (hb : 0 < b)
    (hvar : ∀ y : Matrix k k ℂ, y.PosSemidef → y.trace = 1 → Commute x y →
      (ρ * (x + b • (1 : Matrix k k ℂ)) ^ (-1 : ℝ) * y).trace.re ≤
        (ρ * (x + b • (1 : Matrix k k ℂ)) ^ (-1 : ℝ) * x).trace.re) :
    ∃ (U : Matrix k k ℂ) (s p : k → ℝ) (lam : ℝ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      x = U * diagonal (fun i ↦ (s i : ℂ)) * Uᴴ ∧
      ρ = U * diagonal (fun i ↦ (p i : ℂ)) * Uᴴ ∧
      0 < lam ∧ lam ≤ 1 ∧ ∀ i, s i + b = max (p i / lam) b := by
  obtain ⟨U, s, p, hU, hU', hxs, hρp⟩ :=
    Matrix.exists_unitary_diagonal_of_commute hx.isHermitian hρ.isHermitian hxρ.eq
  let Uu : unitary (Matrix k k ℂ) := ⟨U, by
    simpa only [Unitary.mem_iff, star_eq_conjTranspose] using And.intro hU hU'⟩
  have hdiag (q : k → ℝ) :
      (U * diagonal (fun i ↦ (q i : ℂ)) * Uᴴ).PosSemidef ↔ ∀ i, 0 ≤ q i := by
    simpa only [star_eq_conjTranspose, posSemidef_diagonal_iff, Complex.zero_le_real]
      using Matrix.IsUnit.posSemidef_star_right_conjugate_iff
        (x := diagonal fun i ↦ (q i : ℂ)) (Unitary.isUnit_coe (U := Uu))
  obtain ⟨hs, hp⟩ : (∀ i, 0 ≤ s i) ∧ (∀ i, 0 ≤ p i) :=
    ⟨(hdiag s).mp (hxs ▸ hx), (hdiag p).mp (hρp ▸ hρ)⟩
  have htrace (A : Matrix k k ℂ) : (U * A * Uᴴ).trace = A.trace := by
    rw [trace_mul_cycle, hU, one_mul]
  obtain ⟨hs1, hp1⟩ : (∑ i, s i = 1) ∧ (∑ i, p i = 1) := by
    simpa only [hxs, hρp, htrace, trace_diagonal, Complex.re_sum, Complex.ofReal_re,
      Complex.one_re] using And.intro (congrArg Complex.re hxt) (congrArg Complex.re hρt)
  let Φ := Unitary.conjStarAlgAut ℝ (Matrix k k ℂ) Uu
  have hΦ (A : Matrix k k ℂ) : Φ A = U * A * Uᴴ := rfl
  have hshiftDiag : diagonal (fun i ↦ ((s i + b : ℝ) : ℂ)) =
      diagonal (fun i ↦ (s i : ℂ)) + b • (1 : Matrix k k ℂ) := by
    simpa only [diagonal_smul, diagonal_one', Pi.smul_apply, Pi.one_apply,
      Complex.real_smul, mul_one, Complex.ofReal_add] using
      (diagonal_add (fun i ↦ (s i : ℂ)) (b • (1 : k → ℂ))).symm
  have hshift : x + b • (1 : Matrix k k ℂ) =
      Φ (diagonal (fun i ↦ ((s i + b : ℝ) : ℂ))) := by
    rw [hshiftDiag, map_add, map_smul, map_one, hΦ, ← hxs]
  have hD : (diagonal (fun i ↦ ((s i + b : ℝ) : ℂ))).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i ↦ Complex.zero_le_real.mpr (add_nonneg (hs i) hb.le)
  have hpowD : (diagonal (fun i ↦ ((s i + b : ℝ) : ℂ))) ^ (-1 : ℝ) =
      diagonal (fun i ↦ (((s i + b)⁻¹ : ℝ) : ℂ)) := by
    simpa only [CFC.rpow_eq_cfc_real hD.nonneg, Real.rpow_neg_one] using
      cfc_diagonal (fun i ↦ s i + b) (fun t : ℝ ↦ t ^ (-1 : ℝ))
        ((Set.finite_range _).continuousOn _)
  have hpow : (x + b • (1 : Matrix k k ℂ)) ^ (-1 : ℝ) =
      Φ (diagonal (fun i ↦ (((s i + b)⁻¹ : ℝ) : ℂ))) := by
    simpa only [hshift, hΦ, Uu, star_eq_conjTranspose, hpowD] using
      rpow_conj_unitary hD (-1) Uu
  have hpair (q : k → ℝ) :
      (ρ * (x + b • (1 : Matrix k k ℂ)) ^ (-1 : ℝ) *
        Φ (diagonal (fun i ↦ (q i : ℂ)))).trace.re =
      ∑ i, p i / (s i + b) * q i := by
    rw [hρp, hpow, ← hΦ, ← map_mul, ← map_mul, hΦ, htrace,
      diagonal_mul_diagonal, diagonal_mul_diagonal, trace_diagonal]
    simp only [← Complex.ofReal_mul, Complex.re_sum,
      Complex.ofReal_re, div_eq_mul_inv]
  have hscalar (q : k → ℝ) (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) :
      (∑ i, p i / (s i + b) * q i) ≤ ∑ i, p i / (s i + b) * s i := by
    have hqpos : (Φ (diagonal (fun i ↦ (q i : ℂ)))).PosSemidef := by
      rw [hΦ]
      exact (hdiag q).mpr hq
    have hqt : (Φ (diagonal (fun i ↦ (q i : ℂ)))).trace = 1 := by
      rw [hΦ, htrace, trace_diagonal, ← Complex.ofReal_sum, hq1, Complex.ofReal_one]
    have hqc : Commute x (Φ (diagonal (fun i ↦ (q i : ℂ)))) := by
      rw [hxs, ← hΦ]
      exact (commute_diagonal (fun i ↦ (s i : ℂ)) (fun i ↦ (q i : ℂ))).map Φ
    have hpairx : (ρ * (x + b • (1 : Matrix k k ℂ)) ^ (-1 : ℝ) * x).trace.re =
        ∑ i, p i / (s i + b) * s i := by
      simpa only [hΦ, ← hxs] using hpair s
    simpa only [hpair, hpairx] using hvar _ hqpos hqt hqc
  let g : k → ℝ := fun i ↦ p i / (s i + b)
  let lam := ∑ i, s i * g i
  have hgle (i : k) : g i ≤ lam := by
    simpa [g, lam, mul_comm] using
      hscalar (fun j ↦ if j = i then 1 else 0)
        (fun j ↦ by split <;> norm_num) (by simp)
  have hden (i : k) : 0 < s i + b := add_pos_of_nonneg_of_pos (hs i) hb
  have hg (i : k) : 0 ≤ g i := div_nonneg (hp i) (hden i).le
  have hgp (i : k) : g i * (s i + b) = p i := div_mul_cancel₀ _ (hden i).ne'
  have hcomp (i : k) : s i * g i = s i * lam := by
    exact (Finset.sum_eq_sum_iff_of_le
      (fun j _ ↦ mul_le_mul_of_nonneg_left (hgle j) (hs j))).mp
        (by rw [← Finset.sum_mul, hs1, one_mul]) i (Finset.mem_univ i)
  have hlampos : 0 < lam := by
    obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ ↦ hp i)).mp
      (show 0 < ∑ i, p i by rw [hp1]; norm_num)
    exact (div_pos hi (hden i)).trans_le (hgle i)
  have hlamle : lam ≤ 1 := by
    calc
      lam ≤ ∑ i, p i := Finset.sum_le_sum fun i _ ↦ by
        have := hgp i
        have := mul_nonneg (hg i) hb.le
        nlinarith
      _ = 1 := hp1
  refine ⟨U, s, p, lam, hU, hU', hxs, hρp, hlampos, hlamle, ?_⟩
  intro i
  by_cases hi : s i = 0
  · have hgi : g i * b = p i := by simpa only [hi, zero_add] using hgp i
    have hpi : p i / lam ≤ b := (div_le_iff₀ hlampos).mpr (by
      have := mul_le_mul_of_nonneg_right (hgle i) hb.le
      nlinarith)
    rw [hi, zero_add, max_eq_right hpi]
  · have hgi : g i = lam := mul_left_cancel₀ hi (hcomp i)
    have hpi : p i / lam = s i + b := (div_eq_iff hlampos.ne').mpr (by
      simpa only [hgi, mul_comm] using (hgp i).symm)
    rw [hpi, max_eq_left (le_add_of_nonneg_left (hs i))]

end ShiftedDensityClipping

section ShiftedFilterClipping

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Suppose `x` and `ρ` have a common unitary diagonalization and their real
coordinates satisfy `s i + b = max (p i / lam) b`, with positive `b` and `lam`.
For every nonnegative exponent `a`, the inverse filter `(x + b 1)^(-a/2)`
commutes with `ρ` and has positive eigenvalues whose logarithmic differences
are bounded by `a/2` times those of the positive coordinates of `ρ`.
No positivity or trace condition on `ρ` is required for this implication.

Source: polynomial-PEPS Proposition 4.1, `03-patches.tex`, lines 190–205,
`eq:patch-clipped-eigenvalues` and `eq:patch-log-ratio`; revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`. -/
theorem exists_clipped_rpow_add_smul_one_of_diagonal_max
    {x ρ U : Matrix ι ι ℂ} {s p : ι → ℝ}
    (hU : Uᴴ * U = 1)
    (hx : x = U * diagonal (fun i ↦ (s i : ℂ)) * Uᴴ)
    (hρ : ρ = U * diagonal (fun i ↦ (p i : ℂ)) * Uᴴ)
    {b lam a : ℝ} (hb : 0 < b) (hlam : 0 < lam) (ha : 0 ≤ a)
    (hclip : ∀ i, s i + b = max (p i / lam) b) :
    (x + b • (1 : Matrix ι ι ℂ)) ^ (-a / 2) * ρ =
        ρ * (x + b • (1 : Matrix ι ι ℂ)) ^ (-a / 2) ∧
      ∃ (W : Matrix ι ι ℂ) (l q : ι → ℝ),
        Wᴴ * W = 1 ∧ (∀ i, 0 < l i) ∧
        (x + b • (1 : Matrix ι ι ℂ)) ^ (-a / 2) =
          W * diagonal (fun i ↦ (l i : ℂ)) * Wᴴ ∧
        ρ = W * diagonal (fun i ↦ (q i : ℂ)) * Wᴴ ∧
        ∀ i k, 0 < q i → 0 < q k →
          |Real.log (l i) - Real.log (l k)| ≤
            a / 2 * |Real.log (q i) - Real.log (q k)| := by
  let u : unitary (Matrix ι ι ℂ) := ⟨U, mem_unitaryGroup_iff'.mpr hU⟩
  let e := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℂ) u
  have hg (i : ι) : 0 < s i + b := (hclip i).symm ▸ lt_max_of_lt_right hb
  have hd : diagonal (fun i ↦ ((s i + b : ℝ) : ℂ)) =
      diagonal (fun i ↦ (s i : ℂ)) + b • (1 : Matrix ι ι ℂ) := by
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_one_eq_diagonal,
      diagonal_add, Complex.ofReal_add]
    rfl
  have hshift : x + b • (1 : Matrix ι ι ℂ) =
      e (diagonal (fun i ↦ ((s i + b : ℝ) : ℂ))) := by
    simpa only [map_add, map_smul, map_one, hx, e, Unitary.conjStarAlgAut_apply,
      Unitary.coe_star, u, star_eq_conjTranspose] using (congrArg e hd).symm
  have hfilter : (x + b • (1 : Matrix ι ι ℂ)) ^ (-a / 2) =
      e (diagonal (fun i ↦ (((s i + b) ^ (-a / 2) : ℝ) : ℂ))) := by
    simpa only [hshift, e, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
      rpow_diagonal hg] using
      rpow_conj_unitary (PosSemidef.diagonal fun i ↦ Complex.zero_le_real.mpr (hg i).le)
        (-a / 2) u
  have hlogPos (i k : ι) (hi : 0 < p i) (hk : 0 < p k) :
      |Real.log ((s i + b) ^ (a / 2)) - Real.log ((s k + b) ^ (a / 2))| ≤
        a / 2 * |Real.log (p i) - Real.log (p k)| := by
    simpa only [hclip, max_comm] using Entropy.abs_log_clipped_sub_le hb hlam ha hi hk
  have hlog (i k : ι) (hi : 0 < p i) (hk : 0 < p k) :
      |Real.log ((s i + b) ^ (-a / 2)) - Real.log ((s k + b) ^ (-a / 2))| ≤
        a / 2 * |Real.log (p i) - Real.log (p k)| := by
    simpa only [neg_div, Real.rpow_neg (hg i).le, Real.rpow_neg (hg k).le,
      Real.log_inv, neg_sub_neg, abs_sub_comm] using hlogPos i k hi hk
  refine ⟨?_, U, (fun i ↦ (s i + b) ^ (-a / 2)), p, hU,
    (fun i ↦ Real.rpow_pos_of_pos (hg i) _), ?_, hρ, hlog⟩
  · simpa only [hfilter, hρ, e, Unitary.conjStarAlgAut_apply, Unitary.coe_star, u,
      star_eq_conjTranspose] using
      ((commute_diagonal (fun i ↦ (((s i + b) ^ (-a / 2) : ℝ) : ℂ))
        (fun i ↦ (p i : ℂ))).map e).eq
  · simpa only [e, Unitary.conjStarAlgAut_apply, Unitary.coe_star, u,
      star_eq_conjTranspose] using hfilter

end ShiftedFilterClipping

end Matrix

end ShiftedDensityClippingModule

section

open Complex Matrix
open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {n : V → ℕ} {m : ℕ}

/-- The factors in the order in which their matrices occur in the patch
operator, with the outermost factor first.
Source: polynomial-PEPS Proposition 4.1, `03-patches.tex`, lines 68–99,
`eq:patch-variational-problem`. -/
def regularizedPatchFactorList (regions : Fin m → Finset V) (a : Fin m → ℝ)
    (x : ∀ j, Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (regions j))
      (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (regions j)) ℂ) : List (Entropy.PatchFactor n) :=
  (List.ofFn fun j ↦ ⟨regions j, a j, x j⟩).reverse

private theorem rpow_shift_decidableEq {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (b r : ℝ) (d₁ d₂ : DecidableEq ι) :
    (letI := d₁; (M + b • 1) ^ r) = (letI := d₂; (M + b • 1) ^ r) := by
  have hd : d₁ = d₂ := Subsingleton.elim _ _
  subst d₂
  rfl

/-- The ordered regularized output is the ordered patch-list output.
Source: polynomial-PEPS Proposition 4.1, `03-patches.tex`, lines 68–99. -/
theorem regularizedPatchOutput_eq_patchOutput
    (regions : Fin m → Finset V) (a : Fin m → ℝ) (b : ℝ)
    (Ω : EuclideanSpace ℂ ((v : V) → Fin (n v)))
    (x : ∀ j, Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (regions j))
      (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (regions j)) ℂ) :
    regularizedPatchOutput (Out := fun v ↦ Fin (n v)) regions a b Ω x =
      Entropy.patchOutput b (regularizedPatchFactorList regions a x) Ω := by
  classical
  have hL (j : Fin m) :
      regularizedPatchFilter (Out := fun v ↦ Fin (n v)) regions a b x j =
        ManyBody.place (regions j)
          (Entropy.PatchFactor.filter b ⟨regions j, a j, x j⟩).2 := by
    unfold regularizedPatchFilter Entropy.PatchFactor.filter
    exact congrArg (ManyBody.place (X := fun v ↦ Fin (n v)) (regions j))
      (rpow_shift_decidableEq (x j) b (-(a j) / 2) _ _)
  have hprod :
      regularizedPatchOperator (Out := fun v ↦ Fin (n v)) regions a b x =
        Entropy.liftProd ((regularizedPatchFactorList regions a x).map
          (Entropy.PatchFactor.filter b)) := by
    unfold regularizedPatchOperator Entropy.liftProd regularizedPatchFactorList
    simp only [List.map_reverse, List.map_ofFn, Function.comp_def, hL]
    rfl
  rw [regularizedPatchOutput, Entropy.patchOutput, hprod]
  rfl

/-- The two ordered patch objectives have the same value.
Source: polynomial-PEPS Proposition 4.1, `03-patches.tex`, lines 68–99,
`eq:patch-variational-problem`. -/
theorem regularizedPatchObjective_eq_norm_patchOutput
    (regions : Fin m → Finset V) (a : Fin m → ℝ) (b : ℝ)
    (Ω : EuclideanSpace ℂ ((v : V) → Fin (n v)))
    (x : ∀ j, Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (regions j))
      (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (regions j)) ℂ) :
    regularizedPatchObjective (Out := fun v ↦ Fin (n v)) regions a b Ω x =
      ‖Entropy.patchOutput b (regularizedPatchFactorList regions a x)
        (Ω)‖ := by
  simpa only [regularizedPatchObjective, LinearIsometryEquiv.norm_map] using
    congrArg norm (regularizedPatchOutput_eq_patchOutput regions a b Ω x)

/-- A minimum of the ordered patch objective over independent regional density
matrices also minimizes the norm among all patch lists with the same positional
regions and exponents. Repeated regions retain independent density matrices.
The comparison applies to arbitrary distinguished matrices and arbitrary inputs.
Source: polynomial-PEPS Proposition 4.1, `03-patches.tex`, lines 68–99,
`eq:patch-variational-problem`, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`. -/
theorem isPatchMinimizer_regularizedPatchFactorList
    (regions : Fin m → Finset V) (a : Fin m → ℝ) (b : ℝ)
    (Ω : EuclideanSpace ℂ ((v : V) → Fin (n v)))
    (x : ∀ j, Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (regions j))
      (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (regions j)) ℂ)
    (hmin : IsMinOn
      (regularizedPatchObjective (Out := fun v ↦ Fin (n v)) regions a b Ω)
      (regularizedPatchDomain (Out := fun v ↦ Fin (n v)) regions) x) :
    Entropy.IsPatchMinimizer b (regularizedPatchFactorList regions a x)
      (Ω) := by
  intro l' hregions hexponents hfeasible
  obtain ⟨⟨r, g⟩, hg⟩ := List.equivSigmaTuple.symm.surjective l'.reverse
  change List.ofFn g = l'.reverse at hg
  have hl : (List.ofFn g).reverse = l' := by
    simpa only [List.reverse_reverse] using congrArg List.reverse hg
  subst l'
  have hr : r = m := by
    simpa only [regularizedPatchFactorList, List.length_map, List.length_reverse,
      List.length_ofFn] using congrArg List.length hregions
  subst r
  have hR : (fun j ↦ (g j).region) = regions := List.ofFn_injective <| by
    simpa only [regularizedPatchFactorList, List.map_reverse, List.reverse_reverse,
      List.map_ofFn, Function.comp_def] using congrArg List.reverse hregions
  have ha : (fun j ↦ (g j).exponent) = a := List.ofFn_injective <| by
    simpa only [regularizedPatchFactorList, List.map_reverse, List.reverse_reverse,
      List.map_ofFn, Function.comp_def] using congrArg List.reverse hexponents
  subst regions
  subst a
  have hf : regularizedPatchFactorList (fun j ↦ (g j).region)
      (fun j ↦ (g j).exponent) (fun j ↦ (g j).density) = (List.ofFn g).reverse := rfl
  rw [← hf, ← regularizedPatchObjective_eq_norm_patchOutput,
    ← regularizedPatchObjective_eq_norm_patchOutput]
  apply hmin
  intro j
  exact hfeasible (g j) (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩))

/-- The normalized outputs agree under the same configuration identification,
including when the ordered output is zero.
Source: polynomial-PEPS Proposition 4.1, `03-patches.tex`, lines 68–99 and
130–205. -/
theorem normalizedRegularizedPatchOutput_eq_patchState
    (regions : Fin m → Finset V) (a : Fin m → ℝ) (b : ℝ)
    (Ω : EuclideanSpace ℂ ((v : V) → Fin (n v)))
    (x : ∀ j, Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (regions j))
      (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (regions j)) ℂ) :
    normalizedRegularizedPatchOutput (Out := fun v ↦ Fin (n v)) regions a b Ω x =
      Entropy.patchState b (regularizedPatchFactorList regions a x) Ω := by
  simp only [normalizedRegularizedPatchOutput, Entropy.patchState,
    RCLike.real_smul_eq_coe_smul (K := ℂ),
    regularizedPatchObjective_eq_norm_patchOutput,
    regularizedPatchOutput_eq_patchOutput]
  rfl

/-- Every canonical marginal is the regional state of the same normalized
patch-list output, including on an empty region.
Source: polynomial-PEPS Proposition 4.1, `03-patches.tex`, lines 68–99 and
130–205. -/
theorem normalizedRegularizedPatchMarginal_eq_regionState_patchState
    (regions : Fin m → Finset V) (a : Fin m → ℝ) (b : ℝ)
    (Ω : EuclideanSpace ℂ ((v : V) → Fin (n v)))
    (x : ∀ j, Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (regions j))
      (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (regions j)) ℂ) (R : Finset V) :
    normalizedRegularizedPatchMarginal (Out := fun v ↦ Fin (n v))
        regions a b Ω x R =
      ManyBody.regionState (Entropy.patchState b (regularizedPatchFactorList regions a x)
          (Ω))
        R := by
  exact (reindex_normalizedRegularizedPatchMarginal regions
    (fun v ↦ Equiv.refl (Fin (n v))) a b Ω x R).trans
    (congrArg (fun φ : EuclideanSpace ℂ ((v : V) → Fin (n v)) ↦ ManyBody.regionState φ R)
      (normalizedRegularizedPatchOutput_eq_patchState regions a b Ω x))

end ManyBody

namespace ManyBody

variable {V : Type*} [DecidableEq V]
variable {n : V → ℕ} {m : ℕ}

/-- Mapping the indexed patch factors to their inverse-power filters gives
exactly the chain list in decreasing index order. Every occurrence of a region
is retained. The identity holds for arbitrary regional matrices, exponents and
shifts, including the empty list.

Source: polynomial-PEPS Proposition 4.1, `03-patches.tex`, lines 68–99,
`eq:patch-variational-problem`; revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`. -/
theorem map_filter_regularizedPatchFactorList_eq_chainList
    (D : ℕ → Finset V) (a : Fin m → ℝ) (b : ℝ)
    (x : (j : Fin m) → Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (D j))
      (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (D j)) ℂ) :
    (regularizedPatchFactorList (fun j : Fin m ↦ D j) a x).map
        (Entropy.PatchFactor.filter b) =
      Entropy.chainList D
        (fun j : Fin m ↦
          (x j + b • (1 : Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (D j))
            (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (D j)) ℂ)) ^ (-(a j) / 2))
        (fun _ ↦ True) := by
  simp [regularizedPatchFactorList, Entropy.chainList, Entropy.PatchFactor.filter,
    List.ofFn_eq_map, List.map_reverse, List.map_map, Function.comp_def]

end ManyBody

end

section

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {n : V → ℕ} {m : ℕ}

/-- Every density in a feasible minimizing tuple has a common unitary eigenbasis
with its normalized regional marginal. In that basis the eigenvalues satisfy
`s_i + b = max (p_i / λ) b`, with `0 < λ ≤ 1`.
The input is a unit vector, the weights and shift are positive, and the regions
are nested. No full-rank condition on the densities or their marginals is imposed.

Source: polynomial-PEPS Proposition 4.1, `03-patches.tex`, lines 68–99 and
115–200, `eq:patch-stationarity-commutation`, `eq:patch-kkt`, and
`eq:patch-clipped-eigenvalues`. -/
theorem exists_unitary_diagonal_clipped_of_isMinOn_regularizedPatchObjective
    (regions : Fin m → Finset V) (hnested : Monotone regions)
    (a : Fin m → ℝ) (ha : ∀ j, 0 < a j) {b : ℝ} (hb : 0 < b)
    (Ω : EuclideanSpace ℂ ((v : V) → Fin (n v)))
    (hΩ : ‖Ω‖ = 1)
    (x : ∀ j, Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (regions j))
      (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (regions j)) ℂ)
    (hx : x ∈ regularizedPatchDomain (Out := fun v ↦ Fin (n v)) regions)
    (hmin : IsMinOn
      (regularizedPatchObjective (Out := fun v ↦ Fin (n v)) regions a b Ω)
      (regularizedPatchDomain (Out := fun v ↦ Fin (n v)) regions) x) :
    ∀ j : Fin m,
      ∃ (U : Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (regions j))
          (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (regions j)) ℂ)
        (s p : (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (regions j)) → ℝ) (lam : ℝ),
        Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
        x j = U * diagonal (fun i ↦ (s i : ℂ)) * Uᴴ ∧
        normalizedRegularizedPatchMarginal (Out := fun v ↦ Fin (n v))
            regions a b Ω x (regions j) =
          U * diagonal (fun i ↦ (p i : ℂ)) * Uᴴ ∧
        0 < lam ∧ lam ≤ 1 ∧ ∀ i, s i + b = max (p i / lam) b := by
  classical
  let l := regularizedPatchFactorList regions a x
  have hexp : ∀ f ∈ l, 0 < f.exponent := by
    simpa only [l, regularizedPatchFactorList, List.mem_reverse,
      List.forall_mem_ofFn_iff] using ha
  have hden : ∀ f ∈ l, f.density.PosSemidef ∧ f.density.trace = 1 := by
    simpa only [l, regularizedPatchFactorList, List.mem_reverse,
      List.forall_mem_ofFn_iff] using
      (show ∀ j, (x j).PosSemidef ∧ (x j).trace = 1 from hx)
  have hnest : l.Pairwise (fun g g' ↦ g'.region ⊆ g.region) :=
    List.pairwise_reverse.mpr
      (List.pairwise_ofFn.mpr fun i j hij ↦ hnested hij.le)
  have hminList := isPatchMinimizer_regularizedPatchFactorList regions a b Ω x hmin
  intro j
  have hf : (⟨regions j, a j, x j⟩ : Entropy.PatchFactor n) ∈ l :=
    List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
  let ρ : Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (regions j))
      (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (regions j)) ℂ :=
    normalizedRegularizedPatchMarginal (Out := fun v ↦ Fin (n v)) regions a b Ω x (regions j)
  have hρ : ρ.PosSemidef :=
    normalizedRegularizedPatchMarginal_posSemidef (Out := fun v ↦ Fin (n v))
      regions a b Ω x (regions j)
  have hρt : ρ.trace = 1 :=
    trace_normalizedRegularizedPatchMarginal (Out := fun v ↦ Fin (n v))
      regions a (fun k ↦ (ha k).le) hb Ω hΩ hx (regions j)
  have hρeq : ρ = ManyBody.regionState (Entropy.patchState b l (Ω))
      (regions j) :=
    normalizedRegularizedPatchMarginal_eq_regionState_patchState regions a b Ω x (regions j)
  have hcomm : Commute (x j) ρ := by
    simpa only [hρeq] using (Entropy.patch_stationarity hb hexp hden hnest hminList _ hf).1
  have hvar : ∀ y : Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (regions j))
      (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (regions j)) ℂ,
      y.PosSemidef → y.trace = 1 → Commute (x j) y →
      (ρ * (x j + b • 1) ^ (-1 : ℝ) * y).trace.re ≤
        (ρ * (x j + b • 1) ^ (-1 : ℝ) * x j).trace.re := by
    simpa only [hρeq] using
      Entropy.re_trace_variation_le_of_isPatchMinimizer hb hexp hden hnest hminList _ hf
  exact Matrix.PosSemidef.exists_unitary_diagonal_clipped_of_forall_density
    (x := x j) (ρ := ρ) (hx j).1 hρ (hx j).2 hρt hcomm hb hvar

end ManyBody

end

section

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {n : V → ℕ} {m : ℕ}

open Classical in
/-- At a feasible minimum of the ordered patch objective, each inverse-power
filter commutes with the corresponding regional state of the actual normalized
output. In a common unitary basis, its positive eigenvalues satisfy the
logarithmic bound with coefficient `a j / 2` on positive marginal coordinates.

Source: OpenAI, *Polynomial PEPS approximation of gapped square-grid ground
states*, Proposition 4.1, `03-patches.tex`, `eq:patch-variational-problem`,
`eq:patch-clipped-eigenvalues`, and `eq:patch-log-ratio`; revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`. -/
theorem exists_clipped_filter_of_isMinOn_regularizedPatchObjective
    (regions : Fin m → Finset V) (hnested : Monotone regions)
    (a : Fin m → ℝ) (ha : ∀ j, 0 < a j) {b : ℝ} (hb : 0 < b)
    (Ω : EuclideanSpace ℂ ((v : V) → Fin (n v)))
    (hΩ : ‖Ω‖ = 1)
    (x : ∀ j, Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (regions j))
      (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (regions j)) ℂ)
    (hx : x ∈ regularizedPatchDomain (Out := fun v ↦ Fin (n v)) regions)
    (hmin : IsMinOn
      (regularizedPatchObjective (Out := fun v ↦ Fin (n v)) regions a b Ω)
      (regularizedPatchDomain (Out := fun v ↦ Fin (n v)) regions) x) :
    let K : ∀ j : Fin m, Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (regions j))
        (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (regions j)) ℂ :=
      fun j ↦ (x j + b • 1) ^ (-(a j) / 2)
    let φ : EuclideanSpace ℂ (∀ v, Fin (n v)) :=
      (normalizedRegularizedPatchOutput (Out := fun v ↦ Fin (n v))
          regions a b Ω x)
    ∀ j : Fin m,
      K j * ManyBody.regionState φ (regions j) =
          ManyBody.regionState φ (regions j) * K j ∧
        ∃ (W : Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (regions j))
            (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (regions j)) ℂ)
          (l p : (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (regions j)) → ℝ),
          Wᴴ * W = 1 ∧ (∀ i, 0 < l i) ∧
          K j = W * diagonal (fun i ↦ (l i : ℂ)) * Wᴴ ∧
          ManyBody.regionState φ (regions j) =
            W * diagonal (fun i ↦ (p i : ℂ)) * Wᴴ ∧
          ∀ i k, 0 < p i → 0 < p k →
            |Real.log (l i) - Real.log (l k)| ≤
              a j / 2 * |Real.log (p i) - Real.log (p k)| := by
  intro K φ j
  obtain ⟨U, s, p, lam, hU, _, hxdiag, hρdiag, hlam, _, hclip⟩ :=
    exists_unitary_diagonal_clipped_of_isMinOn_regularizedPatchObjective
      regions hnested a ha hb Ω hΩ x hx hmin j
  simpa only [K, φ, normalizedRegularizedPatchOutput_eq_patchState,
    normalizedRegularizedPatchMarginal_eq_regionState_patchState] using
    Matrix.exists_clipped_rpow_add_smul_one_of_diagonal_max
      hU hxdiag hρdiag hb hlam (ha j).le hclip

end ManyBody

end
