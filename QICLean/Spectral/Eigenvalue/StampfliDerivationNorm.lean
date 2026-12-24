/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.ReflectedCommutatorNorm
public import QICLean.Spectral.Eigenvalue.MatrixVarianceRadius
import QICLean.Analysis.Norm.L2OpNormReindex
import QICLean.Spectral.Eigenvalue.MatrixReindexEuclidean
import QICLean.Spectral.Eigenvalue.NumericalRange
import QICLean.Spectral.Eigenvalue.SupportCompressionNorming
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Stampfli's unconditional derivation norm theorem

For every finite complex square matrix `A`, the inner derivation `D_A(X) = A X - X A` on the
matrix algebra equipped with the Euclidean operator norm satisfies
`‖D_A‖ = ‖D_{A ⊗ I}‖ = 2 * ⨅ c : ℂ, ‖A - c • 1‖` and
`‖D_A‖ = 2 * √(sup_{‖v‖ = 1} (‖A v‖² - |⟪v, A v⟫|²))`
for every nonempty finite reference system `I`, with no centered-norming hypothesis.

The proof combines the maximizing-variance Gram characterization
(`Matrix.rightVariance_maximizer_iff_centered_gram_mul`), support compression lifting of norming
vectors (`Matrix.exists_density_compression_lifting_norming_vectors`), and Toeplitz–Hausdorff
pure-state attainment of density expectations (`Matrix.trace_mul_mem_numericalRange`) to construct
a centered norming unit vector `(c, v)` for every nonempty finite matrix `A`. The reflection
certificate (`Matrix.norm_commutatorCLM_eq_of_centered_norming`,
`Matrix.norm_commutatorCLM_kronecker_one_attained`) then yields the exact derivation norm,
stabilization under tensoring with an identity, pure-state attainment of the maximal right
variance, and the uniqueness and characterization of the optimal scalar shift.

## References

* J. G. Stampfli, *The norm of a derivation*, Pacific J. Math. 33 (1970), 737–747:
  Lemma 2, Theorem 2, Lemma 3, and Theorem 4.
* K. M. R. Audenaert, *Variance bounds, with an application to norm bounds for commutators*,
  Linear Algebra Appl. 432 (2010), 1126–1143, arXiv:0907.3913: Theorem 9.

This closes the centered-norming scope restriction recorded in
`docs/paper-gaps/stampfli70_centered_norming.tex`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator Kronecker InnerProductSpace ComplexOrder

namespace Matrix

private theorem inner_toEuclideanLin_eq_dotProduct {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (x y : EuclideanSpace ℂ n) :
    ⟪x, toEuclideanLin M y⟫_ℂ = star x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

private theorem rightEnergy_pureStateProj_eq_norm_sq {d : ℕ}
    (B : Matrix (Fin d) (Fin d) ℂ) (v : EuclideanSpace ℂ (Fin d)) :
    rightEnergy B (pureStateProj v.ofLp) = ‖toEuclideanLin B v‖ ^ 2 := by
  have h : ((‖toEuclideanLin B v‖ ^ 2 : ℝ) : ℂ) =
      star (B *ᵥ v.ofLp) ⬝ᵥ (B *ᵥ v.ofLp) := by
    have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (toEuclideanLin B v)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hi
    exact_mod_cast hi.symm
  rw [rightEnergy, pureStateProj, mul_vecMulVec, trace_vecMulVec, dotProduct_comm,
    ← mulVec_mulVec, dotProduct_mulVec]
  change ((star v.ofLp ᵥ* Bᴴ) ⬝ᵥ (B *ᵥ v.ofLp)).re = ‖toEuclideanLin B v‖ ^ 2
  rw [← star_mulVec, ← h, Complex.ofReal_re]

private theorem inner_toEuclideanLin_eq_of_sub_scalar_zero {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) {v : EuclideanSpace ℂ n} (hv : ‖v‖ = 1) {c : ℂ}
    (hzero : ⟪v, toEuclideanLin (A - c • 1) v⟫_ℂ = 0) :
    ⟪v, toEuclideanLin A v⟫_ℂ = c := by
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, toEuclideanLin_one_apply,
    inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hv] at hzero
  simpa [sub_eq_zero] using hzero

private theorem norm_toEuclideanLin_sub_scalar_sq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) {v : EuclideanSpace ℂ n} (hv : ‖v‖ = 1) (c : ℂ) :
    ‖toEuclideanLin (A - c • 1) v‖ ^ 2 =
      (‖toEuclideanLin A v‖ ^ 2 - ‖⟪v, toEuclideanLin A v⟫_ℂ‖ ^ 2) +
        ‖⟪v, toEuclideanLin A v⟫_ℂ - c‖ ^ 2 := by
  let w : EuclideanSpace ℂ n := toEuclideanLin A v
  let a : ℂ := ⟪v, w⟫_ℂ
  let u : EuclideanSpace ℂ n := w - a • v
  have hvu : ⟪v, u⟫_ℂ = 0 := by
    simp [u, a, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
  have horth (z : ℂ) : ⟪u, z • v⟫_ℂ = 0 := by
    rw [inner_smul_right, ← inner_conj_symm, hvu, map_zero, mul_zero]
  have hw : ‖w‖ ^ 2 = ‖u‖ ^ 2 + ‖a‖ ^ 2 := by
    have hsplit : u + a • v = w := sub_add_cancel w (a • v)
    rw [← hsplit, norm_add_sq (𝕜 := ℂ), horth a, map_zero, norm_smul, hv, mul_one]
    ring
  have hshift : toEuclideanLin (A - c • 1) v = u + (a - c) • v := by
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, toEuclideanLin_one_apply]
    change w - c • v = (w - a • v) + (a - c) • v
    rw [sub_smul]
    abel
  rw [hshift, norm_add_sq (𝕜 := ℂ), horth (a - c), map_zero, norm_smul, hv, mul_one]
  change ‖u‖ ^ 2 + 2 * 0 + ‖a - c‖ ^ 2 = (‖w‖ ^ 2 - ‖a‖ ^ 2) + ‖a - c‖ ^ 2
  linarith

/-- Compressing a right-variance maximizer to its support and applying Toeplitz–Hausdorff
produces a unit vector in the support that is centered for `A - tr(A ρ) I`, norms `A - tr(A ρ) I`,
and attains the same maximal right variance as a pure state. This is the finite-dimensional
support-compression step behind Stampfli, *The norm of a derivation*, Lemma 2. -/
theorem exists_pureState_centered_norming_of_rightVariance_maximizer
    {d : ℕ} (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℂ) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ ∈ densityMatrices d)
    (hmax : ∀ σ ∈ densityMatrices d, rightVariance A σ ≤ rightVariance A ρ) :
    let c := (A * ρ).trace
    ∃ v : EuclideanSpace ℂ (Fin d),
      ‖v‖ = 1 ∧
      ⟪v, toEuclideanLin (A - c • 1) v⟫_ℂ = 0 ∧
      ‖toEuclideanLin (A - c • 1) v‖ = ‖A - c • 1‖ ∧
      pureStateProj v.ofLp ∈ densityMatrices d ∧
      rightVariance A (pureStateProj v.ofLp) = rightVariance A ρ := by
  dsimp only
  let c : ℂ := (A * ρ).trace
  let B : Matrix (Fin d) (Fin d) ℂ := A - c • 1
  have hG : (Bᴴ * B) * ρ = ((‖B‖ ^ 2 : ℝ) : ℂ) • ρ :=
    (rightVariance_maximizer_iff_centered_gram_mul hd A hρ).mp hmax
  obtain ⟨D, U, hD, hDtr, -, -, -, htr, hlift⟩ :=
    exists_density_compression_lifting_norming_vectors B hρ.1 hρ.2 hG
  have hDmem : D ∈ densityMatrices ρ.rank := ⟨hD.posSemidef, hDtr⟩
  have hBtr : ((Uᴴ * B * U) * D).trace = 0 := by
    rw [trace_mul_comm, ← htr B, trace_mul_comm]
    simp [B, c, sub_mul, one_mul, trace_sub, trace_smul, hρ.2]
  have h0mem : (0 : ℂ) ∈ numericalRange (Uᴴ * B * U) :=
    hBtr ▸ trace_mul_mem_numericalRange (Uᴴ * B * U) hDmem
  obtain ⟨u, hu, hu0⟩ := h0mem
  let w : EuclideanSpace ℂ (Fin ρ.rank) := WithLp.toLp 2 u
  have hw : ‖w‖ = 1 := EuclideanSpace.norm_toLp_eq_one_of_star_dotProduct hu
  obtain ⟨hv, hvNorm, hvExp⟩ := hlift w hw
  let v : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (U *ᵥ w.ofLp)
  have hvZeroDot : star v.ofLp ⬝ᵥ (B *ᵥ v.ofLp) = 0 := by
    simpa [v, w, vectorExpectation] using (hvExp B).trans hu0
  have hvZero : ⟪v, toEuclideanLin B v⟫_ℂ = 0 := by
    rw [inner_toEuclideanLin_eq_dotProduct, hvZeroDot]
  have hPv : pureStateProj v.ofLp ∈ densityMatrices d :=
    ⟨Matrix.posSemidef_vecMulVec_self_star v.ofLp, by
      rw [trace_pureStateProj, dotProduct_comm]
      exact EuclideanSpace.star_dotProduct_self_eq_one_of_norm_eq_one hv⟩
  have hBpureTr : (B * pureStateProj v.ofLp).trace = 0 := by
    rw [pureStateProj, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    exact hvZeroDot
  have hvar : rightVariance A (pureStateProj v.ofLp) = rightVariance A ρ := by
    rw [← rightVariance_sub_scalar A hPv c, rightVariance, rightEnergy_pureStateProj_eq_norm_sq,
      hBpureTr, norm_zero, zero_pow two_ne_zero, sub_zero,
      show ‖toEuclideanLin B v‖ = ‖B‖ from hvNorm,
      (rightVariance_scalar_certificate hd A hρ hmax).1]
  exact ⟨v, hv, hvZero, hvNorm, hPv, hvar⟩

/-- Every complex matrix in positive dimension attains its maximal right variance over all density
matrices at a pure state, whose squared operator-norm shift error equals that maximal variance.
This supplies the pure-state attainment half of Audenaert, arXiv:0907.3913, Theorem 9. -/
theorem exists_pureState_rightVariance_maximizer {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    ∃ v : EuclideanSpace ℂ (Fin d),
      ‖v‖ = 1 ∧
      pureStateProj v.ofLp ∈ densityMatrices d ∧
      (∀ σ ∈ densityMatrices d,
        rightVariance A σ ≤ rightVariance A (pureStateProj v.ofLp)) ∧
      ‖A - ⟪v, toEuclideanLin A v⟫_ℂ • 1‖ ^ 2 =
        rightVariance A (pureStateProj v.ofLp) := by
  obtain ⟨ρ, hρ, hmax⟩ := exists_rightVariance_maximizer hd A
  obtain ⟨v, hv, hvZero, -, hPv, hvar⟩ :=
    exists_pureState_centered_norming_of_rightVariance_maximizer hd A hρ hmax
  have hexp : ⟪v, toEuclideanLin A v⟫_ℂ = (A * ρ).trace :=
    inner_toEuclideanLin_eq_of_sub_scalar_zero A hv hvZero
  refine ⟨v, hv, hPv, fun σ hσ ↦ (hmax σ hσ).trans_eq hvar.symm, ?_⟩
  rw [hexp, hvar, (rightVariance_scalar_certificate hd A hρ hmax).1]

section ArbitraryFiniteIndex

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Unconditional existence of a centered norming pair.** Every matrix on a nonempty finite
index type admits a scalar center `c` and a unit vector `v` with `⟪v, (A - c I) v⟫ = 0` and
`‖(A - c I) v‖ = ‖A - c I‖`, together with the quadratic displacement lower bound at all
competing scalars. This is the finite-dimensional case of Stampfli, *The norm of a derivation*,
Lemma 2. -/
theorem exists_centered_norming_pair [Nonempty n] (A : Matrix n n ℂ) :
    ∃ (c : ℂ) (v : EuclideanSpace ℂ n),
      ‖v‖ = 1 ∧
      ⟪v, toEuclideanLin (A - c • 1) v⟫_ℂ = 0 ∧
      ‖toEuclideanLin (A - c • 1) v‖ = ‖A - c • 1‖ ∧
      ∀ z : ℂ, ‖A - c • 1‖ ^ 2 + ‖c - z‖ ^ 2 ≤ ‖A - z • 1‖ ^ 2 := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let E := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  let A' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := reindex e e A
  have hd : 0 < Fintype.card n := Fintype.card_pos
  obtain ⟨ρ, hρ, hmax⟩ := exists_rightVariance_maximizer hd A'
  obtain ⟨heq, hquad⟩ := rightVariance_scalar_certificate hd A' hρ hmax
  obtain ⟨v', hv', hv'Zero, hv'Norm, -, -⟩ :=
    exists_pureState_centered_norming_of_rightVariance_maximizer hd A' hρ hmax
  let c : ℂ := (A' * ρ).trace
  let v : EuclideanSpace ℂ n := E.symm v'
  have hreindex_sub (z : ℂ) : reindex e e (A - z • 1) = A' - z • 1 := by
    ext i j
    simp [A', reindex_apply, submatrix_apply, Matrix.one_apply]
  have hnorm_sub (z : ℂ) : ‖A' - z • 1‖ = ‖A - z • 1‖ := by
    rw [← hreindex_sub z, l2_opNorm_reindex_equiv]
  have hEv : E v = v' := E.apply_symm_apply v'
  have hintertwine : toEuclideanLin (A' - c • 1) v' = E (toEuclideanLin (A - c • 1) v) := by
    rw [← hreindex_sub c, ← hEv, toEuclideanLin_reindex_piLpCongrLeft e (A - c • 1) v]
  refine ⟨c, v, by simpa [v] using hv', ?_, ?_, fun z ↦ ?_⟩
  · have hinner := E.inner_map_map v (toEuclideanLin (A - c • 1) v)
    rw [hEv, ← hintertwine, hv'Zero] at hinner
    exact hinner.symm
  · calc
      ‖toEuclideanLin (A - c • 1) v‖ = ‖E (toEuclideanLin (A - c • 1) v)‖ :=
        (E.norm_map _).symm
      _ = ‖toEuclideanLin (A' - c • 1) v'‖ := congrArg norm hintertwine.symm
      _ = ‖A' - c • 1‖ := hv'Norm
      _ = ‖A - c • 1‖ := hnorm_sub c
  · have hz := hquad z
    rw [← heq, hnorm_sub c, hnorm_sub z] at hz
    exact hz

/-- Every matrix on a nonempty finite index type has a unique closest scalar multiple of the
identity in the Euclidean operator norm. This is the finite-dimensional case of Stampfli,
*The norm of a derivation*, Theorem 2 (uniqueness). -/
theorem existsUnique_min_l2_opNorm_sub_scalar [Nonempty n] (A : Matrix n n ℂ) :
    ∃! c : ℂ, ∀ z : ℂ, ‖A - c • 1‖ ≤ ‖A - z • 1‖ := by
  obtain ⟨c, -, -, -, -, hquad⟩ := exists_centered_norming_pair A
  refine ⟨c, fun z ↦ ?_, fun z hz ↦ ?_⟩
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith [hquad z, sq_nonneg ‖c - z‖])
  · have hle := pow_le_pow_left₀ (norm_nonneg _) (hz c) 2
    have hzero : ‖c - z‖ = 0 := by nlinarith [hquad z, norm_nonneg (c - z)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

/-- A complex scalar minimizes the Euclidean operator-norm distance `z ↦ ‖A - z • 1‖` if and
only if `A - c • 1` admits a centered norming unit vector. This is the finite-dimensional form
of Stampfli, *The norm of a derivation*, Theorem 2. -/
theorem isMin_l2_opNorm_sub_scalar_iff_exists_centered_norming [Nonempty n]
    (A : Matrix n n ℂ) (c : ℂ) :
    (∀ z : ℂ, ‖A - c • 1‖ ≤ ‖A - z • 1‖) ↔
      ∃ v : EuclideanSpace ℂ n,
        ‖v‖ = 1 ∧ ⟪v, toEuclideanLin (A - c • 1) v⟫_ℂ = 0 ∧
          ‖toEuclideanLin (A - c • 1) v‖ = ‖A - c • 1‖ := by
  constructor
  · intro hc
    obtain ⟨c₀, v, hv, hvZero, hvNorm, hquad⟩ := exists_centered_norming_pair A
    have hle := pow_le_pow_left₀ (norm_nonneg _) (hc c₀) 2
    have hzero : ‖c₀ - c‖ = 0 := by nlinarith only [hle, hquad c]
    have hceq : c = c₀ := (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm
    subst hceq
    exact ⟨v, hv, hvZero, hvNorm⟩
  · rintro ⟨v, hv, hvZero, hvNorm⟩
    rw [inner_toEuclideanLin_eq_dotProduct] at hvZero
    exact (norm_commutatorCLM_eq_of_centered_norming A c hv hvZero hvNorm).2.2

/-- **Stampfli's unconditional derivation norm theorem (reflection attainment).** For every matrix
on a nonempty finite index type, there exist the optimal scalar center `c` and a unit vector `v`
whose line reflection `J_v = 2 v v* - I` is Hermitian and unitary and attains
`‖D_A(J_v)‖ = ‖D_A‖ = 2 ‖A - c I‖`. See Stampfli, *The norm of a derivation*,
Lemma 3 and Theorem 4. -/
theorem exists_reflection_attaining_norm_commutatorCLM [Nonempty n] (A : Matrix n n ℂ) :
    ∃ (c : ℂ) (v : EuclideanSpace ℂ n),
      ‖v‖ = 1 ∧
      (unitLineReflection v).IsHermitian ∧
      unitLineReflection v ∈ unitaryGroup n ℂ ∧
      ‖GaussianFilter.commutatorCLM A (unitLineReflection v)‖ =
        ‖GaussianFilter.commutatorCLM A‖ ∧
      ‖GaussianFilter.commutatorCLM A‖ = 2 * ‖A - c • 1‖ ∧
      ∀ d : ℂ, ‖A - c • 1‖ ≤ ‖A - d • 1‖ := by
  obtain ⟨c, v, hv, hvZero, hvNorm, -⟩ := exists_centered_norming_pair A
  obtain ⟨hH, hU⟩ := unitLineReflection_hermitian_unitary hv
  rw [inner_toEuclideanLin_eq_dotProduct] at hvZero
  obtain ⟨htest, hnormD, hmin⟩ := norm_commutatorCLM_eq_of_centered_norming A c hv hvZero hvNorm
  exact ⟨c, v, hv, hH, hU, htest.trans hnormD.symm, hnormD, hmin⟩

/-- **Stampfli's unconditional derivation norm theorem.** For every finite complex square matrix
(including dimension zero), the operator norm of the inner derivation `X ↦ A X - X A` equals
twice the operator-norm distance from `A` to the scalar matrices. See Stampfli, *The norm of a
derivation*, Theorem 4. -/
theorem norm_commutatorCLM_eq_two_mul_inf_shift (A : Matrix n n ℂ) :
    ‖GaussianFilter.commutatorCLM A‖ = 2 * ⨅ c : ℂ, ‖A - c • 1‖ := by
  by_cases hne : Nonempty n
  · obtain ⟨c, -, -, -, -, -, hnormD, hmin⟩ := exists_reflection_attaining_norm_commutatorCLM A
    have hb : BddBelow (Set.range fun d : ℂ ↦ ‖A - d • 1‖) :=
      ⟨0, by rintro _ ⟨d, rfl⟩; exact norm_nonneg _⟩
    have hinf : (⨅ d : ℂ, ‖A - d • 1‖) = ‖A - c • 1‖ :=
      le_antisymm (ciInf_le hb c) (le_ciInf hmin)
    rw [hinf, hnormD]
  · have : IsEmpty n := not_nonempty_iff.mp hne
    have hD : GaussianFilter.commutatorCLM A = 0 := Subsingleton.elim _ _
    have hsub (c : ℂ) : ‖A - c • 1‖ = 0 := by
      rw [Subsingleton.elim (A - c • 1) 0, norm_zero]
    simp [hD, hsub]

/-- **Unconditional stabilization of the derivation norm.** Adjoining any nonempty finite identity
factor leaves the operator norm of the inner derivation unchanged, including when the primary
system has dimension zero. -/
theorem norm_commutatorCLM_kronecker_one_eq_norm_commutatorCLM
    {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k] (A : Matrix n n ℂ) :
    ‖GaussianFilter.commutatorCLM (A ⊗ₖ (1 : Matrix k k ℂ))‖ =
      ‖GaussianFilter.commutatorCLM A‖ := by
  by_cases hne : Nonempty n
  · obtain ⟨c, -, -, -, -, -, hnormD, -⟩ := exists_reflection_attaining_norm_commutatorCLM A
    exact norm_commutatorCLM_kronecker_one_eq_of_scalar_bound (k := k) A c hnormD
  · have : IsEmpty n := not_nonempty_iff.mp hne
    have hD1 : GaussianFilter.commutatorCLM (A ⊗ₖ (1 : Matrix k k ℂ)) = 0 :=
      Subsingleton.elim _ _
    have hD2 : GaussianFilter.commutatorCLM A = 0 := Subsingleton.elim _ _
    rw [hD1, hD2, norm_zero, norm_zero]

/-- **Unconditional reflection attainment for the stabilized derivation.** For every matrix on a
nonempty finite index type and every nonempty finite reference, there exist the optimal scalar `c`
and a unit vector `v` such that the Hermitian unitary `J_v ⊗ I` attains
`‖D_{A ⊗ I}‖ = ‖D_A‖ = 2 ‖A - c I‖`. -/
theorem exists_reflection_attaining_norm_commutatorCLM_kronecker_one
    {k : Type*} [Fintype k] [DecidableEq k] [Nonempty n] [Nonempty k] (A : Matrix n n ℂ) :
    ∃ (c : ℂ) (v : EuclideanSpace ℂ n),
      let J := unitLineReflection v ⊗ₖ (1 : Matrix k k ℂ)
      let D := GaussianFilter.commutatorCLM (A ⊗ₖ (1 : Matrix k k ℂ))
      ‖v‖ = 1 ∧ J.IsHermitian ∧ J ∈ unitaryGroup (n × k) ℂ ∧
        ‖D J‖ = ‖D‖ ∧ ‖D‖ = 2 * ‖A - c • 1‖ := by
  obtain ⟨c, v, hv, hvZero, hvNorm, -⟩ := exists_centered_norming_pair A
  rw [inner_toEuclideanLin_eq_dotProduct] at hvZero
  obtain ⟨hH, hU, hatt, hval⟩ :=
    norm_commutatorCLM_kronecker_one_attained (k := k) A c hv hvZero hvNorm
  exact ⟨c, v, hv, hH, hU, hatt, hval⟩

/-- The supremum of the pure-state variance `‖A v‖² - |⟪v, A v⟫|²` over the unit sphere
equals the squared operator-norm distance from `A` to the scalar matrices, and is attained on
every nonempty finite space. -/
theorem sSup_pureVariance_eq_sq_iInf_shift (A : Matrix n n ℂ) :
    sSup ((fun v : EuclideanSpace ℂ n ↦
        ‖toEuclideanLin A v‖ ^ 2 - ‖⟪v, toEuclideanLin A v⟫_ℂ‖ ^ 2) ''
        Metric.sphere 0 1) =
      (⨅ c : ℂ, ‖A - c • 1‖) ^ 2 := by
  let f : EuclideanSpace ℂ n → ℝ :=
    fun v ↦ ‖toEuclideanLin A v‖ ^ 2 - ‖⟪v, toEuclideanLin A v⟫_ℂ‖ ^ 2
  by_cases hne : Nonempty n
  · obtain ⟨c, v, hv, hvZero, hvNorm, hquad⟩ := exists_centered_norming_pair A
    have hmin : ∀ d : ℂ, ‖A - c • 1‖ ≤ ‖A - d • 1‖ := fun d ↦
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by linarith [hquad d, sq_nonneg ‖c - d‖])
    have hb : BddBelow (Set.range fun d : ℂ ↦ ‖A - d • 1‖) :=
      ⟨0, by rintro _ ⟨d, rfl⟩; exact norm_nonneg _⟩
    have hinf : (⨅ d : ℂ, ‖A - d • 1‖) = ‖A - c • 1‖ :=
      le_antisymm (ciInf_le hb c) (le_ciInf hmin)
    have hle : ∀ y ∈ f '' Metric.sphere 0 1, y ≤ ‖A - c • 1‖ ^ 2 := by
      rintro _ ⟨u, hu, rfl⟩
      have hu1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
      have hdecomp := norm_toEuclideanLin_sub_scalar_sq A hu1 c
      have hbound : ‖toEuclideanLin (A - c • 1) u‖ ≤ ‖A - c • 1‖ := by
        have h := l2_opNorm_mulVec (A - c • 1) u
        rw [hu1, mul_one] at h
        exact h
      have hsq : ‖toEuclideanLin (A - c • 1) u‖ ^ 2 ≤ ‖A - c • 1‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hbound 2
      have hdisp : 0 ≤ ‖⟪u, toEuclideanLin A u⟫_ℂ - c‖ ^ 2 := sq_nonneg _
      change ‖toEuclideanLin A u‖ ^ 2 - ‖⟪u, toEuclideanLin A u⟫_ℂ‖ ^ 2 ≤
        ‖A - c • 1‖ ^ 2
      linarith
    have hfv : f v = ‖A - c • 1‖ ^ 2 := by
      have hexp : ⟪v, toEuclideanLin A v⟫_ℂ = c :=
        inner_toEuclideanLin_eq_of_sub_scalar_zero A hv hvZero
      have hdecomp := norm_toEuclideanLin_sub_scalar_sq A hv c
      rw [hvNorm, hexp, sub_self, norm_zero, zero_pow two_ne_zero, add_zero] at hdecomp
      change ‖toEuclideanLin A v‖ ^ 2 - ‖⟪v, toEuclideanLin A v⟫_ℂ‖ ^ 2 =
        ‖A - c • 1‖ ^ 2
      rw [hexp]
      exact hdecomp.symm
    have hmem : ‖A - c • 1‖ ^ 2 ∈ f '' Metric.sphere 0 1 :=
      ⟨v, by simpa [Metric.mem_sphere, dist_zero_right] using hv, hfv⟩
    rw [hinf]
    exact IsGreatest.csSup_eq ⟨hmem, hle⟩
  · have : IsEmpty n := not_nonempty_iff.mp hne
    have hempty : Metric.sphere (0 : EuclideanSpace ℂ n) 1 = ∅ := by
      ext v
      simp [Subsingleton.elim v 0]
    have hsub (c : ℂ) : ‖A - c • 1‖ = 0 := by
      rw [Subsingleton.elim (A - c • 1) 0, norm_zero]
    simp [hempty, hsub]

/-- **Stampfli–Audenaert derivation norm variance identity.** For every finite complex square
matrix, the operator norm of the inner derivation equals twice the square root of the maximal
pure-state variance `‖A v‖² - |⟪v, A v⟫|²` over unit vectors. -/
theorem norm_commutatorCLM_eq_two_mul_sqrt_sSup_pureVariance (A : Matrix n n ℂ) :
    ‖GaussianFilter.commutatorCLM A‖ =
      2 * Real.sqrt (sSup ((fun v : EuclideanSpace ℂ n ↦
        ‖toEuclideanLin A v‖ ^ 2 - ‖⟪v, toEuclideanLin A v⟫_ℂ‖ ^ 2) ''
        Metric.sphere 0 1)) := by
  rw [sSup_pureVariance_eq_sq_iInf_shift, norm_commutatorCLM_eq_two_mul_inf_shift]
  have hnonneg : 0 ≤ ⨅ c : ℂ, ‖A - c • 1‖ :=
    Real.iInf_nonneg fun c ↦ norm_nonneg _
  rw [Real.sqrt_sq hnonneg]

end ArbitraryFiniteIndex
end Matrix
