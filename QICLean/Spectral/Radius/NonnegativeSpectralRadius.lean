/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import QICLean.Init.EmptyIndex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import QICLean.Analysis.FixedPoint.CompactConvexFixedPoint
import QICLean.Analysis.Optimization.ProbabilitySimplex
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Spectral radius of a nonnegative real matrix

**Source.** The Perron–Frobenius theorem for nonnegative matrices, as used in
arXiv:2204.05940, `References/2204.05940/source/mpo.tex` line 6068: a nonnegative matrix has a
nonnegative eigenvector for the eigenvalue equal to its spectral radius, and a positive
eigenvector of a nonnegative matrix has the spectral radius as its eigenvalue.

**Formalized here.** For a real matrix `M` with nonnegative entries, with spectral radius
taken over `ℂ` (Mathlib's `spectralRadius`):

* the weak Perron–Frobenius theorem: `ρ(M)` is an eigenvalue of `M` with an eigenvector whose
  entries are nonnegative and not all zero. The proof takes a complex eigenvalue `μ` of maximal
  modulus and an eigenvector `u`; the entrywise moduli `|u|` satisfy `M |u| ≥ ρ |u|`, so the
  compact convex set of probability vectors `x` with `M x ≥ ρ x` is nonempty. The map
  `x ↦ (M + 1) x / ∑ ((M + 1) x)_i` sends it into itself, and a Brouwer fixed point
  (`fixedPoint_of_compact_convex`) is an eigenvector of `M` whose eigenvalue is at
  least `ρ` and at most `ρ`;
* a positive left eigenvector `δ M = r δ` forces `ρ(M) = r`, by pairing `δ` with the entrywise
  moduli of an arbitrary complex eigenvector;
* for a matrix with strictly positive entries, a positive eigenvector spans the real eigenspace
  of its eigenvalue.

## Main results

* `Matrix.exists_nonneg_mulVec_eq_spectralRadius_smul`: the weak Perron–Frobenius theorem.
* `Matrix.spectralRadius_map_ofReal_eq_of_pos_vecMul_eq`: the spectral radius equals the
  eigenvalue of a positive left eigenvector.
* `Matrix.exists_eq_smul_of_pos_of_mulVec_eq`: uniqueness of the positive eigenvector of a
  positive matrix.

Moved from TNLean, `TNLean/Algebra/NonnegativeMatrixSpectralRadius.lean` at commit
`49b78ed821` (Apache-2.0).
-/

@[expose] public section

open scoped Matrix ENNReal NNReal

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- Brouwer's fixed-point theorem on `ι → ℝ`, transported from
`fixedPoint_of_compact_convex` along the identification with Euclidean space. -/
theorem exists_fixedPoint_of_compact_convex_pi [Finite ι] {K : Set (ι → ℝ)} (hne : K.Nonempty)
    (hcomp : IsCompact K) (hconv : Convex ℝ K) {f : (ι → ℝ) → ι → ℝ} (hf : ContinuousOn f K)
    (hmaps : Set.MapsTo f K K) : ∃ x ∈ K, f x = x := by
  have := Fintype.ofFinite ι
  let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := EuclideanSpace.equiv ι ℝ
  obtain ⟨y, hy, hfy⟩ := fixedPoint_of_compact_convex (K := e ⁻¹' K)
    (f := fun y => e.symm (f (e y)))
    (by obtain ⟨x, hx⟩ := hne; exact ⟨e.symm x, by simpa using hx⟩)
    (by rw [← e.image_symm_eq_preimage]; exact hcomp.image e.symm.continuous)
    (hconv.linear_preimage e.toLinearEquiv.toLinearMap)
    (e.symm.continuous.comp_continuousOn (hf.comp e.continuous.continuousOn fun _ hy => hy))
    (fun y hy => by simpa using hmaps hy)
  exact ⟨e y, hy, by simpa using congrArg e hfy⟩

/-- A complex eigenvalue of a real matrix has a complex eigenvector. -/
theorem exists_eigenvector_of_mem_spectrum {M : Matrix ι ι ℝ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (M.map ((↑) : ℝ → ℂ))) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ ∀ i, ∑ j, (M i j : ℂ) * v j = μ * v i := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hμ
  refine ⟨v, hv0, fun i => ?_⟩
  have := congrFun hv i
  simp only [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    sub_eq_zero] at this
  simpa [Matrix.mulVec, dotProduct] using this.symm

omit [DecidableEq ι] in
/-- The entrywise moduli of an eigenvector `M v = μ v` of a nonnegative matrix satisfy
`‖μ‖ ‖v_i‖ ≤ ∑_j M_{ij} ‖v_j‖`. -/
theorem norm_mul_norm_le_of_eigenvector {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) {μ : ℂ}
    {v : ι → ℂ} (hev : ∀ i, ∑ j, (M i j : ℂ) * v j = μ * v i) (i : ι) :
    ‖μ‖ * ‖v i‖ ≤ ∑ j, M i j * ‖v j‖ :=
  calc ‖μ‖ * ‖v i‖ = ‖∑ j, (M i j : ℂ) * v j‖ := by rw [hev i, norm_mul]
    _ ≤ ∑ j, ‖(M i j : ℂ) * v j‖ := norm_sum_le _ _
    _ = ∑ j, M i j * ‖v j‖ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hM i j)]

/-- A real eigenvector `M w = s w`, `w ≠ 0`, makes `s` an eigenvalue of `M` over `ℂ`. -/
theorem ofReal_mem_spectrum_of_mulVec_eq {M : Matrix ι ι ℝ} {w : ι → ℝ} (hw : w ≠ 0) {s : ℝ}
    (h : M *ᵥ w = s • w) : (s : ℂ) ∈ spectrum ℂ (M.map ((↑) : ℝ → ℂ)) := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun i => (w i : ℂ), ?_, ?_⟩
  · intro h0
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
    have := congrFun h0 i
    simp only [Pi.zero_apply, Complex.ofReal_eq_zero] at this
    exact hi this
  · ext i
    have hi := congrFun h i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    exact_mod_cast hi.symm

/-- A complex matrix over a nonempty index type has an eigenvalue of maximal modulus, and the
spectral radius is that modulus. -/
theorem exists_mem_spectrum_spectralRadius_eq [Nonempty ι] (A : Matrix ι ι ℂ) :
    ∃ μ ∈ spectrum ℂ A, (∀ ν ∈ spectrum ℂ A, ‖ν‖ ≤ ‖μ‖) ∧
      spectralRadius ℂ A = ENNReal.ofReal ‖μ‖ := by
  obtain ⟨μ, hμ, hmax⟩ := Set.exists_max_image (spectrum ℂ A) (‖·‖) A.finite_spectrum
    (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ A)
  refine ⟨μ, hμ, hmax, ?_⟩
  rw [spectralRadius_eq_of_unital]
  refine le_antisymm (iSup₂_le fun ν hν => ?_) (le_iSup₂_of_le μ hμ ?_)
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hmax ν hν)
  · rw [← ofReal_norm]

omit [DecidableEq ι] in
/-- **Weak Perron–Frobenius theorem.** A real matrix `M` with nonnegative entries over a
nonempty index type has an eigenvector with nonnegative entries, not all zero, for the
eigenvalue `ρ(M)`, its spectral radius over `ℂ`. -/
theorem exists_nonneg_mulVec_eq_spectralRadius_smul [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : ∀ i j, 0 ≤ M i j) :
    ∃ v : ι → ℝ, v ≠ 0 ∧ (∀ i, 0 ≤ v i) ∧
      M *ᵥ v = (spectralRadius ℂ (M.map ((↑) : ℝ → ℂ))).toReal • v := by
  classical
  obtain ⟨μ, hμ, hmax, hρ⟩ := exists_mem_spectrum_spectralRadius_eq (M.map ((↑) : ℝ → ℂ))
  rw [hρ, ENNReal.toReal_ofReal (norm_nonneg _)]
  set ρ := ‖μ‖
  have hM' {y : ι → ℝ} (hy : 0 ≤ y) : 0 ≤ M *ᵥ y := fun i ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM i j) (hy j)
  have hcont : Continuous fun x : ι → ℝ ↦ M *ᵥ x := continuous_const.matrix_mulVec continuous_id
  -- the compact convex set `K` of probability vectors with `M x ≥ ρ x`
  let K : Set (ι → ℝ) := probabilitySimplex ι ∩ {x | 0 ≤ M *ᵥ x - ρ • x}
  have hK_comp : IsCompact K := isCompact_probabilitySimplex.inter_right <|
    isClosed_le continuous_const (hcont.sub (continuous_const_smul ρ))
  have hK_conv : Convex ℝ K := convex_probabilitySimplex.inter fun x hx y hy a b ha hb _ ↦ by
    have : M *ᵥ (a • x + b • y) - ρ • (a • x + b • y) =
        a • (M *ᵥ x - ρ • x) + b • (M *ᵥ y - ρ • y) := by
      rw [mulVec_add, mulVec_smul, mulVec_smul]
      module
    rw [Set.mem_ofPred_eq, this]
    exact add_nonneg (smul_nonneg ha hx) (smul_nonneg hb hy)
  -- normalizing a nonzero nonnegative vector `y` with `M y ≥ ρ y` gives a point of `K`
  have hK_mem {y : ι → ℝ} (hy : 0 ≤ y) (hsum : 0 < ∑ i, y i) (hMy : 0 ≤ M *ᵥ y - ρ • y) :
      (∑ i, y i)⁻¹ • y ∈ K := by
    refine ⟨⟨smul_nonneg (inv_nonneg.2 hsum.le) hy, ?_⟩, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hsum.ne'
    · rw [Set.mem_ofPred_eq, mulVec_smul, smul_comm ρ, ← smul_sub]
      exact smul_nonneg (inv_nonneg.2 hsum.le) hMy
  -- the entrywise moduli of an eigenvector for `μ` give a point of `K`
  obtain ⟨u, hu0, hu⟩ := exists_eigenvector_of_mem_spectrum hμ
  have hK_ne : K.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu0
    exact ⟨_, hK_mem (y := fun i ↦ ‖u i‖) (fun i ↦ norm_nonneg _)
      (Finset.sum_pos' (fun j _ ↦ norm_nonneg _) ⟨i, Finset.mem_univ _, norm_pos_iff.2 hi⟩)
      fun i ↦ sub_nonneg.2 (norm_mul_norm_le_of_eigenvector hM hu i)⟩
  -- a fixed point of the normalization of `x + M x`
  let g : (ι → ℝ) → ℝ := fun x ↦ ∑ i, (x + M *ᵥ x) i
  have hg {x : ι → ℝ} (hx : x ∈ K) : 0 < g x := by
    have h : g x = 1 + ∑ i, (M *ᵥ x) i := by
      simp only [g, Pi.add_apply, Finset.sum_add_distrib, hx.1.2]
    rw [h]
    exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ ↦ hM' hx.1.1 i)
  obtain ⟨x, hx, hfx⟩ := exists_fixedPoint_of_compact_convex_pi
    (f := fun x ↦ (g x)⁻¹ • (x + M *ᵥ x)) hK_ne hK_comp hK_conv
    (ContinuousOn.smul (ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop))
      fun x hx ↦ (hg hx).ne') (continuous_id.add hcont).continuousOn)
    fun x hx ↦ hK_mem (add_nonneg hx.1.1 (hM' hx.1.1)) (hg hx) (by
      have : M *ᵥ (x + M *ᵥ x) - ρ • (x + M *ᵥ x) =
          (M *ᵥ x - ρ • x) + M *ᵥ (M *ᵥ x - ρ • x) := by
        rw [mulVec_add, mulVec_sub, mulVec_smul]
        module
      rw [this]
      exact add_nonneg hx.2 (hM' hx.2))
  -- the fixed point is an eigenvector with eigenvalue `g x - 1 = ρ`
  have hMeig : M *ᵥ x = (g x - 1) • x := by
    rw [sub_smul, one_smul, eq_sub_iff_add_eq', ← inv_smul_eq_iff₀ (hg hx).ne']
    exact hfx
  have hx0 : x ≠ 0 := by
    rintro rfl
    simpa using hx.1.2
  have hle : g x - 1 ≤ ρ := by
    have := hmax _ (ofReal_mem_spectrum_of_mulVec_eq hx0 hMeig)
    rw [Complex.norm_real] at this
    exact (le_abs_self _).trans this
  have hge : ρ ≤ g x - 1 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
    have h1 := hx.2 i
    rw [hMeig, ← sub_smul] at h1
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_left h1 ((hx.1.1 i).lt_of_ne' hi))
  exact ⟨x, hx0, hx.1.1, by rw [hMeig, le_antisymm hle hge]⟩

omit [DecidableEq ι] in
/-- **Uniqueness of the positive eigenvector of a positive matrix.** If a real matrix `M` with
strictly positive entries has an eigenvector `u` with positive entries for the eigenvalue `ρ`,
then every real eigenvector `w` for `ρ` is a multiple of `u`. With `t = min_i w_i / u_i`, the
vector `w - t u` is a nonnegative eigenvector with a vanishing entry; positivity of `M` forces it
to vanish. -/
theorem exists_eq_smul_of_pos_of_mulVec_eq {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 < M i j)
    {u w : ι → ℝ} (hu : ∀ i, 0 < u i) {ρ : ℝ} (hMu : M *ᵥ u = ρ • u) (hMw : M *ᵥ w = ρ • w) :
    ∃ t : ℝ, w = t • u := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨0, Subsingleton.elim _ _⟩
  | inr _ =>
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i => w i / u i)
      Finset.univ_nonempty
    set t := w i₀ / u i₀
    set z := w - t • u with hz
    have hz0 : ∀ j, 0 ≤ z j := by
      intro j
      have h := hi₀ j (Finset.mem_univ _)
      rw [div_le_div_iff₀ (hu i₀) (hu j)] at h
      have : t * u j ≤ w j := by
        rw [show t = w i₀ / u i₀ from rfl, div_mul_eq_mul_div, div_le_iff₀ (hu i₀)]
        linarith
      simp only [hz, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have hzi₀ : z i₀ = 0 := by
      simp only [hz, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, t]
      rw [div_mul_cancel₀ _ (hu i₀).ne']
      ring
    have hMz : M *ᵥ z = ρ • z := by
      rw [hz, Matrix.mulVec_sub, Matrix.mulVec_smul, hMw, hMu, smul_sub, smul_comm]
    have hsum : ∑ j, M i₀ j * z j = 0 := by
      have := congrFun hMz i₀
      simp only [Pi.smul_apply, smul_eq_mul, hzi₀, mul_zero] at this
      exact this
    have hzero : ∀ j, z j = 0 := by
      intro j
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        mul_nonneg (hM i₀ k).le (hz0 k)).1 hsum j (Finset.mem_univ _)
      exact (mul_eq_zero.1 h).resolve_left (hM i₀ j).ne'
    refine ⟨t, funext fun j => ?_⟩
    have := hzero j
    simp only [hz, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    linarith

/-- Every complex eigenvalue `μ` of a nonnegative real matrix `M` with a positive left
eigenvector `δ ᵥ* M = r • δ` satisfies `‖μ‖ ≤ r`: pairing `δ` with the entrywise moduli of an
eigenvector `v` gives `‖μ‖ ∑ δ_i ‖v_i‖ ≤ ∑_{i,j} δ_i M_{ij} ‖v_j‖ = r ∑ δ_j ‖v_j‖`. -/
theorem norm_le_of_mem_spectrum_of_pos_vecMul_eq {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {δ : ι → ℝ} (hδ : ∀ i, 0 < δ i) {r : ℝ} (h : δ ᵥ* M = r • δ) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (M.map ((↑) : ℝ → ℂ))) : ‖μ‖ ≤ r := by
  obtain ⟨v, hv0, hev⟩ := exists_eigenvector_of_mem_spectrum hμ
  have hrow := norm_mul_norm_le_of_eigenvector hM hev
  have hcol : ∀ j, ∑ i, δ i * M i j = r * δ j := by
    intro j
    simpa [Matrix.vecMul, dotProduct] using congrFun h j
  set S := ∑ i, δ i * ‖v i‖ with hS
  have hSpos : 0 < S := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hδ j).le (norm_nonneg _))
      ⟨i, Finset.mem_univ _, mul_pos (hδ i) (norm_pos_iff.2 hi)⟩
  have hbound : ‖μ‖ * S ≤ r * S := by
    calc ‖μ‖ * S = ∑ i, δ i * (‖μ‖ * ‖v i‖) := by
          rw [hS, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i, δ i * ∑ j, M i j * ‖v j‖ :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hδ i).le
      _ = ∑ j, (∑ i, δ i * M i j) * ‖v j‖ := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = r * S := by
          simp_rw [hcol, hS, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  exact le_of_mul_le_mul_right hbound hSpos

/-- A positive left eigenvector `δ ᵥ* M = r • δ` of a real matrix makes `r` an eigenvalue of `M`
over `ℂ`. -/
theorem ofReal_mem_spectrum_of_pos_vecMul_eq [Nonempty ι] {M : Matrix ι ι ℝ} {δ : ι → ℝ}
    (hδ : ∀ i, 0 < δ i) {r : ℝ} (h : δ ᵥ* M = r • δ) :
    (r : ℂ) ∈ spectrum ℂ (M.map ((↑) : ℝ → ℂ)) := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨fun i => (δ i : ℂ), ?_, ?_⟩
  · intro h0
    obtain ⟨i⟩ := ‹Nonempty ι›
    have := congrFun h0 i
    simp only [Pi.zero_apply, Complex.ofReal_eq_zero] at this
    exact (hδ i).ne' this
  · ext j
    have hj := congrFun h j
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hj
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.vecMul_sub, Matrix.vecMul_smul,
      Matrix.vecMul_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero]
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]
    exact_mod_cast hj.symm

omit [DecidableEq ι] in
/-- **Spectral radius from a positive left eigenvector.** A nonnegative real matrix `M` with a
positive left eigenvector `δ ᵥ* M = r • δ` has spectral radius `r` over `ℂ`. -/
theorem spectralRadius_map_ofReal_eq_of_pos_vecMul_eq [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {δ : ι → ℝ} (hδ : ∀ i, 0 < δ i) {r : ℝ} (h : δ ᵥ* M = r • δ) :
    spectralRadius ℂ (M.map ((↑) : ℝ → ℂ)) = ENNReal.ofReal r := by
  classical
  have hr := ofReal_mem_spectrum_of_pos_vecMul_eq hδ h
  have hr0 : 0 ≤ r := by
    have := norm_le_of_mem_spectrum_of_pos_vecMul_eq hM hδ h hr
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    exact (abs_nonneg r).trans this
  rw [spectralRadius_eq_of_unital]
  refine le_antisymm (iSup₂_le fun μ hμ => ?_) (le_iSup₂_of_le (r : ℂ) hr ?_)
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_le_of_mem_spectrum_of_pos_vecMul_eq hM hδ h hμ)
  · rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr0]

end Matrix
