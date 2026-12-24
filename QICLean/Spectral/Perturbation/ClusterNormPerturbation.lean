/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Order.LowEnergyPerturbation
public import QICLean.Analysis.Subspace.ViableSubspace
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import QICLean.Spectral.Eigenvalue.HermitianSpectrumMultiplicity
import QICLean.Algebra.Polynomial.NewtonGirard
import Mathlib.Analysis.Matrix.Order

/-!
# Stability of a finite low spectral cluster under norm perturbation

Two buffered comparisons transfer a separated low cluster to the actual
Hermitian approximating matrix. The directed losses retain their two
finite window counts. A dimension comparison identifies the approximant's
own low space at every intermediate cutoff; no residual on that new space
is supplied.

This is a finite-dimensional auxiliary for ALVV, arXiv:1602.08828v2,
`t:aisefficient`, lines 1412–1420. It concerns the approximating matrix's
own invariant target, rather than asserting that the exact soft target is
invariant under an approximate matrix. The corrected window count is
recorded in `docs/paper-gaps/alvv16_hard_truncation_windows.tex`.

It also contains the following results.

* `Matrix.IsHermitian.isCloseTo_spectralSpanLE_pair_of_norm_sub_le`: buffered low-energy subspaces
  under a global norm perturbation.

Also includes the merged declarations for: Simple-spectrum perturbations of Hermitian matrices.
-/

@[expose] public section

section ClusterNormPerturbationSection

section BufferedSpectralNormPerturbation

/-!
## Buffered low-energy subspaces under a global norm perturbation

A global operator-norm error gives two directed low-energy comparisons after enlarging the
energy cutoff by a positive buffer. The spectrum between the cutoffs is unrestricted. The
proof reuses the finite-window perturbation theorem and the canonical Hermitian eigenbasis.
This is a quantitative auxiliary to ALVV, arXiv:1602.08828v2, `lem:hard-trunc`, lines 955–968,
and the approximating Hamiltonian in `t:aisefficient`, lines 1412–1420. The finite window count
is retained as in `docs/paper-gaps/alvv16_hard_truncation_windows.tex`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Matrix

private theorem buffered_spectral_norm_perturbation
    {ι : Type*} [Fintype ι] [DecidableEq ι] {H B : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hB : B.IsHermitian) (U c xi w : ℝ)
    (hHU : ‖H‖ ≤ U) (hxi : 0 < xi) (hw : 0 < w) (herr : ‖H - B‖ ≤ xi) :
    let a := min (c - 1) (-U)
    let n := ⌈(c - a) / (2 * xi)⌉₊
    let delta := (n : ℝ) * (2 * xi) ^ 2 / (w + xi) ^ 2
    Submodule.IsCloseTo delta
      (Submodule.spectralSpanLE hB.eigenvectorBasis hB.eigenvalues (c + w))
      (Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues c) := by
  intro a n delta
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) H
  let S := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) B
  have hD : ‖T - S‖ ≤ xi := by
    simpa only [T, S, Matrix.cstar_norm_def, map_sub] using herr
  have hlow (j : ι) : a ≤ hH.eigenvalues j := by
    let : Nonempty ι := ⟨j⟩
    have hb : |hH.eigenvalues j| ≤ ‖H‖ := by
      simpa only [Real.norm_eq_abs] using
        spectrum.norm_le_norm_of_mem (hH.eigenvalues_mem_spectrum_real j)
    exact (min_le_right _ _).trans ((neg_le_neg hHU).trans (abs_le.mp hb).1)
  refine Submodule.isCloseTo_spectralSpanLE_of_perturbation
    (H := T.toLinearMap) (H' := S.toLinearMap) (c := c) (c' := c + w)
    (ξ := xi) (h := xi) (m := a) (δ := delta)
    hH.eigenvectorBasis hB.eigenvectorBasis hH.eigenvalues hB.eigenvalues
    (fun j ↦ hH.toEuclideanCLM_eigenvectorBasis j)
    (fun j ↦ hB.toEuclideanCLM_eigenvectorBasis j)
    ?_ hxi (fun j _ ↦ hlow j)
    ((min_le_left (c - 1) (-U)).trans_lt (by linarith))
    (le_add_of_nonneg_right hw.le) ?_
  · intro phi _hphi
    exact ((T - S).le_opNorm phi).trans
      (mul_le_mul_of_nonneg_right hD (norm_nonneg phi))
  · dsimp only [delta, n]
    rw [show c + w - c + xi = w + xi by ring,
      div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt (add_pos hw hxi)))]
    linarith only []

/-- A global norm approximation gives both directed buffered low-energy comparisons.
The loss depends on the original matrix and the error budget, before the approximant.
No gap or eigenvalue-count assumption is imposed between the cutoffs. Auxiliary to ALVV,
arXiv:1602.08828v2, `lem:hard-trunc` and `t:aisefficient`, lines 955–968 and 1412–1420. -/
theorem IsHermitian.isCloseTo_spectralSpanLE_pair_of_norm_sub_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {H B : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hB : B.IsHermitian) (c xi w : ℝ)
    (hxi : 0 < xi) (hw : 0 < w) (herr : ‖H - B‖ ≤ xi) :
    let U := ‖H‖ + xi
    let a := min (c - 1) (-U)
    let n := ⌈(c - a) / (2 * xi)⌉₊
    let delta := (n : ℝ) * (2 * xi) ^ 2 / (w + xi) ^ 2
    Submodule.IsCloseTo delta
      (Submodule.spectralSpanLE hB.eigenvectorBasis hB.eigenvalues (c + w))
      (Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues c) ∧
    Submodule.IsCloseTo delta
      (Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues (c + w))
      (Submodule.spectralSpanLE hB.eigenvectorBasis hB.eigenvalues c) := by
  intro U a n delta
  have herrRev : ‖B - H‖ ≤ xi := by
    rw [norm_sub_rev]
    exact herr
  have hBU : ‖B‖ ≤ U := by
    calc
      ‖B‖ = ‖(B - H) + H‖ := by rw [sub_add_cancel]
      _ ≤ ‖B - H‖ + ‖H‖ := norm_add_le _ _
      _ ≤ xi + ‖H‖ := _root_.add_le_add herrRev (le_refl ‖H‖)
      _ = U := by dsimp only [U]; ring
  constructor
  · exact buffered_spectral_norm_perturbation hH hB U c xi w
      (le_add_of_nonneg_right hxi.le) hxi hw herr
  · exact buffered_spectral_norm_perturbation hB hH U c xi w
      hBU hxi hw herrRev

end Matrix

end BufferedSpectralNormPerturbation

section ClusterNormPerturbation

open scoped Matrix.Norms.L2Operator

namespace Matrix.IsHermitian

/-- A global norm approximation preserves a separated low cluster after
inward movement of its endpoints. Both directed projection losses retain
their actual finite window counts. The new low cluster has the same
dimension and is the same space at every intervening cutoff. Negative
spectra, repeated eigenvalues and empty index types are allowed.
Auxiliary to ALVV, arXiv:1602.08828v2, `t:aisefficient`, lines 1412–1420;
the approximating operator, rather than the exact soft operator, determines
its invariant target. -/
theorem spectral_cluster_of_norm_sub_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (a b c d xi : ℝ)
    (hab : a < b) (hbc : b ≤ c) (hcd : c < d) (hxi : 0 < xi)
    (herr : ‖A - B‖ ≤ xi)
    (hcluster : Submodule.spectralSpanLE hA.eigenvectorBasis hA.eigenvalues a =
      Submodule.spectralSpanLE hA.eigenvectorBasis hA.eigenvalues d) :
    let U := ‖A‖ + xi
    let nLo := ⌈(a - min (a - 1) (-U)) / (2 * xi)⌉₊
    let nHi := ⌈(c - min (c - 1) (-U)) / (2 * xi)⌉₊
    let deltaLo := (nLo : ℝ) * (2 * xi) ^ 2 / (b - a + xi) ^ 2
    let deltaHi := (nHi : ℝ) * (2 * xi) ^ 2 / (d - c + xi) ^ 2
    deltaLo < 1 → deltaHi < 1 →
    let original := Submodule.spectralSpanLE hA.eigenvectorBasis hA.eigenvalues a
    let low := Submodule.spectralSpanLE hB.eigenvectorBasis hB.eigenvalues b
    let high := Submodule.spectralSpanLE hB.eigenvectorBasis hB.eigenvalues c
    low = high ∧ Module.finrank ℂ low = Module.finrank ℂ original ∧
      Submodule.IsCloseTo deltaLo low original ∧
      Submodule.IsCloseTo deltaHi original low ∧
      ∀ cutoff : ℝ, b ≤ cutoff → cutoff ≤ c →
        Submodule.spectralSpanLE hB.eigenvectorBasis hB.eigenvalues cutoff = low ∧
        Submodule.IsCloseTo deltaLo
          (Submodule.spectralSpanLE hB.eigenvectorBasis hB.eigenvalues cutoff) original ∧
        Submodule.IsCloseTo deltaHi original
          (Submodule.spectralSpanLE hB.eigenvectorBasis hB.eigenvalues cutoff) := by
  intro U nLo nHi deltaLo deltaHi hLo hHi original low high
  have hlow : Submodule.IsCloseTo deltaLo low original := by
    simpa only [show a + (b - a) = b by ring] using
      (hA.isCloseTo_spectralSpanLE_pair_of_norm_sub_le hB a xi (b - a)
        hxi (sub_pos.mpr hab) herr).1
  have hhigh : Submodule.IsCloseTo deltaHi original high := by
    simpa only [show c + (d - c) = d by ring, ← hcluster] using
      (hA.isCloseTo_spectralSpanLE_pair_of_norm_sub_le hB c xi (d - c)
        hxi (sub_pos.mpr hcd) herr).2
  obtain ⟨heq, hintermediate⟩ := Submodule.eq_and_isCloseTo_of_le
    (Submodule.spectralSpanLE_mono_cutoff hB.eigenvectorBasis hB.eigenvalues hbc)
    hlow hhigh hLo hHi
  have hreverse : Submodule.IsCloseTo deltaHi original low :=
    (hintermediate low le_rfl (le_of_eq heq)).2.2
  refine ⟨heq, le_antisymm (hreverse.finrank_le hHi) (hlow.finrank_le hLo),
    hlow, hreverse, ?_⟩
  exact fun cutoff hlo hhi ↦ hintermediate _
    (Submodule.spectralSpanLE_mono_cutoff hB.eigenvectorBasis hB.eigenvalues hlo)
    (Submodule.spectralSpanLE_mono_cutoff hB.eigenvectorBasis hB.eigenvalues hhi)

end Matrix.IsHermitian

end ClusterNormPerturbation

end ClusterNormPerturbationSection

section HermitianSpectrumPerturbationSection

section HermitianSpectrumPerturbation

open scoped Matrix BigOperators

namespace Matrix

/-- The trace of a fixed natural power is a continuous function of a finite
square matrix. -/
theorem continuous_trace_pow {n : Type*} [Fintype n] [DecidableEq n] (k : ℕ) :
    Continuous (fun A : Matrix n n ℂ => Matrix.trace (A ^ k)) :=
  (continuous_pow k).matrix_trace

/-- Trace powers preserve convergence of finite square matrices. -/
theorem tendsto_trace_pow {n α : Type*} [Fintype n] [DecidableEq n] {l : Filter α}
    {f : α → Matrix n n ℂ} {A : Matrix n n ℂ}
    (h : Filter.Tendsto f l (nhds A)) (k : ℕ) :
    Filter.Tendsto (fun x => Matrix.trace ((f x) ^ k)) l
      (nhds (Matrix.trace (A ^ k))) :=
  (continuous_trace_pow k).continuousAt.tendsto.comp h

end Matrix

namespace Matrix.IsHermitian

variable {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}

/-- The ordered eigenvalue `λᵢ` shifted by `ε (d - i)`. -/
noncomputable def orderedPerturbedEigenvalue (hA : A.IsHermitian) (ε : ℝ)
    (i : Fin (Fintype.card (Fin d))) : ℝ :=
  hA.eigenvalues₀ i + ε * (Fintype.card (Fin d) - i : ℕ)

/-- For a positive perturbation parameter, the shifted ordered eigenvalues are
strictly decreasing.  The assertion is vacuous when `d = 0`. -/
theorem orderedPerturbedEigenvalue_strictAnti (hA : A.IsHermitian) {ε : ℝ} (hε : 0 < ε) :
    StrictAnti (hA.orderedPerturbedEigenvalue ε) := by
  intro i j hij
  have hlam : hA.eigenvalues₀ j ≤ hA.eigenvalues₀ i :=
    hA.eigenvalues₀_antitone hij.le
  have hoffNat : Fintype.card (Fin d) - (j : ℕ) <
      Fintype.card (Fin d) - (i : ℕ) := by omega
  have hoff : ((Fintype.card (Fin d) - (j : ℕ) : ℕ) : ℝ) <
      ((Fintype.card (Fin d) - (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast hoffNat
  exact add_lt_add_of_le_of_lt hlam (mul_lt_mul_of_pos_left hoff hε)

/-- Positive ordered eigenvalue splitting is injective. -/
theorem orderedPerturbedEigenvalue_injective (hA : A.IsHermitian) {ε : ℝ} (hε : 0 < ε) :
    Function.Injective (hA.orderedPerturbedEigenvalue ε) :=
  (hA.orderedPerturbedEigenvalue_strictAnti hε).injective

/-- The Hermitian matrix obtained by retaining the chosen eigenvectors and
splitting its ordered eigenvalues by `ε (d - i)`. -/
noncomputable def simpleSpectrumPerturbation (hA : A.IsHermitian) (ε : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let U := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  U * Matrix.diagonal (fun i => (hA.orderedPerturbedEigenvalue ε (e.symm i) : ℂ)) * star U

/-- The explicit perturbation remains Hermitian. -/
theorem simpleSpectrumPerturbation_isHermitian (hA : A.IsHermitian) (ε : ℝ) :
    (hA.simpleSpectrumPerturbation ε).IsHermitian := by
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let U := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hdiag : (Matrix.diagonal (fun i =>
      (hA.orderedPerturbedEigenvalue ε (e.symm i) : ℂ))).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  rw [simpleSpectrumPerturbation]
  change (U * Matrix.diagonal _ * star U).IsHermitian
  rw [Matrix.star_eq_conjTranspose]
  exact Matrix.isHermitian_mul_mul_conjTranspose U hdiag

/-- At parameter zero the explicit perturbation is the original matrix. -/
@[simp]
theorem simpleSpectrumPerturbation_zero (hA : A.IsHermitian) :
    hA.simpleSpectrumPerturbation 0 = A := by
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let U := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hdiag : (fun i : Fin d =>
      (hA.orderedPerturbedEigenvalue 0 (e.symm i) : ℂ)) =
      RCLike.ofReal ∘ hA.eigenvalues := by
    funext i
    simp [orderedPerturbedEigenvalue, Matrix.IsHermitian.eigenvalues, e]
  rw [simpleSpectrumPerturbation]
  change U * Matrix.diagonal _ * star U = A
  rw [hdiag]
  simpa [U, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem.symm

private theorem charpoly_simpleSpectrumPerturbation (hA : A.IsHermitian) (ε : ℝ) :
    (hA.simpleSpectrumPerturbation ε).charpoly =
      (Matrix.diagonal (fun i =>
        (hA.orderedPerturbedEigenvalue ε
          ((Fintype.equivOfCardEq (Fintype.card_fin _) :
            Fin (Fintype.card (Fin d)) ≃ Fin d).symm i) : ℂ))).charpoly := by
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let U := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  rw [simpleSpectrumPerturbation]
  rw [Matrix.charpoly_mul_comm (U * Matrix.diagonal (fun i =>
    (hA.orderedPerturbedEigenvalue ε (e.symm i) : ℂ))) (star U)]
  rw [← Matrix.mul_assoc]
  have hunit : star U * U = 1 := by
    change star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = 1
    exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [hunit, Matrix.one_mul]

/-- A positive perturbation has simple spectrum: every characteristic root
occurs once.  This includes the zero-dimensional matrix. -/
theorem simpleSpectrumPerturbation_roots_nodup
    (hA : A.IsHermitian) {ε : ℝ} (hε : 0 < ε) :
    (hA.simpleSpectrumPerturbation ε).charpoly.roots.Nodup := by
  classical
  rw [hA.charpoly_simpleSpectrumPerturbation ε, Matrix.charpoly_diagonal]
  rw [Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    exact Finset.univ.nodup.map <| by
      intro i j hij
      apply (Fintype.equivOfCardEq (Fintype.card_fin _) :
        Fin (Fintype.card (Fin d)) ≃ Fin d).symm.injective
      apply hA.orderedPerturbedEigenvalue_injective hε
      exact Complex.ofReal_injective hij
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _

/-- The matrix-valued simple-spectrum perturbation depends continuously on its
real parameter. -/
theorem continuous_simpleSpectrumPerturbation (hA : A.IsHermitian) :
    Continuous hA.simpleSpectrumPerturbation := by
  unfold simpleSpectrumPerturbation orderedPerturbedEigenvalue
  fun_prop

/-- The explicit simple-spectrum perturbations converge to the original matrix
as the real parameter tends to zero. -/
theorem tendsto_simpleSpectrumPerturbation (hA : A.IsHermitian) :
    Filter.Tendsto hA.simpleSpectrumPerturbation (nhds 0) (nhds A) := by
  simpa using hA.continuous_simpleSpectrumPerturbation.tendsto 0

/-- The positive sequence `εₙ = 1 / (n + 1)` gives simple-spectrum matrices
converging to the original Hermitian matrix. -/
theorem tendsto_simpleSpectrumPerturbation_one_div (hA : A.IsHermitian) :
    Filter.Tendsto (fun n : ℕ => hA.simpleSpectrumPerturbation (1 / (n + 1 : ℝ)))
      Filter.atTop (nhds A) :=
  hA.tendsto_simpleSpectrumPerturbation.comp tendsto_one_div_add_atTop_nhds_zero_nat

end Matrix.IsHermitian

end HermitianSpectrumPerturbation

section HermitianSpectrumPreserver

/-!
## Characteristic-polynomial preservation from Hermitian set spectra

Wolf's Chapter 1 spectrum-preserver argument assumes equality of spectra as
sets on Hermitian inputs, not equality counting multiplicities.  This file
derives the latter information internally.

For a Hermitian matrix `A`, explicit positive perturbations split its ordered
eigenvalues and converge to `A`.  Set-spectrum equality on each perturbed
matrix then gives equality of characteristic-root multisets, because the input
roots are distinct and both matrices have the same finite dimension.  Hence all
trace powers agree on the perturbations.  Continuity of the linear map and of
matrix trace powers passes these identities to `A`; Newton--Girard then gives
characteristic-polynomial equality.

The proof includes matrix dimension zero and assumes no density theorem.

### Main declaration

* `Matrix.charpoly_map_eq_of_preserves_hermitian_spectrum`: Wolf's exact
  set-spectrum hypothesis implies characteristic-polynomial preservation on
  Hermitian matrices.
-/

open scoped Matrix

namespace Matrix

variable {d : ℕ}

/-- A complex-linear Hermiticity-preserving map that preserves the complex
spectrum as a set on every Hermitian input also preserves characteristic
polynomials on Hermitian inputs.

This is the multiplicity step in Wolf, Chapter 1, "Spectrum preserving maps".
Characteristic-polynomial preservation is a conclusion, not a hypothesis. -/
theorem charpoly_map_eq_of_preserves_hermitian_spectrum
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hHermitian : ∀ A : Matrix (Fin d) (Fin d) ℂ,
      A.IsHermitian → (T A).IsHermitian)
    (hSpectrum : ∀ A : Matrix (Fin d) (Fin d) ℂ,
      A.IsHermitian → spectrum ℂ (T A) = spectrum ℂ A)
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    (T A).charpoly = A.charpoly := by
  apply Matrix.charpoly_eq_of_trace_pow_eq_of_le_card
  intro k _hkPos _hkCard
  let P : ℕ → Matrix (Fin d) (Fin d) ℂ := fun n =>
    hA.simpleSpectrumPerturbation (1 / (n + 1 : ℝ))
  have hP : Filter.Tendsto P Filter.atTop (nhds A) := by
    simpa [P] using hA.tendsto_simpleSpectrumPerturbation_one_div
  have hTP : Filter.Tendsto (fun n => T (P n)) Filter.atTop (nhds (T A)) :=
    T.continuous_of_finiteDimensional.continuousAt.tendsto.comp hP
  have hLeft := Matrix.tendsto_trace_pow hTP k
  have hRight := Matrix.tendsto_trace_pow hP k
  have hTracePerturbation : ∀ n,
      Matrix.trace ((T (P n)) ^ k) = Matrix.trace ((P n) ^ k) := by
    intro n
    have hε : 0 < (1 / (n + 1 : ℝ)) := by positivity
    have hPn : (P n).IsHermitian := by
      exact hA.simpleSpectrumPerturbation_isHermitian _
    exact hPn.trace_pow_eq_of_spectrum_eq_of_roots_nodup
      (hHermitian (P n) hPn) (hSpectrum (P n) hPn)
      (hA.simpleSpectrumPerturbation_roots_nodup hε) k
  have hFunctions :
      (fun n => Matrix.trace ((T (P n)) ^ k)) =
        fun n => Matrix.trace ((P n) ^ k) :=
    funext hTracePerturbation
  rw [hFunctions] at hLeft
  exact tendsto_nhds_unique hLeft hRight

end Matrix

end HermitianSpectrumPreserver

end HermitianSpectrumPerturbationSection
