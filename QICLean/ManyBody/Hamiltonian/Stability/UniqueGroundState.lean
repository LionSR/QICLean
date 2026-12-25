/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Stability.Defs
public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Dynamics.DecayFunction
import QICLean.Algebra.PerronFrobenius.RankOne
import QICLean.Analysis.Real.StretchedExponentialSummability
import QICLean.ManyBody.Hamiltonian.Stability.RegionProjection
import QICLean.ManyBody.Hamiltonian.Stability.GapStability
import QICLean.Spectral.Projection.KernelProjection

/-!
# Stability of a unique gapped ground state

If the frustration-free Hamiltonian of the stability theorem has a nondegenerate ground state, the
patch of the spectrum that the theorem provides is one eigenvalue. So the perturbed Hamiltonian has
a nondegenerate ground state and a gap at least `γ / 4` on every system that is large enough. On the
finitely many smaller sizes the perturbation is small in norm, and the conclusion is the same.

## Main results

* `ManyBody.exists_isGapped_of_patch`: a patch with one state is a ground state.
* `ManyBody.exists_isGapped_add_of_norm_le`: a perturbation small in norm.
* `ManyBody.IsGapped.exists_isGapped_add`: the same for a ground space spanned by one vector.
* `ManyBody.exists_gap_stability_of_unique`: stability of a unique gapped ground state.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Theorem `thm:main_result`.
* Cirac, Michalakis, Pérez-García and Schuch, arXiv:1306.4003, Theorem `thm:ltqo-stable`.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology ComplexConjugate

namespace ManyBody

section Patch

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A patch with one state is a gapped ground state.** Let `P` be a projection of trace one that
commutes with `H`. If `H` is within `η` of `e` on the range of `P` and at least `e + δ` on its
complement, with `η < δ`, then `P` is the projection onto the ground space of `H`, the ground
energy is within `η` of `e`, and the gap is at least `δ - η`. -/
theorem exists_isGapped_of_patch {H P : Matrix n n ℂ} (hH : H.IsHermitian)
    (hP : IsStarProjection P) (hc : Commute H P) (htr : P.trace = 1) {e η δ : ℝ}
    (h1 : ‖(H - (e : ℂ) • 1) * P‖ ≤ η)
    (h2 : ((e + δ : ℝ) : ℂ) • (1 - P) ≤ H * (1 - P)) (hηδ : η < δ) :
    ∃ E : ℝ, |E - e| ≤ η ∧ IsGapped H E (δ - η) ∧
      Module.finrank ℂ (groundSpace H E) = 1 := by
  have hPne : P ≠ 0 := by rintro rfl; simp at htr
  -- the range of `P` is a line
  obtain ⟨a, b, hab⟩ :=
    Matrix.hasRankOneFactorization_of_mul_self_eq_self hP.isIdempotentElem htr
  have hPv (v : n → ℂ) : P *ᵥ v = (b ⬝ᵥ v) • a := by
    rw [hab, vecMulVec_mulVec, op_smul_eq_smul]
  have hPa : P *ᵥ a = a := by
    rw [hPv, dotProduct_comm, ← trace_vecMulVec, ← hab, htr, one_smul]
  have ha : a ≠ 0 := by rintro rfl; exact hPne (by rw [hab, zero_vecMulVec])
  -- which `H` maps to itself
  have hHa' : H *ᵥ a = (b ⬝ᵥ H *ᵥ a) • a := by
    rw [← hPv, mulVec_mulVec, ← hc.eq, ← mulVec_mulVec, hPa]
  obtain ⟨E, hHa⟩ : ∃ E : ℝ, H *ᵥ a = (E : ℂ) • a := by
    refine ⟨(b ⬝ᵥ H *ᵥ a).re, ?_⟩
    have h3 : Module.End.HasEigenvalue (toEuclideanLin H) (b ⬝ᵥ H *ᵥ a) := by
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := WithLp.toLp 2 a)
        (Module.End.hasEigenvector_iff.mpr ⟨?_, by simpa using ha⟩)
      rw [Module.End.mem_eigenspace_iff, ← (WithLp.ofLp_injective 2).eq_iff]
      simpa [toLpLin_apply] using hHa'
    obtain ⟨k, hk⟩ := hH.hasEigenvalue_toEuclideanLin_iff.mp h3
    rw [hk] at hHa' ⊢
    simpa using hHa'
  have hEe : |E - e| ≤ η := by
    have h3 : ((H - (e : ℂ) • 1) * P) *ᵥ a = ((E - e : ℝ) : ℂ) • a := by
      rw [← mulVec_mulVec, hPa, sub_mulVec, smul_mulVec, one_mulVec, hHa, ← sub_smul,
        Complex.ofReal_sub]
    have h4 := l2_opNorm_mulVec ((H - (e : ℂ) • 1) * P) (WithLp.toLp 2 a)
    rw [WithLp.ofLp_toLp, h3, map_smul, norm_smul, Complex.norm_real,
      Real.norm_eq_abs] at h4
    exact (le_of_mul_le_mul_right h4 (norm_pos_iff.mpr (by simpa using ha))).trans h1
  -- an eigenvector in the kernel of `P` lies above the gap
  have hker (t : ℝ) (w : n → ℂ) (hw : w ≠ 0) (hPw : P *ᵥ w = 0)
      (hHw : H *ᵥ w = (t : ℂ) • w) : e + δ ≤ t := by
    have h3 := (Matrix.le_iff.mp h2).dotProduct_mulVec_nonneg w
    have h4 : (H * (1 - P) - ((e + δ : ℝ) : ℂ) • (1 - P)) *ᵥ w =
        ((t - (e + δ) : ℝ) : ℂ) • w := by
      rw [sub_mulVec, ← mulVec_mulVec, smul_mulVec, sub_mulVec, one_mulVec, hPw, sub_zero, hHw,
        ← sub_smul, Complex.ofReal_sub]
    rw [h4, dotProduct_smul, smul_eq_mul] at h3
    have h5 : 0 < star w ⬝ᵥ w := dotProduct_star_self_pos_iff.mpr hw
    have h6 := (Complex.nonneg_iff.mp h3).1
    rw [Complex.re_ofReal_mul] at h6
    linarith [nonneg_of_mul_nonneg_left h6 (Complex.pos_iff.mp h5).1]
  have hE := (abs_le.mp hEe).2
  refine ⟨E, hEe, ⟨?_, fun μ hμ ↦ ?_⟩, ?_⟩
  · refine (Submodule.ne_bot_iff _).mpr ⟨WithLp.toLp 2 a, ?_, by simpa using ha⟩
    exact mem_groundSpace_iff_mulVec.mpr hHa
  · obtain ⟨k, rfl⟩ := hH.hasEigenvalue_toEuclideanLin_iff.mp hμ
    set t := hH.eigenvalues k
    obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
    have hHw : H *ᵥ WithLp.ofLp w = (t : ℂ) • WithLp.ofLp w := mem_groundSpace_iff_mulVec.mp hw.1
    have hw0 : WithLp.ofLp w ≠ 0 := by simpa using hw.2
    by_cases hPw : P *ᵥ WithLp.ofLp w = 0
    · exact Or.inr (Complex.real_le_real.mpr (by linarith [hker t _ hw0 hPw hHw]))
    · refine Or.inl ?_
      have h3 : H *ᵥ (P *ᵥ WithLp.ofLp w) = (t : ℂ) • (P *ᵥ WithLp.ofLp w) := by
        rw [mulVec_mulVec, hc.eq, ← mulVec_mulVec, hHw, mulVec_smul]
      rw [hPv] at h3 hPw
      rw [mulVec_smul, hHa, smul_comm] at h3
      exact (smul_left_injective ℂ hPw h3).symm
  · refine finrank_eq_one_iff'.mpr
      ⟨⟨WithLp.toLp 2 a, mem_groundSpace_iff_mulVec.mpr hHa⟩, by simpa using ha, fun w ↦ ?_⟩
    obtain ⟨w, hw⟩ := w
    have hHw : H *ᵥ WithLp.ofLp w = (E : ℂ) • WithLp.ofLp w := mem_groundSpace_iff_mulVec.mp hw
    refine ⟨b ⬝ᵥ WithLp.ofLp w, Subtype.ext ((WithLp.ofLp_injective 2) ?_)⟩
    change (b ⬝ᵥ WithLp.ofLp w) • a = WithLp.ofLp w
    rw [← hPv]
    by_contra h3
    have h4 := hker E (WithLp.ofLp w - P *ᵥ WithLp.ofLp w) (sub_ne_zero.mpr (Ne.symm h3))
      (by rw [mulVec_sub, mulVec_mulVec, hP.isIdempotentElem.eq, sub_self])
      (by rw [mulVec_sub, mulVec_mulVec, hc.eq, ← mulVec_mulVec, hHw, mulVec_smul, smul_sub])
    linarith

/-- **A small perturbation of a unique gapped ground state.** Let `P` be a projection of trace one
that `H` annihilates, with `H ≥ γ (1 - P)`. If `‖V‖ ≤ η` and `2η < γ`, then `H + V` has a
nondegenerate ground state and a gap at least `γ - 2η`. -/
theorem exists_isGapped_add_of_norm_le {H V P : Matrix n n ℂ} (hH : H.IsHermitian)
    (hV : V.IsHermitian) (hP : IsStarProjection P) (htr : P.trace = 1) (hHP : H * P = 0)
    {γ η : ℝ} (hγ : (γ : ℂ) • (1 - P) ≤ H) (hVη : ‖V‖ ≤ η) (hη : 2 * η < γ) :
    ∃ E : ℝ, IsGapped (H + V) E (γ - 2 * η) ∧ Module.finrank ℂ (groundSpace (H + V) E) = 1 := by
  have hK := hH.add hV
  have hPne : P ≠ 0 := by rintro rfl; simp at htr
  obtain ⟨a, b, hab⟩ :=
    Matrix.hasRankOneFactorization_of_mul_self_eq_self hP.isIdempotentElem htr
  have hPv (v : n → ℂ) : P *ᵥ v = (b ⬝ᵥ v) • a := by
    rw [hab, vecMulVec_mulVec, op_smul_eq_smul]
  have ha : a ≠ 0 := by rintro rfl; exact hPne (by rw [hab, zero_vecMulVec])
  have hPa : P *ᵥ a = a := by
    rw [hPv, dotProduct_comm, ← trace_vecMulVec, ← hab, htr, one_smul]
  have hHa : H *ᵥ a = 0 := by rw [← hPa, mulVec_mulVec, hHP, zero_mulVec]
  have hsq (v : n → ℂ) : 0 ≤ (star v ⬝ᵥ v).re :=
    (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg v)).1
  have hpos {v : n → ℂ} (hv : v ≠ 0) : 0 < (star v ⬝ᵥ v).re :=
    (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hv)).1
  -- the quadratic form of the perturbation
  have hVq (v : n → ℂ) : |(star v ⬝ᵥ V *ᵥ v).re| ≤ η * (star v ⬝ᵥ v).re := by
    have h1 := (Complex.abs_re_le_norm _).trans
      (norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 v) (WithLp.toLp 2 (V *ᵥ v)))
    have h2 := l2_opNorm_mulVec V (WithLp.toLp 2 v)
    have h3 : (star v ⬝ᵥ v).re = ‖WithLp.toLp 2 v‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct_comm]; rfl
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
    rw [h3]
    calc _ ≤ _ := h1
      _ ≤ ‖WithLp.toLp 2 v‖ * (‖V‖ * ‖WithLp.toLp 2 v‖) := by gcongr; exact h2
      _ ≤ ‖WithLp.toLp 2 v‖ * (η * ‖WithLp.toLp 2 v‖) := by gcongr
      _ = _ := by ring
  -- off the unperturbed ground vector the perturbed operator is at least `γ - η`
  have hker {u : n → ℂ} (hu : P *ᵥ u = 0) :
      (γ - η) * (star u ⬝ᵥ u).re ≤ (star u ⬝ᵥ (H + V) *ᵥ u).re := by
    have h1 := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp hγ).dotProduct_mulVec_nonneg u)).1
    have h2 := (abs_le.mp (hVq u)).1
    rw [sub_mulVec, smul_mulVec, sub_mulVec, one_mulVec, hu, sub_zero, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at h1
    rw [add_mulVec, dotProduct_add, Complex.add_re]
    linarith
  -- the least eigenvalue
  have : Nonempty n := by
    by_contra h
    exact ha (funext fun i ↦ (not_nonempty_iff.mp h).elim i)
  obtain ⟨k, hk⟩ := Finite.exists_min hK.eigenvalues
  set E := hK.eigenvalues k with hEdef
  set v : n → ℂ := WithLp.ofLp (hK.eigenvectorBasis k) with hvdef
  have hKv : (H + V) *ᵥ v = (E : ℂ) • v := hK.mulVec_eigenvectorBasis k
  have hv0 : v ≠ 0 := fun h0 ↦ hK.eigenvectorBasis.orthonormal.ne_zero k
    ((WithLp.ofLp_eq_zero 2).mp h0)
  have hEη : E ≤ η := by
    have h1 : algebraMap ℝ (Matrix n n ℂ) E ≤ H + V := by
      rw [algebraMap_le_iff_le_spectrum (a := H + V) hK.isSelfAdjoint]
      intro x hx
      rw [hK.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      exact hk i
    have h2 := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp h1).dotProduct_mulVec_nonneg a)).1
    have h3 := (abs_le.mp (hVq a)).2
    rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, add_mulVec, hHa, zero_add, smul_mulVec,
      one_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re, Complex.real_smul,
      Complex.re_ofReal_mul] at h2
    exact le_of_mul_le_mul_right (by linarith) (hpos ha)
  have hquad {t : ℝ} {w : n → ℂ} (hw : (H + V) *ᵥ w = (t : ℂ) • w) :
      (star w ⬝ᵥ (H + V) *ᵥ w).re = t * (star w ⬝ᵥ w).re := by
    rw [hw, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hPv0 : b ⬝ᵥ v ≠ 0 := by
    intro h0
    have h1 := hker (u := v) (by rw [hPv, h0, zero_smul])
    rw [hquad hKv] at h1
    linarith [le_of_mul_le_mul_right h1 (hpos hv0)]
  refine ⟨E, ⟨?_, fun μ hμ ↦ ?_⟩, ?_⟩
  · exact (Submodule.ne_bot_iff _).mpr ⟨WithLp.toLp 2 v, mem_groundSpace_iff_mulVec.mpr hKv,
      by simpa using hv0⟩
  · obtain ⟨j, rfl⟩ := hK.hasEigenvalue_toEuclideanLin_iff.mp hμ
    set t := hK.eigenvalues j
    refine or_iff_not_imp_left.mpr fun htE ↦ Complex.real_le_real.mpr ?_
    set w : n → ℂ := WithLp.ofLp (hK.eigenvectorBasis j) with hwdef
    have hKw : (H + V) *ᵥ w = (t : ℂ) • w := hK.mulVec_eigenvectorBasis j
    have hjk : j ≠ k := by rintro rfl; exact htE rfl
    have hvw : star v ⬝ᵥ w = 0 := by
      have h : inner ℂ (hK.eigenvectorBasis k) (hK.eigenvectorBasis j) = 0 :=
        hK.eigenvectorBasis.orthonormal.2 hjk.symm
      rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    have hwv : star w ⬝ᵥ v = 0 := by
      rw [← star_star v, star_dotProduct_star, hvw, star_zero]
    -- the combination of the two eigenvectors in the kernel of `P`
    set c : ℂ := (b ⬝ᵥ w) / (b ⬝ᵥ v) with hc
    have hcc : conj c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    have h1 := hker (u := w - c • v) (by
      rw [hPv, dotProduct_sub, dotProduct_smul, smul_eq_mul, hc, div_mul_cancel₀ _ hPv0, sub_self,
        zero_smul])
    have h2 : (star (w - c • v) ⬝ᵥ (w - c • v)).re =
        (star w ⬝ᵥ w).re + ‖c‖ ^ 2 * (star v ⬝ᵥ v).re := by
      have h : star (w - c • v) ⬝ᵥ (w - c • v) =
          star w ⬝ᵥ w + (conj c * c) * (star v ⬝ᵥ v) := by
        simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
          dotProduct_smul, hvw, hwv, smul_eq_mul, RCLike.star_def]
        ring
      rw [h, hcc, Complex.add_re, Complex.re_ofReal_mul]
    have h3 : (star (w - c • v) ⬝ᵥ (H + V) *ᵥ (w - c • v)).re =
        t * (star w ⬝ᵥ w).re + ‖c‖ ^ 2 * (E * (star v ⬝ᵥ v).re) := by
      have h : star (w - c • v) ⬝ᵥ (H + V) *ᵥ (w - c • v) =
          t * (star w ⬝ᵥ w) + (conj c * c) * (E * (star v ⬝ᵥ v)) := by
        rw [mulVec_sub, mulVec_smul, hKv, hKw]
        simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
          dotProduct_smul, hvw, hwv, smul_eq_mul, RCLike.star_def]
        ring
      rw [h, hcc, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul]
    rw [h2, h3] at h1
    have hw0 : w ≠ 0 := fun h0 ↦ hK.eigenvectorBasis.orthonormal.ne_zero j
      ((WithLp.ofLp_eq_zero 2).mp h0)
    have h4 : 0 ≤ ‖c‖ ^ 2 * (star v ⬝ᵥ v).re := mul_nonneg (sq_nonneg _) (hsq v)
    have h5 : (γ - η) * (star w ⬝ᵥ w).re ≤ t * (star w ⬝ᵥ w).re := by
      nlinarith [mul_nonneg h4 (by linarith : 0 ≤ γ - η - E)]
    linarith [le_of_mul_le_mul_right h5 (hpos hw0)]
  · refine finrank_eq_one_iff'.mpr
      ⟨⟨WithLp.toLp 2 v, mem_groundSpace_iff_mulVec.mpr hKv⟩, by simpa using hv0, fun w ↦ ?_⟩
    obtain ⟨w, hw⟩ := w
    have hKw : (H + V) *ᵥ WithLp.ofLp w = (E : ℂ) • WithLp.ofLp w :=
      mem_groundSpace_iff_mulVec.mp hw
    refine ⟨(b ⬝ᵥ WithLp.ofLp w) / (b ⬝ᵥ v), Subtype.ext ((WithLp.ofLp_injective 2) ?_)⟩
    change ((b ⬝ᵥ WithLp.ofLp w) / (b ⬝ᵥ v)) • v = WithLp.ofLp w
    by_contra h3
    set u : n → ℂ := WithLp.ofLp w - ((b ⬝ᵥ WithLp.ofLp w) / (b ⬝ᵥ v)) • v with hu
    have hu0 : u ≠ 0 := sub_ne_zero.mpr (Ne.symm h3)
    have h4 := hker (u := u) (by
      rw [hPv, hu, dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hPv0, sub_self,
        zero_smul])
    rw [hquad (t := E) (by rw [hu, mulVec_sub, mulVec_smul, hKv, hKw, smul_sub, smul_comm])] at h4
    linarith [le_of_mul_le_mul_right h4 (hpos hu0)]

/-- The projection onto a ground space that is spanned by one unit vector. -/
private theorem kernelProjection_eq_vecMulVec {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {ψ : EuclideanSpace ℂ n} (hψ : ‖ψ‖ = 1) (h : groundSpace A 0 = Submodule.span ℂ {ψ}) :
    kernelProjection A = vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ)) := by
  set P := vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ))
  have hψψ : star (WithLp.ofLp ψ) ⬝ᵥ WithLp.ofLp ψ = 1 := by
    have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ
    rw [hψ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
    simpa using this
  have hAψ : A *ᵥ WithLp.ofLp ψ = 0 := by
    have : ψ ∈ groundSpace A 0 := h ▸ Submodule.mem_span_singleton_self ψ
    simpa using mem_groundSpace_iff_mulVec.mp this
  have h1 : kernelProjection A * P = P := (kernelProjection_mul_eq_self_iff hA).mpr (by
    rw [mul_vecMulVec, hAψ, zero_vecMulVec])
  have h2 : P * kernelProjection A = kernelProjection A := by
    refine ext_of_mulVec_single fun i ↦ ?_
    rw [← mulVec_mulVec]
    have h3 : WithLp.toLp 2 (kernelProjection A *ᵥ Pi.single i 1) ∈ groundSpace A 0 := by
      rw [mem_groundSpace_iff_mulVec, Complex.ofReal_zero, zero_smul, mulVec_mulVec,
        mul_kernelProjection_self hA, zero_mulVec]
    rw [h] at h3
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h3
    have h4 : kernelProjection A *ᵥ Pi.single i 1 = c • WithLp.ofLp ψ :=
      (congrArg WithLp.ofLp hc).symm
    rw [h4, mulVec_smul, vecMulVec_mulVec, hψψ, MulOpposite.op_one, one_smul]
  have h3 : Pᴴ = P := by rw [conjTranspose_vecMulVec, star_star]
  calc _ = (kernelProjection A)ᴴ := (kernelProjection_isHermitian A).symm
    _ = _ := by rw [← h2, conjTranspose_mul, h3, (kernelProjection_isHermitian A).eq, h1]

/-- **A unique gapped ground state is stable under perturbations small in norm.** Let the ground
space of `H` be spanned by a unit vector, with a gap at least `δ`. If `‖V‖ ≤ η` and `2η < δ`, then
the ground space of `H + V` is spanned by a unit vector, with a gap at least `δ - 2η`. -/
theorem IsGapped.exists_isGapped_add {H V : Matrix n n ℂ} (hH : H.IsHermitian)
    (hV : V.IsHermitian) {E δ : ℝ} (h : IsGapped H E δ) {ψ : EuclideanSpace ℂ n} (hψ : ‖ψ‖ = 1)
    (hline : groundSpace H E = Submodule.span ℂ {ψ}) {η : ℝ} (hVη : ‖V‖ ≤ η) (hη : 2 * η < δ) :
    ∃ (E' : ℝ) (φ : EuclideanSpace ℂ n), ‖φ‖ = 1 ∧ IsGapped (H + V) E' (δ - 2 * η) ∧
      groundSpace (H + V) E' = Submodule.span ℂ {φ} := by
  set A := H - (E : ℂ) • (1 : Matrix n n ℂ) with hAdef
  have hA : A.IsHermitian := hH.sub (isHermitian_one.smul (Complex.conj_ofReal E))
  have hA0 : groundSpace A 0 = Submodule.span ℂ {ψ} := by
    rw [← hline, groundSpace_sub_smul_one_self]
  have hP := kernelProjection_eq_vecMulVec hA hψ hA0
  have hgap : (δ : ℂ) • (1 - kernelProjection A) ≤ A := by
    have hfin : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ A) := fun f ↦
      (finite_real_spectrum (A := A)).continuousOn f
    rw [Complex.coe_smul, kernelProjection, ← cfc_one ℝ A (ha := hA.isSelfAdjoint),
      ← cfc_sub _ _ A (hfin _) (hfin _), ← cfc_smul _ _ A (hfin _)]
    conv_rhs => rw [← cfc_id' ℝ A (ha := hA.isSelfAdjoint)]
    refine cfc_mono (fun t ht ↦ ?_) (hfin _) (hfin _)
    rw [hA.spectrum_real_eq_range_eigenvalues] at ht
    obtain ⟨i, rfl⟩ := ht
    rcases ((isGapped_iff_eigenvalues hA).mp h.sub_smul_one_self).2 i with h1 | h1
    · simp [h1]
    · by_cases h2 : hA.eigenvalues i = 0
      · simp [h2]
      · simpa [h2] using h1
  obtain ⟨E', hE', hdim⟩ := exists_isGapped_add_of_norm_le hA hV
    (isStarProjection_kernelProjection A) (by
      rw [hP, trace_vecMulVec, dotProduct_comm]
      have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ
      rw [hψ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
      simpa using this) (mul_kernelProjection_self hA) hgap hVη hη
  have hshift : H + V = A + V - ((-E : ℝ) : ℂ) • 1 := by
    rw [hAdef, Complex.ofReal_neg, neg_smul]; abel
  have hE'' := hE'.sub_smul_one (-E)
  rw [← hshift] at hE''
  have hdim' : Module.finrank ℂ (groundSpace (H + V) (E' - -E)) = 1 := by
    rw [hshift, groundSpace_sub_smul_one]; exact hdim
  obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE''.1
  have hφ1 : ‖(‖φ‖⁻¹ : ℂ) • φ‖ = 1 := norm_smul_inv_norm hφ0
  have hmem : (‖φ‖⁻¹ : ℂ) • φ ∈ groundSpace (H + V) (E' - -E) := Submodule.smul_mem _ _ hφ
  refine ⟨_, _, hφ1, hE'', le_antisymm (fun w hw ↦ ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem)⟩
  have hne : (⟨_, hmem⟩ : groundSpace (H + V) (E' - -E)) ≠ 0 := fun h0 ↦ by
    have h1 : (‖φ‖⁻¹ : ℂ) • φ = 0 := congrArg Subtype.val h0
    rw [h1, norm_zero] at hφ1
    exact zero_ne_one hφ1
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).mp hdim' ⟨w, hw⟩
  exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩

end Patch

universe uV uX uk

/-- **Stability of a unique gapped ground state.** Under the hypotheses of `exists_gap_stability`,
let the ground space of the frustration-free Hamiltonian be a line. For all perturbations on balls
with terms of norm at most `J f r`, `J ≤ J₀`, the ground space of the perturbed Hamiltonian is a
line and its gap is at least `γ / 4`. Michalakis and Zwolak, arXiv:1109.1588, Theorem
`thm:main_result`. The system need not be large: on the systems below the size in that theorem the
norm of the perturbation is at most a constant times `J`. -/
theorem exists_gap_stability_of_unique (R vR : ℕ) (b₀ Kg : ℝ) (kg m : ℕ) {γ g₀ : ℝ} (hγ : 0 < γ)
    (hg₀ : 0 < g₀) {Δ : ℕ → ℝ} (hΔ : HasRapidDecay Δ) {f : ℕ → ℝ} {Cf cf α : ℝ} (hcf : 0 < cf)
    (hα : 0 < α) (hα1 : α ≤ 1) (hf : HasStretchedDecay f Cf cf α) (hf0 : ∀ r, 0 ≤ f r) :
    ∃ J₀ : ℝ, 0 < J₀ ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), IsUniformlyLocal G Φ R vR b₀ Kg kg →
        (∀ i, (Φ.term i).PosSemidef) → Φ.zeroSpace ≠ ⊥ →
        (Φ.regionGroundProjection Finset.univ).trace = 1 →
        (γ : ℂ) • (1 - Φ.regionGroundProjection Finset.univ) ≤ Φ.hamiltonian →
        ∀ M : ℕ, (Fintype.card V : ℝ) ≤ Kg * ((M : ℝ) + 1) ^ kg → Φ.HasLocalTQO G Δ M →
        Φ.HasLocalGap G (fun r ↦ g₀ / ((r : ℝ) + 1) ^ m) M →
        ∀ (N : ℕ) (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))) (J : ℝ),
        0 ≤ J → J ≤ J₀ → (∀ k, (Ψ.term k).IsHermitian) → (∀ k, ‖Ψ.term k‖ ≤ J * f k.2) →
        ∃ E : ℝ, IsGapped (Φ.hamiltonian + Ψ.hamiltonian) E (γ / 4) ∧
          Module.finrank ℂ (groundSpace (Φ.hamiltonian + Ψ.hamiltonian) E) = 1 := by
  obtain ⟨J₀, hJ₀, ε, hε, M₁, h⟩ := exists_gap_stability.{uV, uX, uk} R vR b₀ Kg kg m hγ hg₀ hΔ
    hcf hα hα1 hf hf0
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp (hε.eventually_le_const (by linarith : 0 < γ / 4))
  set M₀ := max M₁ M₂
  have hfs : Summable f := .of_nonneg_of_le hf0 hf <| by
    simpa using (Real.summable_nat_pow_mul_exp_neg_mul_rpow 0 hcf hα).mul_left Cf
  -- on the systems of linear size less than `M₀` the perturbation is small in norm
  set B : ℝ := |Kg| * ((M₀ : ℝ) + 1) ^ kg * ∑' r, f r with hB
  have hf1 : 0 ≤ ∑' r, f r := tsum_nonneg hf0
  have hB0 : 0 ≤ B := by positivity
  refine ⟨min J₀ (γ / (8 * (B + 1))), lt_min hJ₀ (by positivity), ?_⟩
  intro V _ _ X _ _ ι _ T G Φ hΦ hΦp hΦ0 htr hΦγ M hV hTQO hLG N Ψ J hJ hJ1 hΨh hΨ
  have hΦh := Interaction.isHermitian_hamiltonian fun i ↦ (hΦp i).isHermitian
  have hΨH := Interaction.isHermitian_hamiltonian hΨh
  obtain hM | hM := le_or_gt M₀ M
  · obtain ⟨P, e, hP, hc, hPtr, h1, h2⟩ := h G Φ hΦ hΦp hΦ0 hΦγ M ((le_max_left _ _).trans hM) hV
      hTQO hLG N Ψ J hJ (hJ1.trans (min_le_left _ _)) hΨh hΨ
    obtain ⟨E, -, hE, hE1⟩ := exists_isGapped_of_patch (hΦh.add hΨH) hP hc (hPtr.trans htr)
      (h1.trans (hM₂ M ((le_max_right _ _).trans hM))) h2 (by linarith)
    exact ⟨E, by convert hE using 1; ring, hE1⟩
  have hcard : (Fintype.card V : ℝ) ≤ |Kg| * ((M₀ : ℝ) + 1) ^ kg :=
    hV.trans (by gcongr; exact le_abs_self Kg)
  have hΨn : ‖Ψ.hamiltonian‖ ≤ γ / 8 := by
    calc ‖Ψ.hamiltonian‖ ≤ ∑ k, ‖Ψ.term k‖ := norm_sum_le _ _
      _ ≤ ∑ k : V × Fin N, J * f k.2 := Finset.sum_le_sum fun k _ ↦ hΨ k
      _ = J * (Fintype.card V * ∑ r ∈ Finset.range N, f r) := by
        rw [Fintype.sum_prod_type]
        simp [← Finset.mul_sum, Finset.sum_range]
        ring
      _ ≤ J * B := by
        rw [hB]
        gcongr
        · exact Finset.sum_nonneg fun r _ ↦ hf0 r
        · exact hfs.sum_le_tsum _ fun r _ ↦ hf0 r
      _ ≤ γ / (8 * (B + 1)) * (B + 1) := by
        gcongr
        · exact hJ1.trans (min_le_right _ _)
        · linarith
      _ = γ / 8 := by field_simp
  have hHP : Φ.hamiltonian * Φ.regionGroundProjection Finset.univ = 0 := by
    simpa using Interaction.partialHamiltonian_mul_regionGroundProjection hΦp Finset.univ
  obtain ⟨E, hE, hE1⟩ := exists_isGapped_add_of_norm_le
    hΦh hΨH (Φ.isStarProjection_regionGroundProjection _) htr
    hHP hΦγ hΨn (by linarith)
  exact ⟨E, hE.mono (by linarith), hE1⟩

end ManyBody
