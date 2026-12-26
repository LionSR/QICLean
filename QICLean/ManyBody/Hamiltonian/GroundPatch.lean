/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.ManyBody.Hamiltonian.PatchClustering
public import QICLean.Spectral.Projection.KernelCompletion
public import QICLean.Spectral.Projection.GroundProjection
import QICLean.Algebra.Matrix.MatrixRankBaseChange
import QICLean.Analysis.Norm.ApproximateProjector
import QICLean.Analysis.Projection.MatrixStarProjection
import QICLean.ManyBody.Hamiltonian.SpectralFlow.GroundProjection
import QICLean.Spectral.Projection.KernelProjection

/-!
# Ground spaces of gapped Hamiltonians as low-energy patches

The projection onto the ground space of a gapped Hamiltonian is a low-energy patch of width zero.
Its trace is the degeneracy. For a unique ground state `Ω` it is `|Ω⟩⟨Ω|`.

## Main results

* `ManyBody.IsGapped.isLowEnergyPatch` — the ground projection is a low-energy patch.
* `ManyBody.trace_groundProjection` — its trace is the dimension of the ground space.
* `ManyBody.IsGapped.isLowEnergyPatch_vecMulVec` — the case of a unique ground state.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} {E δ : ℝ}

/-- **The ground projection is a low-energy patch.** The width is zero, because all states in the
ground space have the same energy. -/
theorem IsGapped.isLowEnergyPatch (hH : H.IsHermitian) (h : IsGapped H E δ) :
    IsLowEnergyPatch H (kernelProjection (H - (E : ℂ) • 1)) 0 δ := by
  have hS := isSpectralPatch_groundProjection hH h
  have henergy {a : ℝ} {v : n → ℂ} (hv : v ≠ 0) (hHv : H *ᵥ v = (a : ℂ) • v)
      (hPv : kernelProjection (H - (E : ℂ) • 1) *ᵥ v = v) : a = E := by
    have h1 := mem_groundSpace_iff_mulVec.mp ((groundProjection_mulVec_eq_self_iff hH).mp hPv)
    exact_mod_cast smul_left_injective ℂ hv (hHv.symm.trans h1)
  refine ⟨hS.isStarProjection, hS.commute, fun a b v u hv hu hHv hPv hHu hPu ↦ ?_,
    fun a b v u hv hu hHv hPv hHu hPu ↦ ?_⟩
  · rw [henergy hv hHv hPv, henergy hu hHu hPu, sub_self]
  · rw [henergy hv hHv hPv]
    refine (h.eq_or_le_of_mulVec_eq hu hHu).resolve_left fun hb ↦ hu ?_
    rw [← hPu, (groundProjection_mulVec_eq_self_iff hH).mpr
      (mem_groundSpace_iff_mulVec.mpr (by rw [hHu, hb]))]

/-- The trace of the ground projection is the degeneracy of the ground energy. -/
theorem trace_groundProjection (hH : H.IsHermitian) :
    (kernelProjection (H - (E : ℂ) • 1)).trace = Module.finrank ℂ (groundSpace H E) := by
  have hid := (isStarProjection_kernelProjection (H - (E : ℂ) • 1)).isIdempotentElem
  set K := kernelProjection (H - (E : ℂ) • 1)
  rw [trace_eq_rank_of_idempotent K hid, ← finrank_range_mulVecLin]
  congr 1
  refine LinearEquiv.finrank_eq ((WithLp.linearEquiv 2 ℂ (n → ℂ)).symm.ofSubmodules _ _ ?_)
  ext v
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨w, ⟨u, rfl⟩, rfl⟩
    refine (groundProjection_mulVec_eq_self_iff hH).mp ?_
    exact (mulVec_mulVec u _ _).trans (by rw [hid]; rfl)
  · exact fun hv ↦ ⟨WithLp.ofLp v, ⟨WithLp.ofLp v,
      (groundProjection_mulVec_eq_self_iff hH).mpr hv⟩, rfl⟩

/-- The orthogonal projection onto a one-dimensional eigenspace. -/
theorem kernelProjection_eq_vecMulVec_of_groundSpace_eq_span (hH : H.IsHermitian)
    {Ω : EuclideanSpace ℂ n} (hΩ : ‖Ω‖ = 1) (hline : groundSpace H E = Submodule.span ℂ {Ω}) :
    kernelProjection (H - (E : ℂ) • 1) = vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)) := by
  have hP := isStarProjection_kernelProjection (H - (E : ℂ) • 1)
  set K := kernelProjection (H - (E : ℂ) • 1)
  set P := vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)) with hPdef
  have hPs : IsStarProjection P := isStarProjection_vecMulVec_of_norm_eq_one hΩ
  have hKP : K * P = P := by
    rw [hPdef, mul_vecMulVec, (groundProjection_mulVec_eq_self_iff hH).mpr
      (hline ▸ Submodule.mem_span_singleton_self Ω)]
  have hPK : P * K = K := by
    refine Matrix.ext_of_mulVec_single fun i ↦ ?_
    rw [← mulVec_mulVec]
    have h2 : WithLp.toLp 2 (K *ᵥ Pi.single i 1) ∈ groundSpace H E :=
      (groundProjection_mulVec_eq_self_iff hH).mp
        (by rw [mulVec_mulVec, hP.isIdempotentElem])
    rw [hline] at h2
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h2
    have h3 : K *ᵥ Pi.single i 1 = a • WithLp.ofLp Ω := (congrArg WithLp.ofLp ha).symm
    have h4 : P *ᵥ WithLp.ofLp Ω = WithLp.ofLp Ω := by
      have h5 := toEuclideanLin_vecMulVec_star_self_apply Ω Ω
      rw [inner_self_eq_norm_sq_to_K, hΩ] at h5
      simpa using congrArg WithLp.ofLp h5
    rw [h3, mulVec_smul, h4]
  have h6 := congrArg star hKP
  rw [star_mul, hPs.isSelfAdjoint, hP.isSelfAdjoint] at h6
  exact hPK.symm.trans h6

/-- **A unique gapped ground state as a low-energy patch of rank one.** -/
theorem IsGapped.isLowEnergyPatch_vecMulVec (hH : H.IsHermitian) (h : IsGapped H E δ)
    {Ω : EuclideanSpace ℂ n} (hΩ : ‖Ω‖ = 1) (hline : groundSpace H E = Submodule.span ℂ {Ω}) :
    IsLowEnergyPatch H (vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) 0 δ := by
  rw [← kernelProjection_eq_vecMulVec_of_groundSpace_eq_span hH hΩ hline]
  exact h.isLowEnergyPatch hH

/-- Identify the projection at the infimum of the spectrum with the outer
product of the unique normalized ground vector. -/
theorem IsGapped.groundProjection_eq_vecMulVec (hH : H.IsHermitian)
    (h : IsGapped H E δ) (hδ : 0 ≤ δ)
    {Ω : EuclideanSpace ℂ n} (hΩ : ‖Ω‖ = 1) (hline : groundSpace H E = Submodule.span ℂ {Ω}) :
    groundProjection H = vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)) := by
  have he : IsLeast (spectrum ℝ H) E := by
    rw [hH.spectrum_real_eq_range_eigenvalues]
    constructor
    · have hEV : Module.End.HasEigenvalue (toEuclideanLin H) (E : ℂ) := h.1
      obtain ⟨i, hi⟩ := hH.hasEigenvalue_toEuclideanLin_iff.mp hEV
      exact ⟨i, Complex.ofReal_inj.mp hi.symm⟩
    · rintro _ ⟨i, rfl⟩
      rcases ((isGapped_iff_eigenvalues hH).mp h).2 i with hi | hi
      · exact hi.ge
      · exact (le_add_of_nonneg_right hδ).trans hi
  rw [groundProjection, he.csInf_eq, ← Complex.coe_smul]
  exact kernelProjection_eq_vecMulVec_of_groundSpace_eq_span hH hΩ hline

end ManyBody
