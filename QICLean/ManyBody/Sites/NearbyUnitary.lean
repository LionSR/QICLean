/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Support
public import QICLean.Analysis.Norm.MatrixL2Contraction
import QICLean.Analysis.TraceInequality.PowersStormer
import QICLean.ManyBody.Sites.CutMatrix

/-!
# Vectors with nearby states on a region

If two vectors of a many-body system give nearly the same expectations to every operator supported
on a region `D`, then a unitary supported outside `D` maps one vector close to the other. This is
Uhlmann's theorem for the purifications of two states of `D` by the sites outside `D`, combined
with the Powers–Størmer inequality.

## Main results

* `ManyBody.exists_supported_unitary_norm_sub_sq_le`: nearby states on a region.

## References

* A. Uhlmann, *The "transition probability" in the state space of a ∗-algebra*,
  Rep. Math. Phys. 9 (1976).
* R. T. Powers and E. Størmer, *Free states of the canonical anticommutation relations*,
  Commun. Math. Phys. 16 (1970), Lemma 4.1.
-/

@[expose] public section

open Matrix
open scoped Kronecker InnerProductSpace Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {D : Finset V}

/-- An operator that is `1 ⊗ R` in the coordinates of the cut along `D` is supported outside
`D`. -/
theorem reindex_one_kronecker_mem_supportedOperators
    (R : Matrix (ComplConfig X D) (ComplConfig X D) ℂ) :
    reindex (cutEquiv X D).symm (cutEquiv X D).symm
      ((1 : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) ⊗ₖ R) ∈ supportedOperators X Dᶜ := by
  rw [mem_supportedOperators_iff]
  refine ⟨fun σ τ ⟨v, hv, hne⟩ ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  · have h : (cutEquiv X D σ).1 ≠ (cutEquiv X D τ).1 := fun h ↦
      hne (cutEquiv_fst_eq_iff.mp h v (by simpa using hv))
    change (1 : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) (cutEquiv X D σ).1
      (cutEquiv X D τ).1 * R (cutEquiv X D σ).2 (cutEquiv X D τ).2 = 0
    rw [Matrix.one_apply_ne h, zero_mul]
  · have e1 : (cutEquiv X D σ).1 = (cutEquiv X D τ).1 :=
      cutEquiv_fst_eq_iff.mpr fun v hv ↦ h3 v (by simpa using hv)
    have e2 : (cutEquiv X D σ').1 = (cutEquiv X D τ').1 :=
      cutEquiv_fst_eq_iff.mpr fun v hv ↦ h4 v (by simpa using hv)
    have e3 : (cutEquiv X D σ).2 = (cutEquiv X D σ').2 :=
      cutEquiv_snd_eq_iff.mpr fun v hv ↦ h1 v (by simpa using hv)
    have e4 : (cutEquiv X D τ).2 = (cutEquiv X D τ').2 :=
      cutEquiv_snd_eq_iff.mpr fun v hv ↦ h2 v (by simpa using hv)
    change (1 : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) (cutEquiv X D σ).1
        (cutEquiv X D τ).1 * R (cutEquiv X D σ).2 (cutEquiv X D τ).2 =
      (1 : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) (cutEquiv X D σ').1
        (cutEquiv X D τ').1 * R (cutEquiv X D σ').2 (cutEquiv X D τ').2
    rw [e1, e2, e3, e4, Matrix.one_apply_eq, Matrix.one_apply_eq]

/-- **Vectors with nearby states on a region are related by a unitary outside the region.** If the
expectations in `ψ` and in `φ` of every contraction supported on `D` differ by at most `ε`, then a
unitary `U` supported outside `D` satisfies `‖U ψ - φ‖² ≤ ε`. -/
theorem exists_supported_unitary_norm_sub_sq_le {ψ φ : EuclideanSpace ℂ (Config X)} {ε : ℝ}
    (h : ∀ Z ∈ supportedOperators X D, ‖Z‖ ≤ 1 →
      ‖⟪ψ, toEuclideanLin Z ψ⟫_ℂ - ⟪φ, toEuclideanLin Z φ⟫_ℂ‖ ≤ ε) :
    ∃ U ∈ unitaryGroup (Config X) ℂ, U ∈ supportedOperators X Dᶜ ∧
      ‖toEuclideanLin U ψ - φ‖ ^ 2 ≤ ε := by
  obtain ⟨V, hV, hVε⟩ := exists_mem_unitaryGroup_trace_mul_sub_le (cutMatrix D ψ) (cutMatrix D φ)
    (ε := ε) fun Z hZ ↦ by
      have h1 := h (place D Z) (place_mem_supportedOperators _) ((norm_place_le _).trans hZ)
      rwa [inner_place, inner_place, regionState_eq_cutMatrix_mul_conjTranspose,
        regionState_eq_cutMatrix_mul_conjTranspose, trace_mul_comm _ Z, trace_mul_comm _ Z] at h1
  set U : Matrix (Config X) (Config X) ℂ := reindex (cutEquiv X D).symm (cutEquiv X D).symm
    ((1 : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) ⊗ₖ Vᵀ) with hU
  have hVV : V * Vᴴ = 1 := mem_unitaryGroup_iff.mp hV
  refine ⟨U, ?_, reindex_one_kronecker_mem_supportedOperators _, ?_⟩
  · have hV' : (Vᵀ)ᴴ * Vᵀ = 1 := by
      have : (Vᵀ)ᴴ = (Vᴴ)ᵀ := rfl
      rw [this, ← transpose_mul, hVV, transpose_one]
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, hU, conjTranspose_reindex,
      reindex_apply, reindex_apply, submatrix_mul_equiv, conjTranspose_kronecker,
      ← mul_kronecker_mul, conjTranspose_one, hV']
    simp
  · have hcut : cutMatrix D (WithLp.ofLp (toEuclideanLin U ψ - φ)) =
        cutMatrix D ψ * V - cutMatrix D φ := by
      have h1 : cutMatrix D (U *ᵥ (WithLp.ofLp ψ)) = cutMatrix D ψ * V := by
        rw [cutMatrix_mulVec_of_cutOperator_eq_kronecker (L := 1) (R := Vᵀ) (by ext; simp [hU]),
          Matrix.one_mul, transpose_transpose]
      rw [← h1]
      rfl
    have h2 := trace_regionState D (toEuclideanLin U ψ - φ)
    rw [regionState_eq_cutMatrix_mul_conjTranspose, hcut, trace_mul_comm] at h2
    rw [h2, Complex.ofReal_re] at hVε
    exact hVε

end ManyBody
