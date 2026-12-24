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
import QICLean.ManyBody.Hamiltonian.Stability.GapStability

/-!
# Stability of a unique gapped ground state

If the frustration-free Hamiltonian of the stability theorem has a nondegenerate ground state, the
patch of the spectrum that the theorem provides is one eigenvalue. So the perturbed Hamiltonian has
a nondegenerate ground state and a gap at least `γ / 4` on every system that is large enough.

## Main results

* `ManyBody.exists_isGapped_of_patch`: a patch with one state is a ground state.
* `ManyBody.exists_gap_stability_of_unique`: stability of a unique gapped ground state.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Theorem `thm:main_result`.
* Cirac, Michalakis, Pérez-García and Schuch, arXiv:1306.4003, Theorem `thm:ltqo-stable`.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology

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
    rw [WithLp.ofLp_toLp, h3, WithLp.toLp_smul, norm_smul, Complex.norm_real,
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

end Patch

universe uV uX uk

/-- **Stability of a unique gapped ground state.** Under the hypotheses of `exists_gap_stability`,
let the ground space of the frustration-free Hamiltonian be a line. For all perturbations on balls
with terms of norm at most `J f r`, `J ≤ J₀`, on all systems of linear size at least `M₀`, the
ground space of the perturbed Hamiltonian is a line and its gap is at least `γ / 4`. Michalakis and
Zwolak, arXiv:1109.1588, Theorem `thm:main_result`. -/
theorem exists_gap_stability_of_unique (R vR : ℕ) (b₀ Kg : ℝ) (kg m : ℕ) {γ g₀ : ℝ} (hγ : 0 < γ)
    (hg₀ : 0 < g₀) {Δ : ℕ → ℝ} (hΔ : HasRapidDecay Δ) {f : ℕ → ℝ} {Cf cf α : ℝ} (hcf : 0 < cf)
    (hα : 0 < α) (hα1 : α ≤ 1) (hf : HasStretchedDecay f Cf cf α) (hf0 : ∀ r, 0 ≤ f r) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∃ M₀ : ℕ,
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), IsUniformlyLocal G Φ R vR b₀ Kg kg →
        (∀ i, (Φ.term i).PosSemidef) → Φ.zeroSpace ≠ ⊥ →
        (Φ.regionGroundProjection Finset.univ).trace = 1 →
        (γ : ℂ) • (1 - Φ.regionGroundProjection Finset.univ) ≤ Φ.hamiltonian →
        ∀ M ≥ M₀, (Fintype.card V : ℝ) ≤ Kg * ((M : ℝ) + 1) ^ kg → Φ.HasLocalTQO G Δ M →
        Φ.HasLocalGap G (fun r ↦ g₀ / ((r : ℝ) + 1) ^ m) M →
        ∀ (N : ℕ) (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))) (J : ℝ),
        0 ≤ J → J ≤ J₀ → (∀ k, (Ψ.term k).IsHermitian) → (∀ k, ‖Ψ.term k‖ ≤ J * f k.2) →
        ∃ E : ℝ, IsGapped (Φ.hamiltonian + Ψ.hamiltonian) E (γ / 4) ∧
          Module.finrank ℂ (groundSpace (Φ.hamiltonian + Ψ.hamiltonian) E) = 1 := by
  obtain ⟨J₀, hJ₀, ε, hε, M₀, h⟩ := exists_gap_stability.{uV, uX, uk} R vR b₀ Kg kg m hγ hg₀ hΔ
    hcf hα hα1 hf hf0
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (hε.eventually_le_const (by linarith : 0 < γ / 4))
  refine ⟨J₀, hJ₀, max M₀ M₁, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ hΦ hΦp hΦ0 htr hΦγ M hM hV hTQO hLG N Ψ J hJ hJ1 hΨh hΨ
  obtain ⟨P, e, hP, hc, hPtr, h1, h2⟩ := h G Φ hΦ hΦp hΦ0 hΦγ M ((le_max_left _ _).trans hM) hV
    hTQO hLG N Ψ J hJ hJ1 hΨh hΨ
  obtain ⟨E, -, hE, hE1⟩ := exists_isGapped_of_patch
    ((Interaction.isHermitian_hamiltonian fun i ↦ (hΦp i).isHermitian).add
      (Interaction.isHermitian_hamiltonian hΨh)) hP hc (hPtr.trans htr)
    (h1.trans (hM₁ M ((le_max_right _ _).trans hM))) h2 (by linarith)
  exact ⟨E, by convert hE using 1; ring, hE1⟩

end ManyBody
