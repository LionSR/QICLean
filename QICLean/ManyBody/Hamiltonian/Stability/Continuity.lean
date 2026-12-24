/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.SpectralFlow.Defs
public import Mathlib.Analysis.Matrix.Order
import QICLean.Analysis.Order.WeylMonotonicity
import QICLean.Spectral.Projection.ContinuousSpectralProjection
import QICLean.Spectral.Projection.ProjectionBounds
import Mathlib.Analysis.Normed.Algebra.GelfandRadius

/-!
# The continuity argument for the stability of the gap

Along `H(s) = H₀ + s K` suppose that, as long as the ground space of `H₀` continues to a spectral
patch with separation `γ / 2`, a unitary carries `H(s)` to `H₀ + W + D + e` with `±W ≤ c H₀` and `D`
small. Then the energies on the patch are within `η` of `e` and the other energies are at least
`e + (1 - c) γ - η`, so that the separation is in fact larger than `γ / 2`, and the patch continues
to `s = 1`. The two sides of the gap are followed as consecutive ordered eigenvalues, which are
continuous in `s`; the gap can therefore not close before `s = 1`. No sites are involved.

## Main results

* `ManyBody.gap_of_unitary_transformation` — the energies of a Hermitian matrix that is
  unitarily equivalent to `H₀ + W + D + e`.
* `ManyBody.abs_eigenvalues₀_sub_le_of_unitary_transformation` — its ordered eigenvalues.
* `ManyBody.exists_gap_of_transformation` — the continuity argument.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Section `sec:theorem` and
  Proposition `prop:local_decomposition`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A continuous function on `[0, 1]` that starts above `δ`, and exceeds `δ` at every point up to
which it is at least `δ`, stays above `δ`. -/
private theorem lt_of_continuousOn_of_forall_lt {g : ℝ → ℝ} {δ : ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) (h0 : δ < g 0)
    (h : ∀ s₀ ∈ Set.Icc (0 : ℝ) 1, (∀ s ∈ Set.Icc (0 : ℝ) s₀, δ ≤ g s) → δ < g s₀) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, δ < g s := by
  by_contra! hcon
  obtain ⟨s₁, hs₁, hgs₁⟩ := hcon
  have hB : IsCompact (Set.Icc (0 : ℝ) 1 ∩ g ⁻¹' Set.Iic δ) :=
    isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      Set.inter_subset_left
  obtain ⟨t, ⟨ht, hgt⟩, hmin⟩ := hB.exists_isLeast ⟨s₁, hs₁, hgs₁⟩
  refine (h t ht fun s hs ↦ ?_).not_ge hgt
  by_contra! hlt
  have hs1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
  obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc' hs.1
    (hg.mono (Set.Icc_subset_Icc_right hs1.2)) ⟨hlt.le, h0.le⟩
  have h1 : t ≤ r := hmin ⟨⟨hr.1, hr.2.trans hs1.2⟩, hgr.le⟩
  have h2 : r = s := le_antisymm hr.2 (hs.2.trans h1)
  rw [h2] at hgr
  exact hlt.ne hgr

omit [DecidableEq n] in
/-- The quadratic form of `r Q` at `v` for an orthogonal projection `Q` fixing `v`, compared with an
eigenvalue: if `r Q ≤ M`, `Q v = v`, `M v = x v` and `v ≠ 0`, then `r ≤ x`. -/
private theorem le_of_smul_le_of_mulVec_eq {M Q : Matrix n n ℂ} {r x : ℝ}
    (h : (r : ℂ) • Q ≤ M) {v : n → ℂ} (hv0 : v ≠ 0) (hQ : Q *ᵥ v = v)
    (hv : M *ᵥ v = (x : ℂ) • v) : r ≤ x := by
  have h1 := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v
  rw [sub_mulVec, smul_mulVec, hQ, hv, ← sub_smul, dotProduct_smul, smul_eq_mul,
    ← Complex.ofReal_sub] at h1
  have h2 : 0 < star v ⬝ᵥ v := dotProduct_star_self_pos_iff.mpr hv0
  have h3 : (0 : ℂ) ≤ ((x - r : ℝ) : ℂ) := le_of_mul_le_mul_right (by simpa using h1) h2
  linarith [Complex.zero_le_real.mp h3]

omit [DecidableEq n] in
/-- An operator bounded on both sides by multiples of `H₀` annihilates the kernel of `H₀`. -/
private theorem mul_eq_zero_of_abs_le {H₀ P₀ W : Matrix n n ℂ} {c : ℝ} (hHP : H₀ * P₀ = 0)
    (h1 : -((c : ℂ) • H₀) ≤ W) (h2 : W ≤ (c : ℂ) • H₀) : W * P₀ = 0 := by
  classical
  refine Matrix.ext_of_mulVec_single fun j ↦ ?_
  rw [← mulVec_mulVec, zero_mulVec]
  set v := P₀ *ᵥ Pi.single j 1
  have hv : H₀ *ᵥ v = 0 := by rw [mulVec_mulVec, hHP, zero_mulVec]
  have h3 : (W + (c : ℂ) • H₀).PosSemidef := by simpa using Matrix.le_iff.mp h1
  have h4 : ((c : ℂ) • H₀ - W).PosSemidef := Matrix.le_iff.mp h2
  have h5 := h3.dotProduct_mulVec_nonneg v
  have h6 := h4.dotProduct_mulVec_nonneg v
  have h7 : (W + (c : ℂ) • H₀) *ᵥ v = W *ᵥ v := by
    rw [add_mulVec, smul_mulVec, hv, smul_zero, add_zero]
  rw [h7] at h5
  rw [sub_mulVec, smul_mulVec, hv, smul_zero, zero_sub, dotProduct_neg, neg_nonneg] at h6
  have h8 := h3.dotProduct_mulVec_zero_iff.mp (by rw [h7]; exact le_antisymm h6 h5)
  rwa [h7] at h8

/-- **The energies after the transformation.** Let `P₀` be the projection onto the kernel of `H₀`
and `H₀ ≥ γ (1 - P₀)`. If a unitary `U` carries the Hermitian matrix `H` to `H₀ + W + D + e` with
`±W ≤ c H₀`, `c ≤ 1`, and `‖D‖ ≤ η`, and `H` commutes with `P = U P₀ U†`, then the energies of `H`
on the range of `P` are within `η` of `e`, and those on its complement are at least
`e + (1 - c) γ - η`. Michalakis and Zwolak, arXiv:1109.1588, Section `sec:theorem`. -/
theorem gap_of_unitary_transformation {H₀ P₀ H U W D : Matrix n n ℂ} (hH₀ : H₀.IsHermitian)
    {γ : ℝ} (hP₀ : IsStarProjection P₀) (hHP : H₀ * P₀ = 0) (hgap : (γ : ℂ) • (1 - P₀) ≤ H₀)
    {c η e : ℝ} (hc : c ≤ 1) (hH : H.IsHermitian) (hU : U ∈ unitaryGroup n ℂ)
    (hcomm : Commute H (U * P₀ * Uᴴ)) (hHU : Uᴴ * H * U = H₀ + W + D + (e : ℂ) • 1)
    (hW1 : -((c : ℂ) • H₀) ≤ W) (hW2 : W ≤ (c : ℂ) • H₀) (hD : ‖D‖ ≤ η) :
    ‖(H - (e : ℂ) • 1) * (U * P₀ * Uᴴ)‖ ≤ η ∧
      ((e + ((1 - c) * γ - η) : ℝ) : ℂ) • (1 - U * P₀ * Uᴴ) ≤ H * (1 - U * P₀ * Uᴴ) := by
  have hUU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hUU' : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
  have hWP : W * P₀ = 0 := mul_eq_zero_of_abs_le hHP hW1 hW2
  have hP₀s : P₀ᴴ = P₀ := hP₀.isSelfAdjoint.star_eq
  have hP₀P₀ : P₀ * P₀ = P₀ := hP₀.isIdempotentElem.eq
  have hcs : ((c : ℂ) • H₀).IsHermitian := hH₀.smul (Complex.conj_ofReal c)
  have hWh : W.IsHermitian := by
    have h1 := (Matrix.le_iff.mp hW2).isHermitian
    simpa using hcs.sub h1
  have heh : ((e : ℂ) • (1 : Matrix n n ℂ)).IsHermitian :=
    isHermitian_one.smul (Complex.conj_ofReal e)
  set A := H₀ + W + D with hA
  have hAe : Uᴴ * H * U - (e : ℂ) • 1 = A := by rw [hHU, add_sub_cancel_right]
  have hAh : A.IsHermitian := by
    rw [← hAe]; exact (isHermitian_conjTranspose_mul_mul U hH).sub heh
  have hDh : D.IsHermitian := by
    have h1 : D = A - H₀ - W := by rw [hA]; abel
    rw [h1]; exact (hAh.sub hH₀).sub hWh
  have hHA : H - (e : ℂ) • 1 = U * A * Uᴴ := by
    rw [← hAe]
    calc H - (e : ℂ) • 1 = (U * Uᴴ) * H * (U * Uᴴ) - (e : ℂ) • (U * Uᴴ) := by
          rw [hUU', Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.one_mul]
  have hAP : A * P₀ = D * P₀ := by rw [hA, Matrix.add_mul, Matrix.add_mul, hHP, hWP]; simp
  -- `A` commutes with `P₀`
  have hAc : A * P₀ = P₀ * A := by
    have h1 : (H - (e : ℂ) • 1) * (U * P₀ * Uᴴ) = U * P₀ * Uᴴ * (H - (e : ℂ) • 1) :=
      hcomm.sub_left ((Commute.one_left _).smul_left _)
    rw [hHA] at h1
    have h2 : U * (A * P₀) * Uᴴ = U * (P₀ * A) * Uᴴ := by
      calc U * (A * P₀) * Uᴴ = U * A * (Uᴴ * U) * P₀ * Uᴴ := by
            rw [hUU]; simp only [Matrix.mul_assoc, Matrix.one_mul]
        _ = U * A * Uᴴ * (U * P₀ * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = U * P₀ * (Uᴴ * U) * A * Uᴴ := by rw [h1]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hUU]; simp only [Matrix.mul_assoc, Matrix.one_mul]
    have h3 (M : Matrix n n ℂ) : Uᴴ * (U * M * Uᴴ) * U = M := by
      calc _ = (Uᴴ * U) * M * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = M := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
    rw [← h3 (A * P₀), h2, h3]
  have hUn : ‖U‖ ≤ 1 := CStarRing.norm_le_one_of_mem_unitary hU
  have hUn' : ‖Uᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  refine ⟨?_, ?_⟩
  · have h1 : (H - (e : ℂ) • 1) * (U * P₀ * Uᴴ) = U * (D * P₀) * Uᴴ := by
      rw [hHA, ← hAP]
      calc U * A * Uᴴ * (U * P₀ * Uᴴ) = U * A * (Uᴴ * U) * P₀ * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hUU]; simp only [Matrix.mul_assoc, Matrix.one_mul]
    rw [h1]
    calc _ ≤ ‖U‖ * (‖D‖ * ‖P₀‖) * ‖Uᴴ‖ := (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))) (norm_nonneg _))
      _ ≤ 1 * (η * 1) * 1 := by
          have hη : 0 ≤ η := (norm_nonneg _).trans hD
          gcongr
          exact hP₀.norm_le
      _ = η := by ring
  · have hQ := hP₀.one_sub
    -- the bound on the complement before the transformation
    have h1 : (((1 - c) * γ - η : ℝ) : ℂ) • (1 - P₀) ≤ A * (1 - P₀) := by
      have h2 : (((1 - c) * γ : ℝ) : ℂ) • (1 - P₀) - (η : ℂ) • 1 ≤ A := by
        have h3 : (((1 - c) * γ : ℝ) : ℂ) • (1 - P₀) ≤ ((1 - c : ℝ) : ℂ) • H₀ := by
          rw [Matrix.le_iff, Complex.ofReal_mul, mul_smul, ← smul_sub]
          exact (Matrix.le_iff.mp hgap).smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hc))
        have h4 : ((1 - c : ℝ) : ℂ) • H₀ ≤ H₀ + W := by
          rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, sub_eq_add_neg]
          exact add_le_add_right hW1 _
        have h5 : -((η : ℂ) • (1 : Matrix n n ℂ)) ≤ D := by
          have h6 : -D ≤ (η : ℂ) • (1 - (0 : Matrix n n ℂ)) :=
            hDh.neg.le_smul_one_sub_of_mul_eq_zero (.zero _) (Matrix.mul_zero _)
              (by rwa [norm_neg])
          rw [sub_zero] at h6
          exact neg_le.mp h6
        rw [hA, sub_eq_add_neg]
        exact add_le_add (h3.trans h4) h5
      have h7 := hQ.isSelfAdjoint.conjugate_le_conjugate h2
      have h8 : (1 - P₀) * A * (1 - P₀) = A * (1 - P₀) := by
        have h9 : (1 - P₀) * A = A * (1 - P₀) := by
          rw [Matrix.sub_mul, Matrix.mul_sub, hAc, Matrix.one_mul, Matrix.mul_one]
        rw [h9, Matrix.mul_assoc, hQ.isIdempotentElem.eq]
      have h10 : (1 - P₀) * ((((1 - c) * γ : ℝ) : ℂ) • (1 - P₀) - (η : ℂ) • 1) * (1 - P₀) =
          (((1 - c) * γ - η : ℝ) : ℂ) • (1 - P₀) := by
        have h11 : (1 - P₀) * (1 - P₀) = 1 - P₀ := hQ.isIdempotentElem.eq
        generalize 1 - P₀ = Q at h11
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one, h11, h11, ← sub_smul, ← Complex.ofReal_sub]
      rwa [h8, h10] at h7
    have h2 : (1 : Matrix n n ℂ) - U * P₀ * Uᴴ = U * (1 - P₀) * Uᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU']
    have h3 : H * (1 - U * P₀ * Uᴴ) =
        U * (A * (1 - P₀)) * Uᴴ + (e : ℂ) • (U * (1 - P₀) * Uᴴ) := by
      have h4 : H = U * A * Uᴴ + (e : ℂ) • 1 := by rw [← hHA, sub_add_cancel]
      rw [h2, h4, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
      congr 1
      calc U * A * Uᴴ * (U * (1 - P₀) * Uᴴ) = U * A * (Uᴴ * U) * (1 - P₀) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hUU]; simp only [Matrix.mul_assoc, Matrix.one_mul]
    rw [h3, h2, Complex.ofReal_add, add_smul, add_comm]
    refine add_le_add_left ?_ _
    have h5 := star_right_conjugate_le_conjugate h1 U
    rwa [star_eq_conjTranspose, Matrix.mul_smul, Matrix.smul_mul] at h5

/-- **The ordered eigenvalues after the transformation.** If a unitary `U` carries the Hermitian
matrix `H` to `H₀ + W + D + e` with `±W ≤ c H₀`, `0 ≤ c ≤ 1`, and `‖D‖ ≤ η`, then the `i`-th
eigenvalue of `H` differs from `e + λᵢ(H₀)` by at most `c λᵢ(H₀) + η`. Bravyi, Hastings and
Michalakis, arXiv:1001.0344, Section `subs:rel`, bound the spectrum of a relatively bounded
perturbation. -/
theorem abs_eigenvalues₀_sub_le_of_unitary_transformation {H₀ H U W D : Matrix n n ℂ}
    (hH₀ : H₀.IsHermitian) (hH : H.IsHermitian) (hU : U ∈ unitaryGroup n ℂ) {c η e : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ 1) (hHU : Uᴴ * H * U = H₀ + W + D + (e : ℂ) • 1)
    (hW1 : -((c : ℂ) • H₀) ≤ W) (hW2 : W ≤ (c : ℂ) • H₀) (hD : ‖D‖ ≤ η)
    (i : Fin (Fintype.card n)) :
    |hH.eigenvalues₀ i - (e + hH₀.eigenvalues₀ i)| ≤ c * hH₀.eigenvalues₀ i + η := by
  have hWh : W.IsHermitian := by
    have h1 := (Matrix.le_iff.mp hW2).isHermitian
    simpa using (hH₀.smul (Complex.conj_ofReal c)).sub h1
  have hB : (H₀ + W).IsHermitian := hH₀.add hWh
  have h1 := (isHermitian_conjTranspose_mul_mul U hH).abs_eigenvalues₀_sub_le
    (hB.add ((IsSelfAdjoint.all e).algebraMap (Matrix n n ℂ)).isHermitian) i
  rw [hH.eigenvalues₀_conjTranspose_mul_mul hU, hB.eigenvalues₀_add_algebraMap] at h1
  have h2 : Uᴴ * H * U - (H₀ + W + algebraMap ℝ (Matrix n n ℂ) e) = D := by
    rw [hHU, IsScalarTower.algebraMap_apply ℝ ℂ (Matrix n n ℂ), Algebra.algebraMap_eq_smul_one]
    simp only [Complex.coe_algebraMap]; abel
  rw [h2] at h1
  have hu := hB.eigenvalues₀_mono (hH₀.smul (IsSelfAdjoint.all (1 + c))) (by
    rw [add_smul, one_smul, ← Complex.coe_smul]; exact add_le_add_right hW2 _) i
  have hl := (hH₀.smul (IsSelfAdjoint.all (1 - c))).eigenvalues₀_mono hB (by
    rw [sub_smul, one_smul, ← Complex.coe_smul, sub_eq_add_neg]
    exact add_le_add_right hW1 _) i
  rw [hH₀.eigenvalues₀_smul (by linarith)] at hu hl
  rw [abs_le] at h1 ⊢
  constructor <;> nlinarith

/-- The energies of `H₀` are `0`, on the range of `P₀`, and at least `γ`, on its complement. -/
private theorem eigenvalue_dichotomy {H₀ P₀ : Matrix n n ℂ} (hH₀ : H₀.IsHermitian) {γ : ℝ}
    (hγ : 0 < γ) (hP₀ : IsStarProjection P₀) (hHP : H₀ * P₀ = 0)
    (hgap : (γ : ℂ) • (1 - P₀) ≤ H₀) {x : ℝ} {v : n → ℂ} (hv0 : v ≠ 0)
    (hv : H₀ *ᵥ v = (x : ℂ) • v) : (x = 0 ∧ P₀ *ᵥ v = v) ∨ (γ ≤ x ∧ P₀ *ᵥ v = 0) := by
  have hPH : P₀ * H₀ = 0 := by
    simpa [conjTranspose_mul, hH₀.eq, show P₀ᴴ = P₀ from hP₀.isSelfAdjoint.star_eq] using
      congrArg conjTranspose hHP
  rcases eq_or_ne x 0 with rfl | hx
  · refine Or.inl ⟨rfl, ?_⟩
    set w := (1 - P₀) *ᵥ v with hw
    by_contra hne
    have hw0 : w ≠ 0 := by
      intro h0
      rw [hw, sub_mulVec, one_mulVec, sub_eq_zero] at h0
      exact hne h0.symm
    have hwQ : (1 - P₀) *ᵥ w = w := by
      rw [hw, mulVec_mulVec, hP₀.one_sub.isIdempotentElem.eq]
    have hwH : H₀ *ᵥ w = ((0 : ℝ) : ℂ) • w := by
      rw [hw, mulVec_mulVec, Matrix.mul_sub, hHP, Matrix.mul_one, sub_zero, hv]
      simp
    exact hγ.not_ge (le_of_smul_le_of_mulVec_eq hgap hw0 hwQ hwH)
  · have h1 : P₀ *ᵥ v = 0 := by
      have h2 : (x : ℂ) • (P₀ *ᵥ v) = 0 := by
        rw [← mulVec_smul, ← hv, mulVec_mulVec, hPH, zero_mulVec]
      exact (smul_eq_zero.mp h2).resolve_left (Complex.ofReal_ne_zero.mpr hx)
    refine Or.inr ⟨le_of_smul_le_of_mulVec_eq hgap hv0 ?_ hv, h1⟩
    rw [sub_mulVec, h1, one_mulVec, sub_zero]

/-- An antitone finite family with values `0` or at least `γ > 0`, both attained, has two
consecutive positions where it drops from at least `γ` to `0`. -/
private theorem exists_consecutive_drop {N : ℕ} {l : Fin N → ℝ} (hl : Antitone l) {γ : ℝ}
    (hγ : 0 < γ) (hd : ∀ i, l i = 0 ∨ γ ≤ l i) (h0 : ∃ i, l i = 0) (h1 : ∃ i, γ ≤ l i) :
    ∃ i₀ i₁ : Fin N, (i₁ : ℕ) = i₀ + 1 ∧ γ ≤ l i₀ ∧ l i₁ = 0 := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < N, l ⟨k, hk⟩ = 0 :=
    let ⟨i, hi⟩ := h0
    ⟨i, i.isLt, hi⟩
  obtain ⟨hk, hk0⟩ := Nat.find_spec hex
  obtain ⟨j, hj⟩ := h1
  have hjk : (j : ℕ) < Nat.find hex := by
    by_contra! hle
    have h2 := hl (show (⟨Nat.find hex, hk⟩ : Fin N) ≤ j from hle)
    linarith
  refine ⟨⟨Nat.find hex - 1, by omega⟩, ⟨Nat.find hex, hk⟩, by simp only; omega, ?_, hk0⟩
  refine (hd _).resolve_left fun h2 ↦ ?_
  exact Nat.find_min hex (m := Nat.find hex - 1) (by omega) ⟨by omega, h2⟩

omit [DecidableEq n] in
/-- A patch in the sense of the ordered eigenvalues is a spectral patch. -/
private theorem isSpectralPatch_of_dichotomy {H P : Matrix n n ℂ} {δ a₁ a₀ : ℝ}
    (hP : IsStarProjection P) (hc : Commute H P) (hδ : a₁ + δ ≤ a₀)
    (h : ∀ (x : ℝ) (v : n → ℂ), v ≠ 0 → H *ᵥ v = (x : ℂ) • v →
      (x ≤ a₁ ∧ P *ᵥ v = v) ∨ (a₀ ≤ x ∧ P *ᵥ v = 0)) : IsSpectralPatch H P δ := by
  refine ⟨hP, hc, fun a b v w hv0 hw0 hv hPv hw hPw ↦ ?_⟩
  have ha : a ≤ a₁ := by
    rcases h a v hv0 hv with h1 | h1
    · exact h1.1
    · exact absurd (hPv.symm.trans h1.2) hv0
  have hb : a₀ ≤ b := by
    rcases h b w hw0 hw with h1 | h1
    · exact absurd (h1.2.symm.trans hPw) hw0
    · exact h1.1
  rw [abs_sub_comm]
  exact le_trans (by linarith) (le_abs_self _)

/-- **The continuity argument.** Let `P₀` be the projection onto the kernel of `H₀ ≥ γ (1 - P₀)`.
Suppose that whenever `P₀` continues along `H(s) = H₀ + s K` to a continuous family of spectral
patches with separation `γ / 2` on `[0, s₀]`, a unitary `U` carries `P₀` to `P(s₀)` and `H(s₀)` to
`H₀ + W + D + e` with `±W ≤ c H₀` and `‖D‖ ≤ η`, where `c ≤ 1 / 3` and `η ≤ γ / 13`. Then `H₀ + K`
has a spectral projection `P` of the rank of `P₀` whose energies are within `η` of some `e`, and all
other energies are at least `e + γ / 2`; moreover, the `i`-th eigenvalue of `H₀ + K` differs from
`e + λᵢ(H₀)` by at most `c λᵢ(H₀) + η`. Michalakis and Zwolak, arXiv:1109.1588,
Section `sec:theorem`, with the transformation of Proposition `prop:local_decomposition` as the
hypothesis `h`. No sites are involved. -/
theorem exists_gap_of_transformation {n : Type*} [Fintype n] [DecidableEq n]
    {H₀ K P₀ : Matrix n n ℂ} (hH₀ : H₀.IsHermitian) (hK : K.IsHermitian) {γ : ℝ} (hγ : 0 < γ)
    (hP₀ : IsStarProjection P₀) (hHP : H₀ * P₀ = 0) (hgap : (γ : ℂ) • (1 - P₀) ≤ H₀) {c η : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ 1 / 3) (hη : η ≤ γ / 13)
    (h : ∀ s₀ ∈ Set.Icc (0 : ℝ) 1, ∀ P : ℝ → Matrix n n ℂ, ContinuousOn P (Set.Icc 0 s₀) →
      P 0 = P₀ → (∀ s ∈ Set.Icc (0 : ℝ) s₀, IsSpectralPatch (H₀ + (s : ℂ) • K) (P s) (γ / 2)) →
      ∃ U ∈ unitaryGroup n ℂ, ∃ (W D : Matrix n n ℂ) (e : ℝ), P s₀ = U * P₀ * Uᴴ ∧
        Uᴴ * (H₀ + (s₀ : ℂ) • K) * U = H₀ + W + D + (e : ℂ) • 1 ∧
        -((c : ℂ) • H₀) ≤ W ∧ W ≤ (c : ℂ) • H₀ ∧ ‖D‖ ≤ η) :
    ∃ (P : Matrix n n ℂ) (e : ℝ), IsStarProjection P ∧ Commute (H₀ + K) P ∧
      P.trace = P₀.trace ∧ ‖(H₀ + K - (e : ℂ) • 1) * P‖ ≤ η ∧
      ((e + γ / 2 : ℝ) : ℂ) • (1 - P) ≤ (H₀ + K) * (1 - P) ∧
      ∀ i, |(hH₀.add hK).eigenvalues₀ i - (e + hH₀.eigenvalues₀ i)| ≤
        c * hH₀.eigenvalues₀ i + η := by
  set H : ℝ → Matrix n n ℂ := fun s ↦ H₀ + (s : ℂ) • K with hHdef
  have hH (s : ℝ) : (H s).IsHermitian := hH₀.add (hK.smul (Complex.conj_ofReal s))
  have hHc : Continuous H := by fun_prop
  have hH0 : H 0 = H₀ := by simp [hHdef]
  -- the energy estimates at the end of a continuous family of patches
  have hstep : ∀ s₀ ∈ Set.Icc (0 : ℝ) 1, ∀ P : ℝ → Matrix n n ℂ, ContinuousOn P (Set.Icc 0 s₀) →
      P 0 = P₀ → (∀ s ∈ Set.Icc (0 : ℝ) s₀, IsSpectralPatch (H s) (P s) (γ / 2)) →
      ∃ e : ℝ, (P s₀).trace = P₀.trace ∧ ‖(H s₀ - (e : ℂ) • 1) * P s₀‖ ≤ η ∧
        ((e + ((1 - c) * γ - η) : ℝ) : ℂ) • (1 - P s₀) ≤ H s₀ * (1 - P s₀) ∧
        ∀ i, |(hH s₀).eigenvalues₀ i - (e + hH₀.eigenvalues₀ i)| ≤
          c * hH₀.eigenvalues₀ i + η := by
    intro s₀ hs₀ P hPc hP0 hP
    obtain ⟨U, hU, W, D, e, hPU, hHU, hW1, hW2, hD⟩ := h s₀ hs₀ P hPc hP0 hP
    have hcomm := (hP s₀ ⟨hs₀.1, le_rfl⟩).commute
    rw [hPU] at hcomm ⊢
    obtain ⟨h1, h2⟩ := gap_of_unitary_transformation hH₀ hP₀ hHP hgap (by linarith) (hH s₀) hU
      hcomm hHU hW1 hW2 hD
    refine ⟨e, ?_, h1, h2, abs_eigenvalues₀_sub_le_of_unitary_transformation hH₀ (hH s₀) hU hc0
      (by linarith) hHU hW1 hW2 hD⟩
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, show Uᴴ * U = 1 from mem_unitaryGroup_iff'.mp hU,
      Matrix.one_mul]
  have hnum : γ / 2 + 2 * η < (1 - c) * γ + 0 := by
    have h1 : c * γ ≤ 1 / 3 * γ := mul_le_mul_of_nonneg_right hc hγ.le
    linarith
  -- the family of patches on the whole interval
  obtain ⟨P, hPc, hP0, hP⟩ : ∃ P : ℝ → Matrix n n ℂ, ContinuousOn P (Set.Icc 0 1) ∧ P 0 = P₀ ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSpectralPatch (H s) (P s) (γ / 2) := by
    have hdich (i : Fin (Fintype.card n)) : hH₀.eigenvalues₀ i = 0 ∨ γ ≤ hH₀.eigenvalues₀ i := by
      obtain ⟨v, hv0, hv⟩ := hH₀.exists_mulVec_eq_eigenvalues₀_smul i
      exact (eigenvalue_dichotomy hH₀ hγ hP₀ hHP hgap hv0 hv).imp And.left And.left
    by_cases hlow : ∃ i, hH₀.eigenvalues₀ i = 0
    swap
    · -- no energy at zero: `P₀ = 0`
      have hP₀0 : P₀ = 0 := hH₀.ext_of_mulVec_eigenvector fun x v hv0 hv ↦ by
        obtain ⟨i, rfl⟩ := hH₀.exists_eigenvalues₀_eq_of_mulVec_eq_smul hv0 hv
        rcases eigenvalue_dichotomy hH₀ hγ hP₀ hHP hgap hv0 hv with h1 | h1
        · exact absurd ⟨i, h1.1⟩ hlow
        · rw [h1.2, zero_mulVec]
      refine ⟨fun _ ↦ P₀, continuousOn_const, rfl, fun s _ ↦ ⟨hP₀, ?_, ?_⟩⟩
      · rw [hP₀0]; exact Commute.zero_right _
      · intro a b v w hv0 _ _ hPv
        rw [hP₀0, zero_mulVec] at hPv
        exact absurd hPv.symm hv0
    by_cases hhigh : ∃ i, γ ≤ hH₀.eigenvalues₀ i
    swap
    · -- no energy above zero: `P₀ = 1`
      have hP₀1 : P₀ = 1 := hH₀.ext_of_mulVec_eigenvector fun x v hv0 hv ↦ by
        obtain ⟨i, rfl⟩ := hH₀.exists_eigenvalues₀_eq_of_mulVec_eq_smul hv0 hv
        rcases eigenvalue_dichotomy hH₀ hγ hP₀ hHP hgap hv0 hv with h1 | h1
        · rw [h1.2, one_mulVec]
        · exact absurd ⟨i, h1.1⟩ hhigh
      refine ⟨fun _ ↦ P₀, continuousOn_const, rfl, fun s _ ↦ ⟨hP₀, ?_, ?_⟩⟩
      · rw [hP₀1]; exact Commute.one_right _
      · intro a b v w _ hw0 _ _ _ hPw
        rw [hP₀1, one_mulVec] at hPw
        exact absurd hPw hw0
    obtain ⟨i₀, i₁, hi, hi₀, hi₁⟩ :=
      exists_consecutive_drop hH₀.eigenvalues₀_antitone hγ hdich hlow hhigh
    have hev0 (i : Fin (Fintype.card n)) : (hH 0).eigenvalues₀ i = hH₀.eigenvalues₀ i := by
      congr 1
    -- the patches from the ordered eigenvalues, as long as the gap is open
    have hpatch (s₀ : ℝ) (hs₀ : 0 ≤ s₀) (hg : ∀ s ∈ Set.Icc (0 : ℝ) s₀,
        γ / 2 ≤ (hH s).eigenvalues₀ i₀ - (hH s).eigenvalues₀ i₁) :
        ∃ P : ℝ → Matrix n n ℂ, ContinuousOn P (Set.Icc 0 s₀) ∧ P 0 = P₀ ∧
          ∀ s ∈ Set.Icc (0 : ℝ) s₀, IsSpectralPatch (H s) (P s) (γ / 2) ∧
            ∀ (x : ℝ) (v : n → ℂ), v ≠ 0 → H s *ᵥ v = (x : ℂ) • v →
              (x ≤ (hH s).eigenvalues₀ i₁ ∧ P s *ᵥ v = v) ∨
                ((hH s).eigenvalues₀ i₀ ≤ x ∧ P s *ᵥ v = 0) := by
      obtain ⟨P, hPc, hP⟩ := exists_continuousOn_spectralProjection_of_gap hH
        hHc.continuousOn hi (half_pos hγ) (I := Set.Icc 0 s₀) fun s hs ↦ by linarith [hg s hs]
      refine ⟨P, hPc, ?_, fun s hs ↦ ⟨isSpectralPatch_of_dichotomy (hP s hs).1 (hP s hs).2.1
        (by linarith [hg s hs]) (hP s hs).2.2, (hP s hs).2.2⟩⟩
      refine hH₀.ext_of_mulVec_eigenvector fun x v hv0 hv ↦ ?_
      have h1 := (hP 0 ⟨le_rfl, hs₀⟩).2.2 x v hv0 (by rw [hH0]; exact hv)
      rw [hev0, hev0, hi₁] at h1
      rcases h1 with h1 | h1 <;>
        rcases eigenvalue_dichotomy hH₀ hγ hP₀ hHP hgap hv0 hv with h2 | h2
      · rw [h1.2, h2.2]
      · linarith [h1.1, h2.1]
      · linarith [h1.1, h2.1]
      · rw [h1.2, h2.2]
    have hopen : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        γ / 2 < (hH s).eigenvalues₀ i₀ - (hH s).eigenvalues₀ i₁ := by
      refine lt_of_continuousOn_of_forall_lt
        ((IsHermitian.continuousOn_eigenvalues₀ hH hHc.continuousOn i₀).sub
          (IsHermitian.continuousOn_eigenvalues₀ hH hHc.continuousOn i₁)) ?_ fun s₀ hs₀ hg ↦ ?_
      · rw [hev0, hev0, hi₁]; linarith
      obtain ⟨P, hPc, hP0, hP⟩ := hpatch s₀ hs₀.1 hg
      obtain ⟨e, -, h1, h2, -⟩ := hstep s₀ hs₀ P hPc hP0 fun s hs ↦ (hP s hs).1
      have hs₀' : s₀ ∈ Set.Icc 0 s₀ := ⟨hs₀.1, le_rfl⟩
      have hgs := hg s₀ hs₀'
      -- the energy below the gap
      obtain ⟨v, hv0, hv⟩ := (hH s₀).exists_mulVec_eq_eigenvalues₀_smul i₁
      have hPv : P s₀ *ᵥ v = v := by
        rcases (hP s₀ hs₀').2 _ v hv0 hv with h3 | h3
        · exact h3.2
        · linarith [h3.1]
      have hlowE : (hH s₀).eigenvalues₀ i₁ ≤ e + η := by
        have h3 : ((H s₀ - (e : ℂ) • 1) * P s₀) *ᵥ v =
            (((hH s₀).eigenvalues₀ i₁ - e : ℝ) : ℂ) • v := by
          rw [← mulVec_mulVec, hPv, sub_mulVec, hv, smul_mulVec, one_mulVec, ← sub_smul,
            ← Complex.ofReal_sub]
        have h4 := l2_opNorm_mulVec ((H s₀ - (e : ℂ) • 1) * P s₀) (WithLp.toLp 2 v)
        have h5 : 0 < ‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖ :=
          norm_pos_iff.mpr fun h6 ↦ hv0 (by simpa using h6)
        rw [WithLp.ofLp_toLp, h3] at h4
        change ‖WithLp.toLp 2 ((((hH s₀).eigenvalues₀ i₁ - e : ℝ) : ℂ) • v)‖ ≤ _ at h4
        rw [WithLp.toLp_smul, norm_smul, Complex.norm_real] at h4
        have h6 := (le_of_mul_le_mul_right h4 h5).trans h1
        linarith [le_abs_self ((hH s₀).eigenvalues₀ i₁ - e), h6,
          Real.norm_eq_abs ((hH s₀).eigenvalues₀ i₁ - e)]
      -- the energy above the gap
      obtain ⟨w, hw0, hw⟩ := (hH s₀).exists_mulVec_eq_eigenvalues₀_smul i₀
      have hPw : P s₀ *ᵥ w = 0 := by
        rcases (hP s₀ hs₀').2 _ w hw0 hw with h3 | h3
        · linarith [h3.1]
        · exact h3.2
      have hQw : (1 - P s₀) *ᵥ w = w := by rw [sub_mulVec, hPw, one_mulVec, sub_zero]
      have hhighE := le_of_smul_le_of_mulVec_eq h2 hw0 hQw
        (by rw [← mulVec_mulVec, hQw]; exact hw)
      linarith
    obtain ⟨P, hPc, hP0, hP⟩ := hpatch 1 zero_le_one fun s hs ↦ (hopen s hs).le
    exact ⟨P, hPc, hP0, fun s hs ↦ (hP s hs).1⟩
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hH1 : H 1 = H₀ + K := by simp [hHdef]
  obtain ⟨e, htr, h1, h2, h3⟩ := hstep 1 h11 P hPc hP0 hP
  have hp := hP 1 h11
  rw [hH1] at h1 h2 hp
  have hη0 : 0 ≤ η := (norm_nonneg _).trans h1
  have h4 {M : Matrix n n ℂ} (hM : M.IsHermitian) (hMH : M = H₀ + K) :
      hM.eigenvalues₀ = (hH₀.add hK).eigenvalues₀ := by subst hMH; rfl
  rw [h4 (hH 1) hH1] at h3
  refine ⟨P 1, e, hp.isStarProjection, hp.commute, htr, h1, le_trans ?_ h2, h3⟩
  rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
  have hQ : (1 - P 1).PosSemidef := by
    have h3 := posSemidef_conjTranspose_mul_self (1 - P 1)
    rwa [show (1 - P 1)ᴴ = 1 - P 1 from hp.isStarProjection.one_sub.isSelfAdjoint.star_eq,
      hp.isStarProjection.one_sub.isIdempotentElem.eq] at h3
  exact hQ.smul (Complex.zero_le_real.mpr (by linarith))

end ManyBody
