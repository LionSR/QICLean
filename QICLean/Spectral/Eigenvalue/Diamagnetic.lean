/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues

/-!
# The diamagnetic inequality for the least eigenvalue

Let `H₀` be a Hermitian matrix whose off-diagonal entries are real and nonpositive, and let `H`
be a Hermitian matrix with the same diagonal and `|H i j| ≤ |H₀ i j|` for every pair of
indices. Then the least eigenvalue of `H` is at least that of `H₀`. In the basis of the index
type, `H₀` is the Hamiltonian without a magnetic field and `H` the Hamiltonian with the phases
of a field on its hopping amplitudes; the field can only raise the ground energy.

The proof compares energies: for every vector `v`, the energy of `v` under `H` is at least the
energy of the vector of moduli `|v|` under `H₀`, term by term.

This is used for the quantum rotor networks of arXiv:2609.18969, whose lines 177 and 195--197
state, from exact diagonalization only, that a loop flux never lowers the ground energy.

## Main results

* `Matrix.re_star_dotProduct_mulVec_abs_le` — the energy of `|v|` under `H₀` is at most the
  energy of `v` under `H`.
* `Matrix.minEigenvalue_le_minEigenvalue_of_norm_le` — the least eigenvalue of `H₀` is at most
  that of `H`.
* `Matrix.exists_phase_of_minEigenvalue_eq` — if `H₀` is irreducible and the least eigenvalues
  agree, `H` is the conjugate of `H₀` by a diagonal matrix of phases.
* `Matrix.minEigenvalue_eq_of_phase` — conversely, such a conjugation preserves the least
  eigenvalue.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The vector of moduli of a complex vector, as a complex vector. -/
noncomputable def absVec (v : n → ℂ) : n → ℂ := fun i ↦ (‖v i‖ : ℂ)

omit [Fintype n] [DecidableEq n] in
@[simp]
theorem absVec_apply (v : n → ℂ) (i : n) : absVec v i = (‖v i‖ : ℂ) := rfl

omit [Fintype n] [DecidableEq n] in
/-- A complex number `z ≤ 0` has real part `-‖z‖`. -/
theorem re_eq_neg_norm_of_nonpos {z : ℂ} (hz : z ≤ 0) : z.re = -‖z‖ := by
  obtain ⟨hre, him⟩ := Complex.le_def.mp hz
  simp only [Complex.zero_re, Complex.zero_im] at hre him
  have : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hre]
  simp

omit [Fintype n] [DecidableEq n] in
/-- Term-by-term comparison of the energies of `|v|` under `H₀` and of `v` under `H`. -/
theorem re_star_mul_mul_abs_le {H₀ H : Matrix n n ℂ} (h₀ : H₀.IsHermitian)
    (hdiag : ∀ i, H i i = H₀ i i) (hoff : ∀ i j, i ≠ j → H₀ i j ≤ 0)
    (hnorm : ∀ i j, ‖H i j‖ ≤ ‖H₀ i j‖) (v : n → ℂ) (i j : n) :
    (star (absVec v i) * (H₀ i j * absVec v j)).re ≤ (star (v i) * (H i j * v j)).re := by
  by_cases hij : i = j
  · subst hij
    rw [hdiag]
    have him : (H₀ i i).im = 0 := by
      have h := congrArg Complex.im (h₀.apply i i)
      simp only [Complex.star_def, Complex.conj_im] at h
      linarith
    have hsq := Complex.sq_norm (v i)
    rw [Complex.normSq_apply] at hsq
    simp only [absVec_apply, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, him]
    apply le_of_eq
    linear_combination (H₀ i i).re * hsq
  · have hl : (star (absVec v i) * (H₀ i j * absVec v j)).re = -(‖v i‖ * ‖H₀ i j‖ * ‖v j‖) := by
      have : star (absVec v i) * (H₀ i j * absVec v j) =
          ((‖v i‖ * ‖v j‖ : ℝ) : ℂ) * H₀ i j := by
        simp only [absVec_apply, Complex.star_def, Complex.conj_ofReal]
        push_cast; ring
      rw [this, Complex.re_ofReal_mul, re_eq_neg_norm_of_nonpos (hoff i j hij)]
      ring
    rw [hl]
    have hr : -‖star (v i) * (H i j * v j)‖ ≤ (star (v i) * (H i j * v j)).re := by
      have := Complex.abs_re_le_norm (star (v i) * (H i j * v j))
      linarith [neg_abs_le (star (v i) * (H i j * v j)).re]
    refine le_trans ?_ hr
    rw [norm_mul, norm_mul, norm_star, neg_le_neg_iff, mul_assoc]
    gcongr
    exact hnorm i j

omit [DecidableEq n] in
/-- **Energy comparison.** The energy of the vector of moduli `|v|` under `H₀` is at most the
energy of `v` under `H`, when `H` has the diagonal of `H₀`, the off-diagonal entries of `H₀`
are nonpositive and `|H i j| ≤ |H₀ i j|`. -/
theorem re_star_dotProduct_mulVec_abs_le {H₀ H : Matrix n n ℂ} (h₀ : H₀.IsHermitian)
    (hdiag : ∀ i, H i i = H₀ i i) (hoff : ∀ i j, i ≠ j → H₀ i j ≤ 0)
    (hnorm : ∀ i j, ‖H i j‖ ≤ ‖H₀ i j‖) (v : n → ℂ) :
    (star (absVec v) ⬝ᵥ (H₀ *ᵥ absVec v)).re ≤ (star v ⬝ᵥ (H *ᵥ v)).re := by
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    re_star_mul_mul_abs_le h₀ hdiag hoff hnorm v i j

omit [DecidableEq n] in
/-- The vector of moduli has the same squared norm. -/
theorem star_absVec_dotProduct_absVec (v : n → ℂ) :
    star (absVec v) ⬝ᵥ absVec v = star v ⬝ᵥ v := by
  simp only [dotProduct, Pi.star_apply, absVec_apply, Complex.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  push_cast; ring

/-- The energy of a vector under a Hermitian matrix is at least the least eigenvalue times its
squared norm. -/
theorem minEigenvalue_mul_le_re_star_dotProduct_mulVec [Nonempty n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (v : n → ℂ) :
    minEigenvalue hH * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (H *ᵥ v)).re := by
  have h := (sub_minEigenvalue_smul_one_posSemidef hH).dotProduct_mulVec_nonneg v
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul] at h
  have h' := (Complex.le_def.mp h).1
  simp only [Complex.zero_re, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at h'
  linarith

/-- **Diamagnetic inequality.** If `H₀` is Hermitian with nonpositive off-diagonal entries and
`H` is Hermitian with the diagonal of `H₀` and `|H i j| ≤ |H₀ i j|`, then the least eigenvalue
of `H₀` is at most that of `H`.

For the rotor networks of arXiv:2609.18969, lines 72--75, `H₀` is the charge-basis Hamiltonian
without loop flux and `H` the one with link phases; this is the inequality `Δ₀ ≥ 0` behind lines
177 and 195--197 of that source, which states it from exact diagonalization only. -/
theorem minEigenvalue_le_minEigenvalue_of_norm_le [Nonempty n] {H₀ H : Matrix n n ℂ}
    (h₀ : H₀.IsHermitian) (h : H.IsHermitian) (hdiag : ∀ i, H i i = H₀ i i)
    (hoff : ∀ i j, i ≠ j → H₀ i j ≤ 0) (hnorm : ∀ i j, ‖H i j‖ ≤ ‖H₀ i j‖) :
    minEigenvalue h₀ ≤ minEigenvalue h := by
  obtain ⟨i, hi⟩ := minEigenvalue_achieved h
  set u : n → ℂ := ⇑(h.eigenvectorBasis i)
  have hu : H *ᵥ u = (minEigenvalue h : ℂ) • u := by
    rw [h.mulVec_eigenvectorBasis, hi]
    simp [u, Complex.coe_smul]
  have hn : star u ⬝ᵥ u = 1 := by
    have h1 := h.eigenvectorBasis.inner_eq_one i
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    simpa [dotProduct_comm] using h1
  have henergy : (star u ⬝ᵥ (H *ᵥ u)).re = minEigenvalue h := by
    rw [hu, dotProduct_smul, hn]; simp
  have h1 := minEigenvalue_mul_le_re_star_dotProduct_mulVec h₀ (absVec u)
  rw [star_absVec_dotProduct_absVec, hn, Complex.one_re, mul_one] at h1
  linarith [re_star_dotProduct_mulVec_abs_le h₀ hdiag hoff hnorm u]

omit [Fintype n] [DecidableEq n] in
/-- A complex number with real part `-r` and modulus at most `r` equals `-r`. -/
theorem eq_neg_of_re_eq_neg_of_norm_le {z : ℂ} {r : ℝ} (hre : z.re = -r) (hn : ‖z‖ ≤ r) :
    z = -(r : ℂ) := by
  have hsq := Complex.sq_norm z
  rw [Complex.normSq_apply] at hsq
  have hr : 0 ≤ r := le_trans (norm_nonneg _) hn
  have h2 : ‖z‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have him : z.im = 0 := by nlinarith [sq_nonneg z.im]
  apply Complex.ext <;> simp [hre, him]

omit [Fintype n] [DecidableEq n] in
/-- A complex number `z ≤ 0` is `-‖z‖`. -/
theorem eq_neg_norm_of_nonpos {z : ℂ} (hz : z ≤ 0) : z = -(‖z‖ : ℂ) :=
  eq_neg_of_re_eq_neg_of_norm_le (re_eq_neg_norm_of_nonpos hz) le_rfl

/-- **Equality in the diamagnetic inequality.** Under the hypotheses of
`minEigenvalue_le_minEigenvalue_of_norm_le`, suppose that `H₀` is irreducible, in the sense that
every nonempty proper set of indices has a nonzero entry `H₀ i j` leaving it. If the least
eigenvalues of `H` and `H₀` agree, then `H = D H₀ D⁻¹` for a diagonal matrix `D` of phases:
`H i j = d i * H₀ i j * conj (d j)` with `|d i| = 1`.

The phases are those of a ground vector of `H`, whose entries are all nonzero. For the rotor
networks of arXiv:2609.18969 this is the step from `Δ₀ = 0` to a sign-free basis rotation,
lines 138--150 of that source. -/
theorem exists_phase_of_minEigenvalue_eq [Nonempty n] {H₀ H : Matrix n n ℂ}
    (h₀ : H₀.IsHermitian) (h : H.IsHermitian) (hdiag : ∀ i, H i i = H₀ i i)
    (hoff : ∀ i j, i ≠ j → H₀ i j ≤ 0) (hnorm : ∀ i j, ‖H i j‖ ≤ ‖H₀ i j‖)
    (hconn : ∀ S : Finset n, S.Nonempty → S ≠ Finset.univ → ∃ i ∈ S, ∃ j ∉ S, H₀ i j ≠ 0)
    (heq : minEigenvalue h = minEigenvalue h₀) :
    ∃ d : n → ℂ, (∀ i, ‖d i‖ = 1) ∧ ∀ i j, H i j = d i * H₀ i j * star (d j) := by
  obtain ⟨i₀, hi⟩ := minEigenvalue_achieved h
  set u : n → ℂ := ⇑(h.eigenvectorBasis i₀)
  have hu : H *ᵥ u = (minEigenvalue h : ℂ) • u := by
    rw [h.mulVec_eigenvectorBasis, hi]
    simp [u, Complex.coe_smul]
  have hn : star u ⬝ᵥ u = 1 := by
    have h1 := h.eigenvectorBasis.inner_eq_one i₀
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    simpa [dotProduct_comm] using h1
  have henergy : (star u ⬝ᵥ (H *ᵥ u)).re = minEigenvalue h₀ := by
    rw [hu, dotProduct_smul, hn, ← heq]; simp
  set w : n → ℂ := absVec u
  set l : ℝ := minEigenvalue h₀
  have hw1 : (star w ⬝ᵥ w).re = 1 := by
    rw [star_absVec_dotProduct_absVec, hn, Complex.one_re]
  have hlow := minEigenvalue_mul_le_re_star_dotProduct_mulVec h₀ w
  rw [hw1, mul_one] at hlow
  have hcmp := re_star_dotProduct_mulVec_abs_le h₀ hdiag hoff hnorm u
  have hEw : (star w ⬝ᵥ (H₀ *ᵥ w)).re = l := by linarith
  -- equality term by term
  have hterm : ∀ i j,
      (star (w i) * (H₀ i j * w j)).re = (star (u i) * (H i j * u j)).re := by
    have hnn : ∀ i j, 0 ≤ (star (u i) * (H i j * u j)).re - (star (w i) * (H₀ i j * w j)).re :=
      fun i j ↦ sub_nonneg.mpr (re_star_mul_mul_abs_le h₀ hdiag hoff hnorm u i j)
    have e1 : (star u ⬝ᵥ (H *ᵥ u)).re = ∑ i, ∑ j, (star (u i) * (H i j * u j)).re := by
      simp [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum]
    have e2 : (star w ⬝ᵥ (H₀ *ᵥ w)).re = ∑ i, ∑ j, (star (w i) * (H₀ i j * w j)).re := by
      simp [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum]
    have hsum : ∑ i, ∑ j,
        ((star (u i) * (H i j * u j)).re - (star (w i) * (H₀ i j * w j)).re) = 0 := by
      simp only [Finset.sum_sub_distrib]; linarith
    intro i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      hnn i j)).mp hsum i (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hnn i j)).mp h1 j (Finset.mem_univ _)
    linarith
  -- `w` is a ground vector of `H₀`
  have hP := sub_minEigenvalue_smul_one_posSemidef h₀
  have hker : (H₀ - (l : ℂ) • 1) *ᵥ w = 0 := by
    apply hP.dotProduct_mulVec_zero_iff.mp
    have hv : star w ⬝ᵥ ((H₀ - (l : ℂ) • 1) *ᵥ w) =
        star w ⬝ᵥ (H₀ *ᵥ w) - (l : ℂ) * (star w ⬝ᵥ w) := by
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    obtain ⟨-, him⟩ := Complex.le_def.mp (hP.dotProduct_mulVec_nonneg w)
    apply Complex.ext
    · rw [hv, Complex.sub_re, Complex.re_ofReal_mul, hEw, hw1]; simp
    · simpa using him.symm
  have hw : H₀ *ᵥ w = (l : ℂ) • w := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hker
    exact hker
  -- every entry of the ground vector is nonzero
  have hpos : ∀ i, u i ≠ 0 := by
    by_contra hcon
    simp only [not_forall, not_not] at hcon
    obtain ⟨k₀, hk₀⟩ := hcon
    set S : Finset n := Finset.univ.filter fun i ↦ u i ≠ 0
    have hSne : S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hS
      have : star u ⬝ᵥ u = 0 := by
        simp only [dotProduct]
        exact Finset.sum_eq_zero fun i _ ↦ by simp [not_not.mp (hS (Finset.mem_univ i))]
      rw [hn] at this
      exact one_ne_zero this
    have hSu : S ≠ Finset.univ := fun hS ↦ by
      have : k₀ ∈ S := hS ▸ Finset.mem_univ k₀
      exact (Finset.mem_filter.mp this).2 hk₀
    obtain ⟨i, hiS, j, hjS, hij⟩ := hconn S hSne hSu
    have hui : u i ≠ 0 := (Finset.mem_filter.mp hiS).2
    have huj : u j = 0 := by
      by_contra hne; exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    have hrow := congrArg Complex.re (congrFun hw j)
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Complex.re_sum] at hrow
    have hwj : w j = 0 := by simp [w, huj]
    rw [hwj, mul_zero, Complex.zero_re] at hrow
    have hterms : ∀ k, (H₀ j k * w k).re ≤ 0 := by
      intro k
      by_cases hk : k = j
      · subst hk; simp [hwj]
      · rw [show w k = ((‖u k‖ : ℝ) : ℂ) from rfl, Complex.re_mul_ofReal]
        exact mul_nonpos_of_nonpos_of_nonneg
          (by simpa using (Complex.le_def.mp (hoff j k (Ne.symm hk))).1) (norm_nonneg _)
    have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun k _ ↦ hterms k)).mp hrow i
      (Finset.mem_univ _)
    have hji : i ≠ j := fun e ↦ hjS (e ▸ hiS)
    rw [show w i = ((‖u i‖ : ℝ) : ℂ) from rfl, Complex.re_mul_ofReal,
      re_eq_neg_norm_of_nonpos (hoff j i (Ne.symm hji))] at hz
    have hn0 : ‖H₀ j i‖ = 0 := by
      have := norm_pos_iff.mpr hui
      nlinarith [norm_nonneg (H₀ j i)]
    apply hij
    rw [← h₀.apply i j, norm_eq_zero.mp hn0, star_zero]
  -- the phases
  refine ⟨fun i ↦ u i / (‖u i‖ : ℂ), fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.mpr (hpos i))]
  have hA : (‖u i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hpos i))
  have hB : (‖u j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hpos j))
  have ka : star (u i) * u i = (‖u i‖ : ℂ) ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul']
  have kb : star (u j) * u j = (‖u j‖ : ℂ) ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul']
  -- the defining identity `conj (u i) H i j u j = H₀ i j |u i| |u j|`
  have hz : star (u i) * (H i j * u j) = H₀ i j * (‖u i‖ : ℂ) * ‖u j‖ := by
    by_cases hij : i = j
    · subst hij
      rw [hdiag, mul_left_comm, ka, ← h₀.coe_re_apply_self i]
      ring
    · have hl : (star (w i) * (H₀ i j * w j)).re = -(‖u i‖ * ‖H₀ i j‖ * ‖u j‖) := by
        have : star (w i) * (H₀ i j * w j) = ((‖u i‖ * ‖u j‖ : ℝ) : ℂ) * H₀ i j := by
          simp only [w, absVec_apply, Complex.star_def, Complex.conj_ofReal]
          push_cast; ring
        rw [this, Complex.re_ofReal_mul, re_eq_neg_norm_of_nonpos (hoff i j hij)]
        ring
      have hre : (star (u i) * (H i j * u j)).re = -(‖u i‖ * ‖H₀ i j‖ * ‖u j‖) := by
        rw [← hterm i j, hl]
      have hnz : ‖star (u i) * (H i j * u j)‖ ≤ ‖u i‖ * ‖H₀ i j‖ * ‖u j‖ := by
        rw [norm_mul, norm_mul, norm_star, ← mul_assoc]
        gcongr
        exact hnorm i j
      rw [eq_neg_of_re_eq_neg_of_norm_le hre hnz]
      conv_rhs => rw [eq_neg_norm_of_nonpos (hoff i j hij)]
      push_cast; ring
  have key : (‖u i‖ : ℂ) * ‖u j‖ * (H i j * ((‖u i‖ : ℂ) * ‖u j‖)) =
      (‖u i‖ : ℂ) * ‖u j‖ * (u i * H₀ i j * star (u j)) := by
    linear_combination (u i * star (u j)) * hz - H i j * (‖u j‖ : ℂ) ^ 2 * ka -
      H i j * star (u i) * u i * kb
  have key' := mul_left_cancel₀ (mul_ne_zero hA hB) key
  have hs : star ((‖u j‖ : ℝ) : ℂ) = (‖u j‖ : ℂ) := by simp
  change H i j = u i / (‖u i‖ : ℂ) * H₀ i j * star (u j / (‖u j‖ : ℂ))
  rw [star_div₀, hs]
  field_simp
  linear_combination key'

/-- Conjugation by a diagonal matrix of phases cannot lower the least eigenvalue: if
`H i j = d i * H' i j * conj (d j)` with `|d i| = 1`, then the least eigenvalue of `H` is at
most that of `H'`. -/
theorem minEigenvalue_le_of_phase [Nonempty n] {H H' : Matrix n n ℂ} (h : H.IsHermitian)
    (h' : H'.IsHermitian) (d : n → ℂ) (hd : ∀ i, ‖d i‖ = 1)
    (hH : ∀ i j, H i j = d i * H' i j * star (d j)) :
    minEigenvalue h ≤ minEigenvalue h' := by
  obtain ⟨i₀, hi⟩ := minEigenvalue_achieved h'
  set u : n → ℂ := ⇑(h'.eigenvectorBasis i₀)
  have hu : H' *ᵥ u = (minEigenvalue h' : ℂ) • u := by
    rw [h'.mulVec_eigenvectorBasis, hi]
    simp [u, Complex.coe_smul]
  have hn : star u ⬝ᵥ u = 1 := by
    have h1 := h'.eigenvectorBasis.inner_eq_one i₀
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    simpa [dotProduct_comm] using h1
  have hdd : ∀ i, star (d i) * d i = 1 := fun i ↦ by
    rw [Complex.star_def, Complex.conj_mul', hd]; simp
  set v : n → ℂ := fun i ↦ d i * u i
  have hvv : star v ⬝ᵥ v = star u ⬝ᵥ u := by
    simp only [v, dotProduct, Pi.star_apply, star_mul']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    linear_combination (star (u i) * u i) * hdd i
  have hvH : star v ⬝ᵥ (H *ᵥ v) = star u ⬝ᵥ (H' *ᵥ u) := by
    simp only [v, dotProduct, mulVec, Pi.star_apply, star_mul', hH, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    linear_combination (star (u i) * H' i j * u j * star (d j) * d j) * hdd i +
      (star (u i) * H' i j * u j) * hdd j
  have h1 := minEigenvalue_mul_le_re_star_dotProduct_mulVec h v
  rw [hvv, hn, hvH, hu, dotProduct_smul, hn] at h1
  simpa using h1

/-- Conjugation by a diagonal matrix of phases preserves the least eigenvalue. -/
theorem minEigenvalue_eq_of_phase [Nonempty n] {H H' : Matrix n n ℂ} (h : H.IsHermitian)
    (h' : H'.IsHermitian) (d : n → ℂ) (hd : ∀ i, ‖d i‖ = 1)
    (hH : ∀ i j, H i j = d i * H' i j * star (d j)) :
    minEigenvalue h = minEigenvalue h' := by
  refine le_antisymm (minEigenvalue_le_of_phase h h' d hd hH)
    (minEigenvalue_le_of_phase h' h (fun i ↦ star (d i)) (fun i ↦ by rw [norm_star, hd])
      fun i j ↦ ?_)
  have hdd : ∀ i, d i * star (d i) = 1 := fun i ↦ by
    rw [Complex.star_def, Complex.mul_conj', hd]; simp
  rw [hH, star_star]
  linear_combination -(H' i j * star (d j) * d j) * hdd i - H' i j * hdd j

end Matrix
