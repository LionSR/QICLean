/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Representation.StabilizerPolytope.GHZPhase

/-!
# The Wigner distance and the robustness of GHZ phase states

For the state `(|0…0⟩ + e^{iφ} |1…1⟩) / √2` on `n ≥ 2` qubits the Wigner distance to the stabilizer
polytope is `2^{⌊n/2⌋ - 1} (|sin φ| + |cos φ| - 1)` and the robustness is `|sin φ| + |cos φ|`.
arXiv:2603.20792 proves the second formula, one inequality in the first (Theorem `thm:ghz`) and
equality for `n = 2`; equality for every `n` is its Conjecture `conj:ghz_parity`.

The proof uses the entry of a matrix at the constant basis vectors `1` and `0`. For a mixture of
stabilizer states this entry `z` satisfies `|Re z| + |Im z| ≤ 1 / 2`; for the GHZ phase state it is
`e^{iφ} / 2`. In the closest mixture both coordinates of the entry are moved towards zero by
`(|sin φ| + |cos φ| - 1) / 4`.
-/

@[expose] public section

open Matrix Finset
open scoped BigOperators

namespace StabilizerPolytope

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The sign of a real number, with the value `1` at zero. -/
private theorem exists_sign (x : ℝ) : ∃ ε : ℝ, ε ^ 2 = 1 ∧ ε * x = |x| ∧ ε * |x| = x := by
  rcases le_total 0 x with h | h
  · exact ⟨1, by norm_num, by rw [abs_of_nonneg h, one_mul], by rw [abs_of_nonneg h, one_mul]⟩
  · exact ⟨-1, by norm_num, by rw [abs_of_nonpos h]; ring, by rw [abs_of_nonpos h]; ring⟩

private theorem abs_le_one_of_sq {ε : ℝ} (h : ε ^ 2 = 1) : |ε| = 1 :=
  (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).mp (by rw [sq_abs, h])

theorem ghzMatrix_apply_one_zero [Nonempty V] (z : ℂ) : ghzMatrix V z 1 0 = z / 2 := by
  have h01 : (0 : V → ZMod 2) ≠ 1 := zero_ne_one
  simp [ghzMatrix, h01, h01.symm]

theorem ghzMatrix_mem [Nonempty V] {z : ℂ} (hz : z ^ 2 = 1 ∨ z ^ 2 = -1) :
    ghzMatrix V z ∈ pureStabilizerStates V := by
  have hz1 : ‖z‖ = 1 := by
    have : ‖z‖ ^ 2 = 1 := by rw [← norm_pow]; rcases hz with h | h <;> simp [h]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).mp this
  exact ⟨ghzVec V z, isStabilizerState_ghzVec hz, (vecMulVec_ghzVec hz1).symm⟩

theorem ghzPhaseState_eq [Nonempty V] (φ : ℝ) :
    ghzPhaseState V φ = ghzMatrix V ⟨Real.cos φ, Real.sin φ⟩ := by
  have h : Complex.exp (φ * Complex.I) = ⟨Real.cos φ, Real.sin φ⟩ :=
    Complex.ext (Complex.exp_ofReal_mul_I_re φ) (Complex.exp_ofReal_mul_I_im φ)
  rw [ghzPhaseState, vecMulVec_ghzVec (Complex.norm_exp_ofReal_mul_I φ), h]

section Lower

variable {ε₁ ε₂ : ℝ}

theorem corner_le_of_mem [Nonempty V] (h₁ : ε₁ ^ 2 = 1) (h₂ : ε₂ ^ 2 = 1)
    {σ : Matrix (V → ZMod 2) (V → ZMod 2) ℂ} (hσ : σ ∈ pureStabilizerStates V) :
    |ε₁ * (σ 1 0).re + ε₂ * (σ 1 0).im| ≤ 1 / 2 := by
  obtain ⟨ψ, hψ, rfl⟩ := hσ
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_le_one_of_sq h₁, abs_le_one_of_sq h₂, one_mul, one_mul]
  exact hψ.abs_re_add_abs_im_le

/-- Mixtures of stabilizer states are Hermitian and satisfy the corner inequality. -/
theorem convexHull_corner_le [Nonempty V] (h₁ : ε₁ ^ 2 = 1) (h₂ : ε₂ ^ 2 = 1)
    {σ : Matrix (V → ZMod 2) (V → ZMod 2) ℂ} (hσ : σ ∈ convexHull ℝ (pureStabilizerStates V)) :
    σᴴ = σ ∧ ε₁ * (σ 1 0).re + ε₂ * (σ 1 0).im ≤ 1 / 2 := by
  have hconv : Convex ℝ {σ : Matrix (V → ZMod 2) (V → ZMod 2) ℂ |
      σᴴ = σ ∧ ε₁ * (σ 1 0).re + ε₂ * (σ 1 0).im ≤ 1 / 2} := by
    rintro A ⟨hA, hA'⟩ B ⟨hB, hB'⟩ a b ha hb hab
    refine ⟨?_, ?_⟩
    · rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, hA, hB]
      simp
    · have e : ε₁ * ((a • A + b • B) 1 0).re + ε₂ * ((a • A + b • B) 1 0).im =
          a * (ε₁ * (A 1 0).re + ε₂ * (A 1 0).im) + b * (ε₁ * (B 1 0).re + ε₂ * (B 1 0).im) := by
        simp
        ring
      rw [e]
      have := mul_le_mul_of_nonneg_left hA' ha
      have := mul_le_mul_of_nonneg_left hB' hb
      have : a * (1 / 2) + b * (1 / 2) = 1 / 2 := by rw [← add_mul, hab, one_mul]
      linarith
  refine convexHull_min ?_ hconv hσ
  intro τ hτ
  refine ⟨?_, (le_abs_self _).trans (corner_le_of_mem h₁ h₂ hτ)⟩
  obtain ⟨ψ, -, rfl⟩ := hτ
  rw [conjTranspose_vecMulVec, star_star]

/-- The corner entry of a Hermitian matrix is bounded by the `ℓ¹` norm of its Wigner function. -/
theorem corner_le_sum_abs_wigner (h₁ : ε₁ ^ 2 = 1) (h₂ : ε₂ ^ 2 = 1)
    {A B : Matrix (V → ZMod 2) (V → ZMod 2) ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    ε₁ * ((A - B) 1 0).re + ε₂ * ((A - B) 1 0).im ≤
      (1 / 2) ^ (Fintype.card V / 2) * ∑ α, |wigner A α - wigner B α| := by
  have hreal (α : V → ZMod 2 × ZMod 2) : ((A - B) * phasePointOp α).trace =
      ((2 ^ Fintype.card V * (wigner A α - wigner B α) : ℝ) : ℂ) := by
    have h1 : star ((A - B) * phasePointOp α).trace = ((A - B) * phasePointOp α).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_phasePointOp, conjTranspose_sub,
        hA, hB, trace_mul_comm]
    have h2 := Complex.conj_eq_iff_re.mp h1
    rw [← h2, sub_mul, trace_sub, Complex.sub_re, wigner, wigner]
    congr 1
    field_simp
  have hrec := sum_trace_mul_phasePointOp (A - B) 1 0
  simp only [hreal] at hrec
  have hrec' : (A - B) 1 0 =
      ∑ α, ((wigner A α - wigner B α : ℝ) : ℂ) * phasePointOp α 1 0 := by
    have hpos : (2 : ℂ) ^ Fintype.card V ≠ 0 := by positivity
    refine mul_left_cancel₀ hpos ?_
    rw [← hrec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    push_cast
    ring
  rw [hrec', Complex.re_sum, Complex.im_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  calc _ = (wigner A α - wigner B α) *
        (ε₁ * (phasePointOp α 1 0).re + ε₂ * (phasePointOp α 1 0).im) := by ring
    _ ≤ |wigner A α - wigner B α| *
        |ε₁ * (phasePointOp α 1 0).re + ε₂ * (phasePointOp α 1 0).im| := by
      rw [← abs_mul]; exact le_abs_self _
    _ ≤ |wigner A α - wigner B α| * (1 / 2) ^ (Fintype.card V / 2) :=
      mul_le_mul_of_nonneg_left (abs_corner_le h₁ h₂ α) (abs_nonneg _)
    _ = _ := mul_comm _ _

end Lower

private theorem one_le_abs_add (φ : ℝ) : 1 ≤ |Real.sin φ| + |Real.cos φ| := by
  have h := Real.sin_sq_add_cos_sq φ
  rw [← sq_abs (Real.sin φ), ← sq_abs (Real.cos φ)] at h
  nlinarith [abs_nonneg (Real.sin φ), abs_nonneg (Real.cos φ), abs_nonneg (Real.sin φ * Real.cos φ),
    mul_nonneg (abs_nonneg (Real.sin φ)) (abs_nonneg (Real.cos φ))]

/-- **The Wigner distance of GHZ phase states, for every nonempty set of qubits.** The least `ℓ¹`
distance to the mixtures of stabilizer states is attained. -/
theorem isLeast_wignerDistances_ghzPhaseState [Nonempty V] (φ : ℝ) :
    IsLeast (wignerDistances (ghzPhaseState V φ))
      (2 ^ (Fintype.card V / 2) / 2 * (|Real.sin φ| + |Real.cos φ| - 1)) := by
  obtain ⟨ε₁, h₁, hc, hc'⟩ := exists_sign (Real.cos φ)
  obtain ⟨ε₂, h₂, hs, hs'⟩ := exists_sign (Real.sin φ)
  have hK : (2 : ℝ) ^ (Fintype.card V / 2) * (1 / 2) ^ (Fintype.card V / 2) = 1 := by
    rw [← mul_pow]; norm_num
  have hδ := one_le_abs_add φ
  have hc1 := Real.abs_cos_le_one φ
  have hs1 := Real.abs_sin_le_one φ
  rw [ghzPhaseState_eq]
  constructor
  · -- the mixture of two GHZ states
    refine ⟨((1 + |Real.cos φ| - |Real.sin φ|) / 2) • ghzMatrix V (ε₁ : ℂ) +
      ((1 + |Real.sin φ| - |Real.cos φ|) / 2) • ghzMatrix V (ε₂ * Complex.I), ?_, ?_⟩
    · refine (convex_convexHull ℝ _) (subset_convexHull ℝ _ (ghzMatrix_mem ?_))
        (subset_convexHull ℝ _ (ghzMatrix_mem ?_)) (by linarith) (by linarith) (by ring)
      · left; exact_mod_cast h₁
      · right
        rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, h₂]
        simp
    · have hmix : ((1 + |Real.cos φ| - |Real.sin φ|) / 2) • ghzMatrix V (ε₁ : ℂ) +
          ((1 + |Real.sin φ| - |Real.cos φ|) / 2) • ghzMatrix V (ε₂ * Complex.I) =
          ghzMatrix V ⟨(1 + |Real.cos φ| - |Real.sin φ|) / 2 * ε₁,
            (1 + |Real.sin φ| - |Real.cos φ|) / 2 * ε₂⟩ := by
        ext σ τ
        simp only [ghzMatrix, Matrix.add_apply, Matrix.smul_apply, single_apply]
        apply Complex.ext <;> simp [apply_ite Complex.re, apply_ite Complex.im] <;>
          split_ifs <;> ring
      simp only [hmix, wigner_ghzMatrix_sub]
      have e (α : V → ZMod 2 × ZMod 2) :
          |(((⟨Real.cos φ, Real.sin φ⟩ : ℂ) - ⟨(1 + |Real.cos φ| - |Real.sin φ|) / 2 * ε₁,
              (1 + |Real.sin φ| - |Real.cos φ|) / 2 * ε₂⟩).re * (phasePointOp α 1 0).re +
            ((⟨Real.cos φ, Real.sin φ⟩ : ℂ) - ⟨(1 + |Real.cos φ| - |Real.sin φ|) / 2 * ε₁,
              (1 + |Real.sin φ| - |Real.cos φ|) / 2 * ε₂⟩).im * (phasePointOp α 1 0).im) /
            2 ^ Fintype.card V| =
          (|Real.sin φ| + |Real.cos φ| - 1) / 2 / 2 ^ Fintype.card V *
            |ε₁ * (phasePointOp α 1 0).re + ε₂ * (phasePointOp α 1 0).im| := by
        have h0 : 0 ≤ (|Real.sin φ| + |Real.cos φ| - 1) / 2 / 2 ^ Fintype.card V := by
          have : 0 ≤ |Real.sin φ| + |Real.cos φ| - 1 := by linarith
          positivity
        have habs (x y : ℝ) (hx : 0 ≤ x) : |x * y| = x * |y| := by rw [abs_mul, abs_of_nonneg hx]
        refine Eq.trans ?_ (habs _ _ h0)
        refine congrArg abs ?_
        rw [Complex.sub_re, Complex.sub_im]
        linear_combination (-((phasePointOp α 1 0).re / 2 ^ Fintype.card V)) * hc' -
          (phasePointOp α 1 0).im / 2 ^ Fintype.card V * hs'
      simp only [e, ← Finset.mul_sum, sum_abs_corner h₁ h₂]
      field_simp
  · rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨hσ1, hσ2⟩ := convexHull_corner_le h₁ h₂ hσ
    have hA : (ghzMatrix V ⟨Real.cos φ, Real.sin φ⟩)ᴴ = ghzMatrix V ⟨Real.cos φ, Real.sin φ⟩ := by
      rw [← ghzPhaseState_eq, ghzPhaseState, conjTranspose_vecMulVec, star_star]
    have h := corner_le_sum_abs_wigner h₁ h₂ hA hσ1
    rw [Matrix.sub_apply, Complex.sub_re, Complex.sub_im, ghzMatrix_apply_one_zero] at h
    have e1 : ((⟨Real.cos φ, Real.sin φ⟩ : ℂ) / 2).re = Real.cos φ / 2 := by simp
    have e2 : ((⟨Real.cos φ, Real.sin φ⟩ : ℂ) / 2).im = Real.sin φ / 2 := by simp
    rw [e1, e2] at h
    have h3 : (|Real.sin φ| + |Real.cos φ| - 1) / 2 ≤ (1 / 2) ^ (Fintype.card V / 2) *
        ∑ α, |wigner (ghzMatrix V ⟨Real.cos φ, Real.sin φ⟩) α - wigner σ α| := by
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3
      (by positivity : (0 : ℝ) ≤ 2 ^ (Fintype.card V / 2))
    rw [← mul_assoc, hK, one_mul] at h4
    linarith

/-- **Conjecture `conj:ghz_parity` of arXiv:2603.20792, the Wigner distance.** On `n ≥ 2` qubits
`C(Φ_φ) = 2^{⌊n/2⌋ - 1} (|sin φ| + |cos φ| - 1)`. -/
theorem wignerDistance_ghzPhaseState (hV : 2 ≤ Fintype.card V) (φ : ℝ) :
    wignerDistance (ghzPhaseState V φ) =
      2 ^ (Fintype.card V / 2 - 1) * (|Real.sin φ| + |Real.cos φ| - 1) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [wignerDistance, (isLeast_wignerDistances_ghzPhaseState φ).csInf_eq]
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V / 2 = m + 1 := ⟨Fintype.card V / 2 - 1, by omega⟩
  rw [hm, Nat.add_sub_cancel, pow_succ]
  ring

/-- **The robustness of GHZ phase states** (arXiv:2603.20792, Theorem `thm:ghz`, `eq:ghz_gamma`). -/
theorem isLeast_stabilizerWeights_ghzPhaseState [Nonempty V] (φ : ℝ) :
    IsLeast (stabilizerWeights (ghzPhaseState V φ)) (|Real.sin φ| + |Real.cos φ|) := by
  obtain ⟨ε₁, h₁, hc, hc'⟩ := exists_sign (Real.cos φ)
  obtain ⟨ε₂, h₂, hs, hs'⟩ := exists_sign (Real.sin φ)
  have hδ := one_le_abs_add φ
  have hc1 := Real.abs_cos_le_one φ
  have hs1 := Real.abs_sin_le_one φ
  rw [ghzPhaseState_eq]
  constructor
  · refine ⟨3, ![(1 + |Real.cos φ| - |Real.sin φ|) / 2, |Real.sin φ|,
      -((|Real.sin φ| + |Real.cos φ| - 1) / 2)],
      ![ghzMatrix V (ε₁ : ℂ), ghzMatrix V (ε₂ * Complex.I), ghzMatrix V (-ε₁ : ℂ)], ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ghzMatrix_mem (Or.inl (by exact_mod_cast h₁))
      · refine ghzMatrix_mem (Or.inr ?_)
        rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, h₂]
        simp
      · exact ghzMatrix_mem (Or.inl (by rw [neg_sq]; exact_mod_cast h₁))
    · have hz : (⟨Real.cos φ, Real.sin φ⟩ : ℂ) = ⟨|Real.cos φ| * ε₁, |Real.sin φ| * ε₂⟩ := by
        rw [mul_comm _ ε₁, hc', mul_comm _ ε₂, hs']
      rw [hz, Fin.sum_univ_three]
      ext σ τ
      simp only [ghzMatrix, Matrix.add_apply, Matrix.smul_apply, single_apply, Matrix.cons_val]
      apply Complex.ext <;> simp [apply_ite Complex.re, apply_ite Complex.im] <;>
        split_ifs <;> ring
    · rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val, abs_neg, abs_abs]
      rw [abs_of_nonneg (by linarith : 0 ≤ (1 + |Real.cos φ| - |Real.sin φ|) / 2),
        abs_of_nonneg (by linarith : 0 ≤ (|Real.sin φ| + |Real.cos φ| - 1) / 2)]
      ring
  · rintro _ ⟨k, x, σ, hσ, hsum, rfl⟩
    have h := congrFun (congrFun hsum 1) 0
    rw [ghzMatrix_apply_one_zero, Matrix.sum_apply] at h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.re_sum, Complex.im_sum, Matrix.smul_apply, Complex.smul_re, Complex.smul_im,
      smul_eq_mul, Complex.div_ofNat_re, Complex.div_ofNat_im] at hre him
    have h1 : (|Real.sin φ| + |Real.cos φ|) / 2 =
        ∑ i, x i * (ε₁ * (σ i 1 0).re + ε₂ * (σ i 1 0).im) := by
      calc _ = ε₁ * (Real.cos φ / 2) + ε₂ * (Real.sin φ / 2) := by rw [← hc, ← hs]; ring
        _ = _ := by
          rw [hre, him, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : ∑ i, x i * (ε₁ * (σ i 1 0).re + ε₂ * (σ i 1 0).im) ≤ ∑ i, |x i| * (1 / 2) := by
      refine Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (corner_le_of_mem h₁ h₂ (hσ i)) (abs_nonneg _)
    rw [← h1, ← Finset.sum_mul] at h2
    linarith

/-- **Conjecture `conj:ghz_parity` of arXiv:2603.20792, the tightness ratio.** If the GHZ phase
state is not a stabilizer state, then `(Γ - 1) / C = 2^{1 - ⌊n/2⌋}`. -/
theorem tightnessRatio_ghzPhaseState (hV : 2 ≤ Fintype.card V) {φ : ℝ}
    (hφ : |Real.sin φ| + |Real.cos φ| ≠ 1) :
    (stabilizerRobustness (ghzPhaseState V φ) - 1) / wignerDistance (ghzPhaseState V φ) =
      (2 ^ (Fintype.card V / 2 - 1))⁻¹ := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [wignerDistance_ghzPhaseState hV, stabilizerRobustness,
    (isLeast_stabilizerWeights_ghzPhaseState φ).csInf_eq]
  have h : |Real.sin φ| + |Real.cos φ| - 1 ≠ 0 := sub_ne_zero.mpr hφ
  field_simp

end StabilizerPolytope
