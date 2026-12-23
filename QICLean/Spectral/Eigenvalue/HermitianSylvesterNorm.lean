/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
public import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Sharp operator-norm bound for the Hermitian Sylvester map

For Hermitian matrices of possibly different sizes, the norm of
`X ↦ AX - XB` on rectangular matrices equipped with the Euclidean
operator norm equals the largest separation of their spectral endpoints.
A dyad made of two endpoint eigenvectors attains the norm. Subtracting
a common real scalar between the spectral midpoints gives a sharp upper
bound, which is minimal even among complex scalar shifts.

This is the finite Hermitian case of the norm problem in Stampfli,
*The norm of a derivation*, Section 3, Theorem 8, including rectangular
inputs. It does not assert the nonnormal case of that theorem.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem norm_sylvester_apply_le (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (X : Matrix m n ℂ) : ‖A * X - X * B‖ ≤ (‖A‖ + ‖B‖) * ‖X‖ := by
  calc
    ‖A * X - X * B‖ ≤ ‖A * X‖ + ‖X * B‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖X‖ + ‖X‖ * ‖B‖ :=
      add_le_add (l2_opNorm_mul _ _) (l2_opNorm_mul _ _)
    _ = _ := by ring

/-- The rectangular Sylvester map, with Euclidean operator norms on
both the input and output matrix spaces. -/
def sylvesterCLM (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    Matrix m n ℂ →L[ℂ] Matrix m n ℂ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ A * X - X * B
      map_add' := fun X Y ↦ by
        simp only [Matrix.mul_add, Matrix.add_mul]
        abel
      map_smul' := fun c X ↦ by
        simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub] }
    (‖A‖ + ‖B‖) (norm_sylvester_apply_le A B)

/-- Evaluation of the Sylvester map. -/
@[simp] theorem sylvesterCLM_apply (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (X : Matrix m n ℂ) : sylvesterCLM A B X = A * X - X * B := rfl

/-- Subtracting a common complex scalar from both sides leaves the map unchanged. -/
theorem sylvesterCLM_sub_smul_one (A : Matrix m m ℂ) (B : Matrix n n ℂ) (c : ℂ) :
    sylvesterCLM (A - c • 1) (B - c • 1) = sylvesterCLM A B := by
  ext X : 1
  simp only [sylvesterCLM_apply, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  abel

/-- Every common complex scalar gives an upper bound on the norm. -/
theorem norm_sylvesterCLM_le_common_shift (A : Matrix m m ℂ) (B : Matrix n n ℂ) (c : ℂ) :
    ‖sylvesterCLM A B‖ ≤ ‖A - c • 1‖ + ‖B - c • 1‖ := by
  rw [← sylvesterCLM_sub_smul_one A B c]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  exact norm_sylvester_apply_le (A - c • 1) (B - c • 1)

/-- The norm of a real scalar translate of a Hermitian matrix is the
farther of its two spectral endpoints. -/
theorem norm_hermitian_sub_smul_one_eq_endpoint [Nonempty n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℝ) :
    ‖A - (c : ℂ) • 1‖ = max |minEigenvalue hA - c| |maxEigenvalue hA - c| := by
  rw [hermitian_sub_scalar_spectral hA]
  simp only [← Matrix.star_eq_conjTranspose, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  have hi (i : n) : ‖((hA.eigenvalues i - c : ℝ) : ℂ)‖ ≤
      max |minEigenvalue hA - c| |maxEigenvalue hA - c| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor
    · have h := le_max_left |minEigenvalue hA - c| |maxEigenvalue hA - c|
      linarith [minEigenvalue_le hA i, neg_abs_le (minEigenvalue hA - c)]
    · have h := le_max_right |minEigenvalue hA - c| |maxEigenvalue hA - c|
      linarith [le_maxEigenvalue hA i, le_abs_self (maxEigenvalue hA - c)]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 hi) ?_
  obtain ⟨i, hi⟩ := minEigenvalue_achieved hA
  obtain ⟨j, hj⟩ := maxEigenvalue_achieved hA
  apply max_le
  · simpa only [hi, Complex.norm_real, Real.norm_eq_abs] using
      (norm_le_pi_norm (fun z ↦ ((hA.eigenvalues z - c : ℝ) : ℂ)) i)
  · simpa only [hj, Complex.norm_real, Real.norm_eq_abs] using
      (norm_le_pi_norm (fun z ↦ ((hA.eigenvalues z - c : ℝ) : ℂ)) j)

private theorem max_abs_sub_eq_halfwidth_add (l r c : ℝ) (h : l ≤ r) :
    max |l - c| |r - c| = (r - l) / 2 + |(l + r) / 2 - c| := by
  simp only [abs_eq_max_neg]
  by_cases hc : c ≤ (l + r) / 2
  · rw [max_eq_left (by linarith : -((l + r) / 2 - c) ≤ (l + r) / 2 - c)]
    have hr : -(r - c) ≤ r - c := by linarith
    rw [max_eq_left hr]
    apply le_antisymm
    · exact max_le (max_le (by linarith) (by linarith)) (by linarith)
    · exact (show (r - l) / 2 + ((l + r) / 2 - c) ≤ r - c by linarith).trans (le_max_right _ _)
  · rw [max_eq_right (by linarith : (l + r) / 2 - c ≤ -((l + r) / 2 - c))]
    have hl : l - c ≤ -(l - c) := by linarith
    rw [max_eq_right hl]
    apply le_antisymm
    · exact max_le (by linarith) (max_le (by linarith) (by linarith))
    · exact (show (r - l) / 2 + -((l + r) / 2 - c) ≤ -(l - c) by linarith).trans
        (le_max_left _ _)

/-- The largest distance between opposite real endpoints is the sum
of the half-widths and the distance between the midpoints. -/
theorem max_opposite_endpoint_distance (a b d e : ℝ) (hab : a ≤ b) (hde : d ≤ e) :
    max |b - d| |a - e| = (b - a) / 2 + (e - d) / 2 + |(a + b) / 2 - (d + e) / 2| := by
  have hh := max_abs_sub_eq_halfwidth_add (a - e) (b - d) 0 (by linarith)
  simp only [sub_zero] at hh
  rw [max_comm] at hh
  have hm : (a - e + (b - d)) / 2 = (a + b) / 2 - (d + e) / 2 := by ring
  rw [hm] at hh
  exact hh.trans (by ring)

/-- The eigenvector dyad for real eigenvalues has Sylvester eigenvalue
equal to their difference. Only the right matrix must be Hermitian. -/
theorem sylvesterCLM_eigenvector_dyad (A : Matrix m m ℂ) {B : Matrix n n ℂ}
    (hB : B.IsHermitian) (u : m → ℂ) (v : n → ℂ) (a b : ℝ)
    (hu : A *ᵥ u = (a : ℂ) • u) (hv : B *ᵥ v = (b : ℂ) • v) :
    sylvesterCLM A B (vecMulVec u (star v)) = ((a - b : ℝ) : ℂ) • vecMulVec u (star v) := by
  have hr : star v ᵥ* B = (b : ℂ) • star v := by
    simpa only [star_mulVec, hB.eq, star_smul, Complex.star_def, Complex.conj_ofReal] using
      congrArg star hv
  rw [sylvesterCLM_apply, mul_vecMulVec, vecMulVec_mul, hu, hr, smul_vecMulVec, vecMulVec_smul,
    Complex.ofReal_sub, sub_smul]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
private theorem eigenvector_dyad_nonzero
    {u : m → ℂ} {v : n → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) : vecMulVec u (star v) ≠ 0 := by
  intro h
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have he : u i * star (v j) = 0 := congrFun (congrFun h i) j
  exact (mul_ne_zero hi (star_ne_zero.mpr hj)) he

/-- Opposite endpoint eigenvectors give a norm-one dyad after normalization.
The endpoint difference is no larger than the norm of the map. -/
theorem exists_normalized_dyad_le_norm_sylvesterCLM
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i : m) (j : n) :
    ∃ (X : Matrix m n ℂ) (s : ℝ), ‖X‖ = 1 ∧
      X = (s : ℂ) • vecMulVec (hA.eigenvectorBasis i).ofLp
        (star (hB.eigenvectorBasis j).ofLp) ∧
      ‖sylvesterCLM A B X‖ = |hA.eigenvalues i - hB.eigenvalues j| ∧
      |hA.eigenvalues i - hB.eigenvalues j| ≤ ‖sylvesterCLM A B‖ := by
  let u := hA.eigenvectorBasis i
  let v := hB.eigenvectorBasis j
  let Y : Matrix m n ℂ := vecMulVec u.ofLp (star v.ofLp)
  have hu : u.ofLp ≠ 0 := by
    intro hz
    have hu0 : u = 0 := WithLp.ofLp_injective 2 hz
    have hu1 : ‖u‖ = 1 := hA.eigenvectorBasis.norm_eq_one i
    rw [hu0, norm_zero] at hu1
    exact zero_ne_one hu1
  have hv : v.ofLp ≠ 0 := by
    intro hz
    have hv0 : v = 0 := WithLp.ofLp_injective 2 hz
    have hv1 : ‖v‖ = 1 := hB.eigenvectorBasis.norm_eq_one j
    rw [hv0, norm_zero] at hv1
    exact zero_ne_one hv1
  have hY : ‖Y‖ ≠ 0 := norm_ne_zero_iff.mpr (eigenvector_dyad_nonzero hu hv)
  let s := ‖Y‖⁻¹
  let X := (s : ℂ) • Y
  have hx : ‖X‖ = 1 := by
    rw [show X = (s : ℂ) • Y from rfl, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg Y))]
    exact inv_mul_cancel₀ hY
  have hs : sylvesterCLM A B Y = ((hA.eigenvalues i - hB.eigenvalues j : ℝ) : ℂ) • Y :=
    sylvesterCLM_eigenvector_dyad A hB u.ofLp v.ofLp _ _
      (hA.mulVec_eigenvectorBasis i) (hB.mulVec_eigenvectorBasis j)
  have hSX : sylvesterCLM A B X = ((hA.eigenvalues i - hB.eigenvalues j : ℝ) : ℂ) • X := by
    change sylvesterCLM A B ((s : ℂ) • Y) = _
    rw [map_smul, hs, smul_comm (s : ℂ)]
  have he : ‖sylvesterCLM A B X‖ = |hA.eigenvalues i - hB.eigenvalues j| := by
    rw [hSX, norm_smul, Complex.norm_real, Real.norm_eq_abs, hx, mul_one]
  refine ⟨X, s, hx, rfl, he, ?_⟩
  simpa only [he, hx, mul_one] using (sylvesterCLM A B).le_opNorm X

section HermitianEndpoints

variable [Nonempty m] [Nonempty n]
variable {A : Matrix m m ℂ} {B : Matrix n n ℂ}

/-- A common real shift between the spectral midpoints makes the sum
of the two shifted norms equal the opposite-endpoint distance. -/
theorem norm_hermitian_common_shift_eq_endpoints (hA : A.IsHermitian) (hB : B.IsHermitian)
    (c : ℝ)
    (hc : c ∈ Set.uIcc ((minEigenvalue hA + maxEigenvalue hA) / 2)
      ((minEigenvalue hB + maxEigenvalue hB) / 2)) :
    ‖A - (c : ℂ) • 1‖ + ‖B - (c : ℂ) • 1‖ =
      max |maxEigenvalue hA - minEigenvalue hB| |minEigenvalue hA - maxEigenvalue hB| := by
  let a := minEigenvalue hA
  let b := maxEigenvalue hA
  let d := minEigenvalue hB
  let e := maxEigenvalue hB
  have hab : a ≤ b := (minEigenvalue_le hA (Classical.choice ‹Nonempty m›)).trans
    (le_maxEigenvalue hA _)
  have hde : d ≤ e := (minEigenvalue_le hB (Classical.choice ‹Nonempty n›)).trans
    (le_maxEigenvalue hB _)
  have hm : |(a + b) / 2 - c| + |(d + e) / 2 - c| = |(a + b) / 2 - (d + e) / 2| := by
    change c ∈ Set.uIcc ((a + b) / 2) ((d + e) / 2) at hc
    rcases le_total ((a + b) / 2) ((d + e) / 2) with h | h
    · rw [Set.uIcc_of_le h] at hc
      rw [abs_of_nonpos (sub_nonpos.mpr hc.1), abs_of_nonneg (sub_nonneg.mpr hc.2),
        abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [Set.uIcc_comm, Set.uIcc_of_le h] at hc
      rw [abs_of_nonneg (sub_nonneg.mpr hc.2), abs_of_nonpos (sub_nonpos.mpr hc.1),
        abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  rw [norm_hermitian_sub_smul_one_eq_endpoint hA, norm_hermitian_sub_smul_one_eq_endpoint hB]
  change max |a - c| |b - c| + max |d - c| |e - c| = max |b - d| |a - e|
  rw [max_abs_sub_eq_halfwidth_add a b c hab, max_abs_sub_eq_halfwidth_add d e c hde,
    max_opposite_endpoint_distance a b d e hab hde, ← hm]
  ring

/-- For Hermitian matrices of different sizes, the rectangular operator norm
of the Sylvester map is the farther of the two opposite endpoint distances. -/
theorem norm_sylvesterCLM_eq_max_opposite_endpoints (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ‖sylvesterCLM A B‖ =
      max |maxEigenvalue hA - minEigenvalue hB| |minEigenvalue hA - maxEigenvalue hB| := by
  let c := (minEigenvalue hA + maxEigenvalue hA) / 2
  have h := norm_sylvesterCLM_le_common_shift A B (c : ℂ)
  rw [norm_hermitian_common_shift_eq_endpoints hA hB c Set.left_mem_uIcc] at h
  apply le_antisymm h
  obtain ⟨i, hi⟩ := maxEigenvalue_achieved hA
  obtain ⟨j, hj⟩ := minEigenvalue_achieved hB
  obtain ⟨i', hi'⟩ := minEigenvalue_achieved hA
  obtain ⟨j', hj'⟩ := maxEigenvalue_achieved hB
  obtain ⟨_, _, _, _, _, hfirst⟩ := exists_normalized_dyad_le_norm_sylvesterCLM hA hB i j
  obtain ⟨_, _, _, _, _, hsecond⟩ := exists_normalized_dyad_le_norm_sylvesterCLM hA hB i' j'
  rw [hi, hj] at hfirst
  rw [hi', hj'] at hsecond
  exact max_le hfirst hsecond

/-- An endpoint dyad attains the norm, including when both spectra
consist of the same single scalar. -/
theorem norm_sylvesterCLM_attained_at_endpoint_dyad (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ (i : m) (j : n) (s : ℝ),
      ((hA.eigenvalues i = maxEigenvalue hA ∧ hB.eigenvalues j = minEigenvalue hB) ∨
        (hA.eigenvalues i = minEigenvalue hA ∧ hB.eigenvalues j = maxEigenvalue hB)) ∧
      let X := (s : ℂ) • vecMulVec (hA.eigenvectorBasis i).ofLp (star (hB.eigenvectorBasis j).ofLp)
      ‖X‖ = 1 ∧ ‖sylvesterCLM A B X‖ = ‖sylvesterCLM A B‖ := by
  classical
  rw [norm_sylvesterCLM_eq_max_opposite_endpoints hA hB]
  rcases le_total |minEigenvalue hA - maxEigenvalue hB|
      |maxEigenvalue hA - minEigenvalue hB| with h | h
  · rw [max_eq_left h]
    obtain ⟨i, hi⟩ := maxEigenvalue_achieved hA
    obtain ⟨j, hj⟩ := minEigenvalue_achieved hB
    obtain ⟨X, s, hX, rfl, hSX, _⟩ := exists_normalized_dyad_le_norm_sylvesterCLM hA hB i j
    exact ⟨i, j, s, Or.inl ⟨hi, hj⟩, hX, by simpa only [hi, hj] using hSX⟩
  · rw [max_eq_right h]
    obtain ⟨i, hi⟩ := minEigenvalue_achieved hA
    obtain ⟨j, hj⟩ := maxEigenvalue_achieved hB
    obtain ⟨X, s, hX, rfl, hSX, _⟩ := exists_normalized_dyad_le_norm_sylvesterCLM hA hB i j
    exact ⟨i, j, s, Or.inr ⟨hi, hj⟩, hX, by simpa only [hi, hj] using hSX⟩

/-- Real shifts between the midpoints are minimizers even when all complex
shifts are allowed. The attained value equals the Sylvester norm. -/
theorem norm_sylvesterCLM_eq_optimal_common_shift (hA : A.IsHermitian) (hB : B.IsHermitian)
    (c : ℝ) (hc : c ∈ Set.uIcc ((minEigenvalue hA + maxEigenvalue hA) / 2)
      ((minEigenvalue hB + maxEigenvalue hB) / 2)) :
    ‖sylvesterCLM A B‖ = ‖A - (c : ℂ) • 1‖ + ‖B - (c : ℂ) • 1‖ ∧
      ∀ z : ℂ, ‖A - (c : ℂ) • 1‖ + ‖B - (c : ℂ) • 1‖ ≤
        ‖A - z • 1‖ + ‖B - z • 1‖ := by
  have he := (norm_sylvesterCLM_eq_max_opposite_endpoints hA hB).trans
    (norm_hermitian_common_shift_eq_endpoints hA hB c hc).symm
  exact ⟨he, fun z ↦ he.symm.le.trans (norm_sylvesterCLM_le_common_shift A B z)⟩

end HermitianEndpoints
end Matrix
