/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Order.IntermediateValue
public import QICLean.Analysis.Order.DensityMatrix
public import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp

/-!
# Numerical range of a complex matrix

The Toeplitz–Hausdorff theorem says that the expectation values of a complex
matrix on unit vectors form a convex set. The proof rotates one endpoint by a
phase so that the quadratic form remains real along the connecting path.
Consequently every expectation on a density matrix is already a pure-state
expectation, even for a nonnormal matrix.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace

namespace Matrix

variable {d : ℕ}

/-- The expectation pairing with separate bra and ket vectors. -/
def expectationPair (A : Matrix (Fin d) (Fin d) ℂ)
    (u v : Fin d → ℂ) : ℂ :=
  star u ⬝ᵥ A *ᵥ v

/-- The expectation of a matrix on a vector, without normalizing the vector. -/
def vectorExpectation (A : Matrix (Fin d) (Fin d) ℂ) (u : Fin d → ℂ) : ℂ :=
  expectationPair A u u

/-- The numerical range consists of expectations of unit vectors. -/
def numericalRange (A : Matrix (Fin d) (Fin d) ℂ) : Set ℂ :=
  {z | ∃ u : Fin d → ℂ, IsUnitVector u ∧ vectorExpectation A u = z}

private lemma expectationPair_add_left (A : Matrix (Fin d) (Fin d) ℂ)
    (u v w : Fin d → ℂ) :
    expectationPair A (u + v) w = expectationPair A u w + expectationPair A v w := by
  simp [expectationPair, star_add, add_dotProduct]

private lemma expectationPair_add_right (A : Matrix (Fin d) (Fin d) ℂ)
    (u v w : Fin d → ℂ) :
    expectationPair A u (v + w) = expectationPair A u v + expectationPair A u w := by
  simp [expectationPair, mulVec_add, dotProduct_add]

private lemma expectationPair_smul_left (A : Matrix (Fin d) (Fin d) ℂ)
    (c : ℂ) (u v : Fin d → ℂ) :
    expectationPair A (c • u) v = conj c * expectationPair A u v := by
  simp [expectationPair, star_smul, smul_dotProduct, smul_eq_mul]

private lemma expectationPair_smul_right (A : Matrix (Fin d) (Fin d) ℂ)
    (c : ℂ) (u v : Fin d → ℂ) :
    expectationPair A u (c • v) = c * expectationPair A u v := by
  simp [expectationPair, mulVec_smul, dotProduct_smul, smul_eq_mul]

private lemma vectorExpectation_smul_vector (A : Matrix (Fin d) (Fin d) ℂ)
    (c : ℂ) (u : Fin d → ℂ) :
    vectorExpectation A (c • u) = (conj c * c) * vectorExpectation A u := by
  simp [vectorExpectation, expectationPair_smul_left, expectationPair_smul_right,
    mul_left_comm, mul_assoc]

private lemma vectorExpectation_zero (A : Matrix (Fin d) (Fin d) ℂ) :
    vectorExpectation A 0 = 0 := by
  simp [vectorExpectation, expectationPair]

private lemma vectorExpectation_one (u : Fin d → ℂ) :
    vectorExpectation (1 : Matrix (Fin d) (Fin d) ℂ) u = star u ⬝ᵥ u := by
  simp [vectorExpectation, expectationPair]

private lemma vectorExpectation_affine (A : Matrix (Fin d) (Fin d) ℂ)
    (c z : ℂ) (u : Fin d → ℂ) (hu : IsUnitVector u) :
    vectorExpectation (c • (A - z • 1)) u = c * (vectorExpectation A u - z) := by
  change star u ⬝ᵥ u = 1 at hu
  simp [vectorExpectation, expectationPair, smul_mulVec, sub_mulVec, dotProduct_smul,
    dotProduct_sub, hu, smul_eq_mul]

/-- Matrix expectations depend continuously on the vector. -/
theorem continuous_vectorExpectation (A : Matrix (Fin d) (Fin d) ℂ) :
    Continuous (vectorExpectation A) := by
  unfold vectorExpectation expectationPair
  simp only [dotProduct, mulVec, Pi.star_apply]
  fun_prop

private lemma vectorExpectation_one_eq_norm_sq (u : Fin d → ℂ) :
    vectorExpectation (1 : Matrix (Fin d) (Fin d) ℂ) u =
      ((‖WithLp.toLp 2 u‖ ^ 2 : ℝ) : ℂ) := by
  rw [vectorExpectation_one, dotProduct_comm (star u), ← EuclideanSpace.inner_toLp_toLp]
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 u)

private lemma isUnitVector_iff_norm (u : Fin d → ℂ) :
    IsUnitVector u ↔ ‖WithLp.toLp 2 u‖ = 1 := by
  change star u ⬝ᵥ u = 1 ↔ _
  rw [← vectorExpectation_one, vectorExpectation_one_eq_norm_sq]
  constructor
  · intro h
    have hh := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.one_re] at hh
    nlinarith [norm_nonneg (WithLp.toLp 2 u)]
  · intro h
    simp [h]

/-- The numerical range is compact, including when the dimension is zero. -/
theorem isCompact_numericalRange (A : Matrix (Fin d) (Fin d) ℂ) :
    IsCompact (numericalRange A) := by
  let f : EuclideanSpace ℂ (Fin d) → ℂ :=
    fun u => vectorExpectation A (WithLp.ofLp u)
  have hc : Continuous f :=
    (continuous_vectorExpectation A).comp (PiLp.continuous_ofLp 2 _)
  have hr : numericalRange A = f '' Metric.sphere 0 1 := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨WithLp.toLp 2 u, by
        simpa [Metric.mem_sphere, dist_zero_right] using (isUnitVector_iff_norm u).mp hu,
        rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨WithLp.ofLp u, (isUnitVector_iff_norm _).mpr (by
        simpa [Metric.mem_sphere, dist_zero_right] using hu), rfl⟩
  rw [hr]
  exact (isCompact_sphere _ _).image hc

private lemma conj_real (x : ℝ) : conj (x : ℂ) = (x : ℂ) := by simp

-- Rotating the ket changes the two cross terms by conjugate phases.
private lemma exists_phase_for_real_cross_term (a b : ℂ) :
    ∃ c : ℂ, conj c * c = 1 ∧ (c * a + conj c * b).im = 0 := by
  let z := a - conj b
  have him (c : ℂ) : (c * a + conj c * b).im = (c * z).im := by
    simp [z, Complex.mul_im, Complex.sub_re, Complex.sub_im]
    ring
  by_cases hz : z = 0
  · exact ⟨1, by simp, by rw [him, hz]; simp⟩
  · let c : ℂ := conj z / (‖z‖ : ℂ)
    have h₀ : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    have hq : conj z * z = (‖z‖ : ℂ) ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
    refine ⟨c, ?_, ?_⟩
    · simp only [c, map_div₀, conj_real, starRingEnd_self_apply]
      rw [div_mul_div_comm, mul_comm z (conj z), hq]
      field_simp
    · rw [him]
      have hp : c * z = (‖z‖ : ℂ) := by
        rw [show c * z = (conj z * z) / (‖z‖ : ℂ) by simp [c, div_mul_eq_mul_div], hq]
        field_simp
      simp [hp]

-- Interpolate an expectation of 0 with one of 1 after the affine change of coordinates.
private lemma exists_vectorExpectation_of_real (A : Matrix (Fin d) (Fin d) ℂ)
    (u v : Fin d → ℂ) (hu : IsUnitVector u) (hv : IsUnitVector v)
    (huA : vectorExpectation A u = 1) (hvA : vectorExpectation A v = 0)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x : Fin d → ℂ, IsUnitVector x ∧ vectorExpectation A x = (r : ℂ) := by
  obtain ⟨c, hc, hcross⟩ :=
    exists_phase_for_real_cross_term (expectationPair A u v) (expectationPair A v u)
  let v' := c • v
  have hv'A : vectorExpectation A v' = 0 := by
    rw [show v' = c • v from rfl, vectorExpectation_smul_vector, hvA, mul_zero]
  have hv' : IsUnitVector v' := by
    change star v' ⬝ᵥ v' = 1
    rw [← vectorExpectation_one]
    rw [show v' = c • v from rfl, vectorExpectation_smul_vector, hc, one_mul,
      vectorExpectation_one]
    exact hv
  have hcross' : (expectationPair A u v' + expectationPair A v' u).im = 0 := by
    simpa [v', expectationPair_smul_right, expectationPair_smul_left] using hcross
  let w (t : ℝ) := (t : ℂ) • u + ((1 - t : ℝ) : ℂ) • v'
  have hwc : Continuous w :=
    (Complex.continuous_ofReal.smul continuous_const).add
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul
        continuous_const)
  have hw0 : w 0 = v' := by simp [w]
  have hw1 : w 1 = u := by simp [w]
  have hwn (t : ℝ) : w t ≠ 0 := by
    intro ht
    by_cases hz : t = 0
    · have h := hv'
      rw [← hw0, ← hz, ht] at h
      simp [IsUnitVector] at h
    · have htc : (t : ℂ) ≠ 0 := by exact_mod_cast hz
      have hsum : (t : ℂ) • u + ((1 - t : ℝ) : ℂ) • v' = 0 := ht
      have hrel : (t : ℂ) • u = (-(↑(1 - t) : ℂ)) • v' := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left hsum
      have heq : u = ((t : ℂ)⁻¹ * (-(↑(1 - t) : ℂ))) • v' := by
        have h := congrArg (fun x : Fin d → ℂ => (t : ℂ)⁻¹ • x) hrel
        change (t : ℂ)⁻¹ • ((t : ℂ) • u) = _ at h
        rwa [smul_smul, smul_smul, inv_mul_cancel₀ htc, one_smul] at h
      have h := huA
      rw [heq, vectorExpectation_smul_vector, hv'A, mul_zero] at h
      exact zero_ne_one h
  have hreal (t : ℝ) : (vectorExpectation A (w t)).im = 0 := by
    change (expectationPair A (w t) (w t)).im = 0
    simp only [w, expectationPair_add_left, expectationPair_add_right,
      expectationPair_smul_left, expectationPair_smul_right, conj_real,
      show expectationPair A u u = 1 from huA,
      show expectationPair A v' v' = 0 from hv'A]
    have h := hcross'
    simp only [Complex.add_im] at h
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_im, mul_zero, zero_mul, add_zero, zero_add]
    linear_combination t * (1 - t) * h
  let q (t : ℝ) := (vectorExpectation (1 : Matrix (Fin d) (Fin d) ℂ) (w t)).re
  let g (t : ℝ) := (vectorExpectation A (w t)).re - r * q t
  have hgc : Continuous g :=
    (Complex.continuous_re.comp ((continuous_vectorExpectation A).comp hwc)).sub
      (continuous_const.mul
        (Complex.continuous_re.comp ((continuous_vectorExpectation 1).comp hwc)))
  have hg0 : g 0 = -r := by
    simp [g, q, hw0, hv'A, show vectorExpectation 1 v' = 1 from by
      rw [vectorExpectation_one]; exact hv']
  have hg1 : g 1 = 1 - r := by
    simp [g, q, hw1, huA, show vectorExpectation 1 u = 1 from by
      rw [vectorExpectation_one]; exact hu]
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    hgc.continuousOn (show (0 : ℝ) ∈ Set.Icc (g 0) (g 1) from
      ⟨by rw [hg0]; linarith [hr.1], by rw [hg1]; linarith [hr.2]⟩)
  have hq : q t = ‖WithLp.toLp 2 (w t)‖ ^ 2 := by
    change (vectorExpectation 1 (w t)).re = _
    rw [vectorExpectation_one_eq_norm_sq, Complex.ofReal_re]
  have hq0 : q t ≠ 0 := by
    rw [hq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (by simpa using hwn t))
  have hval : vectorExpectation A (w t) = (r : ℂ) * (q t : ℂ) := by
    apply Complex.ext
    · simpa [g, sub_eq_zero, Complex.mul_re] using ht
    · simp [hreal, Complex.mul_im]
  let a := (‖WithLp.toLp 2 (w t)‖ : ℂ)
  have hscale : conj (a⁻¹) * a⁻¹ = (q t : ℂ)⁻¹ := by
    simp only [a, map_inv₀, conj_real, ← mul_inv]
    rw [hq, Complex.ofReal_pow, pow_two]
  refine ⟨a⁻¹ • w t, ?_, ?_⟩
  · change star (a⁻¹ • w t) ⬝ᵥ (a⁻¹ • w t) = 1
    rw [← vectorExpectation_one]
    rw [vectorExpectation_smul_vector, hscale, vectorExpectation_one_eq_norm_sq, ← hq]
    exact inv_mul_cancel₀ (by exact_mod_cast hq0)
  · rw [vectorExpectation_smul_vector, hscale, hval, ← mul_assoc,
      mul_comm ((q t : ℂ)⁻¹) (r : ℂ), mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast hq0), mul_one]

/-- The Toeplitz–Hausdorff theorem: the numerical range is convex over the reals. -/
theorem convex_numericalRange (A : Matrix (Fin d) (Fin d) ℂ) :
    Convex ℝ (numericalRange A) := by
  rintro x ⟨u, hu, rfl⟩ y ⟨v, hv, rfl⟩ r s hr hs hrs
  let a := vectorExpectation A u
  let b := vectorExpectation A v
  change r • a + s • b ∈ numericalRange A
  by_cases hab : a = b
  · rw [← hab, ← add_smul, hrs, one_smul]
    exact ⟨u, hu, rfl⟩
  · have hd : a - b ≠ 0 := sub_ne_zero.mpr hab
    let B := (a - b)⁻¹ • (A - b • 1)
    have huB : vectorExpectation B u = 1 := by
      rw [show B = (a - b)⁻¹ • (A - b • 1) from rfl, vectorExpectation_affine _ _ _ _ hu]
      exact inv_mul_cancel₀ hd
    have hvB : vectorExpectation B v = 0 := by
      rw [show B = (a - b)⁻¹ • (A - b • 1) from rfl, vectorExpectation_affine _ _ _ _ hv]
      change (a - b)⁻¹ * (b - b) = 0
      simp
    obtain ⟨w, hw, hwB⟩ :=
      exists_vectorExpectation_of_real B u v hu hv huB hvB ⟨hr, by linarith⟩
    refine ⟨w, hw, ?_⟩
    rw [show B = (a - b)⁻¹ • (A - b • 1) from rfl, vectorExpectation_affine _ _ _ _ hw] at hwB
    have he := congrArg (fun z : ℂ => (a - b) * z) hwB
    simp only [← mul_assoc, mul_inv_cancel₀ hd, one_mul] at he
    have hs' : s = 1 - r := by linarith
    rw [hs', Complex.real_smul, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination he

/-- A pure projector pairs with a matrix by the expectation on its defining vector. -/
private theorem trace_mul_pureStateProj_eq_vectorExpectation
    (A : Matrix (Fin d) (Fin d) ℂ) (u : Fin d → ℂ) :
    (A * pureStateProj u).trace = vectorExpectation A u := by
  rw [pureStateProj, mul_vecMulVec, trace_vecMulVec, vectorExpectation,
    expectationPair, dotProduct_comm]
  rfl

/-- Every mixed-state expectation belongs to the numerical range. -/
theorem trace_mul_mem_numericalRange (A : Matrix (Fin d) (Fin d) ℂ)
    {B : Matrix (Fin d) (Fin d) ℂ} (hρ : B ∈ densityMatrices d) :
    (A * B).trace ∈ numericalRange A := by
  have hB := hρ.1
  let v (i : Fin d) : Fin d → ℂ := fun j => hB.1.eigenvectorUnitary j i
  let p := hB.1.eigenvalues
  have hp (i : Fin d) : 0 ≤ p i := hB.eigenvalues_nonneg i
  have ht : ∑ i, p i = 1 := by
    have h := hB.1.trace_eq_sum_eigenvalues
    change B.trace = ∑ i, (p i : ℂ) at h
    rw [hρ.2, ← Complex.ofReal_sum] at h
    exact_mod_cast h.symm
  have hv (i : Fin d) : IsUnitVector (v i) := eigenvectorUnitary_isUnitVector hB.1 i
  have hS : B = ∑ i, (p i : ℂ) • pureStateProj (v i) :=
    hB.eq_sum_eigenvalue_smul_eigenprojector
  have hE : (A * B).trace = ∑ i, p i • vectorExpectation A (v i) := by
    rw [hS, Matrix.mul_sum, trace_sum]
    simp only [Matrix.mul_smul, trace_smul, trace_mul_pureStateProj_eq_vectorExpectation,
      Complex.real_smul, smul_eq_mul]
  rw [hE]
  exact (convex_numericalRange A).sum_mem (fun i _ => hp i) ht
    (fun i _ => ⟨v i, hv i, rfl⟩)

/-- The numerical range is exactly the image of the density matrices under the trace pairing. -/
theorem numericalRange_eq_density_image (A : Matrix (Fin d) (Fin d) ℂ) :
    numericalRange A = (fun B => (A * B).trace) '' densityMatrices d := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨pureStateProj u, ⟨Matrix.posSemidef_vecMulVec_self_star u, ?_⟩,
      trace_mul_pureStateProj_eq_vectorExpectation A u⟩
    rw [trace_pureStateProj, dotProduct_comm]
    exact hu
  · rintro ⟨B, hB, rfl⟩
    exact trace_mul_mem_numericalRange A hB

/-- A pure state attains the smallest absolute trace pairing over all density matrices. -/
theorem exists_unit_vectorExpectation_min_norm (A : Matrix (Fin d) (Fin d) ℂ)
    (hd : 0 < d) :
    ∃ u : Fin d → ℂ, IsUnitVector u ∧
      ∀ B ∈ densityMatrices d, ‖vectorExpectation A u‖ ≤ ‖(A * B).trace‖ := by
  have hn : (numericalRange A).Nonempty := by
    let hI : (1 : Matrix (Fin d) (Fin d) ℂ).IsHermitian := isHermitian_one
    let u : Fin d → ℂ := fun j => hI.eigenvectorUnitary j ⟨0, hd⟩
    exact ⟨vectorExpectation A u, u, eigenvectorUnitary_isUnitVector hI ⟨0, hd⟩, rfl⟩
  obtain ⟨z, ⟨u, hu, rfl⟩, hz⟩ :=
    (isCompact_numericalRange A).exists_isMinOn hn continuous_norm.continuousOn
  exact ⟨u, hu, fun B hB => hz (trace_mul_mem_numericalRange A hB)⟩

end Matrix
