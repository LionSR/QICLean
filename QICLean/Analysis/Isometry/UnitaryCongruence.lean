/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# Congruence factorizations of symmetric and skew-symmetric unitary matrices

The two branches of the finite spectral-projector construction in CPSV17, Lemma
`lemma:conjclass-normalform-continuous`, give congruence factorizations of symmetric and
skew-symmetric unitary matrices (arXiv:1703.09188, lines 1054--1083).

For the skew branch, the spectral projectors of a normal matrix are defined by the continuous
functional calculus applied to point indicators. Transposition pairs the projector at `λ` with
the one at `-λ`, which supplies the paired projectors consumed by
`Matrix.exists_skew_unitary_congruence_of_paired_projectors`. The two branches combine into
`Matrix.exists_unitary_congruence_normalForm`.

Moved from TNLean, `TNLean/Algebra/UnitaryCongruence.lean`
at commit `49b78ed821` (Apache-2.0).
-/

@[expose] public section

noncomputable section

namespace Matrix

section FunctionalCalculus

open scoped Matrix.Norms.L2Operator

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The continuous functional calculus of a normal matrix commutes with transposition: on the
finite spectrum the function agrees with a polynomial. -/
theorem transpose_cfc (f : ℂ → ℂ) (x : Matrix m m ℂ) [hx : IsStarNormal x] :
    (cfc f x)ᵀ = cfc f xᵀ := by
  have hxt : IsStarNormal xᵀ := ⟨by
    simp only [commute_iff_eq, star_eq_conjTranspose,
      conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul]
    exact congrArg transpose hx.star_comm_self.eq.symm⟩
  let q : Polynomial ℂ := Lagrange.interpolate (finite_spectrum x).toFinset id f
  have hq : Set.EqOn f (fun z ↦ q.eval z) (spectrum ℂ x) := fun z hz ↦
    (Lagrange.eval_interpolate_at_node f (Set.injOn_id _)
      ((finite_spectrum x).mem_toFinset.2 hz)).symm
  rw [cfc_congr hq, cfc_congr (a := xᵀ) (hq.mono (spectrum_transpose x).subset),
    cfc_polynomial q x, cfc_polynomial q xᵀ]
  simp only [Polynomial.aeval_eq_sum_range, transpose_sum, transpose_smul, transpose_pow]

/-- A complex symmetric unitary matrix has a symmetric unitary square root.

This is the symmetric branch of CPSV17, Lemma `lemma:conjclass-normalform-continuous`
(arXiv:1703.09188, lines 1054--1064). -/
theorem exists_symmetric_unitary_squareRoot {n : ℕ}
    (x : Matrix (Fin n) (Fin n) ℂ)
    (hx : x ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hsym : x.transpose = x) :
    ∃ S : Matrix (Fin n) (Fin n) ℂ,
      S.transpose = S ∧
      S ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      x = S.transpose * S := by
  have hnormal : IsStarNormal x := isStarNormal_of_mem_unitary hx
  have hcont (f : ℂ → ℂ) : ContinuousOn f (spectrum ℂ x) := (finite_spectrum x).continuousOn f
  have hsq (z : ℂ) : Complex.sqrt z * Complex.sqrt z = z := by
    rw [← pow_two]
    exact Complex.cpow_nat_inv_pow z two_ne_zero
  have hS : (cfc Complex.sqrt x)ᵀ = cfc Complex.sqrt x := by rw [transpose_cfc, hsym]
  refine ⟨cfc Complex.sqrt x, hS, (cfc_unitary_iff _ x hnormal (hcont _)).2 fun z hz ↦ ?_, ?_⟩
  · have h : ‖Complex.sqrt z‖ ^ 2 = 1 := by
      rw [← norm_pow, pow_two, hsq, spectrum.norm_eq_one_of_unitary hx hz]
    rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, h, RCLike.ofReal_one]
  · rw [hS, ← cfc_mul _ _ x (hcont _) (hcont _)]
    simp only [hsq, cfc_id' ℂ x]

end FunctionalCalculus

end Matrix

namespace Matrix

variable {ι κ m : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype m]

/-- Multiplication of sums weighted by a family of orthogonal idempotents reduces
pointwise to multiplication of their weights. -/
theorem weighted_sum_mul_weighted_sum
    (Q : ι → Matrix m m ℂ)
    (hQmul : ∀ a b, Q a * Q b = if a = b then Q a else 0)
    (u v : ι → ℂ) :
    (∑ a, u a • Q a) * (∑ a, v a • Q a) = ∑ a, (u a * v a) • Q a := by
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hQmul,
    smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_comm]

variable [DecidableEq m]

/-- A sum of mutually orthogonal Hermitian idempotents with unit-modulus weights is unitary
when the idempotents sum to the identity. -/
theorem weighted_sum_mem_unitaryGroup
    (Q : ι → Matrix m m ℂ)
    (hQstar : ∀ a, (Q a)ᴴ = Q a)
    (hQmul : ∀ a b, Q a * Q b = if a = b then Q a else 0)
    (hQsum : ∑ a, Q a = 1)
    (u : ι → ℂ)
    (hu : ∀ a, ‖u a‖ = 1) :
    (∑ a, u a • Q a) ∈ Matrix.unitaryGroup m ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_sum, ← hQsum]
  simp_rw [conjTranspose_smul, hQstar]
  rw [weighted_sum_mul_weighted_sum Q hQmul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Complex.star_def, Complex.conj_mul', hu, Complex.ofReal_one, one_pow, one_smul]

/-- If `H` is a Hermitian involution of trace zero, then `i • H` has determinant one.

The eigenvalues of `H` are `±1` with sum zero, so the eigenvalues of `i • H` are `±i` in equal
numbers. This is the determinant step of the skew branch of CPSV17, Lemma
`lemma:conjclass-normalform-continuous` (arXiv:1703.09188, lines 1081--1083). -/
theorem IsHermitian.det_I_smul_eq_one {H : Matrix m m ℂ} (hH : H.IsHermitian)
    (hHH : H * H = 1) (htr : H.trace = 0) :
    (Complex.I • H).det = 1 := by
  have hev (j : m) : hH.eigenvalues j = 1 ∨ hH.eigenvalues j = -1 := by
    rw [← mul_self_eq_one_iff]
    set v := ⇑(hH.eigenvectorBasis j)
    have hv : v ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 <| hH.eigenvectorBasis.orthonormal.ne_zero j
    have hHv := hH.mulVec_eigenvectorBasis j
    have h1 : (H * H) *ᵥ v = (hH.eigenvalues j * hH.eigenvalues j) • v := by
      rw [← mulVec_mulVec, hHv, mulVec_smul, hHv, smul_smul]
    rw [hHH, one_mulVec] at h1
    exact smul_left_injective ℝ hv (h1.symm.trans (one_smul ℝ v).symm)
  have hexp (j : m) : Complex.I * (hH.eigenvalues j : ℂ) =
      Complex.exp ((Real.pi : ℂ) / 2 * Complex.I * (hH.eigenvalues j : ℂ)) := by
    rcases hev j with h | h
    · rw [h]
      simp
    · rw [h]
      push_cast
      rw [show (Real.pi : ℂ) / 2 * Complex.I * -1 = -Real.pi / 2 * Complex.I by ring,
        Complex.exp_neg_pi_div_two_mul_I]
      ring
  rw [det_smul, hH.det_eq_prod_eigenvalues, Fintype.card, ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  refine (Finset.prod_congr rfl fun j _ ↦ hexp j).trans ?_
  rw [← Complex.exp_sum, ← Finset.mul_sum]
  refine (congrArg (fun z ↦ Complex.exp (_ * z)) hH.trace_eq_sum_eigenvalues.symm).trans ?_
  rw [htr, mul_zero, Complex.exp_zero]

/-- The phase identity behind `x = Sᵀ Λ S` in CPSV17, Lemma
`lemma:conjclass-normalform-continuous`: `e^{-iπ/4} e^{-ir/2} i e^{-iπ/4} e^{-ir/2} = e^{-ir}`. -/
private theorem skew_congruence_phase (r : ℝ) :
    Complex.exp (-((Real.pi : ℂ) / 4) * Complex.I) *
        (Complex.exp (-((r : ℂ) / 2) * Complex.I) *
          (Complex.I * (Complex.exp (-((Real.pi : ℂ) / 4) * Complex.I) *
            Complex.exp (-((r : ℂ) / 2) * Complex.I)))) =
      Complex.exp (-(r : ℂ) * Complex.I) := by
  suffices h : ∀ c, Complex.exp ((Real.pi : ℂ) / 2 * Complex.I) = c →
      Complex.exp (-((Real.pi : ℂ) / 4) * Complex.I) * (Complex.exp (-((r : ℂ) / 2) * Complex.I) *
        (c * (Complex.exp (-((Real.pi : ℂ) / 4) * Complex.I) *
          Complex.exp (-((r : ℂ) / 2) * Complex.I)))) = Complex.exp (-(r : ℂ) * Complex.I) from
    h _ Complex.exp_pi_div_two_mul_I
  rintro _ rfl
  simp only [← Complex.exp_add]
  ring_nf

/-- The same phase identity with `-i` in place of `i`. -/
private theorem skew_congruence_phase_neg (r : ℝ) :
    Complex.exp (-((Real.pi : ℂ) / 4) * Complex.I) *
        (Complex.exp (-((r : ℂ) / 2) * Complex.I) *
          (-Complex.I * (Complex.exp (-((Real.pi : ℂ) / 4) * Complex.I) *
            Complex.exp (-((r : ℂ) / 2) * Complex.I)))) =
      -Complex.exp (-(r : ℂ) * Complex.I) := by
  rw [← skew_congruence_phase]
  ring

/-- Assemble the skew-symmetric branch of the unitary congruence normal form from the paired
spectral projectors in CPSV17, Lemma `lemma:conjclass-normalform-continuous`
(arXiv:1703.09188, lines 1066--1083).

The two summands of `Sum κ κ` index `P_E` and `P_Eᵀ`. The hypotheses say that these form a
complete orthogonal family of Hermitian projectors. The witnesses are exactly
`S = exp (-iπ/4) ∑_E exp (-iE/2) (P_E + P_Eᵀ)` and
`Λ = i ∑_E (P_E - P_Eᵀ)` from the paper. The determinant of `Λ` is one because its
eigenvalues come in pairs `±i` (lines 1081--1083): `Λ = i H` with `H = ∑_E (P_E - P_Eᵀ)` a
Hermitian involution of trace zero. -/
theorem exists_skew_unitary_congruence_of_paired_projectors
    (P : κ → Matrix m m ℂ)
    (E : κ → ℝ)
    (hPstar : ∀ k, (P k)ᴴ = P k)
    (hPmul : ∀ a b : Sum κ κ,
      Sum.elim P (fun k ↦ (P k).transpose) a *
          Sum.elim P (fun k ↦ (P k).transpose) b =
        if a = b then Sum.elim P (fun k ↦ (P k).transpose) a else 0)
    (hPsum : ∑ a : Sum κ κ, Sum.elim P (fun k ↦ (P k).transpose) a = 1) :
    let x := ∑ k, Complex.exp (-(E k : ℂ) * Complex.I) • (P k - (P k).transpose)
    ∃ S Λ : Matrix m m ℂ,
      S = Complex.exp (-((Real.pi : ℂ) / 4) * Complex.I) •
          ∑ k, Complex.exp (-((E k : ℂ) / 2) * Complex.I) •
            (P k + (P k).transpose) ∧
      Λ = Complex.I • ∑ k, (P k - (P k).transpose) ∧
      S.transpose = S ∧
      S ∈ Matrix.unitaryGroup m ℂ ∧
      Λ.map (starRingEnd ℂ) = Λ ∧
      Λ.transpose = -Λ ∧
      Λ ∈ Matrix.unitaryGroup m ℂ ∧
      Λ.det = 1 ∧
      x = S.transpose * Λ * S := by
  let Q : Sum κ κ → Matrix m m ℂ :=
    Sum.elim P (fun k ↦ (P k).transpose)
  let s : Sum κ κ → ℂ := fun a ↦
    Complex.exp (-((Real.pi : ℂ) / 4) * Complex.I) *
      Complex.exp (-((E (Sum.elim id id a) : ℂ) / 2) * Complex.I)
  let l : Sum κ κ → ℂ := Sum.elim (fun _ ↦ Complex.I) (fun _ ↦ -Complex.I)
  let S : Matrix m m ℂ := ∑ a, s a • Q a
  let Λ : Matrix m m ℂ := ∑ a, l a • Q a
  have hQstar : ∀ a, (Q a)ᴴ = Q a := by
    rintro (k | k)
    · exact hPstar k
    · exact (conjTranspose_transpose_eq_transpose_conjTranspose _).trans
        (congrArg transpose (hPstar k))
  have hs_formula :
      S = Complex.exp (-((Real.pi : ℂ) / 4) * Complex.I) •
          ∑ k, Complex.exp (-((E k : ℂ) / 2) * Complex.I) •
            (P k + (P k).transpose) := by
    simp only [S, Fintype.sum_sum_type, s, Q, Sum.elim_inl, Sum.elim_inr, id_eq, Finset.smul_sum,
      smul_add, smul_smul, Finset.sum_add_distrib]
  have hl_formula : Λ = Complex.I • ∑ k, (P k - (P k).transpose) := by
    simp only [Λ, Fintype.sum_sum_type, l, Q, Sum.elim_inl, Sum.elim_inr, Finset.smul_sum, smul_sub,
      Finset.sum_sub_distrib, neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  have hS_transpose : S.transpose = S := by
    rw [hs_formula]
    simp only [transpose_smul, transpose_sum, transpose_add, transpose_transpose, add_comm]
  have hs_norm (a : Sum κ κ) : ‖s a‖ = 1 := by
    simp only [s, norm_mul]
    rw [Complex.norm_exp, Complex.norm_exp]
    simp
  have hS_unitary : S ∈ Matrix.unitaryGroup m ℂ :=
    weighted_sum_mem_unitaryGroup Q hQstar hPmul hPsum s hs_norm
  have hΛ_transpose : Λ.transpose = -Λ := by
    simp only [hl_formula, transpose_smul, transpose_sum, transpose_sub, transpose_transpose,
      ← smul_neg, ← Finset.sum_neg_distrib, neg_sub]
  have hΛ_star : Λᴴ = -Λ := by
    simp only [Λ, conjTranspose_sum, conjTranspose_smul, hQstar, ← Finset.sum_neg_distrib,
      ← neg_smul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    cases a <;> simp [l]
  have hΛ_real : Λ.map (starRingEnd ℂ) = Λ := by
    change Λ.map star = Λ
    rw [← conjTranspose_transpose, hΛ_star, transpose_neg, hΛ_transpose, neg_neg]
  have hΛ_unitary : Λ ∈ Matrix.unitaryGroup m ℂ :=
    weighted_sum_mem_unitaryGroup Q hQstar hPmul hPsum l fun a ↦ by cases a <;> simp [l]
  have hΛ_det : Λ.det = 1 := by
    have hH : Λ = Complex.I • (-Complex.I • Λ) := by simp [smul_smul]
    have hΛΛ : Λ * Λ = -1 := by
      rw [← mem_unitaryGroup_iff'.1 hΛ_unitary, star_eq_conjTranspose, hΛ_star, Matrix.neg_mul,
        neg_neg]
    have htr : Λ.trace = 0 := self_eq_neg.1 (by rw [← trace_neg, ← hΛ_transpose, trace_transpose])
    rw [hH]
    refine IsHermitian.det_I_smul_eq_one ?_ ?_ (by rw [trace_smul, htr, smul_zero])
    · rw [IsHermitian, conjTranspose_smul, hΛ_star]
      simp
    · rw [smul_mul_smul_comm, hΛΛ]
      simp
  have hfactor :
      (∑ k, Complex.exp (-(E k : ℂ) * Complex.I) • (P k - (P k).transpose)) =
        S.transpose * Λ * S := by
    rw [hS_transpose]
    dsimp only [S, Λ]
    rw [weighted_sum_mul_weighted_sum Q hPmul,
      weighted_sum_mul_weighted_sum Q hPmul]
    rw [Fintype.sum_sum_type]
    simp only [s, l, Q, Sum.elim_inl, Sum.elim_inr, id_eq, mul_assoc]
    simp_rw [skew_congruence_phase, skew_congruence_phase_neg, smul_sub]
    rw [Finset.sum_sub_distrib, sub_eq_add_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [neg_smul]
  exact ⟨S, Λ, hs_formula, hl_formula, hS_transpose, hS_unitary, hΛ_real,
    hΛ_transpose, hΛ_unitary, hΛ_det, hfactor⟩

end Matrix

section SkewSpectralPairs

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The spectral projector of a square complex matrix at `μ ∈ ℂ`: the continuous functional
calculus applied to the indicator function of the point `μ`. For a normal matrix this is the
orthogonal projector onto the `μ`-eigenspace, and it vanishes when `μ` is not an eigenvalue.
These are the projectors `P_E` of the spectral decompositions in CPSV17, Lemma
`lemma:conjclass-normalform-continuous` (arXiv:1703.09188, lines 1054--1070). -/
def spectralProjector (x : Matrix m m ℂ) (μ : ℂ) : Matrix m m ℂ :=
  cfc (fun z : ℂ ↦ if z = μ then (1 : ℂ) else 0) x

/-- Spectral projectors are Hermitian, since the indicator function of a point is real. -/
lemma conjTranspose_spectralProjector (x : Matrix m m ℂ) (μ : ℂ) :
    (spectralProjector x μ)ᴴ = spectralProjector x μ := by
  change star (cfc _ x) = cfc _ x
  rw [← cfc_star]
  congr 1
  funext z
  split_ifs <;> simp

/-- Spectral projectors of a normal matrix are idempotent, and those at distinct points are
mutually orthogonal. -/
lemma spectralProjector_mul (x : Matrix m m ℂ) [IsStarNormal x] (μ ν : ℂ) :
    spectralProjector x μ * spectralProjector x ν =
      if μ = ν then spectralProjector x μ else 0 := by
  have hspec := Matrix.finite_spectrum x
  unfold spectralProjector
  rw [← cfc_mul _ _ x (hspec.continuousOn _) (hspec.continuousOn _)]
  split_ifs with h
  · subst h
    congr 1
    funext z
    split_ifs <;> simp
  · rw [← cfc_zero ℂ x]
    congr 1
    funext z
    split_ifs <;> simp_all

/-- The spectral projectors of a normal matrix over its finite spectrum sum to the identity. -/
lemma sum_spectralProjector (x : Matrix m m ℂ) [IsStarNormal x] :
    ∑ μ ∈ (Matrix.finite_spectrum x).toFinset, spectralProjector x μ = 1 := by
  have hspec := Matrix.finite_spectrum x
  unfold spectralProjector
  rw [← cfc_sum _ x _ (fun _ _ ↦ hspec.continuousOn _), ← cfc_one ℂ x]
  refine cfc_congr fun z hz ↦ ?_
  simp [Finset.sum_apply, hspec.mem_toFinset.mpr hz]

/-- A normal matrix is the sum of its spectral values weighted by its spectral projectors. -/
lemma sum_smul_spectralProjector (x : Matrix m m ℂ) [IsStarNormal x] :
    ∑ μ ∈ (Matrix.finite_spectrum x).toFinset, μ • spectralProjector x μ = x := by
  have hspec := Matrix.finite_spectrum x
  unfold spectralProjector
  simp_rw [← cfc_smul (R := ℂ) _ _ x (hspec.continuousOn _)]
  rw [← cfc_sum _ x _ (fun _ _ ↦ hspec.continuousOn _)]
  conv_rhs => rw [← cfc_id' ℂ x]
  refine cfc_congr fun z hz ↦ ?_
  simp [Finset.sum_apply, hspec.mem_toFinset.mpr hz]

/-- The spectrum of a complex matrix with `xᵀ = -x` is symmetric under `z ↦ -z`. -/
theorem neg_mem_spectrum_of_transpose_eq_neg {x : Matrix m m ℂ} (hskew : xᵀ = -x) {z : ℂ}
    (hz : z ∈ spectrum ℂ x) : -z ∈ spectrum ℂ x := by
  rw [← spectrum_transpose, hskew, ← spectrum.neg_eq]
  simpa using hz

/-- For a normal matrix with `xᵀ = -x`, transposition sends the spectral projector at `μ` to
the spectral projector at `-μ`.

The transpose is the functional calculus of the indicator of `μ` at `xᵀ = -x`, which is the
indicator of `-μ` at `x`. This is the pairing `P_E ↔ P_Eᵀ` in the skew branch of CPSV17, Lemma
`lemma:conjclass-normalform-continuous` (arXiv:1703.09188, lines 1066--1070). -/
lemma transpose_spectralProjector_of_transpose_eq_neg (x : Matrix m m ℂ) [IsStarNormal x]
    (hskew : xᵀ = -x) (μ : ℂ) :
    (spectralProjector x μ)ᵀ = spectralProjector x (-μ) := by
  rw [spectralProjector, transpose_cfc, hskew,
    ← cfc_comp_neg _ x (((finite_spectrum x).image _).continuousOn _)]
  simp only [spectralProjector, neg_eq_iff_eq_neg]

end Matrix

/-- A nonzero complex number has argument in `(-π, 0]` exactly when its negative does not.

This selects one member of each pair `{λ, -λ}` of spectral values in the skew branch of
CPSV17, Lemma `lemma:conjclass-normalform-continuous` (arXiv:1703.09188, lines 1066--1070). -/
theorem Complex.arg_nonpos_iff_not_arg_neg_nonpos {z : ℂ} (hz : z ≠ 0) :
    Complex.arg z ≤ 0 ↔ ¬ Complex.arg (-z) ≤ 0 := by
  have key (w : ℂ) : Complex.arg w ≤ 0 ↔ w.im < 0 ∨ (0 ≤ w.re ∧ w.im = 0) := by
    rw [le_iff_lt_or_eq, Complex.arg_neg_iff, Complex.arg_eq_zero_iff]
  rw [key, key, Complex.neg_re, Complex.neg_im]
  have hz' : ¬ (z.re = 0 ∧ z.im = 0) := fun h ↦ hz (Complex.ext h.1 h.2)
  grind

namespace Matrix

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The paired spectral data of a complex skew-symmetric unitary matrix.

If `x` is unitary and `xᵀ = -x`, there are a finite index set `κ`, Hermitian projectors `P k`,
and angles `E k ∈ [0, π)` such that the family `{P k, (P k)ᵀ}` is a complete orthogonal family
of projectors and `x = ∑ k, exp (-i E k) • (P k - (P k)ᵀ)`. The unit half-phases of the source
are `exp (-i E k / 2)`. This is the spectral decomposition in the skew branch of CPSV17, Lemma
`lemma:conjclass-normalform-continuous` (arXiv:1703.09188, lines 1066--1074), and the
conclusions are exactly the hypotheses of `exists_skew_unitary_congruence_of_paired_projectors`.

The projector `P k` is the spectral projector of `x` at a spectral value `λ_k` with
`arg λ_k ∈ (-π, 0]`, and `E k = -arg λ_k`. Transposition sends the spectral projector at `λ`
to the one at `-λ`, and `λ ↦ -λ` has no fixed point on the spectrum because `x` is unitary,
so exactly one member of each pair `{λ, -λ}` is chosen. -/
lemma exists_paired_spectralProjectors_of_transpose_eq_neg
    (x : Matrix m m ℂ) (hx : x ∈ Matrix.unitaryGroup m ℂ) (hskew : xᵀ = -x) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (P : κ → Matrix m m ℂ) (E : κ → ℝ),
      (∀ k, E k ∈ Set.Ico 0 Real.pi) ∧
      (∀ k, (P k)ᴴ = P k) ∧
      (∀ a b : Sum κ κ,
        Sum.elim P (fun k ↦ (P k)ᵀ) a * Sum.elim P (fun k ↦ (P k)ᵀ) b =
          if a = b then Sum.elim P (fun k ↦ (P k)ᵀ) a else 0) ∧
      (∑ a : Sum κ κ, Sum.elim P (fun k ↦ (P k)ᵀ) a = 1) ∧
      x = ∑ k, Complex.exp (-(E k : ℂ) * Complex.I) • (P k - (P k)ᵀ) := by
  have hnormal : IsStarNormal x := isStarNormal_of_mem_unitary hx
  have hspec := Matrix.finite_spectrum x
  let σ := hspec.toFinset
  have hnorm {z : ℂ} (hz : z ∈ σ) : ‖z‖ = 1 :=
    spectrum.norm_eq_one_of_unitary hx (hspec.mem_toFinset.mp hz)
  have hne {z : ℂ} (hz : z ∈ σ) : z ≠ 0 := by
    intro h
    simpa [h] using hnorm hz
  have hneg {z : ℂ} (hz : z ∈ σ) : -z ∈ σ :=
    hspec.mem_toFinset.mpr
      (neg_mem_spectrum_of_transpose_eq_neg hskew (hspec.mem_toFinset.mp hz))
  let T : Finset ℂ := σ.filter fun z ↦ Complex.arg z ≤ 0
  have hT {z : ℂ} (hz : z ∈ T) : z ∈ σ ∧ Complex.arg z ≤ 0 := Finset.mem_filter.mp hz
  have hsplit (g : ℂ → Matrix m m ℂ) :
      ∑ z ∈ σ, g z = ∑ z ∈ T, g z + ∑ z ∈ T, g (-z) := by
    rw [← Finset.sum_filter_add_sum_filter_not σ (fun z ↦ Complex.arg z ≤ 0)]
    congr 1
    refine Finset.sum_nbij' (fun z ↦ -z) (fun z ↦ -z) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      have hz' := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨hneg hz'.1, ?_⟩
      have := (Complex.arg_nonpos_iff_not_arg_neg_nonpos (hne (hneg hz'.1))).mpr
      simp only [neg_neg] at this
      exact this hz'.2
    · intro z hz
      have hz' := hT hz
      refine Finset.mem_filter.mpr ⟨hneg hz'.1, ?_⟩
      exact (Complex.arg_nonpos_iff_not_arg_neg_nonpos (hne hz'.1)).mp hz'.2
    · intro z _; simp
    · intro z _; simp
    · intro z _; simp
  let κ := {z : ℂ // z ∈ T}
  let P : κ → Matrix m m ℂ := fun k ↦ spectralProjector x k.val
  let E : κ → ℝ := fun k ↦ -Complex.arg k.val
  let pt : Sum κ κ → ℂ := Sum.elim (fun k ↦ k.val) (fun k ↦ -k.val)
  have hQ (a : Sum κ κ) : Sum.elim P (fun k ↦ (P k)ᵀ) a = spectralProjector x (pt a) := by
    cases a with
    | inl k => rfl
    | inr k => exact transpose_spectralProjector_of_transpose_eq_neg x hskew k.val
  have hpt : Function.Injective pt := by
    have hcross (k l : κ) : k.val ≠ -l.val := by
      intro h
      have hk := hT k.property
      have hl := hT l.property
      have := (Complex.arg_nonpos_iff_not_arg_neg_nonpos (hne hl.1)).mp hl.2
      rw [← h] at this
      exact this hk.2
    rintro (k | k) (l | l) h <;> simp only [pt, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact absurd h (hcross k l)
    · exact absurd h.symm (hcross l k)
    · exact congrArg Sum.inr (Subtype.ext (neg_inj.mp h))
  refine ⟨κ, inferInstance, inferInstance, P, E, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨by simpa [E] using (hT k.property).2, ?_⟩
    have := Complex.neg_pi_lt_arg k.val
    simp only [E]
    linarith
  · intro k
    exact conjTranspose_spectralProjector x k.val
  · intro a b
    simp only [hQ]
    rw [spectralProjector_mul]
    exact if_congr hpt.eq_iff rfl rfl
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← sum_spectralProjector x, hsplit (spectralProjector x)]
    congr 1
    · exact Finset.sum_coe_sort T (spectralProjector x)
    · simp_rw [P, transpose_spectralProjector_of_transpose_eq_neg x hskew]
      exact Finset.sum_coe_sort T (fun z ↦ spectralProjector x (-z))
  · have hphase (k : κ) : Complex.exp (-(E k : ℂ) * Complex.I) = k.val := by
      have h := Complex.norm_mul_exp_arg_mul_I k.val
      rw [hnorm (hT k.property).1] at h
      simpa [E] using h
    simp_rw [hphase, P, transpose_spectralProjector_of_transpose_eq_neg x hskew]
    conv_lhs => rw [← sum_smul_spectralProjector x, hsplit]
    rw [Finset.sum_coe_sort T (fun z ↦ z • (spectralProjector x z - spectralProjector x (-z))),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [smul_sub, neg_smul, sub_eq_add_neg]

/-- Every complex skew-symmetric unitary matrix is congruent, by a symmetric unitary, to a
real skew-symmetric unitary of determinant one: `x = Sᵀ Λ S`.

This is the skew branch of CPSV17, Lemma `lemma:conjclass-normalform-continuous`
(arXiv:1703.09188, lines 1066--1083): the spectral data of
`exists_paired_spectralProjectors_of_transpose_eq_neg` are assembled by
`exists_skew_unitary_congruence_of_paired_projectors`. -/
lemma exists_skew_unitary_congruence
    (x : Matrix m m ℂ) (hx : x ∈ Matrix.unitaryGroup m ℂ) (hskew : xᵀ = -x) :
    ∃ S Λ : Matrix m m ℂ,
      Sᵀ = S ∧
      S ∈ Matrix.unitaryGroup m ℂ ∧
      Λ.map (starRingEnd ℂ) = Λ ∧
      Λᵀ = -Λ ∧
      Λ ∈ Matrix.unitaryGroup m ℂ ∧
      Λ.det = 1 ∧
      x = Sᵀ * Λ * S := by
  obtain ⟨κ, _, _, P, E, -, hPstar, hPmul, hPsum, hxP⟩ :=
    exists_paired_spectralProjectors_of_transpose_eq_neg x hx hskew
  obtain ⟨S, Λ, -, -, hS, hSu, hΛr, hΛt, hΛu, hΛd, hfac⟩ :=
    exists_skew_unitary_congruence_of_paired_projectors P E hPstar hPmul hPsum
  exact ⟨S, Λ, hS, hSu, hΛr, hΛt, hΛu, hΛd, hxP.trans hfac⟩

variable {n : ℕ}

/-- A complex unitary matrix with `xᵀ = x` or `xᵀ = -x` has the form `x = Sᵀ Λ S`, where `S`
is symmetric and unitary and `Λ` is real with determinant one; `Λ` is symmetric when `x` is
symmetric and skew-symmetric when `x` is skew-symmetric.

This is CPSV17, Lemma `lemma:conjclass-normalform-continuous` (arXiv:1703.09188,
lines 1045--1083). In the symmetric branch `Λ = 1`; the skew branch is
`exists_skew_unitary_congruence`. -/
lemma exists_unitary_congruence_normalForm
    (x : Matrix (Fin n) (Fin n) ℂ) (hx : x ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hsymm : xᵀ = x ∨ xᵀ = -x) :
    ∃ S Λ : Matrix (Fin n) (Fin n) ℂ,
      Sᵀ = S ∧
      S ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      Λ.map (starRingEnd ℂ) = Λ ∧
      (xᵀ = x → Λᵀ = Λ) ∧
      (xᵀ = -x → Λᵀ = -Λ) ∧
      Λ.det = 1 ∧
      x = Sᵀ * Λ * S := by
  have hdeg (hs : xᵀ = x) (ha : xᵀ = -x) : Subsingleton (Matrix (Fin n) (Fin n) ℂ) := by
    have hx0 : x = 0 := by
      ext i j
      have h := congrFun (congrFun (hs.symm.trans ha) i) j
      simp only [Matrix.neg_apply] at h
      simp only [Matrix.zero_apply]
      linear_combination h / 2
    have h1 := Matrix.mem_unitaryGroup_iff.mp hx
    rw [hx0, zero_mul] at h1
    exact subsingleton_of_zero_eq_one h1
  rcases hsymm with hs | ha
  · obtain ⟨S, hS, hSu, hxS⟩ := exists_symmetric_unitary_squareRoot x hx hs
    refine ⟨S, 1, hS, hSu, by simp, fun _ ↦ Matrix.transpose_one, fun ha ↦ ?_, Matrix.det_one,
      by rw [Matrix.mul_one]; exact hxS⟩
    have := hdeg hs ha
    exact Subsingleton.elim _ _
  · obtain ⟨S, Λ, hS, hSu, hΛr, hΛt, hΛu, hΛd, hfac⟩ := exists_skew_unitary_congruence x hx ha
    refine ⟨S, Λ, hS, hSu, hΛr, fun hs ↦ ?_, fun _ ↦ hΛt, hΛd, hfac⟩
    have := hdeg hs ha
    exact Subsingleton.elim _ _

end Matrix

end SkewSpectralPairs
