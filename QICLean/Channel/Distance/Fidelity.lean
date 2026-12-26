/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.TraceNorm.KroneckerTraceNorm
public import QICLean.Analysis.TraceNorm.PureStateTraceDistance
public import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
public import QICLean.Analysis.TraceNorm.TraceDistance
public import QICLean.Channel.Basic
public import QICLean.Channel.Schmidt.UhlmannIsometry
public import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
public import QICLean.Analysis.TraceNorm.RectangularTraceNorm
public import QICLean.Analysis.TraceNorm.TraceNormAbs
public import QICLean.Channel.Schmidt.MaximalOverlap
public import QICLean.Channel.Schmidt.Rank
public import QICLean.Analysis.Isometry.FramePerturbation

/-!
# Fidelity of finite-dimensional states

This file develops the root fidelity $F(\rho,\sigma)=\lVert\sqrt\rho\sqrt\sigma\rVert_1$
(`Matrix.rootFidelity`) through purifications. A purification of `ρ` on `A × R` is a vector
`ψ` with $\operatorname{tr}_R\lvert\psi\rangle\langle\psi\rvert=\rho$.

## Main definitions

* `Matrix.pureFidelity` — $\lvert\langle\psi|\phi\rangle\rvert$ (Definition 1.6).

## Main results

* `Matrix.partialTraceRight_eq_iff_exists_unitary` — Uhlmann's theorem on the unitary
  freedom of purifications (Theorem 1.2).
* `Matrix.norm_star_dotProduct_le_rootFidelity` — every overlap of purifications is at most
  the root fidelity, for purifying systems of any size.
* `Matrix.isGreatest_norm_star_dotProduct_purification` — the root fidelity is the largest
  overlap of purifications (Definition 1.7 and Theorem 1.8).
* `Matrix.rootFidelity_eq_re_trace_sqrt` — $F(\rho,\sigma)=\operatorname{tr}
  \sqrt{\sqrt\rho\,\sigma\sqrt\rho}$ (Theorem 1.8).
* `Matrix.rootFidelity_comm`, `Matrix.rootFidelity_le_one`,
  `Matrix.rootFidelity_eq_one_iff`, `Matrix.rootFidelity_eq_zero_iff`,
  `Matrix.rootFidelity_unitary_conj`, `Matrix.rootFidelity_kronecker`,
  `Matrix.rootFidelity_pure_left` — the listed properties 1–5 of the fidelity.
* `Matrix.traceDistance_le_sqrt_one_sub_rootFidelity_sq` — the upper Fuchs–van de Graaf
  inequality (Eq. (1.3), right half).
* `Matrix.rootFidelity_le_rootFidelity_map` — monotonicity of the fidelity under channels.

## References

* R. Trivedi, *NAT3045: Quantum error correction and fault tolerance* (Summer 2026),
  Preliminaries: Quantum Information, Section 1.1 (Definition 1.1, Theorem 1.2) and
  Section 1.2 (Definitions 1.6, 1.7, Theorem 1.8, the properties of the fidelity and
  Eq. (1.3)).
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace Matrix

/-! ### Square roots of positive matrices -/

section Sqrt

variable {n : Type*} [Fintype n] [DecidableEq n]

set_option linter.unusedDecidableInType false in
/-- The positive square root is Hermitian. -/
private theorem sqrt_conjTranspose (ρ : Matrix n n ℂ) : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
  (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq

/-- The root fidelity is the trace norm of $\sqrt\rho\sqrt\sigma$ on the original index
type. -/
theorem rootFidelity_eq_traceNorm (ρ σ : Matrix n n ℂ) :
    rootFidelity ρ σ = traceNorm (CFC.sqrt ρ * CFC.sqrt σ) := by
  rw [rootFidelity, traceNorm_reindex]

/-- **Symmetry** of the fidelity, $F(\rho,\sigma)=F(\sigma,\rho)$ (property 1).

Source: Trivedi, NAT3045 (2026), Preliminaries, Remark after Theorem 1.9, item 1. -/
theorem rootFidelity_comm (ρ σ : Matrix n n ℂ) : rootFidelity ρ σ = rootFidelity σ ρ := by
  rw [rootFidelity_eq_traceNorm, rootFidelity_eq_traceNorm,
    ← traceNorm_conjTranspose, conjTranspose_mul, sqrt_conjTranspose,
    sqrt_conjTranspose]

/-- **Uhlmann's fidelity formula** (Theorem 1.8):
$F(\rho,\sigma)=\operatorname{Re}\operatorname{tr}\sqrt{\sqrt\rho\,\sigma\sqrt\rho}$ for
positive semidefinite `σ`; the trace is real since the square root is positive.

Source: Trivedi, NAT3045 (2026), Preliminaries, Theorem 1.8. -/
theorem rootFidelity_eq_re_trace_sqrt (ρ : Matrix n n ℂ) {σ : Matrix n n ℂ}
    (hσ : σ.PosSemidef) :
    rootFidelity ρ σ = (CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ)).trace.re := by
  rw [rootFidelity_comm, rootFidelity_eq_traceNorm,
    traceNorm_eq_re_trace_sqrt_gram, conjTranspose_mul, sqrt_conjTranspose,
    sqrt_conjTranspose]
  rw [show CFC.sqrt ρ * CFC.sqrt σ * (CFC.sqrt σ * CFC.sqrt ρ) =
      CFC.sqrt ρ * σ * CFC.sqrt ρ by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt σ), CFC.sqrt_mul_sqrt_self σ hσ.nonneg,
      Matrix.mul_assoc]]

/-- The trace in Uhlmann's formula is the (real) root fidelity. -/
theorem trace_sqrt_eq_rootFidelity (ρ : Matrix n n ℂ) {σ : Matrix n n ℂ}
    (hσ : σ.PosSemidef) :
    (CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ)).trace = (rootFidelity ρ σ : ℂ) := by
  rw [rootFidelity_eq_re_trace_sqrt ρ hσ]
  have h := (nonneg_iff_posSemidef.mp
    (CFC.sqrt_nonneg (CFC.sqrt ρ * σ * CFC.sqrt ρ))).trace_nonneg
  exact Complex.ext (Complex.ofReal_re _)
    (by rw [Complex.ofReal_im]; exact (Complex.nonneg_iff.mp h).2.symm)

/-- The fidelity of a positive semidefinite matrix with itself is its trace. -/
theorem rootFidelity_self {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    rootFidelity ρ ρ = ρ.trace.re := by
  rw [rootFidelity_eq_traceNorm, CFC.sqrt_mul_sqrt_self ρ hρ.nonneg,
    traceNorm_eq_re_trace_of_posSemidef hρ]

/-- **Vanishing fidelity** (property 2): for positive semidefinite `ρ, σ`, `F(ρ, σ) = 0`
exactly when `ρ σ = 0`, that is, when the supports of `ρ` and `σ` are orthogonal.

Source: Trivedi, NAT3045 (2026), Preliminaries, Remark after Theorem 1.9, item 2. -/
theorem rootFidelity_eq_zero_iff {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) : rootFidelity ρ σ = 0 ↔ ρ * σ = 0 := by
  rw [rootFidelity_eq_traceNorm, traceNorm_eq_zero_iff]
  constructor
  · intro h
    rw [← CFC.sqrt_mul_sqrt_self ρ hρ.nonneg, ← CFC.sqrt_mul_sqrt_self σ hσ.nonneg,
      Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt ρ) (CFC.sqrt σ), h, Matrix.zero_mul,
      Matrix.mul_zero]
  · intro h
    rw [← trace_conjTranspose_mul_self_eq_zero_iff, conjTranspose_mul, sqrt_conjTranspose,
      sqrt_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt ρ),
      CFC.sqrt_mul_sqrt_self ρ hρ.nonneg, trace_mul_comm, Matrix.mul_assoc,
      CFC.sqrt_mul_sqrt_self σ hσ.nonneg, h, trace_zero]

/-- The square root of a unitary conjugate is the unitary conjugate of the square root. -/
private theorem sqrt_unitary_conj {ρ U : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hU : U ∈ unitaryGroup n ℂ) :
    CFC.sqrt (U * ρ * Uᴴ) = U * CFC.sqrt ρ * Uᴴ := by
  have hUU : Uᴴ * U = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.1 hU
  have hs := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  apply CFC.sqrt_unique
  · rw [show U * CFC.sqrt ρ * Uᴴ * (U * CFC.sqrt ρ * Uᴴ) =
        U * CFC.sqrt ρ * (Uᴴ * U) * CFC.sqrt ρ * Uᴴ by simp only [Matrix.mul_assoc],
      hUU, Matrix.mul_one, Matrix.mul_assoc U, CFC.sqrt_mul_sqrt_self ρ hρ.nonneg,
      Matrix.mul_assoc]
  · exact (hs.mul_mul_conjTranspose_same U).nonneg

/-- **Unitary invariance** (property 3): $F(U\rho U^\dagger,U\sigma U^\dagger)=F(\rho,\sigma)$.

Source: Trivedi, NAT3045 (2026), Preliminaries, Remark after Theorem 1.9, item 3. -/
theorem rootFidelity_unitary_conj {ρ σ U : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (hU : U ∈ unitaryGroup n ℂ) :
    rootFidelity (U * ρ * Uᴴ) (U * σ * Uᴴ) = rootFidelity ρ σ := by
  have hUU : Uᴴ * U = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.1 hU
  rw [rootFidelity_eq_traceNorm, rootFidelity_eq_traceNorm,
    sqrt_unitary_conj hρ hU, sqrt_unitary_conj hσ hU,
    show U * CFC.sqrt ρ * Uᴴ * (U * CFC.sqrt σ * Uᴴ) =
      U * (CFC.sqrt ρ * CFC.sqrt σ) * Uᴴ by
        simp only [← Matrix.mul_assoc]
        rw [Matrix.mul_assoc (U * CFC.sqrt ρ), hUU, Matrix.mul_one],
    traceNorm_isometry_sandwich _ _ _ hUU hUU]

/-- **Multiplicativity under tensor products** (property 4):
$F(\rho_a\otimes\rho_b,\sigma_a\otimes\sigma_b)=F(\rho_a,\sigma_a)F(\rho_b,\sigma_b)$.

Source: Trivedi, NAT3045 (2026), Preliminaries, Remark after Theorem 1.9, item 4. -/
theorem rootFidelity_kronecker {q : Type*} [Fintype q] [DecidableEq q]
    {ρa σa : Matrix n n ℂ} {ρb σb : Matrix q q ℂ} (hρa : ρa.PosSemidef)
    (hσa : σa.PosSemidef) (hρb : ρb.PosSemidef) (hσb : σb.PosSemidef) :
    rootFidelity (ρa ⊗ₖ ρb) (σa ⊗ₖ σb) = rootFidelity ρa σa * rootFidelity ρb σb := by
  classical
  rw [rootFidelity_eq_traceNorm, rootFidelity_eq_traceNorm,
    rootFidelity_eq_traceNorm, hρa.sqrt_kronecker hρb, hσa.sqrt_kronecker hσb,
    ← mul_kronecker_mul, traceNorm_kronecker]

set_option linter.unusedDecidableInType false in
/-- The square root of a pure state is the state itself. -/
private theorem sqrt_vecMulVec_of_unit {ψ : n → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    CFC.sqrt (vecMulVec ψ (star ψ)) = vecMulVec ψ (star ψ) := by
  apply CFC.sqrt_unique
  · rw [vecMulVec_mul_vecMulVec, hψ, one_smul]
  · exact (posSemidef_vecMulVec_self_star ψ).nonneg

/-- **Fidelity with a pure state** (property 5): for a unit vector `ψ` and a positive
semidefinite `σ`, $F(\lvert\psi\rangle\langle\psi\rvert,\sigma)=
\sqrt{\langle\psi|\sigma|\psi\rangle}$.

**Local fix (Josza property 5):** the notes print $\sqrt{\langle\psi|\rho|\psi\rangle}$ with
$\rho=\lvert\psi\rangle\langle\psi\rvert$, which is identically one; the intended quantity,
used in the sentence after the list, is $\sqrt{\langle\psi|\sigma|\psi\rangle}$.
Documented in `docs/paper-gaps/trivedi26_pure_state_fidelity_typo.tex`.

Source: Trivedi, NAT3045 (2026), Preliminaries, Remark after Theorem 1.9, item 5. -/
theorem rootFidelity_pure_left {ψ : n → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {σ : Matrix n n ℂ}
    (hσ : σ.PosSemidef) :
    rootFidelity (vecMulVec ψ (star ψ)) σ = Real.sqrt (star ψ ⬝ᵥ (σ *ᵥ ψ)).re := by
  set P := vecMulVec ψ (star ψ)
  set c := star ψ ⬝ᵥ (σ *ᵥ ψ)
  have hc : 0 ≤ c := hσ.dotProduct_mulVec_nonneg ψ
  have hcre : (c.re : ℂ) = c := Complex.ext (Complex.ofReal_re _)
    (by rw [Complex.ofReal_im]; exact (Complex.nonneg_iff.mp hc).2)
  have hPP : P * P = P := by rw [vecMulVec_mul_vecMulVec, hψ, one_smul]
  have hPσP : P * σ * P = c • P := by
    rw [vecMulVec_mul, vecMulVec_mul_vecMulVec, ← dotProduct_mulVec]
    ext i j
    simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, P, c]
    ring
  have hsqrt : CFC.sqrt (c • P) = (Real.sqrt c.re : ℂ) • P := by
    apply CFC.sqrt_unique
    · rw [smul_mul_smul_comm, hPP, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (Complex.nonneg_iff.mp hc).1, hcre]
    · exact ((posSemidef_vecMulVec_self_star ψ).smul
        (by exact_mod_cast Real.sqrt_nonneg _)).nonneg
  rw [rootFidelity_eq_re_trace_sqrt _ hσ, sqrt_vecMulVec_of_unit hψ, hPσP, hsqrt,
    trace_smul, trace_vecMulVec, dotProduct_comm, hψ, smul_eq_mul, mul_one, Complex.ofReal_re]

end Sqrt

/-! ### Purifications -/

section Purification

variable {A R : Type*} [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R]

/-- **Pure-state fidelity** $F(\psi,\phi)=\lvert\langle\psi|\phi\rangle\rvert$.

Source: Trivedi, NAT3045 (2026), Preliminaries, Definition 1.6. -/
def pureFidelity {ι : Type*} [Fintype ι] (ψ φ : ι → ℂ) : ℝ := ‖star ψ ⬝ᵥ φ‖

/-- An isometry acting on the purifying system does not change the reduced state. -/
theorem partialTraceRight_one_kronecker_mulVec {S : Type*} [Fintype S] {V : Matrix S R ℂ}
    (hV : Vᴴ * V = 1) (ψ : A × R → ℂ) :
    partialTraceRight (vecMulVec (((1 : Matrix A A ℂ) ⊗ₖ V) *ᵥ ψ)
        (star (((1 : Matrix A A ℂ) ⊗ₖ V) *ᵥ ψ))) =
      partialTraceRight (vecMulVec ψ (star ψ)) := by
  have hVt : Vᵀ * (Vᵀ)ᴴ = 1 := by
    rw [show (Vᵀ)ᴴ = (Vᴴ)ᵀ by ext i j; simp, ← transpose_mul, hV, transpose_one]
  rw [partialTraceRight_vecMulVec_eq, partialTraceRight_vecMulVec_eq,
    schmidtCoeffMatrix_one_kronecker_mulVec, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Vᵀ, hVt, Matrix.one_mul]

/-- **Uhlmann's theorem on the freedom of purifications** (Theorem 1.2): two vectors on
`A × R` have the same reduced state on `A` if and only if they differ by a unitary acting on
the purifying system `R`.

Source: Trivedi, NAT3045 (2026), Preliminaries, Theorem 1.2. -/
theorem partialTraceRight_eq_iff_exists_unitary (ψ φ : A × R → ℂ) :
    partialTraceRight (vecMulVec ψ (star ψ)) = partialTraceRight (vecMulVec φ (star φ)) ↔
      ∃ U ∈ unitaryGroup R ℂ, ψ = ((1 : Matrix A A ℂ) ⊗ₖ U) *ᵥ φ := by
  classical
  constructor
  · intro h
    rw [partialTraceRight_vecMulVec_eq, partialTraceRight_vecMulVec_eq] at h
    obtain ⟨U, hU⟩ := exists_unitary_mul_eq_of_conjTranspose_mul_eq
      (schmidtCoeffMatrix ψ)ᴴ (schmidtCoeffMatrix φ)ᴴ
      (by rw [conjTranspose_conjTranspose, conjTranspose_conjTranspose, h])
    have hUU : (U : Matrix R R ℂ) * (U : Matrix R R ℂ)ᴴ = 1 := by
      rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.1 U.property
    refine ⟨((U : Matrix R R ℂ)ᴴ)ᵀ, ?_, ?_⟩
    · rw [mem_unitaryGroup_iff, star_eq_conjTranspose,
        show (((U : Matrix R R ℂ)ᴴ)ᵀ)ᴴ = (U : Matrix R R ℂ)ᵀ by ext i j; simp,
        ← transpose_mul, hUU, transpose_one]
    · have h2 : schmidtCoeffMatrix ψ =
          schmidtCoeffMatrix (((1 : Matrix A A ℂ) ⊗ₖ ((U : Matrix R R ℂ)ᴴ)ᵀ) *ᵥ φ) := by
        rw [schmidtCoeffMatrix_one_kronecker_mulVec, transpose_transpose,
          ← conjTranspose_conjTranspose (schmidtCoeffMatrix ψ), hU, conjTranspose_mul,
          conjTranspose_conjTranspose]
      funext q
      exact congrFun (congrFun h2 q.1) q.2
  · rintro ⟨U, hU, rfl⟩
    have hUU : Uᴴ * U = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.1 hU
    exact partialTraceRight_one_kronecker_mulVec hUU φ

/-- **Theorem 1.2, purification form**: if `φ` purifies `ρ`, then `ψ` purifies `ρ` exactly
when $\psi=(\mathbf 1\otimes U)\phi$ for a unitary `U` on the purifying system.

Source: Trivedi, NAT3045 (2026), Preliminaries, Theorem 1.2. -/
theorem isPurification_iff_exists_unitary {ρ : Matrix A A ℂ} {φ : A × R → ℂ}
    (hφ : partialTraceRight (vecMulVec φ (star φ)) = ρ) (ψ : A × R → ℂ) :
    partialTraceRight (vecMulVec ψ (star ψ)) = ρ ↔
      ∃ U ∈ unitaryGroup R ℂ, ψ = ((1 : Matrix A A ℂ) ⊗ₖ U) *ᵥ φ := by
  rw [← hφ]
  exact partialTraceRight_eq_iff_exists_unitary ψ φ

omit [DecidableEq R] in
/-- An isometric embedding of `A` into `R` when `|A| ≤ |R|`. -/
private theorem exists_isometry_of_card_le' (hcard : Fintype.card A ≤ Fintype.card R) :
    ∃ J : Matrix R A ℂ, Jᴴ * J = 1 := by
  classical
  have hne : Nonempty (A ↪ R) := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨ι⟩ := hne
  refine ⟨(1 : Matrix R R ℂ).submatrix id ι, ?_⟩
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply, ι.injective.eq_iff]

omit [DecidableEq A] [DecidableEq R] in
/-- **Existence of purifications** (Remark after Theorem 1.2): a positive semidefinite `ρ` on
`A` has a purification on `A × R` as soon as `|A| ≤ |R|`.

Source: Trivedi, NAT3045 (2026), Preliminaries, Remark after Theorem 1.2. -/
theorem exists_purification {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef)
    (hcard : Fintype.card A ≤ Fintype.card R) :
    ∃ ψ : A × R → ℂ, partialTraceRight (vecMulVec ψ (star ψ)) = ρ := by
  classical
  obtain ⟨J, hJ⟩ := exists_isometry_of_card_le' hcard
  refine ⟨fun q ↦ (CFC.sqrt ρ * Jᴴ) q.1 q.2, ?_⟩
  rw [partialTraceRight_vecMulVec_eq]
  change (CFC.sqrt ρ * Jᴴ) * (CFC.sqrt ρ * Jᴴ)ᴴ = ρ
  rw [conjTranspose_mul, conjTranspose_conjTranspose, sqrt_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul, CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]

omit [DecidableEq R] in
/-- Overlaps of purifications are bounded by the root fidelity when the purifying system is
at least as large as the system. -/
private theorem norm_star_dotProduct_le_rootFidelity_of_card_le {ρ σ : Matrix A A ℂ}
    {ψ φ : A × R → ℂ} (hψ : partialTraceRight (vecMulVec ψ (star ψ)) = ρ)
    (hφ : partialTraceRight (vecMulVec φ (star φ)) = σ)
    (hcard : Fintype.card A ≤ Fintype.card R) :
    ‖star φ ⬝ᵥ ψ‖ ≤ rootFidelity ρ σ := by
  classical
  have hρ : ρ.PosSemidef := hψ ▸ (posSemidef_vecMulVec_self_star ψ).partialTraceRight
  have hσ : σ.PosSemidef := hφ ▸ (posSemidef_vecMulVec_self_star φ).partialTraceRight
  have hΨ : schmidtCoeffMatrix ψ * (schmidtCoeffMatrix ψ)ᴴ = ρ :=
    (partialTraceRight_vecMulVec_eq ψ).symm.trans hψ
  have hΦ : schmidtCoeffMatrix φ * (schmidtCoeffMatrix φ)ᴴ = σ :=
    (partialTraceRight_vecMulVec_eq φ).symm.trans hφ
  obtain ⟨T₁, hT₁, hΨT⟩ := exists_isIsometry_eq_mul_conjTranspose_of_mul_conjTranspose_eq
    (schmidtCoeffMatrix ψ) (CFC.sqrt ρ)
    (by rw [hΨ, sqrt_conjTranspose, CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]) hcard
  obtain ⟨T₂, hT₂, hΦT⟩ := exists_isIsometry_eq_mul_conjTranspose_of_mul_conjTranspose_eq
    (schmidtCoeffMatrix φ) (CFC.sqrt σ)
    (by rw [hΦ, sqrt_conjTranspose, CFC.sqrt_mul_sqrt_self σ hσ.nonneg]) hcard
  have hT₁' : T₁ᴴ * T₁ = 1 := hT₁
  have hT₂' : T₂ᴴ * T₂ = 1 := hT₂
  have hov : star φ ⬝ᵥ ψ = ((CFC.sqrt ρ * CFC.sqrt σ)ᴴ * (T₁ᴴ * T₂)).trace := by
    rw [star_dotProduct_eq_trace_conjTranspose_mul, hΨT, hΦT, conjTranspose_mul,
      conjTranspose_conjTranspose, sqrt_conjTranspose, conjTranspose_mul, sqrt_conjTranspose,
      sqrt_conjTranspose, Matrix.mul_assoc, trace_mul_comm T₂]
    simp only [Matrix.mul_assoc]
  rw [hov, rootFidelity_eq_traceNorm]
  apply norm_trace_conjTranspose_mul_le_traceNorm
  exact l2_opNorm_mul_le_one _ _
    (by rw [l2_opNorm_conjTranspose]; exact l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hT₁')
    (l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hT₂')

omit [DecidableEq A] in
/-- Zero padding does not change overlaps. -/
private theorem star_padPurification_dotProduct {S K : Type*} [Fintype S] [Fintype K]
    (φ ψ : A × S → ℂ) :
    star (padPurification (K := K) φ) ⬝ᵥ padPurification (K := K) ψ = star φ ⬝ᵥ ψ := by
  simp [dotProduct, padPurification, Fintype.sum_prod_type, Fintype.sum_sum_type]

omit [DecidableEq R] in
/-- **Upper half of Theorem 1.8**: for purifications `ψ` of `ρ` and `φ` of `σ` on `A × R`,
with a purifying system `R` of any size,
$\lvert\langle\phi|\psi\rangle\rvert\le F(\rho,\sigma)=\lVert\sqrt\rho\sqrt\sigma\rVert_1$.

Source: Trivedi, NAT3045 (2026), Preliminaries, Definition 1.7 and Theorem 1.8. -/
theorem norm_star_dotProduct_le_rootFidelity {ρ σ : Matrix A A ℂ} {ψ φ : A × R → ℂ}
    (hψ : partialTraceRight (vecMulVec ψ (star ψ)) = ρ)
    (hφ : partialTraceRight (vecMulVec φ (star φ)) = σ) :
    ‖star φ ⬝ᵥ ψ‖ ≤ rootFidelity ρ σ := by
  classical
  have h := norm_star_dotProduct_le_rootFidelity_of_card_le (R := R ⊕ A)
    (ψ := padPurification ψ) (φ := padPurification φ)
    ((partialTraceRight_vecMulVec_padPurification ψ).trans hψ)
    ((partialTraceRight_vecMulVec_padPurification φ).trans hφ)
    (by simp only [Fintype.card_sum]; omega)
  rwa [star_padPurification_dotProduct] at h

omit [DecidableEq R] in
/-- **Definition 1.7 and Theorem 1.8**: the root fidelity is the largest modulus of the overlap
of purifications of `ρ` and `σ` on `A × R`, for any purifying system with `|A| ≤ |R|`.

**Corrected (false-source, Definition 1.7):** the notes define the fidelity as the *minimum*
of the *squared* overlap of purifications, which contradicts Theorem 1.8: for
`ρ = σ = |0⟩⟨0|` the purifications `|0⟩|0⟩` and `|0⟩|1⟩` are orthogonal, and the maximum of
the squared overlap is the square of the fidelity. The permanent corrected definition is the
maximum of the unsquared overlap, as here. Documented in
`docs/paper-gaps/trivedi26_projective_measurement_and_purified_fidelity.tex`.

Source: Trivedi, NAT3045 (2026), Preliminaries, Definition 1.7 and Theorem 1.8. -/
theorem isGreatest_norm_star_dotProduct_purification {ρ σ : Matrix A A ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hcard : Fintype.card A ≤ Fintype.card R) :
    IsGreatest {v | ∃ ψ φ : A × R → ℂ, partialTraceRight (vecMulVec ψ (star ψ)) = ρ ∧
        partialTraceRight (vecMulVec φ (star φ)) = σ ∧ v = ‖star φ ⬝ᵥ ψ‖}
      (rootFidelity ρ σ) := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨ψ, hψ⟩ := exists_purification (R := R) hρ hcard
    obtain ⟨φ, hφ⟩ := exists_purification (R := R) hσ hcard
    obtain ⟨V, hV, hov⟩ := exists_isIsometry_star_dotProduct_eq_rootFidelity hψ hφ hcard le_rfl
    refine ⟨((1 : Matrix A A ℂ) ⊗ₖ V) *ᵥ ψ, φ, ?_, hφ, ?_⟩
    · rw [partialTraceRight_one_kronecker_mulVec hV, hψ]
    · rw [hov, Complex.norm_real, Real.norm_of_nonneg (rootFidelity_nonneg _ _)]
  · rintro v ⟨ψ, φ, hψ, hφ, rfl⟩
    exact norm_star_dotProduct_le_rootFidelity hψ hφ

end Purification

/-! ### Range of the fidelity and the Fuchs–van de Graaf bound -/

section States

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- A vector with unit squared length in the dot-product form is a unit vector. -/
private theorem norm_toLp_eq_one {ι : Type*} [Fintype ι] {w : ι → ℂ}
    (hw : star w ⬝ᵥ w = 1) : ‖(WithLp.toLp 2 w : EuclideanSpace ℂ ι)‖ = 1 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 w : EuclideanSpace ℂ ι)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  change star w ⬝ᵥ w = _ at h
  rw [hw] at h
  change (1 : ℂ) = ((‖(WithLp.toLp 2 w : EuclideanSpace ℂ ι)‖ : ℝ) : ℂ) ^ 2 at h
  have h' : ‖(WithLp.toLp 2 w : EuclideanSpace ℂ ι)‖ ^ 2 = 1 := by exact_mod_cast h.symm
  nlinarith [norm_nonneg (WithLp.toLp 2 w : EuclideanSpace ℂ ι)]

omit [DecidableEq A] in
/-- A purification of a trace-one matrix is a unit vector. -/
private theorem star_dotProduct_self_of_purification {R : Type*} [Fintype R]
    {ρ : Matrix A A ℂ} {ψ : A × R → ℂ} (hψ : partialTraceRight (vecMulVec ψ (star ψ)) = ρ)
    (hρ1 : ρ.trace = 1) : star ψ ⬝ᵥ ψ = 1 := by
  rw [← hρ1, ← hψ, trace_partialTraceRight, trace_vecMulVec, dotProduct_comm]

/-- The overlap `star φ ⬝ᵥ ψ` is the Euclidean inner product `⟪φ, ψ⟫`. -/
private theorem inner_toLp {ι : Type*} [Fintype ι] (φ ψ : ι → ℂ) :
    inner ℂ (WithLp.toLp 2 φ : EuclideanSpace ℂ ι) (WithLp.toLp 2 ψ) = star φ ⬝ᵥ ψ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- Two states have purifications on `A × A` whose overlap is exactly `F(ρ, σ)`. -/
private theorem exists_purifications_star_dotProduct_eq_rootFidelity {ρ σ : Matrix A A ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    ∃ ψ φ : A × A → ℂ, partialTraceRight (vecMulVec ψ (star ψ)) = ρ ∧
      partialTraceRight (vecMulVec φ (star φ)) = σ ∧ star φ ⬝ᵥ ψ = (rootFidelity ρ σ : ℂ) := by
  obtain ⟨ψ, hψ⟩ := exists_purification (R := A) hρ le_rfl
  obtain ⟨φ, hφ⟩ := exists_purification (R := A) hσ le_rfl
  obtain ⟨V, hV, hov⟩ := exists_isIsometry_star_dotProduct_eq_rootFidelity hψ hφ le_rfl le_rfl
  exact ⟨((1 : Matrix A A ℂ) ⊗ₖ V) *ᵥ ψ, φ,
    (partialTraceRight_one_kronecker_mulVec hV ψ).trans hψ, hφ, hov⟩

/-- **Range of the fidelity** (property 2): $F(\rho,\sigma)\le1$ for states.

Source: Trivedi, NAT3045 (2026), Preliminaries, Remark after Theorem 1.9, item 2. -/
theorem rootFidelity_le_one {ρ σ : Matrix A A ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1) : rootFidelity ρ σ ≤ 1 := by
  obtain ⟨ψ, φ, hψ, hφ, hov⟩ := exists_purifications_star_dotProduct_eq_rootFidelity hρ hσ
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 φ : EuclideanSpace ℂ (A × A))
    (WithLp.toLp 2 ψ)
  rw [inner_toLp, hov, Complex.norm_real, Real.norm_of_nonneg (rootFidelity_nonneg _ _),
    norm_toLp_eq_one (star_dotProduct_self_of_purification hφ hσ1),
    norm_toLp_eq_one (star_dotProduct_self_of_purification hψ hρ1), mul_one] at h
  exact h

/-- **Fidelity one characterizes equality** (property 2): for states, `F(ρ, σ) = 1` if and
only if `ρ = σ`. If the optimal purifications have overlap one, they coincide.

Source: Trivedi, NAT3045 (2026), Preliminaries, Remark after Theorem 1.9, item 2. -/
theorem rootFidelity_eq_one_iff {ρ σ : Matrix A A ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1) : rootFidelity ρ σ = 1 ↔ ρ = σ := by
  constructor
  · intro hF
    obtain ⟨ψ, φ, hψ, hφ, hov⟩ := exists_purifications_star_dotProduct_eq_rootFidelity hρ hσ
    rw [hF, Complex.ofReal_one] at hov
    have hnψ := norm_toLp_eq_one (star_dotProduct_self_of_purification hψ hρ1)
    have hnφ := norm_toLp_eq_one (star_dotProduct_self_of_purification hφ hσ1)
    have hsq : ‖(WithLp.toLp 2 φ : EuclideanSpace ℂ (A × A)) - WithLp.toLp 2 ψ‖ ^ 2 = 0 := by
      rw [@norm_sub_sq ℂ, hnψ, hnφ, inner_toLp, hov]
      norm_num
    have heq : (WithLp.toLp 2 φ : EuclideanSpace ℂ (A × A)) = WithLp.toLp 2 ψ :=
      sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsq))
    have hψφ : ψ = φ := (congrArg WithLp.ofLp heq).symm
    rw [← hψ, ← hφ, hψφ]
  · rintro rfl
    rw [rootFidelity_self hρ, hρ1, Complex.one_re]

/-- **Fidelity of pure states**: for unit vectors,
$F(\lvert\psi\rangle\langle\psi\rvert,\lvert\phi\rangle\langle\phi\rvert)=
\lvert\langle\psi|\phi\rangle\rvert$, so the root fidelity extends Definition 1.6.

Source: Trivedi, NAT3045 (2026), Preliminaries, Definition 1.6 and Remark after Theorem 1.9,
item 5. -/
theorem rootFidelity_vecMulVec {ψ φ : A → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    rootFidelity (vecMulVec ψ (star ψ)) (vecMulVec φ (star φ)) = pureFidelity ψ φ := by
  rw [rootFidelity_pure_left hψ (posSemidef_vecMulVec_self_star φ), pureFidelity,
    vecMulVec_mulVec, dotProduct_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  have hconj : star φ ⬝ᵥ ψ = star (star ψ ⬝ᵥ φ) := by
    rw [star_dotProduct]
  rw [hconj, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- **Fuchs–van de Graaf inequality, upper half** (Eq. (1.3)): for states,
$d_{tr}(\rho,\sigma)\le\sqrt{1-F(\rho,\sigma)^2}$. The trace distance of the optimal
purifications is $\sqrt{1-F^2}$, and the partial trace does not increase it.

Source: Trivedi, NAT3045 (2026), Preliminaries, Eq. (1.3), right inequality. -/
theorem traceDistance_le_sqrt_one_sub_rootFidelity_sq {ρ σ : Matrix A A ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1) :
    traceDistance ρ σ ≤ Real.sqrt (1 - rootFidelity ρ σ ^ 2) := by
  obtain ⟨ψ, φ, hψ, hφ, hov⟩ := exists_purifications_star_dotProduct_eq_rootFidelity hρ hσ
  have hnψ := norm_toLp_eq_one (star_dotProduct_self_of_purification hψ hρ1)
  have hnφ := norm_toLp_eq_one (star_dotProduct_self_of_purification hφ hσ1)
  have hpure := traceDistance_vecMulVec_eq hnφ hnψ
  rw [inner_toLp, hov, Complex.norm_real, Real.norm_of_nonneg (rootFidelity_nonneg _ _)]
    at hpure
  have htr : (vecMulVec ψ (star ψ)).trace = (vecMulVec φ (star φ)).trace := by
    rw [trace_vecMulVec, trace_vecMulVec, dotProduct_comm, dotProduct_comm φ,
      star_dotProduct_self_of_purification hψ hρ1, star_dotProduct_self_of_purification hφ hσ1]
  have h := traceDistance_partialTraceRight_le (posSemidef_vecMulVec_self_star ψ).isHermitian
    (posSemidef_vecMulVec_self_star φ).isHermitian htr
  rw [hψ, hφ, traceDistance_comm (vecMulVec ψ (star ψ)), hpure] at h
  exact h

end States

/-! ### Monotonicity under channels -/

section Monotone

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **Monotonicity of the fidelity under channels**: a completely positive trace-preserving
map does not decrease the fidelity, $F(\rho,\sigma)\le F(\mathcal E(\rho),\mathcal E(\sigma))$.
Applying the Stinespring isometry $\psi\mapsto\sum_i(K_i\otimes\mathbf 1)\psi\otimes|i\rangle$
to optimal purifications of `ρ` and `σ` gives purifications of the outputs with the same
overlap.

Source: Trivedi, NAT3045 (2026), Preliminaries, Section 2.1, Remark on contractivity
($F(\rho,\sigma)\le F(\mathcal E(\rho),\mathcal E(\sigma))$). -/
theorem rootFidelity_le_rootFidelity_map {T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hcp : IsCPMap T) (htp : ∀ X, (T X).trace = X.trace) {ρ σ : Matrix A A ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rootFidelity ρ σ ≤ rootFidelity (T ρ) (T σ) := by
  obtain ⟨r, K, hK⟩ := hcp
  obtain ⟨ψ, φ, hψ, hφ, hov⟩ := exists_purifications_star_dotProduct_eq_rootFidelity hρ hσ
  -- The Stinespring image of a purification, as a vector on `B × (Fin r × A)`.
  let dil : (A × A → ℂ) → B × (Fin r × A) → ℂ :=
    fun χ q ↦ (K q.2.1 * schmidtCoeffMatrix χ) q.1 q.2.2
  have hptr (χ : A × A → ℂ) :
      partialTraceRight (vecMulVec (dil χ) (star (dil χ))) =
        T (partialTraceRight (vecMulVec χ (star χ))) := by
    rw [partialTraceRight_vecMulVec_eq, partialTraceRight_vecMulVec_eq, hK]
    ext b b'
    simp only [Matrix.mul_apply, conjTranspose_apply, schmidtCoeffMatrix_apply, dil,
      Fintype.sum_prod_type, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    ring
  have hoverlap : star (dil φ) ⬝ᵥ dil ψ = star φ ⬝ᵥ ψ := by
    have h1 : star (dil φ) ⬝ᵥ dil ψ = ∑ i, ((K i * schmidtCoeffMatrix φ)ᴴ *
        (K i * schmidtCoeffMatrix ψ)).trace := by
      simp only [dotProduct, Pi.star_apply, dil, trace, diag, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      simp only [Matrix.mul_apply, conjTranspose_apply]
    have h2 (i : Fin r) : ((K i * schmidtCoeffMatrix φ)ᴴ * (K i * schmidtCoeffMatrix ψ)).trace =
        (K i * (schmidtCoeffMatrix ψ * (schmidtCoeffMatrix φ)ᴴ) * (K i)ᴴ).trace := by
      rw [conjTranspose_mul, trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [h1, star_dotProduct_eq_trace_conjTranspose_mul]
    simp only [h2]
    rw [← trace_sum, ← hK, htp, trace_mul_comm]
  have h := norm_star_dotProduct_le_rootFidelity (hptr ψ) (hptr φ)
  rw [hψ, hφ, hoverlap, hov, Complex.norm_real,
    Real.norm_of_nonneg (rootFidelity_nonneg _ _)] at h
  exact h

end Monotone

end Matrix
