/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Convexity.EnergyEntropyBalance
public import QICLean.ManyBody.Thermal.KMS
import QICLean.Analysis.Exponential.KroneckerExponential
import QICLean.Entropy.Relative.LiebTraceExponential
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Matrix energy–entropy balance for a finite Gibbs state

This is the finite-dimensional case of Fawzi, Fawzi and Scalet,
arXiv:2311.18706, Theorem 3.4. The proof uses the action
`a ↦ K * a - a * H` on rectangular matrices and so applies to transitions
between two Hilbert spaces. A common prefactor for the two Gibbs weights suffices for
the stated inequality. A family of observables need not be linearly independent.

## Scope restriction

The reference also treats KMS states in infinite volume. Here all operators
are matrices of finite size.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
open Matrix NormedSpace ManyBody.GlobalMarkov

namespace ManyBody

variable {α δ ι : Type*} [Fintype α] [DecidableEq α] [Fintype δ] [DecidableEq δ]
  [Fintype ι] [DecidableEq ι] {H ρ : Matrix α α ℂ} {K : Matrix δ δ ℂ}

/-- The correlation matrix `A` in arXiv:2311.18706, (37), for operators from
the source space to the target space. -/
noncomputable def forwardCorrelation (ρ : Matrix α α ℂ) (a : ι → Matrix δ α ℂ) :
    Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ (ρ * ((a i)ᴴ * a j)).trace

/-- The correlation matrix `B` in arXiv:2311.18706, (37), evaluated in the
target space. -/
noncomputable def backwardCorrelation (σ : Matrix δ δ ℂ) (a : ι → Matrix δ α ℂ) :
    Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ (σ * (a j * (a i)ᴴ)).trace

/-- The energy matrix `C` in arXiv:2311.18706, (37). In one space with
`K = H` the difference is the commutator with `H`. -/
noncomputable def energyChange (ρ H : Matrix α α ℂ) (K : Matrix δ δ ℂ)
    (a : ι → Matrix δ α ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ (ρ * ((a i)ᴴ * (K * a j - a j * H))).trace

omit [DecidableEq α] [DecidableEq δ] [Fintype ι] [DecidableEq ι] in
/-- Stationarity of the source state makes the energy matrix Hermitian,
including at zero inverse temperature. -/
theorem energyChange_isHermitian (hρ : ρ.IsHermitian) (hH : H.IsHermitian)
    (hK : K.IsHermitian) (hc : Commute ρ H) (a : ι → Matrix δ α ℂ) :
    (energyChange ρ H K a).IsHermitian := by
  ext i j
  simp only [energyChange, conjTranspose_apply, of_apply, ← trace_conjTranspose,
    conjTranspose_mul, conjTranspose_sub, conjTranspose_conjTranspose, hρ.eq, hH.eq, hK.eq]
  rw [Matrix.trace_mul_comm _ ρ]
  simp only [Matrix.sub_mul, Matrix.mul_sub, trace_sub]
  congr 1
  · simp only [Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc ρ, ← Matrix.mul_assoc ρ, hc.eq, Matrix.mul_assoc H,
      Matrix.mul_assoc H, Matrix.trace_mul_comm H]
    simp only [Matrix.mul_assoc]

/-- The generator of the relative time evolution on matrices from the
source space to the target space, in column order. -/
noncomputable def transitionGenerator (H : Matrix α α ℂ) (K : Matrix δ δ ℂ) :
    Matrix (α × δ) (α × δ) ℂ :=
  (1 : Matrix α α ℂ) ⊗ₖ K - Hᵀ ⊗ₖ (1 : Matrix δ δ ℂ)

omit [Fintype α] [Fintype δ] in
/-- The difference of the two commuting Hermitian actions is Hermitian. -/
theorem transitionGenerator_isHermitian (hH : H.IsHermitian) (hK : K.IsHermitian) :
    (transitionGenerator H K).IsHermitian := by
  rw [IsHermitian, transitionGenerator, conjTranspose_sub, conjTranspose_kronecker,
    conjTranspose_kronecker, conjTranspose_one, conjTranspose_one, hK.eq, hH.transpose.eq]

/-- On a vectorized matrix the generator acts by the difference of the
left and right Hamiltonian actions. -/
theorem transitionGenerator_mulVec (H : Matrix α α ℂ) (K : Matrix δ δ ℂ)
    (a : Matrix δ α ℂ) :
    transitionGenerator H K *ᵥ vec a = vec (K * a - a * H) := by
  rw [transitionGenerator, sub_mulVec, kronecker_mulVec_vec, kronecker_mulVec_vec,
    transpose_one, transpose_transpose, Matrix.one_mul, Matrix.mul_one, vec_sub]

/-- Exponentiating gives left and right multiplication by exponentials.
No commutation relation between the Hamiltonians and the observable is needed. -/
theorem complex_exp_transitionGenerator_mulVec (β : ℂ) (H : Matrix α α ℂ) (K : Matrix δ δ ℂ)
    (a : Matrix δ α ℂ) :
    exp (β • transitionGenerator H K) *ᵥ vec a =
      vec (exp (β • K) * a * exp (-β • H)) := by
  have he : β • transitionGenerator H K =
      (-β • H)ᵀ ⊗ₖ (1 : Matrix δ δ ℂ) + (1 : Matrix α α ℂ) ⊗ₖ (β • K) := by
    rw [transitionGenerator, smul_sub, transpose_smul, smul_kronecker, kronecker_smul,
      neg_smul, add_comm, sub_eq_add_neg]
  rw [he, exp_kronecker_sum, exp_transpose, kronecker_mulVec_vec, transpose_transpose]


/-- Real parameters give the two oppositely signed thermal factors. -/
theorem exp_transitionGenerator_mulVec (β : ℝ) (H : Matrix α α ℂ) (K : Matrix δ δ ℂ)
    (a : Matrix δ α ℂ) :
    exp (β • transitionGenerator H K) *ᵥ vec a =
      vec (exp (β • K) * a * exp (-β • H)) := by
  simpa only [← Complex.ofReal_neg, Complex.coe_smul] using
    complex_exp_transitionGenerator_mulVec (β : ℂ) H K a

/-- The `i`-th column is the vectorization of `exp (-β K / 2) * a i`. -/
noncomputable def thermalColumns (β : ℝ) (K : Matrix δ δ ℂ) (a : ι → Matrix δ α ℂ) :
    Matrix (α × δ) ι ℂ :=
  Matrix.of fun p i ↦ vec (exp ((-β / 2) • K) * a i) p

omit [Fintype ι] [DecidableEq ι] in
/-- The two thermal correlations and the energy change arise from a
single family of vectors. This factorization of (37) in arXiv:2311.18706
also applies to rectangular observables. -/
theorem thermalColumns_gram (β : ℝ) (H : Matrix α α ℂ) (hK : K.IsHermitian)
    (a : ι → Matrix δ α ℂ) :
    let V := thermalColumns β K a
    let L := transitionGenerator H K
    let Δ := exp (β • L)
    forwardCorrelation (exp (-β • H)) a = Vᴴ * Δ * V ∧
      backwardCorrelation (exp (-β • K)) a = Vᴴ * V ∧
      energyChange (exp (-β • H)) H K a = Vᴴ * (Δ * L) * V := by
  let V := thermalColumns β K a
  let L := transitionGenerator H K
  let Δ := exp (β • L)
  let S := exp ((-β / 2) • K)
  have hs : S.IsHermitian := (hK.smul (IsSelfAdjoint.all (-β / 2))).exp
  have hc : K * S = S * K := ((Commute.refl K).smul_right (-β / 2)).exp_right.eq
  have hss : S * S = exp (-β • K) := by
    conv_rhs => rw [show -β = -β / 2 + -β / 2 by ring, add_smul]
    exact (Matrix.exp_add_of_commute _ _ (Commute.refl _)).symm
  have he : S * exp (β • K) * S = 1 := by
    dsimp only [S]
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl K).smul_left _).smul_right _),
      ← add_smul, ← Matrix.exp_add_of_commute _ _ (((Commute.refl K).smul_left _).smul_right _),
      ← add_smul, show (-β / 2 + β + -β / 2) = 0 by ring, zero_smul, NormedSpace.exp_zero]
  have hact (b : Matrix δ α ℂ) :
      L *ᵥ vec (S * b) = vec (S * (K * b - b * H)) := by
    rw [show L = transitionGenerator H K from rfl, transitionGenerator_mulVec,
      ← Matrix.mul_assoc K, hc, Matrix.mul_sub, ← Matrix.mul_assoc S, ← Matrix.mul_assoc S]
  have hpair (b c : Matrix δ α ℂ) :
      star (vec (S * b)) ⬝ᵥ Δ *ᵥ vec (S * c) =
        (exp (-β • H) * (bᴴ * c)).trace := by
    rw [show Δ = exp (β • transitionGenerator H K) from rfl, exp_transitionGenerator_mulVec,
      star_vec_dotProduct_vec, conjTranspose_mul, hs.eq, Matrix.trace_mul_comm (exp (-β • H))]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc bᴴ S, Matrix.mul_assoc bᴴ _ S, he, Matrix.mul_one]
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    rw [mul_mul_apply]
    exact (hpair (a i) (a j)).symm
  · ext i j
    rw [mul_apply']
    change (exp (-β • K) * (a j * (a i)ᴴ)).trace =
      star (vec (S * a i)) ⬝ᵥ vec (S * a j)
    rw [star_vec_dotProduct_vec, conjTranspose_mul, hs.eq, ← hss,
      ← Matrix.mul_assoc (S * S), ← Matrix.mul_assoc ((a i)ᴴ * S),
      Matrix.mul_assoc (a i)ᴴ S S,
      Matrix.mul_assoc (a i)ᴴ _ (a j), Matrix.trace_mul_comm (a i)ᴴ]
  · ext i j
    rw [mul_mul_apply, ← mulVec_mulVec]
    change _ = star (vec (S * a i)) ⬝ᵥ Δ *ᵥ L *ᵥ vec (S * a j)
    rw [hact, hpair]
    rfl


/-- The matrix energy–entropy inequality for transitions between two
finite systems. The two Gibbs weights are unnormalized. This extends the
finite-dimensional case of arXiv:2311.18706, Theorem 3.4, to rectangular
operators. -/
theorem energyEntropyBound_exp (β : ℝ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (a : ι → Matrix δ α ℂ) :
    EnergyEntropyBound β (forwardCorrelation (exp (-β • H)) a)
      (backwardCorrelation (exp (-β • K)) a)
      (energyChange (exp (-β • H)) H K a) := by
  let V := thermalColumns β K a
  let L := transitionGenerator H K
  let Δ := exp (β • L)
  have hL : (β • L).IsHermitian :=
    (transitionGenerator_isHermitian hH hK).smul (IsSelfAdjoint.all β)
  have hΔ : Δ.PosSemidef := hL.posDef_exp.posSemidef
  have hlog : CFC.log Δ = β • L := CFC.log_exp _ hL.isSelfAdjoint
  obtain ⟨hA, hB, hC⟩ := thermalColumns_gram β H hK a
  rw [hA, hB]
  refine ⟨hΔ.conjTranspose_mul_mul_same V, posSemidef_conjTranspose_mul_self V,
    energyChange_isHermitian (hH.smul (IsSelfAdjoint.all (-β))).exp hH hK
      ((Commute.refl H).smul_left (-β)).exp_left a, ?_, ?_⟩
  · intro v hv
    have hz := (conjTranspose_mul_self_mulVec_eq_zero V v).mp hv
    change (Vᴴ * Δ * V) *ᵥ v = 0
    rw [← mulVec_mulVec, hz, mulVec_zero]
  · have h := operatorRelativeEntropy_conjTranspose_mul_self_le V hΔ
    rw [hlog, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul] at h
    rw [hC]
    exact h

private theorem smul_trace_entries {ν ι : Type*} [Fintype ν] (c : ℝ)
    (X : Matrix ν ν ℂ) (Y : ι → ι → Matrix ν ν ℂ) :
    Matrix.of (fun i j ↦ (c • X * Y i j).trace) =
      c • Matrix.of (fun i j ↦ (X * Y i j).trace) := by
  ext i j
  rw [Matrix.smul_apply, of_apply, of_apply, Matrix.smul_mul, trace_smul]

omit [DecidableEq α] [DecidableEq δ] [Fintype ι] [DecidableEq ι] in
/-- Scaling the source weight scales the forward correlation. -/
theorem forwardCorrelation_smul (c : ℝ) (ρ : Matrix α α ℂ) (a : ι → Matrix δ α ℂ) :
    forwardCorrelation (c • ρ) a = c • forwardCorrelation ρ a :=
  smul_trace_entries c ρ (fun i j ↦ (a i)ᴴ * a j)

omit [DecidableEq α] [DecidableEq δ] [Fintype ι] [DecidableEq ι] in
/-- Scaling the target weight scales the backward correlation. -/
theorem backwardCorrelation_smul (c : ℝ) (σ : Matrix δ δ ℂ) (a : ι → Matrix δ α ℂ) :
    backwardCorrelation (c • σ) a = c • backwardCorrelation σ a :=
  smul_trace_entries c σ (fun i j ↦ a j * (a i)ᴴ)

omit [DecidableEq α] [DecidableEq δ] [Fintype ι] [DecidableEq ι] in
/-- Scaling the source weight scales the matrix of energy changes. -/
theorem energyChange_smul (c : ℝ) (ρ H : Matrix α α ℂ) (K : Matrix δ δ ℂ)
    (a : ι → Matrix δ α ℂ) :
    energyChange (c • ρ) H K a = c • energyChange ρ H K a :=
  smul_trace_entries c ρ (fun i j ↦ (a i)ᴴ * (K * a j - a j * H))

/-- The same bound with a common nonnegative prefactor for the two
Gibbs weights. -/
theorem energyEntropyBound_smul_exp (β : ℝ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (a : ι → Matrix δ α ℂ) {c : ℝ} (hc : 0 ≤ c) :
    EnergyEntropyBound β (forwardCorrelation (c • exp (-β • H)) a)
      (backwardCorrelation (c • exp (-β • K)) a)
      (energyChange (c • exp (-β • H)) H K a) := by
  rw [forwardCorrelation_smul, backwardCorrelation_smul, energyChange_smul]
  exact (energyEntropyBound_exp β hH hK a).smul hc

/-- **Matrix energy–entropy inequality.** Finite-dimensional case of
arXiv:2311.18706, Theorem 3.4 and (37). The observables may be linearly
dependent and the Hamiltonian may have degenerate eigenvalues. -/
theorem energyEntropyBound_gibbsState (β : ℝ) (hH : H.IsHermitian) (a : ι → Matrix α α ℂ) :
    EnergyEntropyBound β (forwardCorrelation (gibbsState β H) a)
      (backwardCorrelation (gibbsState β H) a) (energyChange (gibbsState β H) H H a) := by
  have hp := (hH.smul (IsSelfAdjoint.all (-β))).posDef_exp.posSemidef.trace_nonneg
  exact energyEntropyBound_smul_exp β hH hH a (inv_nonneg.mpr (Complex.nonneg_iff.mp hp).1)

/-- **Matrix energy–entropy inequality for KMS states.** Scope restriction
to a full matrix algebra in arXiv:2311.18706, Theorem 3.4. The KMS condition
itself and normalization suffice. -/
theorem energyEntropyBound_of_kms {β : ℝ} (hH : H.IsHermitian) (hρ : ρ.trace = 1)
    (h : ∀ X Y : Matrix α α ℂ,
      (ρ * (X * (exp (-β • H) * Y * exp (β • H)))).trace = (ρ * (Y * X)).trace)
    (a : ι → Matrix α α ℂ) :
    EnergyEntropyBound β (forwardCorrelation ρ a) (backwardCorrelation ρ a)
      (energyChange ρ H H a) := by
  rw [eq_gibbsState_of_kms hH hρ h]
  exact energyEntropyBound_gibbsState β hH a


end ManyBody
