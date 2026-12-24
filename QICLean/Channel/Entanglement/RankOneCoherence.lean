/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Kronecker.Vectors
public import QICLean.Channel.Entanglement.BipartiteCopies
import QICLean.Analysis.Order.PowerAmplification
import QICLean.Channel.Entanglement.LocalTensorCopies
import QICLean.Spectral.Projection.TwoForms
import QICLean.Analysis.TraceNorm.OptimizedPureStateTraceError
import QICLean.Channel.Entanglement.TraceNormCoherence

/-!
# Dimension-independent rank-one coherence bound for locally factorized maps

This file states the all-copy coherence inequality for vectors

  `‖⟨a₀ ⊗ b₀ | ρ^{⊗ N} | a₁ ⊗ b₁⟩‖ ^ 4 ≤ p₀₀ p₀₁ p₁₀ p₁₁`

where `pᵢⱼ = Re ⟨aᵢ ⊗ bⱼ | ρ^{⊗ N} | aᵢ ⊗ bⱼ⟩`, for any bipartite operator
`ρ = c • C(|u⟩⟨u|)` (`c ≥ 0`) produced by a locally factorized completely
positive map `C = L ⊗ M` acting on an arbitrary complex vector `u`, whenever `C`
admits a single-copy reverse-block certificate `S` satisfying:
1. `IsCPMap (C + S)` and `IsCPMap (C - S)`,
2. `IsCompletelyCopositiveMap S`,
3. `C(|u⟩⟨u|) = S(|u⟩⟨u|)`.

It is the case of the rank-one filters `|e⟩⟨aᵢ|` and `|f⟩⟨bⱼ|`, with `e` and `f` fixed unit
vectors, of the trace-norm bound `QuantumInfo.traceNorm_coherence_pow_four_le_of_smul`.

## Main declarations

* `QuantumInfo.rankOne_coherence_pow_four_le_of_smul` — the bound for any nonnegative
  real multiple `ρ = c • C(|u⟩⟨u|)`.
* `QuantumInfo.rankOne_coherence_pow_four_le` — the bound for `C(|u⟩⟨u|)`.
-/

@[expose] public section

open Matrix Finset
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

/-- Between the rank-one filters `|e⟩⟨x|` and `|e⟩⟨y|`, with `e` a unit vector, the trace is the
matrix element `⟨x | R | y⟩`. -/
private theorem trace_rankOne_filter {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (i : α) (j : β) (R : Matrix (α × β) (α × β) ℂ) (a a' : α → ℂ) (b b' : β → ℂ) :
    ((Matrix.vecMulVec (Pi.single i 1) (star a) ⊗ₖ Matrix.vecMulVec (Pi.single j 1) (star b)) * R *
      (Matrix.vecMulVec (Pi.single i 1) (star a') ⊗ₖ
        Matrix.vecMulVec (Pi.single j 1) (star b'))ᴴ).trace =
      star (Matrix.vecKronecker a b) ⬝ᵥ R *ᵥ Matrix.vecKronecker a' b' := by
  have h : ∀ (x : α → ℂ) (y : β → ℂ),
      Matrix.vecMulVec (Pi.single i 1) (star x) ⊗ₖ Matrix.vecMulVec (Pi.single j 1) (star y) =
        Matrix.vecMulVec (Pi.single (i, j) 1) (star (Matrix.vecKronecker x y)) := by
    intro x y
    ext ⟨k, l⟩ ⟨m, n⟩
    by_cases hk : k = i <;> by_cases hl : l = j <;>
      simp [Matrix.vecMulVec_apply, Matrix.vecKronecker_apply, hk, hl]
  rw [h, h, Matrix.conjTranspose_vecMulVec, star_star, Matrix.vecMulVec_mul,
    Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec,
    ← Matrix.dotProduct_mulVec]
  simp

/-- **Sharp all-copy rank-one coherence inequality for any nonnegative multiple
`ρ = c • C(|u⟩⟨u|)`.** Covers both normalized states `ρ = (tr C(|u⟩⟨u|))⁻¹ • C(|u⟩⟨u|)`
and unnormalized / zero multiples `c = 0`. -/
theorem QuantumInfo.rankOne_coherence_pow_four_le_of_smul
    {A_in B_in A_out B_out : Type}
    [Fintype A_in] [Fintype B_in] [Fintype A_out] [Fintype B_out]
    {L : Matrix A_in A_in ℂ →ₗ[ℂ] Matrix A_out A_out ℂ}
    {M : Matrix B_in B_in ℂ →ₗ[ℂ] Matrix B_out B_out ℂ}
    {C S : Matrix (A_in × B_in) (A_in × B_in) ℂ →ₗ[ℂ] Matrix (A_out × B_out) (A_out × B_out) ℂ}
    (hL : IsCPMap L) (hM : IsCPMap M)
    (hC : ∀ X Y, C (X ⊗ₖ Y) = L X ⊗ₖ M Y)
    (hadd : IsCPMap (C + S)) (hsub : IsCPMap (C - S))
    (hcop : IsCompletelyCopositiveMap S)
    {u : A_in × B_in → ℂ}
    (hu : C (Matrix.vecMulVec u (star u)) = S (Matrix.vecMulVec u (star u)))
    {c : ℝ} (hc : 0 ≤ c)
    {ρ : Matrix (A_out × B_out) (A_out × B_out) ℂ}
    (hρ : ρ = (c : ℂ) • C (Matrix.vecMulVec u (star u)))
    (N : ℕ)
    (a₀ a₁ : (Fin N → A_out) → ℂ) (b₀ b₁ : (Fin N → B_out) → ℂ) :
    let ρ_N := QuantumInfo.bipartiteCopies N ρ
    let p00 := (star (Matrix.vecKronecker a₀ b₀) ⬝ᵥ ρ_N *ᵥ Matrix.vecKronecker a₀ b₀).re
    let p01 := (star (Matrix.vecKronecker a₀ b₁) ⬝ᵥ ρ_N *ᵥ Matrix.vecKronecker a₀ b₁).re
    let p10 := (star (Matrix.vecKronecker a₁ b₀) ⬝ᵥ ρ_N *ᵥ Matrix.vecKronecker a₁ b₀).re
    let p11 := (star (Matrix.vecKronecker a₁ b₁) ⬝ᵥ ρ_N *ᵥ Matrix.vecKronecker a₁ b₁).re
    ‖star (Matrix.vecKronecker a₀ b₀) ⬝ᵥ ρ_N *ᵥ Matrix.vecKronecker a₁ b₁‖ ^ 4 ≤
      p00 * p01 * p10 * p11 := by
  classical
  intro ρ_N p00 p01 p10 p11
  rcases isEmpty_or_nonempty ((Fin N → A_out) × (Fin N → B_out)) with h | ⟨⟨i, j⟩⟩
  · simp [p00, p01, p10, p11, dotProduct]
  have hbase := QuantumInfo.traceNorm_coherence_pow_four_le_of_smul hL hM hC hadd hsub hcop hu
    hc hρ N
    (Matrix.vecMulVec (Pi.single i 1) (star a₀)) (Matrix.vecMulVec (Pi.single i 1) (star a₁))
    (Matrix.vecMulVec (Pi.single j 1) (star b₀)) (Matrix.vecMulVec (Pi.single j 1) (star b₁))
  simp only [Matrix.kronecker, trace_rankOne_filter] at hbase
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 4) hbase
  rw [← trace_rankOne_filter i j]
  exact Matrix.norm_trace_le_traceNorm _

/-- **Sharp all-copy rank-one coherence inequality for `C(|u⟩⟨u|)`.**
Under the single-copy local-factorization and reverse-block hypotheses, for every `N : ℕ`
and arbitrary local filter vectors `a₀, a₁, b₀, b₁`,

  `‖⟨a₀ ⊗ b₀ | R_N | a₁ ⊗ b₁⟩‖ ^ 4 ≤ p₀₀ * p₀₁ * p₁₀ * p₁₁`

where `R_N = bipartiteCopies N (C(|u⟩⟨u|))` and `pᵢⱼ = Re ⟨aᵢ ⊗ bⱼ | R_N | aᵢ ⊗ bⱼ⟩`. -/
theorem QuantumInfo.rankOne_coherence_pow_four_le
    {A_in B_in A_out B_out : Type}
    [Fintype A_in] [Fintype B_in] [Fintype A_out] [Fintype B_out]
    {L : Matrix A_in A_in ℂ →ₗ[ℂ] Matrix A_out A_out ℂ}
    {M : Matrix B_in B_in ℂ →ₗ[ℂ] Matrix B_out B_out ℂ}
    {C S : Matrix (A_in × B_in) (A_in × B_in) ℂ →ₗ[ℂ] Matrix (A_out × B_out) (A_out × B_out) ℂ}
    (hL : IsCPMap L) (hM : IsCPMap M)
    (hC : ∀ X Y, C (X ⊗ₖ Y) = L X ⊗ₖ M Y)
    (hadd : IsCPMap (C + S)) (hsub : IsCPMap (C - S))
    (hcop : IsCompletelyCopositiveMap S)
    {u : A_in × B_in → ℂ}
    (hu : C (Matrix.vecMulVec u (star u)) = S (Matrix.vecMulVec u (star u)))
    (N : ℕ)
    (a₀ a₁ : (Fin N → A_out) → ℂ) (b₀ b₁ : (Fin N → B_out) → ℂ) :
    let R_N := QuantumInfo.bipartiteCopies N (C (Matrix.vecMulVec u (star u)))
    let p00 := (star (Matrix.vecKronecker a₀ b₀) ⬝ᵥ R_N *ᵥ Matrix.vecKronecker a₀ b₀).re
    let p01 := (star (Matrix.vecKronecker a₀ b₁) ⬝ᵥ R_N *ᵥ Matrix.vecKronecker a₀ b₁).re
    let p10 := (star (Matrix.vecKronecker a₁ b₀) ⬝ᵥ R_N *ᵥ Matrix.vecKronecker a₁ b₀).re
    let p11 := (star (Matrix.vecKronecker a₁ b₁) ⬝ᵥ R_N *ᵥ Matrix.vecKronecker a₁ b₁).re
    ‖star (Matrix.vecKronecker a₀ b₀) ⬝ᵥ R_N *ᵥ Matrix.vecKronecker a₁ b₁‖ ^ 4 ≤
      p00 * p01 * p10 * p11 :=
  QuantumInfo.rankOne_coherence_pow_four_le_of_smul hL hM hC hadd hsub hcop hu zero_le_one
    (by simp) N a₀ a₁ b₀ b₁
