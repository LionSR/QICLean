/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Channel.Entanglement.BellOverlapBound
import QICLean.Channel.Entanglement.ChoiCertificate
import QICLean.Circuit.Model.Distillation

/-!
# Zero distillable entanglement from reverse-block and Choi certificates

This module connects the dimension-independent all-copy two-qubit Bell-overlap cap
`QuantumInfo.bellOverlap_separableOperation_le` (cap `(1 + √2) / 4 < 1`) and the generic
Choi-certificate soundness bridges in `QICLean.Channel.Entanglement.ChoiCertificate` to
the operational distillation obstruction
`QuantumCircuit.distillableEntanglement_eq_zero_of_uniformBellOverlapCap`.

All results are completely general: they apply to arbitrary finite local input and output
types `A_in, B_in, A_out, B_out`, arbitrary rectangular completely positive local maps
`L, M`, arbitrary complex pure input vectors `u : A_in × B_in → ℂ`, and any
trace-preserving bipartite protocol class `P` contained in product-Kraus separable
operations (in particular `IsSeparableTPChannel` and `IsBipartiteFiniteRoundLOCC`).
No NPT assumption, fixed local dimension, or ansatz symmetry is assumed.

## Main results

* `QuantumCircuit.distillableEntanglement_eq_zero_of_reverseBlockCertificate` — map-level
  criterion: if `C(X ⊗ Y) = L(X) ⊗ M(Y)` admits a witness map `S` with `C ± S` CP, `S`
  completely copositive, and `C(|u⟩⟨u|) = S(|u⟩⟨u|)`, then every unit-trace nonnegative
  multiple `ρ = c • C(|u⟩⟨u|)` satisfies `distillableEntanglement P ρ = 0`.
* `QuantumCircuit.distillableEntanglement_eq_zero_of_choiCertificate` — Choi-matrix
  kernel criterion using `J(C) ± Q ⪰ 0`, `Q^{T₁} ⪰ 0`, and
  `(J(C) - Q)(bar u ⊗ I) = 0`.
* `QuantumCircuit.distillableEntanglement_eq_zero_of_choiCertificate_compression` —
  Choi-matrix compression criterion replacing the kernel condition with
  `(bar u ⊗ I)ᴴ (J(C) - Q) (bar u ⊗ I) = 0`.
-/

open Matrix QuantumInfo
open scoped ComplexOrder Kronecker

namespace QuantumCircuit

/-- Strict inequality `(1 + √2) / 4 < 1`, proved via `√2 < 3`. -/
private theorem one_add_sqrt_two_div_four_lt_one : (1 + Real.sqrt 2) / 4 < 1 := by
  have hsqrt : Real.sqrt 2 < 3 := by
    have h2 : (2 : ℝ) < 3 ^ 2 := by norm_num
    have hlt : Real.sqrt 2 < Real.sqrt (3 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h2
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] at hlt
  linarith

/-- **Map-level reverse-block certificate implies zero distillable entanglement.**
Let `L, M` be arbitrary rectangular completely positive local maps, `C` a bipartite linear
map acting as `C(X ⊗ Y) = L(X) ⊗ M(Y)` on all product inputs, and `S` an auxiliary linear
map with `C + S` and `C - S` completely positive, `S` completely copositive, and
`C(|u⟩⟨u|) = S(|u⟩⟨u|)` for a complex vector `u`. Then for every unit-trace state of the
form `ρ = c • C(|u⟩⟨u|)` with `c ≥ 0` and every trace-preserving bipartite protocol class
`P` contained in product-Kraus separable operations, `distillableEntanglement P ρ = 0`. -/
theorem distillableEntanglement_eq_zero_of_reverseBlockCertificate
    {A_in B_in A_out B_out : Type}
    [Fintype A_in] [DecidableEq A_in] [Fintype B_in] [DecidableEq B_in]
    [Fintype A_out] [DecidableEq A_out] [Fintype B_out] [DecidableEq B_out]
    {L : Matrix A_in A_in ℂ →ₗ[ℂ] Matrix A_out A_out ℂ}
    {M : Matrix B_in B_in ℂ →ₗ[ℂ] Matrix B_out B_out ℂ}
    {C S : Matrix (A_in × B_in) (A_in × B_in) ℂ →ₗ[ℂ]
      Matrix (A_out × B_out) (A_out × B_out) ℂ}
    (hL : IsKrausCP L) (hM : IsKrausCP M)
    (hC : ∀ X Y, C (X ⊗ₖ Y) = L X ⊗ₖ M Y)
    (hadd : IsKrausCP (C + S)) (hsub : IsKrausCP (C - S))
    (hcop : IsCompletelyCopositiveMap S)
    {u : A_in × B_in → ℂ}
    (hu : C (Matrix.vecMulVec u (star u)) = S (Matrix.vecMulVec u (star u)))
    {c : ℝ} (hc : 0 ≤ c)
    {ρ : Matrix (A_out × B_out) (A_out × B_out) ℂ}
    (hρ : ρ = (c : ℂ) • C (Matrix.vecMulVec u (star u)))
    (hρ_tr : ρ.trace = 1)
    {P : BipartiteProtocolClass}
    (hP_tp : IsTracePreservingClass P)
    (hP_sep : IsContainedInSeparable P) :
    distillableEntanglement P ρ = 0 := by
  have hcap : HasUniformBellOverlapCap ρ ((1 + Real.sqrt 2) / 4) := fun n _ Λ ↦
    bellOverlap_separableOperation_le hL hM hC hadd hsub hcop hu hc hρ n Λ
  exact distillableEntanglement_eq_zero_of_uniformBellOverlapCap
    hP_tp hP_sep hρ_tr one_add_sqrt_two_div_four_lt_one hcap

/-- **Choi-matrix kernel certificate implies zero distillable entanglement.**
Given `L, M, C` with `L, M` completely positive and `C(X ⊗ Y) = L(X) ⊗ M(Y)`, if a
bipartite certificate matrix `Q` satisfies `rectangularChoi C + Q ⪰ 0`,
`rectangularChoi C - Q ⪰ 0`, `partialTransposeFst Q ⪰ 0`, and
`(rectangularChoi C - Q) * conjVecTensorId (A_out × B_out) u = 0`, then every unit-trace
state `ρ = c • C(|u⟩⟨u|)` (`c ≥ 0`) has `distillableEntanglement P ρ = 0` for every
trace-preserving protocol class `P` contained in product-Kraus separable operations. -/
theorem distillableEntanglement_eq_zero_of_choiCertificate
    {A_in B_in A_out B_out : Type}
    [Fintype A_in] [DecidableEq A_in] [Fintype B_in] [DecidableEq B_in]
    [Fintype A_out] [DecidableEq A_out] [Fintype B_out] [DecidableEq B_out]
    {L : Matrix A_in A_in ℂ →ₗ[ℂ] Matrix A_out A_out ℂ}
    {M : Matrix B_in B_in ℂ →ₗ[ℂ] Matrix B_out B_out ℂ}
    {C : Matrix (A_in × B_in) (A_in × B_in) ℂ →ₗ[ℂ]
      Matrix (A_out × B_out) (A_out × B_out) ℂ}
    {Q : Matrix ((A_in × B_in) × (A_out × B_out)) ((A_in × B_in) × (A_out × B_out)) ℂ}
    (hL : IsKrausCP L) (hM : IsKrausCP M)
    (hC : ∀ X Y, C (X ⊗ₖ Y) = L X ⊗ₖ M Y)
    (hadd : (Matrix.rectangularChoi C + Q).PosSemidef)
    (hsub : (Matrix.rectangularChoi C - Q).PosSemidef)
    (hpt : (Matrix.partialTransposeFst Q).PosSemidef)
    {u : A_in × B_in → ℂ}
    (hker : (Matrix.rectangularChoi C - Q) * Matrix.conjVecTensorId (A_out × B_out) u = 0)
    {c : ℝ} (hc : 0 ≤ c)
    {ρ : Matrix (A_out × B_out) (A_out × B_out) ℂ}
    (hρ : ρ = (c : ℂ) • C (Matrix.vecMulVec u (star u)))
    (hρ_tr : ρ.trace = 1)
    {P : BipartiteProtocolClass}
    (hP_tp : IsTracePreservingClass P)
    (hP_sep : IsContainedInSeparable P) :
    distillableEntanglement P ρ = 0 := by
  obtain ⟨S, _, hCPadd, hCPsub, hcop, hu⟩ :=
    exists_map_of_choiCertificate hadd hsub hpt hker
  exact distillableEntanglement_eq_zero_of_reverseBlockCertificate
    hL hM hC hCPadd hCPsub hcop hu hc hρ hρ_tr hP_tp hP_sep

/-- **Choi-matrix compression certificate implies zero distillable entanglement.**
Replaces the full-matrix kernel check `(rectangularChoi C - Q) * (bar u ⊗ I) = 0` with the
smaller compressed vanishing condition
`(bar u ⊗ I)ᴴ * (rectangularChoi C - Q) * (bar u ⊗ I) = 0`. -/
theorem distillableEntanglement_eq_zero_of_choiCertificate_compression
    {A_in B_in A_out B_out : Type}
    [Fintype A_in] [DecidableEq A_in] [Fintype B_in] [DecidableEq B_in]
    [Fintype A_out] [DecidableEq A_out] [Fintype B_out] [DecidableEq B_out]
    {L : Matrix A_in A_in ℂ →ₗ[ℂ] Matrix A_out A_out ℂ}
    {M : Matrix B_in B_in ℂ →ₗ[ℂ] Matrix B_out B_out ℂ}
    {C : Matrix (A_in × B_in) (A_in × B_in) ℂ →ₗ[ℂ]
      Matrix (A_out × B_out) (A_out × B_out) ℂ}
    {Q : Matrix ((A_in × B_in) × (A_out × B_out)) ((A_in × B_in) × (A_out × B_out)) ℂ}
    (hL : IsKrausCP L) (hM : IsKrausCP M)
    (hC : ∀ X Y, C (X ⊗ₖ Y) = L X ⊗ₖ M Y)
    (hadd : (Matrix.rectangularChoi C + Q).PosSemidef)
    (hsub : (Matrix.rectangularChoi C - Q).PosSemidef)
    (hpt : (Matrix.partialTransposeFst Q).PosSemidef)
    {u : A_in × B_in → ℂ}
    (hcomp : (Matrix.conjVecTensorId (A_out × B_out) u)ᴴ * (Matrix.rectangularChoi C - Q) *
      Matrix.conjVecTensorId (A_out × B_out) u = 0)
    {c : ℝ} (hc : 0 ≤ c)
    {ρ : Matrix (A_out × B_out) (A_out × B_out) ℂ}
    (hρ : ρ = (c : ℂ) • C (Matrix.vecMulVec u (star u)))
    (hρ_tr : ρ.trace = 1)
    {P : BipartiteProtocolClass}
    (hP_tp : IsTracePreservingClass P)
    (hP_sep : IsContainedInSeparable P) :
    distillableEntanglement P ρ = 0 := by
  obtain ⟨S, _, hCPadd, hCPsub, hcop, hu⟩ :=
    exists_map_of_choiCertificate_compression hadd hsub hpt hcomp
  exact distillableEntanglement_eq_zero_of_reverseBlockCertificate
    hL hM hC hCPadd hCPsub hcop hu hc hρ hρ_tr hP_tp hP_sep

end QuantumCircuit
