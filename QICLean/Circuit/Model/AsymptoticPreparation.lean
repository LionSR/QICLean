/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Geometry.Ring
public import QICLean.Circuit.Model.Measurement
public import QICLean.Analysis.TraceNorm.PureStateTraceDistance
public import QICLean.Spectral.Eigenvalue.TailTraceNorm
public import QICLean.Channel.Positive.TraceNormContractionCoefficient
public import QICLean.Analysis.TraceNorm.Variational
public import QICLean.Analysis.Isometry.UnitaryMulVecInner

/-!
# Asymptotic preparation of sequences of states with measurements

Piroli, Styliaris and Cirac (arXiv:2103.13367, paragraph "Phases of matter") compare sequences
of states `Ψ = {|ψ_M⟩}` and `Φ = {|φ_M⟩}` on chains of increasing size: `Ψ ↦ Φ` when, for some
`k`, compositions of `k` channels of `QCcc` of depth `f(M)` map `|ψ_M⟩` to states `σ_M` with
`‖σ_M - |φ_M⟩⟨φ_M|‖₁ → 0`, where `f` is polylogarithmic in `M`. This file records the case in
which `Ψ` is the trivial sequence of product states and every `σ_M` is pure and prepared
deterministically: a sequence `φ` is *asymptotically prepared with measurements in depth `f`*
when, for all large `N`, a unit vector `ψ_N` is converted from a product vector by one round of
measurements followed by a unitary circuit, in total depth at most `f N`, and
`‖|ψ_N⟩⟨ψ_N| - |φ_N⟩⟨φ_N|‖₁ → 0`.

A conversion with one round of measurements followed by a unitary circuit
(`QuantumCircuit.IsOneRoundConversion` on the ring `QuantumCircuit.Geometry.ring N`) is the
composition of two channels of `QCcc`, the second without measurements, each of depth at most the
total depth, so this is the relation `Ψ ↦ Φ` of arXiv:2103.13367 with `k = 2` and `Ψ` the product
states.

Moved from TNLean, `TNLean/Circuit/Measurement/Asymptotic.lean` at commit `49b78ed821`
(Apache-2.0). Changes: the trace norm of `|ψ_N⟩⟨ψ_N| - |φ_N⟩⟨φ_N|` is
`Matrix.traceNorm` of the difference, the trace norm of
`QuantumCircuit.IsApproxConversion`, instead of TNLean's `traceNormPureSub`.

## Main definitions

* `QuantumCircuit.IsAsymptoticallyPreparedWithMeasurementsInDepth` — the sequence `φ` is
  prepared up to a trace-norm error tending to zero, in depth at most `f N`.

## Main results

* `QuantumCircuit.isAsymptoticallyPreparedWithMeasurementsInDepth_of_one_sub_norm_inner_le` —
  preparations whose overlap error `1 - |⟨ψ_N|φ_N⟩|` tends to zero give an asymptotic
  preparation.

## References

* arXiv:2103.13367 (Piroli, Styliaris, Cirac), paragraph "Phases of matter".

Also includes the merged declarations for: Trace norm of a difference of pure states.

Moved from TNLean, `TNLean/Algebra/PureStateTraceNorm.lean` at commit `49b78ed821`
(Apache-2.0). Changes: TNLean's `traceNormPureSub`, the trace norm of `|ψ⟩⟨ψ| - |φ⟩⟨φ|` after
enumerating the index type, is replaced by `Matrix.traceNorm` of the difference, and
its bound `traceNormPureSub_le` by `Matrix.traceNorm_vecMulVec_sub_le`.
-/

@[expose] public section

section PureStateTraceNormSection

open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace Matrix

variable {D : ℕ}

/-- **Trace norm of a rank-one matrix.** `‖|u⟩⟨v|‖₁ ≤ ‖u‖ ‖v‖`: for the unitary `U` attaining
the trace norm in its variational form, `‖|u⟩⟨v|‖₁ = |⟨u|Uv⟩| ≤ ‖u‖ ‖Uv‖ = ‖u‖ ‖v‖`. -/
theorem traceNorm_vecMulVec_le (u v : Fin D → ℂ) :
    traceNorm (vecMulVec u (star v)) ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  obtain ⟨U, hU, htr⟩ := exists_mem_unitaryGroup_trace_conjTranspose_mul_eq (vecMulVec u (star v))
  have htrace : ((vecMulVec u (star v))ᴴ * U).trace =
      ⟪WithLp.toLp 2 u, WithLp.toLp 2 (U *ᵥ v)⟫_ℂ := by
    rw [conjTranspose_vecMulVec, star_star, vecMulVec_mul, trace_vecMulVec,
      EuclideanSpace.inner_toLp_toLp, dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u) (WithLp.toLp 2 (U *ᵥ v))
  rw [← htrace, htr, Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg _),
    norm_eq_of_mulVec_eq hU (x := WithLp.toLp 2 v) (x' := WithLp.toLp 2 (U *ᵥ v)) rfl] at h
  exact h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Trace norm of a difference of pure states**, for vectors of a finite Euclidean space:
`‖|ψ⟩⟨ψ| - |φ⟩⟨φ|‖₁ ≤ 2 √(2 (1 - |⟨ψ|φ⟩|))` for unit vectors `ψ` and `φ`. The trace norm is
`2 √(1 - |⟨ψ|φ⟩|²)`, and `1 - t² ≤ 2 (1 - t)` for `0 ≤ t ≤ 1`.

Source: arXiv:2103.13367, paragraph "Phases of matter", the trace norm
`‖σ_M - |φ_M⟩⟨φ_M|‖₁` at a pure state `σ_M = |ψ_M⟩⟨ψ_M|`. -/
theorem traceNorm_vecMulVec_sub_le {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    (hφ : ‖φ‖ = 1) :
    traceNorm (vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ)) -
        vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ))) ≤
      2 * Real.sqrt (2 * (1 - ‖⟪ψ, φ⟫_ℂ‖)) := by
  have h := traceDistance_eq_traceNorm
    (vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ)))
    (vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ)))
  rw [traceDistance_vecMulVec_eq hψ hφ] at h
  have hz : ‖⟪ψ, φ⟫_ℂ‖ ≤ 1 := by
    simpa [hψ, hφ] using norm_inner_le_norm (𝕜 := ℂ) ψ φ
  have hle : 1 - ‖⟪ψ, φ⟫_ℂ‖ ^ 2 ≤ 2 * (1 - ‖⟪ψ, φ⟫_ℂ‖) := by
    nlinarith [norm_nonneg ⟪ψ, φ⟫_ℂ]
  linarith [Real.sqrt_le_sqrt hle]

/-- **Trace norm of a difference of pure states.** For unit vectors `ψ` and `φ`,
`‖|ψ⟩⟨ψ| - |φ⟩⟨φ|‖₁ ≤ 2 √(2 (1 - |⟨ψ|φ⟩|))`. -/
theorem traceNorm_pureStateProj_sub_le {ψ φ : EuclideanSpace ℂ (Fin D)} (hψ : ‖ψ‖ = 1)
    (hφ : ‖φ‖ = 1) :
    traceNorm (pureStateProj (WithLp.ofLp ψ) - pureStateProj (WithLp.ofLp φ)) ≤
      2 * Real.sqrt (2 * (1 - ‖⟪ψ, φ⟫_ℂ‖)) := by
  simp only [pureStateProj]
  exact traceNorm_vecMulVec_sub_le hψ hφ

end Matrix

end

end PureStateTraceNormSection

section AsymptoticPreparationSection

open Filter Topology Matrix
open scoped InnerProductSpace

namespace QuantumCircuit

variable {d : ℕ}

/-- **Asymptotic preparation with measurements.** The sequence of vectors `φ N` on the rings of
`N` sites is prepared with measurements in depth `f` when there are unit vectors `ψ N`, each
converted for all large `N` from a product vector by one round of measurements in depth `T₁`
followed by a unitary circuit of depth `T₂`, with `T₁ + T₂ ≤ f N`, and
`‖|ψ_N⟩⟨ψ_N| - |φ_N⟩⟨φ_N|‖₁ → 0`.

Source: arXiv:2103.13367, paragraph "Phases of matter": `Ψ ↦ Φ` "if `∃ k ∈ ℕ` and a sequence of
(mixed) states `{σ_M}`, s.t. `|ψ_M⟩ → σ_M` under `QCcc^{(k)}_{f(M)}` and
`‖σ_M - |φ_M⟩⟨φ_M|‖₁ → 0`", here with `|ψ_M⟩` the product state, `k = 2` (a preparation with
measurements, then a circuit), and `σ_M = |ψ_M⟩⟨ψ_M|` pure. -/
def IsAsymptoticallyPreparedWithMeasurementsInDepth (f : ℕ → ℝ)
    (φ : (N : ℕ) → EuclideanSpace ℂ (Fin N → Fin d)) : Prop :=
  ∃ ψ : (N : ℕ) → EuclideanSpace ℂ (Fin N → Fin d),
    (∀ᶠ N in atTop, ∀ [NeZero N], ‖ψ N‖ = 1 ∧
      ∃ T : ℕ, (T : ℝ) ≤ f N ∧ ∃ T₁ T₂ : ℕ, T₁ + T₂ ≤ T ∧ ∃ v : Fin N → Fin d → ℂ,
        IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ s, v s (σ s))
          (fun s => ψ N s)) ∧
    Tendsto (fun N => traceNorm
      (vecMulVec (WithLp.ofLp (ψ N)) (star (WithLp.ofLp (ψ N))) -
        vecMulVec (WithLp.ofLp (φ N)) (star (WithLp.ofLp (φ N))))) atTop (𝓝 0)

/-- **Overlap errors tending to zero give an asymptotic preparation.** If the target vectors are
eventually unit vectors, and for all large `N` some unit vector `ψ` with
`1 - |⟨ψ|φ_N⟩| ≤ ε N` is converted from a product vector by one round of measurements followed
by a unitary circuit, in total depth at most `f N`, where
`ε N → 0`, then `φ` is asymptotically prepared with measurements in depth `f`: by
`Matrix.traceNorm_vecMulVec_sub_le`, `‖|ψ⟩⟨ψ| - |φ_N⟩⟨φ_N|‖₁ ≤ 2 √(2 ε N)`.

Source: arXiv:2103.13367, paragraph "Phases of matter" (the trace-norm convergence). -/
theorem isAsymptoticallyPreparedWithMeasurementsInDepth_of_one_sub_norm_inner_le {f : ℕ → ℝ}
    {φ : (N : ℕ) → EuclideanSpace ℂ (Fin N → Fin d)} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hφ : ∀ᶠ N in atTop, ‖φ N‖ = 1)
    (h : ∀ᶠ N in atTop, ∀ [NeZero N], ∃ ψ : EuclideanSpace ℂ (Fin N → Fin d), ‖ψ‖ = 1 ∧
      (∃ T : ℕ, (T : ℝ) ≤ f N ∧ ∃ T₁ T₂ : ℕ, T₁ + T₂ ≤ T ∧ ∃ v : Fin N → Fin d → ℂ,
        IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ s, v s (σ s))
          (fun s => ψ s)) ∧
      1 - ‖⟪ψ, φ N⟫_ℂ‖ ≤ ε N) :
    IsAsymptoticallyPreparedWithMeasurementsInDepth f φ := by
  classical
  -- The property asked of `ψ N`, at a positive length.
  let P : (N : ℕ) → [NeZero N] → EuclideanSpace ℂ (Fin N → Fin d) → Prop := fun N _ ψ =>
    ‖ψ‖ = 1 ∧ (∃ T : ℕ, (T : ℝ) ≤ f N ∧ ∃ T₁ T₂ : ℕ, T₁ + T₂ ≤ T ∧ ∃ v : Fin N → Fin d → ℂ,
      IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ s, v s (σ s)) (fun s => ψ s)) ∧
      1 - ‖⟪ψ, φ N⟫_ℂ‖ ≤ ε N
  have key : ∀ N, ∃ ψ : EuclideanSpace ℂ (Fin N → Fin d),
      ∀ [NeZero N], (∃ ψ', P N ψ') → P N ψ := by
    intro N
    by_cases hN : N = 0
    · exact ⟨0, fun _ => absurd hN (NeZero.ne N)⟩
    · have : NeZero N := ⟨hN⟩
      by_cases hex : ∃ ψ', P N ψ'
      · obtain ⟨ψ', hψ'⟩ := hex
        exact ⟨ψ', fun _ => hψ'⟩
      · exact ⟨0, fun h' => absurd h' hex⟩
  choose ψ hψ using key
  have hev : ∀ᶠ N in atTop, ∀ [NeZero N], P N (ψ N) :=
    h.mono fun N hN _ => hψ N (hN)
  refine ⟨ψ, hev.mono fun N hN _ => ⟨hN.1, hN.2.1⟩, ?_⟩
  -- The trace-norm bound `2 √(2 ε N)`.
  have hlim : Tendsto (fun N => 2 * Real.sqrt (2 * ε N)) atTop (𝓝 0) := by
    simpa using ((hε.const_mul 2).sqrt).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun N => traceNorm_nonneg _) ?_ hlim
  filter_upwards [hev, hφ, eventually_ge_atTop 1] with N hN hφN hN1
  have : NeZero N := ⟨by omega⟩
  obtain ⟨hψ1, -, herr⟩ := hN
  calc _ ≤ 2 * Real.sqrt (2 * (1 - ‖⟪ψ N, φ N⟫_ℂ‖)) :=
        traceNorm_vecMulVec_sub_le hψ1 hφN
    _ ≤ 2 * Real.sqrt (2 * ε N) := by gcongr

end QuantumCircuit

end AsymptoticPreparationSection
