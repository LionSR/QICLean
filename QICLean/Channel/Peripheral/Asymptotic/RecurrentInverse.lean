/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Peripheral.Asymptotic.AsymptoticImage
public import QICLean.Channel.Determinant.Bound
public import QICLean.Channel.Schwarz.Closure
public import QICLean.Channel.Schwarz.TwoPositive
import QICLean.Channel.Peripheral.Projection.CesaroRecurrence

/-!
# The recurrent inverse on Wolf's asymptotic image

A positive trace-preserving map `T` permutes its asymptotic image `X_T`, the range of the
peripheral projection `P`. Let `S` be the inverse of `T` on `X_T`, extended by `P`:

`S ∘ T = P = T ∘ S`, `S ∘ P = S = P ∘ S`.

Along the recurrent subsequence with `T ^ (n i) → P` the preceding powers `T ^ (n i - 1)` converge
to `S`. Hence `S` is again positive and trace preserving, and it inherits the Schwarz inequality
from `T`, and that of its trace adjoint from the trace adjoint of `T`. Wolf writes `T⁻¹` for `S` in
the proof of Theorem 6.16.

## Main results

* `IsPositiveMap.exists_peripheralRestrictedInverse`: the inverse on the asymptotic image as a
  limit of powers.
* `IsSchwarzMap.of_tendsto_pow`, `IsSchwarzMap.traceAdjointMap_of_tendsto_pow`: the Schwarz
  inequality for a limit of powers, and for its trace adjoint.

## References

* M. Wolf, *Quantum Channels & Operations: Guided Tour*, proof of Theorem 6.16,
  local source `Notes/WolfNoteTexSource/ch06_spectral_properties.tex`,
  lines 1626--1640.
-/

@[expose] public section

open Filter Matrix
open scoped Topology Matrix ComplexOrder MatrixOrder TNOperatorSpace

variable {D : ℕ} {T S : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}

/-- A pointwise limit of powers of a positive Schwarz map is a Schwarz map. -/
theorem IsSchwarzMap.of_tendsto_pow (hT : IsSchwarzMap T) (hPos : IsPositiveMap T) {n : ℕ → ℕ}
    (hn : ∀ X, Tendsto (fun i ↦ (T ^ n i) X) atTop (𝓝 (S X))) : IsSchwarzMap S :=
  .of_tendsto (fun i ↦ hT.pow hPos (n i)) hn

/-- If the trace adjoint of a positive map is a Schwarz map, then so is the trace adjoint of every
pointwise limit of its powers. -/
theorem IsSchwarzMap.traceAdjointMap_of_tendsto_pow (hT : IsSchwarzMap (traceAdjointMap T))
    (hPos : IsPositiveMap T) {n : ℕ → ℕ}
    (hn : ∀ X, Tendsto (fun i ↦ (T ^ n i) X) atTop (𝓝 (S X))) :
    IsSchwarzMap (traceAdjointMap S) :=
  hT.of_tendsto_pow hPos.traceAdjointMap fun X ↦ by
    simpa only [traceAdjointMap_pow] using tendsto_traceAdjointMap hn X

/-- **Wolf Theorem 6.16, inverse on the asymptotic image.** For a positive trace-preserving `T`
there is a positive trace-preserving map `S`, a limit of powers of `T`, which inverts `T` on the
asymptotic image and annihilates the complementary spectral subspace. No inverse of `T` on the whole
matrix algebra is asserted.

Source: Wolf, proof of Theorem 6.16, local source
`Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines 1629--1640. -/
theorem IsPositiveMap.exists_peripheralRestrictedInverse [NeZero D]
    (hPos : IsPositiveMap T) (hTP : IsTracePreservingMap T) :
    ∃ S : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ),
      (∃ n : ℕ → ℕ, ∀ X, Tendsto (fun i ↦ (T ^ n i) X) atTop (𝓝 (S X))) ∧
      IsPositiveMap S ∧ IsTracePreservingMap S ∧
      S ∘ₗ T = T.peripheralProjection ∧ T ∘ₗ S = T.peripheralProjection ∧
      S ∘ₗ T.peripheralProjection = S ∧ T.peripheralProjection ∘ₗ S = S := by
  set P := T.peripheralProjection
  -- `T` restricts to a bijection of the asymptotic image.
  let R : T.peripheralSubspace →ₗ[ℂ] T.peripheralSubspace :=
    T.restrict fun X hX ↦ T.map_peripheralSubspace_le ⟨X, hX, rfl⟩
  have hR : Function.Surjective R := by
    rintro ⟨Y, hY⟩
    obtain ⟨X, hX, rfl⟩ := (hPos.map_peripheralSubspace hTP).ge hY
    exact ⟨⟨X, hX⟩, rfl⟩
  let e := LinearEquiv.ofBijective R ⟨LinearMap.injective_iff_surjective.2 hR, hR⟩
  let S : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ) := T.peripheralSubspace.subtype ∘ₗ
    e.symm.toLinearMap ∘ₗ P.codRestrict _ T.peripheralProjection_apply_mem
  have hTS (X) : T (S X) = P X := congrArg Subtype.val (e.apply_symm_apply _)
  have hS (X) : S X ∈ T.peripheralSubspace := Subtype.property _
  have hPS (X) : P (S X) = S X := T.peripheralProjection_apply_of_mem (hS X)
  have hST (X) : S (T X) = P X := by
    have hP := T.peripheralProjection_apply_mem X
    refine congrArg Subtype.val (e.injective (a₁ := ⟨S (T X), hS _⟩) (a₂ := ⟨P X, hP⟩) ?_)
    exact Subtype.ext ((hTS _).trans (LinearMap.congr_fun T.peripheralProjection_comp X))
  have hSP (X) : S (P X) = S X := by
    rw [← hTS X, hST, hPS]
  -- The predecessors of the recurrent powers converge to `S`.
  obtain ⟨n, hn, hn₀, hlim⟩ := hPos.exists_strictMono_tendsto_pow_peripheralProjection hTP
  have hpos (i : ℕ) : n i - 1 + 1 = n i :=
    Nat.sub_add_cancel (hn₀.trans_le (hn.monotone (Nat.zero_le i)))
  have hlimS (X) : Tendsto (fun i ↦ (T ^ (n i - 1)) X) atTop (𝓝 (S X)) := by
    have h₁ : Tendsto (fun i ↦ (T ^ (n i - 1)) (P X)) atTop (𝓝 (S X)) := by
      refine (hPS X ▸ hlim (S X)).congr fun i ↦ ?_
      rw [← hTS X, ← mul_apply_eq_comp (T ^ _) T, ← pow_succ, hpos]
    have h₂ : Tendsto (fun m ↦ (T ^ m) (X - P X)) atTop (𝓝 0) :=
      T.tendsto_pow_apply_zero_of_mem_nonPeripheralSubspace
        (hPos.eigenvalue_norm_le_one_of_tracePreserving hTP) (T.sub_peripheralProjection_mem X)
    have h₃ := h₁.add (h₂.comp ((tendsto_sub_atTop_nat 1).comp hn.tendsto_atTop))
    rw [add_zero] at h₃
    refine h₃.congr fun i ↦ ?_
    rw [Function.comp_apply, Function.comp_apply, ← map_add, add_sub_cancel]
  exact ⟨S, ⟨_, hlimS⟩, .of_tendsto (fun i ↦ hPos.pow _) hlimS,
    .of_tendsto (fun i ↦ hTP.pow _) hlimS, LinearMap.ext hST, LinearMap.ext hTS, LinearMap.ext hSP,
    LinearMap.ext hPS⟩
