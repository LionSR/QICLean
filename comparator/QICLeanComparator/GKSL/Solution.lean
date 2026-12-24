/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Semigroup.LindbladForm.GKSLTheorem
import QICLean.Channel.KrausMap.CompletelyPositiveClosure
public import QICLean.Channel.Schwarz.TwoPositive

/-!
# Generators of quantum dynamical semigroups: proof

The definitions repeat those of the challenge. Complete positivity is identified with the existence
of a Kraus representation, and the entrywise exponential series with the exponential in the algebra
of continuous linear maps. The two theorems then follow from the existence of a generator
(`continuousDynSemigroup_eq_exp`) and from `gksl_iff_lindbladForm`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace GKSL

variable {D : ℕ}

section Definitions

-- The library imports a second path to the normed ring structure of `ℂ`. Without it the definitions
-- elaborate as in the challenge.
attribute [-instance] instCommCStarAlgebraComplex

/-- A linear map `E` on `D × D` matrices is **completely positive** when, for every `k`, applying
`E` to each `D × D` block of a positive semidefinite matrix on `ℂ^D ⊗ ℂ^k` gives a positive
semidefinite matrix; that is, `E ⊗ id_k` is positive for every `k`. -/
def IsCompletelyPositive (E : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) : Prop :=
  ∀ (k : ℕ) (X : Matrix (Fin D × Fin k) (Fin D × Fin k) ℂ), X.PosSemidef →
    (Matrix.of fun p q : Fin D × Fin k ↦
      E (Matrix.of fun i j ↦ X (i, p.2) (j, q.2)) p.1 q.1).PosSemidef

/-- A **quantum channel** on `D × D` matrices: a completely positive trace-preserving linear map. -/
structure IsChannel (E : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) : Prop where
  /-- The map is completely positive. -/
  completelyPositive : IsCompletelyPositive E
  /-- The map preserves the trace. -/
  trace_map : ∀ X, (E X).trace = X.trace

/-- A **quantum dynamical semigroup** on `D × D` matrices: channels `T t` for `t ≥ 0` with
`T 0 = id` and `T (s + t) = T s ∘ T t`, such that `t ↦ T t X` is continuous on `[0, ∞)` for every
matrix `X`. The values `T t` at negative `t` are not constrained. -/
structure IsQuantumDynamicalSemigroup
    (T : ℝ → Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) : Prop where
  /-- Each `T t` with `t ≥ 0` is a quantum channel. -/
  channel : ∀ t, 0 ≤ t → IsChannel (T t)
  /-- The semigroup starts at the identity. -/
  map_zero : T 0 = LinearMap.id
  /-- The semigroup law. -/
  map_add : ∀ s t, 0 ≤ s → 0 ≤ t → T (s + t) = T s ∘ₗ T t
  /-- Continuity in time, entry by entry. -/
  continuousOn : ∀ X, ContinuousOn (fun t ↦ T t X) (Set.Ici 0)

/-- `T` is **generated** by `L` when `T t = exp (t L)` for `t ≥ 0`: for every matrix `X`, the series
`∑ₖ (tᵏ / k!) Lᵏ X` converges to `T t X`, entry by entry. -/
def IsGeneratedBy (T : ℝ → Module.End ℂ (Matrix (Fin D) (Fin D) ℂ))
    (L : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ X,
    HasSum (fun k : ℕ ↦ ((t : ℂ) ^ k / (k.factorial : ℂ)) • (L ^ k) X) (T t X)

/-- `L` has **Lindblad form** when there are a Hermitian matrix `H` and finitely many matrices
`A₁, …, Aᵣ` with
`L ρ = -i (H ρ - ρ H) + ∑ⱼ (Aⱼ ρ Aⱼᴴ - ½ (Aⱼᴴ Aⱼ ρ + ρ Aⱼᴴ Aⱼ))` for every matrix `ρ`. -/
def HasLindbladForm (L : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) : Prop :=
  ∃ (r : ℕ) (H : Matrix (Fin D) (Fin D) ℂ) (A : Fin r → Matrix (Fin D) (Fin D) ℂ),
    H.IsHermitian ∧ ∀ ρ, L ρ = -Complex.I • (H * ρ - ρ * H) +
      ∑ j, (A j * ρ * (A j)ᴴ - (1 / 2 : ℂ) • ((A j)ᴴ * A j * ρ + ρ * ((A j)ᴴ * A j)))

end Definitions

/-! ### Comparison with the definitions of the library -/

private theorem isCompletelyPositive_iff (E : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) :
    IsCompletelyPositive E ↔ IsCPMap E := by
  refine ⟨fun h ↦ ?_, fun h k ↦ h.isNPositiveMap k⟩
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact isCPMap_finZero _
  · have : NeZero D := ⟨hD.ne'⟩
    exact isCPMap_iff_isNPositiveMap_card.mpr (h D)

private theorem isChannel_iff (E : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) :
    IsChannel E ↔ _root_.IsChannel E :=
  ⟨fun h ↦ ⟨(isCompletelyPositive_iff E).mp h.completelyPositive, h.trace_map⟩,
    fun h ↦ ⟨(isCompletelyPositive_iff E).mpr h.cp, h.tp⟩⟩

section Exponential

open scoped TNOperatorSpace

local instance : IsNormableSpace ℂ (Matrix (Fin D) (Fin D) ℂ) :=
  ⟨⟨normSeminorm ℂ (Matrix (Fin D) (Fin D) ℂ), norm_withSeminorms ℂ (Matrix (Fin D) (Fin D) ℂ)⟩⟩

private theorem hasSum_expSemigroup (L : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) (t : ℝ)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    HasSum (fun k : ℕ ↦ ((t : ℂ) ^ k / (k.factorial : ℂ)) • (L ^ k) X) (expSemigroup L t X) := by
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • endEquiv L)).mapL
    (ContinuousLinearMap.apply ℂ (Matrix (Fin D) (Fin D) ℂ) X)
  have hterm (k : ℕ) : ContinuousLinearMap.apply ℂ (Matrix (Fin D) (Fin D) ℂ) X
      (((k.factorial : ℂ)⁻¹) • ((t : ℂ) • endEquiv L) ^ k) =
        ((t : ℂ) ^ k / (k.factorial : ℂ)) • (L ^ k) X := by
    rw [smul_pow, smul_smul, ← map_pow, div_eq_inv_mul]
    rfl
  convert h using 1
  · exact funext fun k ↦ (hterm k).symm
  · rfl

private theorem continuous_endEquiv {T : ℝ → Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hT : ∀ X, Continuous fun t ↦ T t X) : Continuous fun t ↦ endEquiv (T t) :=
  continuous_clm_apply.mpr hT

private theorem continuous_expSemigroup_apply (L : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ))
    (X : Matrix (Fin D) (Fin D) ℂ) : Continuous fun t ↦ expSemigroup L t X :=
  continuous_clm_apply.mp (expSemigroup_isContinuousDynSemigroup L).continuous X

end Exponential

private theorem isGeneratedBy_iff (T : ℝ → Module.End ℂ (Matrix (Fin D) (Fin D) ℂ))
    (L : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) :
    IsGeneratedBy T L ↔ ∀ t, 0 ≤ t → T t = expSemigroup L t := by
  refine ⟨fun h t ht ↦ LinearMap.ext fun X ↦ (h t ht X).unique (hasSum_expSemigroup L t X),
    fun h t ht X ↦ ?_⟩
  rw [h t ht]
  exact hasSum_expSemigroup L t X

private theorem hasLindbladForm_iff (L : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) :
    HasLindbladForm L ↔ ∃ F : LindbladForm D, L = F.toLinearMap := by
  have key (F : LindbladForm D) (ρ : Matrix (Fin D) (Fin D) ℂ) : F.toLinearMap ρ =
      -Complex.I • (F.H * ρ - ρ * F.H) + ∑ j, (F.L j * ρ * (F.L j)ᴴ -
        (1 / 2 : ℂ) • ((F.L j)ᴴ * F.L j * ρ + ρ * ((F.L j)ᴴ * F.L j))) := by
    change Complex.I • (ρ * F.H - F.H * ρ) + ∑ j, dissipator (F.L j) ρ = _
    rw [neg_smul, ← smul_neg, neg_sub]
    simp only [dissipator, smul_add, sub_sub]
  constructor
  · rintro ⟨r, H, A, hH, hL⟩
    exact ⟨⟨r, H, A, hH⟩, LinearMap.ext fun ρ ↦ (hL ρ).trans (key ⟨r, H, A, hH⟩ ρ).symm⟩
  · rintro ⟨F, rfl⟩
    exact ⟨F.r, F.H, F.L, F.H_hermitian, key F⟩

private theorem isQuantumDynamicalSemigroup_of_generated
    {T : ℝ → Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}
    {L : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hL : HasLindbladForm L) (hT : IsGeneratedBy T L) : IsQuantumDynamicalSemigroup T := by
  rw [isGeneratedBy_iff] at hT
  have hgen := (gksl_iff_lindbladForm L).mpr ((hasLindbladForm_iff L).mp hL)
  refine ⟨fun t ht ↦ ?_, ?_, fun s t hs ht ↦ ?_, fun X ↦ ?_⟩
  · rw [hT t ht]
    exact (isChannel_iff _).mpr (hgen t ht)
  · rw [hT 0 le_rfl, expSemigroup_zero]
  · rw [hT _ (add_nonneg hs ht), hT s hs, hT t ht, expSemigroup_comp]
  · exact (continuous_expSemigroup_apply L X).continuousOn.congr fun t ht ↦ by rw [hT t ht]

private theorem hasLindbladForm_of_semigroup
    {T : ℝ → Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}
    {L : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hS : IsQuantumDynamicalSemigroup T) (hT : IsGeneratedBy T L) : HasLindbladForm L := by
  rw [isGeneratedBy_iff] at hT
  refine (hasLindbladForm_iff L).mpr ((gksl_iff_lindbladForm L).mp fun t ht ↦ ?_)
  rw [← hT t ht]
  exact (isChannel_iff _).mp (hS.channel t ht)

private theorem exists_isGeneratedBy {T : ℝ → Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hS : IsQuantumDynamicalSemigroup T) : ∃ L, IsGeneratedBy T L := by
  have hcont : IsContinuousDynSemigroup fun t ↦ T (max t 0) := by
    refine ⟨⟨fun s t hs ht ↦ ?_, ?_⟩, continuous_endEquiv fun X ↦ ?_⟩
    · simp only [max_eq_left hs, max_eq_left ht, max_eq_left (add_nonneg hs ht)]
      exact hS.map_add s t hs ht
    · simpa only [max_self] using hS.map_zero
    · exact (hS.continuousOn X).comp_continuous (continuous_id.max continuous_const)
        fun t ↦ le_max_right t 0
  obtain ⟨L, hL⟩ := continuousDynSemigroup_eq_exp _ hcont
  exact ⟨L, (isGeneratedBy_iff T L).mpr fun t ht ↦ by simpa only [max_eq_left ht] using hL t ht⟩

/-! ### The theorems -/

/-- **Gorini–Kossakowski–Sudarshan–Lindblad theorem, for semigroups.** A family `T t` of linear maps
is a quantum dynamical semigroup if and only if it is `exp (t L)`, for `t ≥ 0`, with a generator `L`
of Lindblad form. -/
theorem isQuantumDynamicalSemigroup_iff (T : ℝ → Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) :
    IsQuantumDynamicalSemigroup T ↔ ∃ L, HasLindbladForm L ∧ IsGeneratedBy T L := by
  constructor
  · intro hS
    obtain ⟨L, hL⟩ := exists_isGeneratedBy hS
    exact ⟨L, hasLindbladForm_of_semigroup hS hL, hL⟩
  · rintro ⟨L, hL, hT⟩
    exact isQuantumDynamicalSemigroup_of_generated hL hT

/-- **Gorini–Kossakowski–Sudarshan–Lindblad theorem, for generators.** A linear map generates a
quantum dynamical semigroup if and only if it has Lindblad form. -/
theorem exists_semigroup_iff_hasLindbladForm (L : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) :
    (∃ T, IsQuantumDynamicalSemigroup T ∧ IsGeneratedBy T L) ↔ HasLindbladForm L := by
  constructor
  · rintro ⟨T, hS, hT⟩
    exact hasLindbladForm_of_semigroup hS hT
  · intro hL
    have hT : IsGeneratedBy (expSemigroup L) L := (isGeneratedBy_iff _ L).mpr fun _ _ ↦ rfl
    exact ⟨_, isQuantumDynamicalSemigroup_of_generated hL hT, hT⟩

end GKSL
