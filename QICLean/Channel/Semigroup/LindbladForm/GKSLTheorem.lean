/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Semigroup.LindbladForm.Basic
public import QICLean.Channel.Semigroup.LindbladForm.TracePreservation
public import QICLean.Channel.Semigroup.LindbladForm.ConditionalPositivity

/-!
# Lindblad Form — GKSL Theorem (Wolf Theorem 7.1)

This file proves the GKSL theorem characterizing generators of CPTP semigroups.

## Main results

* `generator_shift_invariance` — **Proposition 7.4** (Kraus shift freedom).
* `exists_traceless_kraus_shift` — **Proposition 7.4(1)** (traceless choice).
* `LindbladForm.exists_traceless` — an equivalent traceless Lindblad form exists.
* `IsGKSLGenerator` — definition.
* `gksl_iff_generatorDecomp` — **Theorem 7.1**: GKSL ↔ `φ - κ · - · κ†` with
  `φ*(𝟙) = κ + κ†`.
* `gksl_iff_lindbladForm` — **Theorem 7.1**: GKSL ↔ Lindblad form.
-/

@[expose] public section

open scoped Matrix ComplexOrder BigOperators NNReal MatrixOrder TNOperatorSpace
open Matrix

noncomputable section

variable {D : ℕ}

section LindbladForms

/-! ## Proposition 7.4: Freedom in generator representation (Wolf Proposition 7.4) -/

/-- **Wolf Proposition 7.4 (item 1)**: If we shift the Kraus operators by
`L'ᵢ = Lᵢ + cᵢ 𝟙` and adjust `κ` accordingly (Equation 7.19), we get the same
generator. -/
theorem generator_shift_invariance
    {r : ℕ} (K : Fin r → Matrix (Fin D) (Fin D) ℂ)
    (κ : Matrix (Fin D) (Fin D) ℂ)
    (c : Fin r → ℂ) (mu : ℝ) :
    let K' := fun i => K i + c i • (1 : Matrix (Fin D) (Fin D) ℂ)
    let κ' := κ + ∑ i, (starRingEnd ℂ (c i)) • K i +
              (Complex.I * ↑mu) • (1 : Matrix (Fin D) (Fin D) ℂ) +
              (1/2 : ℂ) •
                (∑ i, (starRingEnd ℂ (c i) * c i) • (1 : Matrix (Fin D) (Fin D) ℂ))
    ∀ ρ : Matrix (Fin D) (Fin D) ℂ,
      (∑ i, K' i * ρ * (K' i)ᴴ) - κ' * ρ - ρ * κ'ᴴ =
      (∑ i, K i * ρ * (K i)ᴴ) - κ * ρ - ρ * κᴴ := by
  intro K' κ' ρ
  have hsum : ∑ i, K' i * ρ * (K' i)ᴴ = ∑ i, K i * ρ * (K i)ᴴ +
      (∑ i, starRingEnd ℂ (c i) • K i) * ρ + ρ * (∑ i, starRingEnd ℂ (c i) • K i)ᴴ +
      (∑ i, starRingEnd ℂ (c i) * c i) • ρ := by
    simp only [K', conjTranspose_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_smul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_one, add_mul, mul_add,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, starRingEnd_apply, star_star]
    module
  have hreal : star (∑ i, starRingEnd ℂ (c i) * c i) = ∑ i, starRingEnd ℂ (c i) * c i := by
    simp [mul_comm]
  have hμ : star (Complex.I * (mu : ℂ)) = -(Complex.I * mu) := by simp
  have hhalf : star (1/2 : ℂ) = 1/2 := by simp
  simp only [hsum, κ', ← Finset.sum_smul, conjTranspose_add, conjTranspose_smul,
    conjTranspose_one, hreal, hμ, hhalf, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one]
  module

/-- **Wolf Proposition 7.4(1), existence of traceless Kraus operators**:
Given any Kraus representation `{Lⱼ}`, there exist shifts `cⱼ` such that
`L'ⱼ = Lⱼ + cⱼ 𝟙` is traceless. -/
theorem exists_traceless_kraus_shift
    {r : ℕ} (K : Fin r → Matrix (Fin D) (Fin D) ℂ) :
    ∃ c : Fin r → ℂ,
      ∀ i, trace (K i + c i • (1 : Matrix (Fin D) (Fin D) ℂ)) = 0 := by
  obtain rfl | hD := eq_or_ne D 0
  · exact ⟨0, fun i ↦ by simp [Matrix.trace]⟩
  · exact ⟨fun i ↦ -trace (K i) / D, fun i ↦ by
      simp [div_mul_cancel₀ _ (Nat.cast_ne_zero (R := ℂ).2 hD)]⟩

/-- Shifting the Lindblad operators as in Wolf, Proposition 7.4,
Equations (7.18)--(7.19), gives an equivalent Lindblad form with traceless
operators. If the original operators lie in a linear subspace containing the
identity, then the shifted operators remain in that subspace. The shift does
not change the number of displayed operators. -/
theorem LindbladForm.exists_traceless_in_submodule
    (G : LindbladForm D)
    (V : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ))
    (hone : (1 : Matrix (Fin D) (Fin D) ℂ) ∈ V)
    (hmem : ∀ j : Fin G.r, G.L j ∈ V) :
    ∃ G' : LindbladForm D,
      G'.toLinearMap = G.toLinearMap ∧
      G'.HasTracelessKraus ∧
      (∀ j : Fin G'.r, G'.L j ∈ V) ∧
      G'.r = G.r := by
  obtain ⟨c, hc⟩ := exists_traceless_kraus_shift G.L
  have hshift (ρ : Matrix (Fin D) (Fin D) ℂ) :=
    (generator_shift_invariance G.L G.toGeneratorDecomp.κ c 0 ρ).trans
      (LinearMap.congr_fun G.toLinearMap_eq_generatorDecomp ρ).symm
  have hκ := (forall_trace_kraus_sub_drift_eq_zero_iff _ _).1 fun ρ ↦
    (congrArg trace (hshift ρ)).trans (G.isTraceAnnihilating ρ)
  exact ⟨.ofKraus _ _, LinearMap.ext fun ρ ↦ (toLinearMap_ofKraus_apply hκ ρ).trans (hshift ρ),
    hc, fun j ↦ V.add_mem (hmem j) (V.smul_mem _ hone), rfl⟩

/-- Every Lindblad form has an equivalent form whose Lindblad operators are
traceless (Wolf, Proposition 7.4(1)). -/
theorem LindbladForm.exists_traceless (G : LindbladForm D) :
    ∃ G' : LindbladForm D,
      G'.toLinearMap = G.toLinearMap ∧ G'.HasTracelessKraus := by
  obtain ⟨G', hG', htr, -⟩ := G.exists_traceless_in_submodule ⊤ trivial fun _ ↦ trivial
  exact ⟨G', hG', htr⟩

/-! ## Theorem 7.1: GKSL/Lindblad theorem (Wolf Theorem 7.1) -/

/-- A linear map is a **GKSL generator** if it generates a continuous dynamical
semigroup of trace-preserving, completely positive (CPTP) maps. -/
def IsGKSLGenerator
    (L : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → IsChannel (expSemigroup L t)

/-- **Wolf Theorem 7.1 (equivalence)**: `L` is a GKSL generator iff it is CCP
and trace-annihilating. -/
theorem gksl_iff_ccp_and_traceAnnihilating
    (L : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) :
    IsGKSLGenerator L ↔ (IsCCP L ∧ IsTraceAnnihilating L) :=
  ⟨fun hL ↦ ⟨cp_semigroup_implies_ccp_generator L fun t ht ↦ (hL t ht).cp,
      isTraceAnnihilating_of_isTracePreservingMap_semigroup L fun t ht ↦ (hL t ht).tp⟩,
    fun ⟨hCCP, hTA⟩ t ht ↦ ⟨ccp_generator_implies_cp_semigroup L hCCP t ht,
      isTracePreservingMap_expSemigroup_of_isTraceAnnihilating L hTA t⟩⟩

/-- **Wolf Theorem 7.1 (Form i)**: `L` is a GKSL generator iff
`L(ρ) = φ(ρ) - κρ - ρκ†` with `φ` CP and `φ*(𝟙) = κ + κ†`. -/
theorem gksl_iff_generatorDecomp
    (L : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) :
    IsGKSLGenerator L ↔ ∃ G : GeneratorDecomp D, L = G.toLinearMap ∧ G.isTraceConstraint := by
  simp only [gksl_iff_ccp_and_traceAnnihilating, IsCCP, ← exists_and_right,
    GeneratorDecomp.isTraceConstraint_iff_isTraceAnnihilating]
  exact exists_congr fun G ↦ and_congr_right fun h ↦ by rw [h]

/-- **Wolf Theorem 7.1 (Lindblad form)**: `L` is a GKSL generator iff it can be
written in the standard Lindblad form (Equation 7.21):
`L(ρ) = i[ρ, H] + Σⱼ (Lⱼ ρ Lⱼ† - ½ {Lⱼ†Lⱼ, ρ}₊)`
with `H = H†`. -/
theorem gksl_iff_lindbladForm
    (L : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) :
    IsGKSLGenerator L ↔ ∃ F : LindbladForm D, L = F.toLinearMap := by
  constructor
  · intro hL
    obtain ⟨G, rfl, r, K, hK, hκ⟩ := (gksl_iff_generatorDecomp L).1 hL
    exact ⟨.ofKraus K G.κ, LinearMap.ext fun ρ ↦ by
      rw [LindbladForm.toLinearMap_ofKraus_apply hκ, GeneratorDecomp.toLinearMap_apply, hK]⟩
  · rintro ⟨F, rfl⟩
    exact (gksl_iff_ccp_and_traceAnnihilating _).2 ⟨F.isCCP, F.isTraceAnnihilating⟩

end LindbladForms

end -- noncomputable section
