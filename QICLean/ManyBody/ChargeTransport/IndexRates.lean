/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Index
import QICLean.Analysis.Exponential.CommutingTransport

/-!
# Finite index bounds with linear clustering error

The same integer satisfies a one-sided estimate and, if the
other boundary and total charge have bounded norm, an estimate
linear in the charge variance.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {q : V → Matrix (Config X) (Config X) ℂ} {Γ S₁ S₂ : Finset V}

local notation "T" => toEuclideanCLM (n := Config X) (𝕜 := ℂ)
local notation "Tn" => toEuclideanCLM (𝕜 := ℂ)

private theorem joint_bound {Z : ℤ → ℝ} {a b : ℝ} {P R S : Prop}
    (h : ∃ m, Z m ≤ a) (h' : P → R → S → ∃ m, Z m ≤ b) :
    ∃ m, Z m ≤ a ∧ (P → R → S → Z m ≤ b) := by
  obtain ⟨m, hm⟩ := h
  by_cases hh : P ∧ R ∧ S
  · obtain ⟨n, hn⟩ := h' hh.1 hh.2.1 hh.2.2
    rcases le_total (Z n) (Z m) with hnm | hmn
    · exact ⟨n, hnm.trans hm, fun _ _ _ ↦ hn⟩
    exact ⟨m, hm, fun _ _ _ ↦ hmn.trans hn⟩
  exact ⟨m, hm, fun p r s ↦ (hh ⟨p, r, s⟩).elim⟩

omit [Fintype V] [DecidableEq V] in
/-- One- and two-sided finite estimates in an arbitrary local net,
for charges of finite range. The approximants may be non-Hermitian. -/
theorem exists_int_norm_transportedCharge_bounds_of_isLocalNet
    {n : Type*} [Fintype n] [DecidableEq n] {𝓡 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)}
    (hR : IsLocalNet 𝓡) {q : Finset V → Matrix n n ℂ} (hq : IsLocalCharge 𝓡 q)
    {S₁' S₂' : Finset V} (hS : Disjoint S₁' S₂') (hS₁ : S₁ ⊆ S₁') (hS₂ : S₂ ⊆ S₂')
    (h₁ : ∀ Z ⊆ Γ, q Z ≠ 0 → ¬Disjoint Z S₁ → Z ⊆ S₁')
    (h₂ : ∀ Z ⊆ Γ, q Z ≠ 0 → ¬Disjoint Z S₂ → Z ⊆ S₂')
    {Ω : EuclideanSpace ℂ n} (hΩ : ‖Ω‖ = 1) {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) {T₁ T₂ K₁ K₂ R₁ R₂ : Matrix n n ℂ}
    (hT₁ : T₁.IsHermitian) (hT₂ : T₂.IsHermitian) (hK₁ : K₁.IsHermitian) (hK₂ : K₂.IsHermitian)
    (hT₁S : T₁ ∈ 𝓡 S₁) (hT₂S : T₂ ∈ 𝓡 S₂) (hK₁S : K₁ ∈ 𝓡 S₁) (hK₂S : K₂ ∈ 𝓡 S₂)
    (hR₁S : R₁ ∈ 𝓡 S₁) (hR₂S : R₂ ∈ 𝓡 S₂)
    {M εT εc εU ν κ ζ : ℝ} (hMT : ‖T₁‖ ≤ M) (hMK : ‖K₁‖ ≤ M)
    (hU₁ : ‖Uᴴ * K₁ * U - R₁‖ ≤ εU) (hU₂ : ‖Uᴴ * K₂ * U - R₂‖ ≤ εU)
    (hT : ‖Uᴴ * totalCharge q Γ * U - totalCharge q Γ - T₁ - T₂‖ ≤ εT)
    (hc : ‖hermitianUnitaryPath (totalCharge q Γ + T₁) (2 * Real.pi) - 1‖ ≤ εc)
    (hν : 0 ≤ ν) (hinv : vectorVariance Ω U ≤ ν ^ 2)
    (hκ : 0 ≤ κ) (hK : vectorVariance Ω (totalCharge q Γ - K₁ - K₂) ≤ κ ^ 2)
    (hclus : ∀ A ∈ 𝓡 S₁', ∀ B ∈ 𝓡 S₂',
      ‖⟪Ω, Tn (A * B) Ω⟫_ℂ - ⟪Ω, Tn A Ω⟫_ℂ * ⟪Ω, Tn B Ω⟫_ℂ‖ ≤ ζ * (‖A‖ * ‖B‖)) :
    ∃ m : ℤ, ‖⟪Ω, Tn T₁ Ω⟫_ℂ - m‖ ≤
        min (1 / 2) ((5 + 60 * M) * (εT + εc + εU + ν + κ + ζ)) ∧
      (‖totalCharge q Γ‖ ≤ M → ‖T₂‖ ≤ M → ‖K₂‖ ≤ M →
        ‖⟪Ω, Tn T₁ Ω⟫_ℂ - m‖ ≤
          4 * (εT + εc + εU) + 2 * M * ν +
            (100 + 240 * M) * (ν ^ 2 + (κ + εT + εU) ^ 2 + ζ)) := by
  obtain ⟨𝓐, 𝓑, Q₁, Qm, Q₂, h𝓐, h𝓐', h𝓑, h𝓑', hcomm, hQ, hQ₁, hQ₂, hm₁, hm₂, hQ₁H, hQmH, hQ₂H,
    hQ₁i, hQmi, hQ₂i⟩ := hq.exists_split hR hS hS₁ hS₂ h₁ h₂
  have hherm (R : Matrix n n ℂ) : ((2⁻¹ : ℂ) • (R + Rᴴ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
    simp
  have hhalf {S : Finset V} {R : Matrix n n ℂ} (hR' : R ∈ 𝓡 S) : (2⁻¹ : ℂ) • (R + Rᴴ) ∈ 𝓡 S :=
    SMulMemClass.smul_mem _ (add_mem hR' (star_mem hR'))
  rw [hQ] at hT hc hK ⊢
  refine joint_bound ?_ (fun hMQ hT₂n hK₂n ↦ ?_)
  · exact exists_int_norm_inner_transport_sub_le_linear
      hcomm hQ₁ hQ₂ hm₁ hm₂ hQ₁H hQmH hQ₂H hQ₁i hQmi hQ₂i
      hU (h𝓐 hT₁S) (h𝓑 hT₂S) (h𝓐 hK₁S) (h𝓑 hK₂S) (h𝓐 (hhalf hR₁S)) (h𝓑 (hhalf hR₂S)) hT₁ hT₂ hK₁
      hK₂ (hherm R₁) (hherm R₂) hΩ hMT hMK hT hc
      (norm_sub_half_add_conjTranspose_le (isHermitian_conjTranspose_mul_mul U hK₁) hU₁)
      (norm_sub_half_add_conjTranspose_le (isHermitian_conjTranspose_mul_mul U hK₂) hU₂)
      hν hinv hκ hK (fun A hA B hB ↦ hclus A (h𝓐' hA) B (h𝓑' hB))
  exact exists_int_norm_inner_transport_sub_le_quadratic
    hcomm hQ₁ hQ₂ hm₁ hm₂ hQ₁H hQmH hQ₂H hQ₁i hQmi hQ₂i
    hU (h𝓐 hT₁S) (h𝓑 hT₂S) (h𝓐 hK₁S) (h𝓑 hK₂S) (h𝓐 (hhalf hR₁S)) (h𝓑 (hhalf hR₂S)) hT₁ hT₂ hK₁
    hK₂ (hherm R₁) (hherm R₂) hΩ hMT hMK hT hc
    (norm_sub_half_add_conjTranspose_le (isHermitian_conjTranspose_mul_mul U hK₁) hU₁)
    (norm_sub_half_add_conjTranspose_le (isHermitian_conjTranspose_mul_mul U hK₂) hU₂)
    hν hinv hκ hK (fun A hA B hB ↦ hclus A (h𝓐' hA) B (h𝓑' hB))
    hMQ hT₂n hK₂n

/-- The same bounds for a spin system with on-site charges. -/
theorem exists_int_norm_transportedCharge_bounds (hq : IsOnSiteCharge q) (hS : Disjoint S₁ S₂)
    {Ω : EuclideanSpace ℂ (Config X)} (hΩ : ‖Ω‖ = 1) {U : Matrix (Config X) (Config X) ℂ}
    (hU : U ∈ unitaryGroup (Config X) ℂ) {T₁ T₂ K₁ K₂ R₁ R₂ : Matrix (Config X) (Config X) ℂ}
    (hT₁ : T₁.IsHermitian) (hT₂ : T₂.IsHermitian) (hK₁ : K₁.IsHermitian) (hK₂ : K₂.IsHermitian)
    (hT₁S : T₁ ∈ supportedOperators X S₁) (hT₂S : T₂ ∈ supportedOperators X S₂)
    (hK₁S : K₁ ∈ supportedOperators X S₁) (hK₂S : K₂ ∈ supportedOperators X S₂)
    (hR₁S : R₁ ∈ supportedOperators X S₁) (hR₂S : R₂ ∈ supportedOperators X S₂)
    {M εT εc εU ν κ ζ : ℝ} (hMT : ‖T₁‖ ≤ M) (hMK : ‖K₁‖ ≤ M)
    (hU₁ : ‖Uᴴ * K₁ * U - R₁‖ ≤ εU) (hU₂ : ‖Uᴴ * K₂ * U - R₂‖ ≤ εU)
    (hT : ‖Uᴴ * regionCharge q Γ * U - regionCharge q Γ - T₁ - T₂‖ ≤ εT)
    (hc : ‖hermitianUnitaryPath (regionCharge q Γ + T₁) (2 * Real.pi) - 1‖ ≤ εc)
    (hν : 0 ≤ ν) (hinv : vectorVariance Ω U ≤ ν ^ 2)
    (hκ : 0 ≤ κ) (hK : vectorVariance Ω (regionCharge q Γ - K₁ - K₂) ≤ κ ^ 2)
    (hclus : ∀ A ∈ supportedOperators X S₁, ∀ B ∈ supportedOperators X S₂,
      ‖⟪Ω, T (A * B) Ω⟫_ℂ - ⟪Ω, T A Ω⟫_ℂ * ⟪Ω, T B Ω⟫_ℂ‖ ≤ ζ * (‖A‖ * ‖B‖)) :
    ∃ m : ℤ, ‖⟪Ω, T T₁ Ω⟫_ℂ - m‖ ≤
        min (1 / 2) ((5 + 60 * M) * (εT + εc + εU + ν + κ + ζ)) ∧
      (‖regionCharge q Γ‖ ≤ M → ‖T₂‖ ≤ M → ‖K₂‖ ≤ M →
        ‖⟪Ω, T T₁ Ω⟫_ℂ - m‖ ≤
          4 * (εT + εc + εU) + 2 * M * ν +
            (100 + 240 * M) * (ν ^ 2 + (κ + εT + εU) ^ 2 + ζ)) := by
  rw [← totalCharge_onSiteCharge] at hT hc hK ⊢
  exact exists_int_norm_transportedCharge_bounds_of_isLocalNet
    (isLocalNet_supportedOperators X)
    hq.isLocalCharge hS subset_rfl subset_rfl (fun Z _ ↦ subset_of_onSiteCharge_ne_zero q)
    (fun Z _ ↦ subset_of_onSiteCharge_ne_zero q) hΩ hU hT₁ hT₂ hK₁ hK₂ hT₁S hT₂S hK₁S hK₂S hR₁S hR₂S
    hMT hMK hU₁ hU₂ hT hc hν hinv hκ hK hclus

end ManyBody
