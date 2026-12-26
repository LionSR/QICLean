/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Adiabatic.Expansion

/-!
# Gevrey bounds for the adiabatic expansion

This file defines the vectors `φ_j` of the adiabatic expansion with all their derivatives and
proves the bounds of Ge, Molnár and Cirac, arXiv:1508.00570v2, Supplemental Material,
Lemmas `lem:gs_derivative` and `lem:derivative_bound`, with the constants

`A₁ = 8π²/3`, `A₃ = 2 c (K/Δ) (4π²/3)²`, `A₂ = 4 c² (K²/Δ³) (4π²/3)⁵`.

**Local fix (size of `K` and `c`):** the printed proofs use `Δ ≤ 2 (4π²/3) K` and `2Δ ≤ c K`
without stating them; see `docs/paper-gaps/gmc15_gevrey_constants.tex`.
-/

@[expose] public section

open Set MeasureTheory Gevrey
open scoped ContDiff InnerProductSpace

namespace Adiabatic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {g : ℕ → ℝ → E →L[ℂ] E} {p : ℝ → E →L[ℂ] E} {q : ℕ → ℝ → E →L[ℂ] E}
  {φ : ℕ → ℝ → E}

/-- The constant `A₁ = 8π²/3` of Lemma `lem:derivative_bound`. -/
noncomputable def constA₁ : ℝ := 2 * sumConst

/-- The constant `A₂ = 4c² (K²/Δ³) (4π²/3)⁵` of Lemma `lem:derivative_bound`. -/
noncomputable def constA₂ (K c Δ : ℝ) : ℝ := 4 * c ^ 2 * (K ^ 2 / Δ ^ 3) * sumConst ^ 5

/-- The constant `A₃ = 2c (K/Δ) (4π²/3)²` of Lemma `lem:derivative_bound`. -/
noncomputable def constA₃ (K c Δ : ℝ) : ℝ := 2 * c * (K / Δ) * sumConst ^ 2

/-- The Gevrey hypothesis on a gapped path, with the resulting bound on its reduced resolvent. -/
structure GevreyPath (α K c Δ : ℝ) (g : ℕ → ℝ → E →L[ℂ] E) (p : ℝ → E →L[ℂ] E)
    (q : ℕ → ℝ → E →L[ℂ] E) : Prop extends GappedPath g p q where
  α_nonneg : 0 ≤ α
  K_nonneg : 0 ≤ K
  c_nonneg : 0 ≤ c
  Δ_pos : 0 < Δ
  gap_le_K : Δ ≤ 2 * sumConst * K
  gap_le : 2 * Δ ≤ c * K
  bound : ∀ k, ∀ s ∈ J, ‖g (k + 1) s‖ ≤ K * c ^ (k + 1) * weight α (k + 1)
  bound_q : Bound α J 0 (2 / Δ) (2 * c * (K / Δ) * sumConst) q

namespace GevreyPath

variable {α K c Δ : ℝ}

theorem K_pos (h : GevreyPath α K c Δ g p q) : 0 < K := by
  refine h.K_nonneg.lt_of_ne fun h0 ↦ ?_
  have := h.gap_le
  rw [← h0, mul_zero] at this
  linarith [h.Δ_pos]

theorem c_pos (h : GevreyPath α K c Δ g p q) : 0 < c := by
  refine h.c_nonneg.lt_of_ne fun h0 ↦ ?_
  have := h.gap_le
  rw [← h0, zero_mul] at this
  linarith [h.Δ_pos]

theorem constA₃_pos (h : GevreyPath α K c Δ g p q) : 0 < constA₃ K c Δ := by
  have := h.K_pos; have := h.c_pos; have := h.Δ_pos; have := sumConst_pos
  unfold constA₃; positivity

theorem constA₂_pos (h : GevreyPath α K c Δ g p q) : 0 < constA₂ K c Δ := by
  have := h.K_pos; have := h.c_pos; have := h.Δ_pos; have := sumConst_pos
  unfold constA₂; positivity

theorem rate_le (h : GevreyPath α K c Δ g p q) :
    2 * c * (K / Δ) * sumConst ≤ constA₃ K c Δ := by
  have := h.K_pos; have := h.c_pos; have := h.Δ_pos
  have h1 := one_le_sumConst
  unfold constA₃
  gcongr
  nlinarith

theorem bound_q' (h : GevreyPath α K c Δ g p q) :
    Bound α J 0 (2 / Δ) (constA₃ K c Δ) q := by
  have := h.K_pos; have := h.c_pos; have := h.Δ_pos; have := sumConst_pos
  exact h.bound_q.mono (by positivity) le_rfl (by positivity) h.rate_le

/-- The bound on `(q g')⁽ᵏ⁾` in the proof of Lemma `lem:gs_derivative`. -/
theorem bound_transport (h : GevreyPath α K c Δ g p q) :
    Bound α J 1 (2 * c * (K / Δ) * sumConst) (constA₃ K c Δ) (transport g q) := by
  have hK := h.K_pos; have hc := h.c_pos; have hΔ := h.Δ_pos; have hS := sumConst_pos
  have hcr : c ≤ constA₃ K c Δ := by
    refine le_trans ?_ h.rate_le
    calc c = c * 1 := (mul_one c).symm
      _ ≤ c * (2 * sumConst * K / Δ) := by
        gcongr
        rw [one_le_div hΔ]
        exact h.gap_le_K
      _ = _ := by ring
  have h1 : Bound α J 1 (K * c) c fun k ↦ g (k + 1) := by
    intro k s hs
    refine (h.bound k s hs).trans (le_of_eq (by ring))
  have h2 := Bound.bilin h.α_nonneg (ContinuousLinearMap.mul ℝ (E →L[ℂ] E)) norm_mul_apply_le
    (by positivity) (by positivity) h.constA₃_pos.le hc.le le_rfl hcr h.bound_q' h1
  intro k s hs
  have h3 := h2 k s hs
  rw [transport, norm_neg]
  rw [zero_add] at h3
  exact h3.trans (le_of_eq (by ring))

/-- **Lemma `lem:gs_derivative`** of arXiv:1508.00570v2 (Supplemental Material). -/
theorem bound_ground (h : GevreyPath α K c Δ g p q) (hφ : GroundPath g q φ) :
    Bound α J 0 1 (constA₃ K c Δ) φ := by
  have hK := h.K_pos; have hc := h.c_pos; have hΔ := h.Δ_pos; have hS := sumConst_pos
  intro k s hs
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simp [hφ.norm_eq s hs, weight_zero]
    · rw [hφ.succ k s hs]
      have h1 := norm_bilin_le (E := E →L[ℂ] E) (F := E) (G := E) (k := k) (s := s) h.α_nonneg app
        norm_app_le (C := 2 * c * (K / Δ) * sumConst) (D := 1) (by positivity) zero_le_one
        h.constA₃_pos.le (fun l _ ↦ h.bound_transport l s hs) fun l hl ↦ ih l (by omega)
      refine h1.trans (le_of_eq ?_)
      simp only [add_zero, constA₃]
      ring

end GevreyPath

/-! ### One step of the recursion -/

/-- The derivatives of `q ψ'`. -/
noncomputable def resolventStep (q : ℕ → ℝ → E →L[ℂ] E) (ψ : ℕ → ℝ → E) : ℕ → ℝ → E :=
  bilin app q fun k ↦ ψ (k + 1)

/-- The derivatives of `β' = i ⟪φ', q ψ'⟫`. -/
noncomputable def phaseRate (q : ℕ → ℝ → E →L[ℂ] E) (φ ψ : ℕ → ℝ → E) (k : ℕ) (s : ℝ) : ℂ :=
  mulI (bilin innerR (fun k ↦ φ (k + 1)) (resolventStep q ψ) k s)

/-- The coefficient `β(s) = i ∫₀ˢ ⟪φ', q ψ'⟫` and its derivatives. -/
noncomputable def phase (q : ℕ → ℝ → E →L[ℂ] E) (φ ψ : ℕ → ℝ → E) : ℕ → ℝ → ℂ
  | 0, s => ∫ t in (0 : ℝ)..s, phaseRate q φ ψ 0 t
  | k + 1, s => phaseRate q φ ψ k s

/-- One step `ψ ↦ β φ + i q ψ'` of Eq. `eq:adiabatic_recursion`. -/
noncomputable def step (q : ℕ → ℝ → E →L[ℂ] E) (φ ψ : ℕ → ℝ → E) (k : ℕ) (s : ℝ) : E :=
  bilin smulR (phase q φ ψ) φ k s + mulI (resolventStep q ψ k s)

/-- The vectors `φ_j` of the adiabatic expansion with their derivatives. -/
noncomputable def coeff (q : ℕ → ℝ → E →L[ℂ] E) (φ : ℕ → ℝ → E) (j : ℕ) : ℕ → ℝ → E :=
  (step q φ)^[j] φ

theorem coeff_zero (q : ℕ → ℝ → E →L[ℂ] E) (φ : ℕ → ℝ → E) : coeff q φ 0 = φ := rfl

theorem coeff_succ (q : ℕ → ℝ → E →L[ℂ] E) (φ : ℕ → ℝ → E) (j : ℕ) :
    coeff q φ (j + 1) = step q φ (coeff q φ j) := Function.iterate_succ_apply' _ _ _

section Step

variable {ψ : ℕ → ℝ → E}

theorem isJet_resolventStep (hq : IsJet J q) (hψ : IsJet J ψ) : IsJet J (resolventStep q ψ) :=
  Gevrey.IsJet.bilin (E := E →L[ℂ] E) (F := E) (G := E) app hq hψ.shift

theorem isJet_phaseRate (hq : IsJet J q) (hφ : IsJet J φ) (hψ : IsJet J ψ) :
    IsJet J (phaseRate q φ ψ) :=
  Gevrey.IsJet.clm mulI
    (Gevrey.IsJet.bilin (E := E) (F := E) (G := ℂ) innerR hφ.shift (isJet_resolventStep hq hψ))

theorem isJet_phase (hq : IsJet J q) (hφ : IsJet J φ) (hψ : IsJet J ψ) :
    IsJet J (phase q φ ψ) := by
  have h := isJet_phaseRate hq hφ hψ
  intro k s hs
  rcases k with _ | k
  · have hc := h.continuousOn 0
    have : Fact (s ∈ Icc (0 : ℝ) 1) := ⟨hs⟩
    refine intervalIntegral.integral_hasDerivWithinAt_right (t := J) ?_
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (hc s hs)
    exact (hc.mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hs)).intervalIntegrable
  · exact h k s hs

theorem isJet_step (hq : IsJet J q) (hφ : IsJet J φ) (hψ : IsJet J ψ) : IsJet J (step q φ ψ) :=
  (Gevrey.IsJet.bilin (E := ℂ) (F := E) (G := E) smulR (isJet_phase hq hφ hψ) hφ).add
    ((isJet_resolventStep hq hψ).clm mulI)

variable {α K c Δ C : ℝ} {j : ℕ}

private theorem weight_nonneg (α : ℝ) (k : ℕ) : 0 ≤ weight α k := (weight_pos α k).le

theorem bound_resolventStep (h : GevreyPath α K c Δ g p q) (hC : 0 ≤ C)
    (hψ : Bound α J j C (constA₃ K c Δ) ψ) :
    Bound α J (j + 1) (sumConst * (2 / Δ * (C * constA₃ K c Δ))) (constA₃ K c Δ)
      (resolventStep q ψ) := by
  have hΔ := h.Δ_pos; have h3 := h.constA₃_pos
  have := Gevrey.Bound.bilin (E := E →L[ℂ] E) (F := E) (G := E) h.α_nonneg app norm_app_le
    (by positivity) (by positivity) h3.le h3.le le_rfl le_rfl h.bound_q' hψ.shift
  rwa [zero_add] at this

/-- The relations between the constants used in Lemma `lem:derivative_bound`. -/
theorem constants_phase (h : GevreyPath α K c Δ g p q) :
    sumConst ^ 2 * (2 / Δ) * constA₁ * constA₃ K c Δ ≤ constA₂ K c Δ := by
  have hK := h.K_pos; have hc := h.c_pos; have hΔ := h.Δ_pos; have hS := sumConst_pos
  have e1 : sumConst ^ 2 * (2 / Δ) * constA₁ * constA₃ K c Δ =
      4 * c * K / Δ ^ 3 * sumConst ^ 5 * (2 * Δ) := by
    unfold constA₁ constA₃; field_simp; ring
  have e2 : constA₂ K c Δ = 4 * c * K / Δ ^ 3 * sumConst ^ 5 * (c * K) := by
    unfold constA₂; ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left h.gap_le (by positivity)

theorem constants_zero (h : GevreyPath α K c Δ g p q) :
    constA₃ K c Δ / 4 * (2 / Δ) * constA₁ * constA₃ K c Δ = constA₂ K c Δ := by
  have hΔ := h.Δ_pos
  unfold constA₁ constA₂ constA₃; field_simp; ring

/-- The bound on `β_j` in Lemma `lem:derivative_bound`. -/
theorem bound_phase (h : GevreyPath α K c Δ g p q) (hφ : GroundPath g q φ)
    (hψ : Bound α J j (constA₁ * constA₂ K c Δ ^ j) (constA₃ K c Δ) ψ) :
    Bound α J (j + 1) (constA₂ K c Δ ^ (j + 1)) (constA₃ K c Δ) (phase q φ ψ) := by
  have hΔ := h.Δ_pos; have h3 := h.constA₃_pos; have h2 := h.constA₂_pos
  have hS := sumConst_pos
  have hA1 : 0 < constA₁ := by unfold constA₁; positivity
  have hu := bound_resolventStep h (by positivity) hψ
  have hφ1 := (h.bound_ground hφ).shift
  intro k s hs
  rcases k with _ | k
  · -- order zero: bound the integrand
    have hint : ∀ t ∈ J, ‖phaseRate q φ ψ 0 t‖ ≤
        constA₂ K c Δ ^ (j + 1) * weight α (j + 1) := by
      intro t ht
      have e1 : ‖φ 1 t‖ ≤ constA₃ K c Δ / 4 := by
        have := h.bound_ground hφ 1 t ht
        simpa [weight_one, div_eq_mul_inv] using this
      have e2 : ‖q 0 t‖ ≤ 2 / Δ := by simpa [weight_zero] using h.bound_q 0 t ht
      have e3 : ‖ψ 1 t‖ ≤ constA₁ * constA₂ K c Δ ^ j * constA₃ K c Δ * weight α (j + 1) := by
        have := hψ 1 t ht
        rwa [pow_one, add_comm 1 j] at this
      have hw := weight_nonneg α (j + 1)
      calc ‖phaseRate q φ ψ 0 t‖ ≤ ‖φ 1 t‖ * (‖q 0 t‖ * ‖ψ 1 t‖) := by
            simp only [phaseRate, mulI_apply, norm_smul, Complex.norm_I, one_mul, bilin_zero,
              resolventStep]
            exact (norm_innerR_le _ _).trans (by gcongr; exact norm_app_le _ _)
        _ ≤ constA₃ K c Δ / 4 *
            (2 / Δ * (constA₁ * constA₂ K c Δ ^ j * constA₃ K c Δ * weight α (j + 1))) := by
            gcongr
        _ = (constA₃ K c Δ / 4 * (2 / Δ) * constA₁ * constA₃ K c Δ) * constA₂ K c Δ ^ j *
            weight α (j + 1) := by ring
        _ = _ := by rw [constants_zero h, pow_succ]; ring
    have h1 : ‖phase q φ ψ 0 s‖ ≤ constA₂ K c Δ ^ (j + 1) * weight α (j + 1) * |s - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
        hint t (by rw [uIoc_of_le hs.1] at ht; exact ⟨ht.1.le, ht.2.trans hs.2⟩)
    rw [sub_zero, abs_of_nonneg hs.1] at h1
    have hw := weight_nonneg α (j + 1)
    calc _ ≤ _ := h1
      _ ≤ constA₂ K c Δ ^ (j + 1) * weight α (j + 1) * 1 := by gcongr; exact hs.2
      _ = _ := by rw [zero_add]; ring
  · have h1 := Gevrey.Bound.bilin (E := E) (F := E) (G := ℂ) h.α_nonneg innerR norm_innerR_le
      (by positivity) (by positivity) h3.le h3.le le_rfl le_rfl hφ1 hu k s hs
    have e0 : ‖phase q φ ψ (k + 1) s‖ =
        ‖bilin innerR (fun k ↦ φ (k + 1)) (resolventStep q ψ) k s‖ := by
      simp [phase, phaseRate]
    rw [e0]
    refine h1.trans ?_
    rw [show k + (0 + 1 + (j + 1)) = k + 1 + (j + 1) by ring]
    refine mul_le_mul_of_nonneg_right ?_ (weight_nonneg _ _)
    calc _ = (sumConst ^ 2 * (2 / Δ) * constA₁ * constA₃ K c Δ) * constA₂ K c Δ ^ j *
          constA₃ K c Δ ^ (k + 1) := by ring
      _ ≤ constA₂ K c Δ * constA₂ K c Δ ^ j * constA₃ K c Δ ^ (k + 1) := by
          gcongr; exact constants_phase h
      _ = _ := by ring

theorem bound_step (h : GevreyPath α K c Δ g p q) (hφ : GroundPath g q φ)
    (hψ : Bound α J j (constA₁ * constA₂ K c Δ ^ j) (constA₃ K c Δ) ψ) :
    Bound α J (j + 1) (constA₁ * constA₂ K c Δ ^ (j + 1)) (constA₃ K c Δ) (step q φ ψ) := by
  have hΔ := h.Δ_pos; have h3 := h.constA₃_pos; have h2 := h.constA₂_pos
  have hS := sumConst_pos
  have hA1 : 0 < constA₁ := by unfold constA₁; positivity
  have hu := (bound_resolventStep h (by positivity) hψ).clm mulI norm_mulI_le
  have hb := Gevrey.Bound.bilin (E := ℂ) (F := E) (G := E) h.α_nonneg smulR norm_smulR_le
      (by positivity) zero_le_one h3.le h3.le le_rfl le_rfl (bound_phase h hφ hψ)
      (h.bound_ground hφ)
  rw [add_zero] at hb
  refine (hb.add hu).mono (by positivity) ?_ h3.le le_rfl
  have h1 := constants_phase h
  have hS1 := one_le_sumConst
  have h4 : 2 / Δ * constA₁ * constA₃ K c Δ ≤ constA₂ K c Δ := by
    refine le_trans ?_ h1
    have h5 : 0 ≤ 2 / Δ * constA₁ * constA₃ K c Δ := by positivity
    have h6 : (1 : ℝ) ≤ sumConst ^ 2 := one_le_pow₀ hS1
    calc _ = 1 * (2 / Δ * constA₁ * constA₃ K c Δ) := (one_mul _).symm
      _ ≤ sumConst ^ 2 * (2 / Δ * constA₁ * constA₃ K c Δ) := by gcongr
      _ = _ := by ring
  calc _ = sumConst * constA₂ K c Δ ^ (j + 1) +
        sumConst * (2 / Δ * constA₁ * constA₃ K c Δ) * constA₂ K c Δ ^ j := by ring
    _ ≤ sumConst * constA₂ K c Δ ^ (j + 1) +
        sumConst * constA₂ K c Δ * constA₂ K c Δ ^ j := by gcongr
    _ = _ := by unfold constA₁; ring

end Step

/-- **Lemma `lem:derivative_bound`** of arXiv:1508.00570v2 (Supplemental Material). -/
theorem bound_coeff {α K c Δ : ℝ} (h : GevreyPath α K c Δ g p q) (hφ : GroundPath g q φ) (j : ℕ) :
    IsJet J (coeff q φ j) ∧
      Bound α J j (constA₁ * constA₂ K c Δ ^ j) (constA₃ K c Δ) (coeff q φ j) := by
  induction j with
  | zero =>
    refine ⟨hφ.jet, (h.bound_ground hφ).mono zero_le_one ?_ h.constA₃_pos.le le_rfl⟩
    have := one_le_sumConst
    unfold constA₁; linarith
  | succ j ih =>
    rw [coeff_succ]
    exact ⟨isJet_step h.jet_q hφ.jet ih.1, bound_step h hφ ih.2⟩

end Adiabatic
