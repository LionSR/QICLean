/-
Copyright (c) 2027 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.HeisenbergEvolution
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.ManyBody.Dynamics.HeisenbergGeneratorDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The superadiabatic step

Let `V(s)` be unitary, let `P(s)` be a projection with `P' = i [K, P]` that commutes with `H` and
`Z`, and put `T = H - Vᴴ H V + i ε Vᴴ V' - ε K + Z`. Then the dressed projection `Π = V P Vᴴ` solves
`i ε Π' = [H + V T Vᴴ, Π]`. Replacing `V` by `V e^{iM}` and `Z` by `Z - F`, where
`T - F = i [H, M]`, removes `T` to first order: the new `T` is
`-∫₀¹ τ_{-u}^M(i [M, ε K - Z + T] + ε M' + (1 - u) i [M, F - T]) du`.
This is an identity; no smallness is assumed.

## Main results

* `ManyBody.heisenbergEvolution_neg_one_eq`, `ManyBody.integral_heisenbergEvolution_neg_eq` — the
  first two orders of Taylor's formula for the conjugation.
* `ManyBody.hasDerivWithinAt_hermitianUnitaryPath_one` — the derivative of `e^{i M(s)}`.
* `ManyBody.superadiabatic_step`, `ManyBody.superadiabatic_step_pow` — the identity for the new `T`.
* `ManyBody.dressed_projection_equation` — the equation of the dressed projection.

## References

* Bachmann, De Roeck and Fraas, arXiv:1705.02838, Lemma `ConstructPhi`, where the exponentials are
  expanded in powers of `ε` instead.
-/

@[expose] public section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The derivative of `u ↦ τ_{-u}(X)`. -/
theorem hasDerivAt_heisenbergEvolution_neg (M X : Matrix n n ℂ) (u : ℝ) :
    HasDerivAt (fun u ↦ heisenbergEvolution M (-u) X)
      (-heisenbergEvolution M (-u) (Complex.I • (M * X - X * M))) u := by
  have h := (hasDerivAt_heisenbergEvolution_commutator M X (-u)).scomp u (hasDerivAt_neg u)
  exact h.congr_deriv (neg_one_smul ℝ _)

/-- The first order of the conjugation by `e^{-iM}`. -/
theorem heisenbergEvolution_neg_one_eq (M X : Matrix n n ℂ) :
    heisenbergEvolution M (-1) X =
      X - ∫ u in (0 : ℝ)..1, heisenbergEvolution M (-u) (Complex.I • (M * X - X * M)) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun u _ ↦ hasDerivAt_heisenbergEvolution_neg M X u)
    (((continuous_heisenbergEvolution M _).comp continuous_neg).neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg, neg_zero, heisenbergEvolution_zero] at h
  rw [sub_eq_add_neg, h]
  abel

/-- The remainder of the average of the conjugations over `[0, 1]`. -/
theorem integral_heisenbergEvolution_neg_eq (M X : Matrix n n ℂ) :
    ∫ u in (0 : ℝ)..1, heisenbergEvolution M (-u) X =
      X - ∫ u in (0 : ℝ)..1,
        (1 - u) • heisenbergEvolution M (-u) (Complex.I • (M * X - X * M)) := by
  have hc (Y : Matrix n n ℂ) : Continuous fun u : ℝ ↦ heisenbergEvolution M (-u) Y :=
    (continuous_heisenbergEvolution M Y).comp continuous_neg
  have hd (u : ℝ) : HasDerivAt (fun u : ℝ ↦ (1 - u) • heisenbergEvolution M (-u) X)
      (-heisenbergEvolution M (-u) X -
        (1 - u) • heisenbergEvolution M (-u) (Complex.I • (M * X - X * M))) u := by
    refine ((((hasDerivAt_id' u).const_sub 1).smul
      (hasDerivAt_heisenbergEvolution_neg M X u))).congr_deriv ?_
    rw [smul_neg, neg_one_smul]
    abel
  have hi1 : IntervalIntegrable (fun u : ℝ ↦ -heisenbergEvolution M (-u) X) volume 0 1 :=
    (hc X).neg.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun u : ℝ ↦ (1 - u) • heisenbergEvolution M (-u)
      (Complex.I • (M * X - X * M))) volume 0 1 :=
    Continuous.intervalIntegrable ((by fun_prop : Continuous fun u : ℝ ↦ 1 - u).smul (hc _)) _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun u _ ↦ hd u)
    (hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_neg] at h
  simp only [sub_self, zero_smul, sub_zero, neg_zero, heisenbergEvolution_zero, one_smul,
    zero_sub] at h
  rw [neg_sub_left, neg_inj] at h
  exact eq_sub_iff_add_eq'.mpr h

/-- **The derivative of `e^{i M(s)}`** is `e^{i M} · i ∫₀¹ τ_{-u}^M(M') du`. -/
theorem hasDerivWithinAt_hermitianUnitaryPath_one {M : ℝ → Matrix n n ℂ} {M' : Matrix n n ℂ}
    {I : Set ℝ} {s : ℝ} (hM : HasDerivWithinAt M M' I s) :
    HasDerivWithinAt (fun s ↦ hermitianUnitaryPath (M s) 1) (hermitianUnitaryPath (M s) 1 *
      (Complex.I • ∫ u in (0 : ℝ)..1, heisenbergEvolution (M s) (-u) M')) I s := by
  have h := NormedSpace.hasDerivWithinAt_exp (hM.const_smul Complex.I)
  have h1 (s : ℝ) : hermitianUnitaryPath (M s) 1 = NormedSpace.exp ((Complex.I • M) s) := by
    rw [hermitianUnitaryPath, one_smul]; rfl
  simp only [h1]
  refine h.congr_deriv ?_
  have hi : IntervalIntegrable (fun u : ℝ ↦ Complex.I • heisenbergEvolution (M s) (-u) M') volume
      0 1 := (((continuous_heisenbergEvolution (M s) M').comp continuous_neg).const_smul
    Complex.I).intervalIntegrable _ _
  rw [← h1, ← intervalIntegral.integral_smul]
  refine Eq.trans ?_ (((ContinuousLinearMap.mul ℂ (Matrix n n ℂ))
    (hermitianUnitaryPath (M s) 1)).intervalIntegral_comp_comm hi)
  have hsub := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun u : ℝ ↦ NormedSpace.exp (u • (Complex.I • M) s) * (Complex.I • M') *
      NormedSpace.exp ((1 - u) • (Complex.I • M) s)) 1
  rw [sub_self, sub_zero] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have h2 : hermitianUnitaryPath (M s) 1 * hermitianUnitaryPath (M s) (-u) =
      hermitianUnitaryPath (M s) (1 - u) := by
    rw [← hermitianUnitaryPath_add, sub_eq_add_neg]
  simp only [ContinuousLinearMap.mul_apply', heisenbergEvolution, neg_neg, mul_smul_comm,
    smul_mul_assoc, ← mul_assoc, h2, sub_sub_cancel]
  rfl

/-- **The superadiabatic step.** Let `T = H - Vᴴ H V + i ε Vᴴ V' - ε K + Z`, and let `M` satisfy
`T - F = i [H, M]`. With `W = V e^{iM}`, whose derivative is `W'`, the operator
`H - Wᴴ H W + i ε Wᴴ W' - ε K + (Z - F)` is the sum of two averages of commutators with `M` and of
`M'`. -/
theorem superadiabatic_step {H K Z T F M M' V V' : Matrix n n ℂ} {ε : ℝ} (hM : M.IsHermitian)
    (hV : Vᴴ * V = 1)
    (hT : T = H - Vᴴ * H * V + ((ε : ℂ) * Complex.I) • (Vᴴ * V') - (ε : ℂ) • K + Z)
    (hF : T - F = Complex.I • (H * M - M * H)) :
    H - (V * hermitianUnitaryPath M 1)ᴴ * H * (V * hermitianUnitaryPath M 1) +
        ((ε : ℂ) * Complex.I) • ((V * hermitianUnitaryPath M 1)ᴴ *
          (V' * hermitianUnitaryPath M 1 + V * (hermitianUnitaryPath M 1 *
            (Complex.I • ∫ u in (0 : ℝ)..1, heisenbergEvolution M (-u) M')))) -
        (ε : ℂ) • K + (Z - F) =
      -((∫ u in (0 : ℝ)..1, heisenbergEvolution M (-u) (Complex.I •
          (M * ((ε : ℂ) • K - Z + T) - ((ε : ℂ) • K - Z + T) * M) + (ε : ℂ) • M')) +
        ∫ u in (0 : ℝ)..1, (1 - u) • heisenbergEvolution M (-u) (Complex.I •
          (M * (F - T) - (F - T) * M))) := by
  have hc (Y : Matrix n n ℂ) : IntervalIntegrable (fun u : ℝ ↦ heisenbergEvolution M (-u) Y)
      volume 0 1 :=
    ((continuous_heisenbergEvolution M Y).comp continuous_neg).intervalIntegrable _ _
  set e := hermitianUnitaryPath M 1 with he
  have hee : eᴴ = hermitianUnitaryPath M (-1) :=
    SpectralFilter.hermitianUnitaryPath_conjTranspose hM 1
  have hee1 : eᴴ * e = 1 := by
    rw [hee, he, ← hermitianUnitaryPath_add, neg_add_cancel, hermitianUnitaryPath_zero]
  have hconj (X : Matrix n n ℂ) : eᴴ * X * e = heisenbergEvolution M (-1) X := by
    rw [hee, heisenbergEvolution, neg_neg]
  -- the average over `[0, 1]`
  set L : Matrix n n ℂ → Matrix n n ℂ :=
    fun X ↦ ∫ u in (0 : ℝ)..1, heisenbergEvolution M (-u) X with hL
  have hLadd (X Y : Matrix n n ℂ) : L (X + Y) = L X + L Y := by
    simp only [hL, heisenbergEvolution_add]
    exact intervalIntegral.integral_add (hc X) (hc Y)
  have hLsub (X Y : Matrix n n ℂ) : L (X - Y) = L X - L Y := by
    simp only [hL, heisenbergEvolution_sub]
    exact intervalIntegral.integral_sub (hc X) (hc Y)
  have hLsmul (c : ℂ) (X : Matrix n n ℂ) : L (c • X) = c • L X := by
    simp only [hL, heisenbergEvolution_smul_right]
    exact intervalIntegral.integral_smul c _
  have h1 (X : Matrix n n ℂ) : eᴴ * X * e = X - L (Complex.I • (M * X - X * M)) := by
    rw [hconj, heisenbergEvolution_neg_one_eq]
  have h2 : L (F - T) = (F - T) - ∫ u in (0 : ℝ)..1, (1 - u) • heisenbergEvolution M (-u)
      (Complex.I • (M * (F - T) - (F - T) * M)) := integral_heisenbergEvolution_neg_eq M _
  -- the undressed combination
  have h3 : (V * e)ᴴ * H * (V * e) - ((ε : ℂ) * Complex.I) • ((V * e)ᴴ * (V' * e)) =
      eᴴ * (H - (ε : ℂ) • K + Z - T) * e := by
    have : H - (ε : ℂ) • K + Z - T = Vᴴ * H * V - ((ε : ℂ) * Complex.I) • (Vᴴ * V') := by
      rw [hT]; abel
    rw [this, conjTranspose_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    simp only [mul_assoc]
  have h4 : (V * e)ᴴ * (V * (e * (Complex.I • L M'))) = Complex.I • L M' := by
    calc _ = eᴴ * (Vᴴ * V) * e * (Complex.I • L M') := by
          rw [conjTranspose_mul]; simp only [mul_assoc]
      _ = _ := by rw [hV, mul_one, hee1, one_mul]
  have h5 : Complex.I • (M * (H - (ε : ℂ) • K + Z - T) - (H - (ε : ℂ) • K + Z - T) * M) =
      (F - T) - Complex.I • (M * ((ε : ℂ) • K - Z + T) - ((ε : ℂ) • K - Z + T) * M) := by
    rw [← neg_sub T F, hF, ← smul_neg, ← smul_sub]
    congr 1
    noncomm_ring
  have h7 : ((ε : ℂ) * Complex.I) • Complex.I • L M' = -((ε : ℂ) • L M') := by
    rw [smul_smul, mul_assoc, Complex.I_mul_I, mul_neg_one, neg_smul]
  have h8 : H - (V * e)ᴴ * H * (V * e) + ((ε : ℂ) * Complex.I) • ((V * e)ᴴ *
      (V' * e + V * (e * (Complex.I • L M')))) - (ε : ℂ) • K + (Z - F) =
      H - eᴴ * (H - (ε : ℂ) • K + Z - T) * e + -((ε : ℂ) • L M') - (ε : ℂ) • K + (Z - F) := by
    rw [← h3, mul_add, smul_add, h4, h7]
    abel
  refine h8.trans ?_
  change _ = -(L _ + _)
  rw [h1, h5, hLsub, h2, hLadd, hLsmul (ε : ℂ) M']
  abel

/-- **The superadiabatic step in powers of `ε`.** With `T = ε^{k + 1} t`, `M = ε^{k + 1} A` and
`Z = ε z`, the new remainder is `ε^{k + 2}` times an average of commutators of order one. -/
theorem superadiabatic_step_pow {H K z t F A A' V V' : Matrix n n ℂ} {ε : ℝ} (k : ℕ)
    (hM : ((ε : ℂ) ^ (k + 1) • A).IsHermitian) (hV : Vᴴ * V = 1)
    (hT : (ε : ℂ) ^ (k + 1) • t = H - Vᴴ * H * V + ((ε : ℂ) * Complex.I) • (Vᴴ * V') -
      (ε : ℂ) • K + (ε : ℂ) • z)
    (hF : t - F = Complex.I • (H * A - A * H)) :
    (ε : ℂ) ^ (k + 2) • -((∫ u in (0 : ℝ)..1, heisenbergEvolution ((ε : ℂ) ^ (k + 1) • A) (-u)
          (Complex.I • (A * (K - z + (ε : ℂ) ^ k • t) - (K - z + (ε : ℂ) ^ k • t) * A) + A')) +
        ∫ u in (0 : ℝ)..1, (1 - u) • heisenbergEvolution ((ε : ℂ) ^ (k + 1) • A) (-u)
          ((ε : ℂ) ^ k • Complex.I • (A * (F - t) - (F - t) * A))) =
      H - (V * hermitianUnitaryPath ((ε : ℂ) ^ (k + 1) • A) 1)ᴴ * H *
          (V * hermitianUnitaryPath ((ε : ℂ) ^ (k + 1) • A) 1) +
        ((ε : ℂ) * Complex.I) • ((V * hermitianUnitaryPath ((ε : ℂ) ^ (k + 1) • A) 1)ᴴ *
          (V' * hermitianUnitaryPath ((ε : ℂ) ^ (k + 1) • A) 1 +
            V * (hermitianUnitaryPath ((ε : ℂ) ^ (k + 1) • A) 1 * (Complex.I •
              ∫ u in (0 : ℝ)..1, heisenbergEvolution ((ε : ℂ) ^ (k + 1) • A) (-u)
                ((ε : ℂ) ^ (k + 1) • A'))))) -
        (ε : ℂ) • K + ((ε : ℂ) • z - (ε : ℂ) ^ (k + 1) • F) := by
  have hF' : (ε : ℂ) ^ (k + 1) • t - (ε : ℂ) ^ (k + 1) • F =
      Complex.I • (H * ((ε : ℂ) ^ (k + 1) • A) - ((ε : ℂ) ^ (k + 1) • A) * H) := by
    rw [← smul_sub, hF, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm]
  rw [superadiabatic_step hM hV hT hF']
  have h1 : (ε : ℂ) • K - (ε : ℂ) • z + (ε : ℂ) ^ (k + 1) • t =
      (ε : ℂ) • (K - z + (ε : ℂ) ^ k • t) := by
    rw [smul_add, smul_sub, smul_smul, ← pow_succ']
  have h2 : Complex.I • (((ε : ℂ) ^ (k + 1) • A) * ((ε : ℂ) • (K - z + (ε : ℂ) ^ k • t)) -
      ((ε : ℂ) • (K - z + (ε : ℂ) ^ k • t)) * ((ε : ℂ) ^ (k + 1) • A)) +
        (ε : ℂ) • ((ε : ℂ) ^ (k + 1) • A') = (ε : ℂ) ^ (k + 2) •
      (Complex.I • (A * (K - z + (ε : ℂ) ^ k • t) - (K - z + (ε : ℂ) ^ k • t) * A) + A') := by
    generalize K - z + (ε : ℂ) ^ k • t = Y
    simp only [mul_smul_comm, smul_mul_assoc]
    module
  have h3 : Complex.I • (((ε : ℂ) ^ (k + 1) • A) *
      ((ε : ℂ) ^ (k + 1) • F - (ε : ℂ) ^ (k + 1) • t) -
        ((ε : ℂ) ^ (k + 1) • F - (ε : ℂ) ^ (k + 1) • t) * ((ε : ℂ) ^ (k + 1) • A)) =
      (ε : ℂ) ^ (k + 2) • ((ε : ℂ) ^ k • Complex.I • (A * (F - t) - (F - t) * A)) := by
    rw [← smul_sub]
    generalize F - t = Y
    simp only [mul_smul_comm, smul_mul_assoc]
    module
  rw [h1, h2, h3]
  simp only [heisenbergEvolution_smul_right _ _ ((ε : ℂ) ^ (k + 2)),
    smul_comm (_ : ℝ) ((ε : ℂ) ^ (k + 2))]
  rw [intervalIntegral.integral_smul, intervalIntegral.integral_smul, ← smul_add, ← smul_neg]

/-- **The equation of the dressed projection.** If `P' = i [K, P]` and `P` commutes with `H` and
`Z`, then `Π = V P Vᴴ` satisfies `i ε Π' = [H + V T Vᴴ, Π]`. -/
theorem dressed_projection_equation {H K Z T P V V' : Matrix n n ℂ} {ε : ℝ} (hV : Vᴴ * V = 1)
    (hV' : V'ᴴ * V + Vᴴ * V' = 0) (hHP : Commute H P) (hZP : Commute Z P)
    (hT : T = H - Vᴴ * H * V + ((ε : ℂ) * Complex.I) • (Vᴴ * V') - (ε : ℂ) • K + Z) :
    ((ε : ℂ) * Complex.I) •
        ((V' * P + V * (Complex.I • (K * P - P * K))) * Vᴴ + V * P * V'ᴴ) =
      (H + V * T * Vᴴ) * (V * P * Vᴴ) - (V * P * Vᴴ) * (H + V * T * Vᴴ) := by
  have hVV : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have h1 : V'ᴴ = -(Vᴴ * V' * Vᴴ) := by
    have h := congrArg (· * Vᴴ) hV'
    simp only [add_mul, zero_mul, mul_assoc, hVV, mul_one] at h
    rw [mul_assoc]
    exact eq_neg_of_add_eq_zero_left h
  have h2 : V' = V * (Vᴴ * V') := by rw [← mul_assoc, hVV, one_mul]
  have h3 : H = V * (Vᴴ * H * V) * Vᴴ := by
    calc H = (V * Vᴴ) * H * (V * Vᴴ) := by rw [hVV, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  have h4 (X : Matrix n n ℂ) : V * X * Vᴴ * (V * P * Vᴴ) - V * P * Vᴴ * (V * X * Vᴴ) =
      V * (X * P - P * X) * Vᴴ := by
    calc _ = V * X * (Vᴴ * V) * P * Vᴴ - V * P * (Vᴴ * V) * X * Vᴴ := by
          simp only [mul_assoc]
      _ = _ := by rw [hV]; noncomm_ring
  set Y := Vᴴ * V' with hY
  have h5 : H + V * T * Vᴴ = V * (H + ((ε : ℂ) * Complex.I) • Y - (ε : ℂ) • K + Z) * Vᴴ := by
    rw [hT]
    conv_lhs => rw [h3]
    rw [← add_mul, ← mul_add]
    congr 2
    have : V * (Vᴴ * H * V) * Vᴴ = H := h3.symm
    rw [this]
    abel
  rw [h5, h4, h1, h2]
  have h6 : (H + ((ε : ℂ) * Complex.I) • Y - (ε : ℂ) • K + Z) * P -
      P * (H + ((ε : ℂ) * Complex.I) • Y - (ε : ℂ) • K + Z) =
      ((ε : ℂ) * Complex.I) • (Y * P - P * Y + Complex.I • (K * P - P * K)) := by
    have hI : ((ε : ℂ) * Complex.I) * Complex.I = -(ε : ℂ) := by
      rw [mul_assoc, Complex.I_mul_I, mul_neg_one]
    rw [smul_add, smul_smul, hI]
    simp only [add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, hHP.eq, hZP.eq,
      smul_sub, neg_smul]
    abel
  rw [h6, mul_smul_comm ((ε : ℂ) * Complex.I) V, smul_mul_assoc ((ε : ℂ) * Complex.I)]
  congr 1
  have h7 : V * P * -(Y * Vᴴ) = -(V * (P * Y) * Vᴴ) := by simp only [mul_neg, mul_assoc]
  rw [h7]
  simp only [add_mul, mul_add, mul_sub, sub_mul, mul_assoc]
  abel

end ManyBody
