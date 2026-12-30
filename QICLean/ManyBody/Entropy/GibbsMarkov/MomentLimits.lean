/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.ExpectedEntropy
public import QICLean.ManyBody.Entropy.GibbsMarkov.TraceMoments
import QICLean.Entropy.VonNeumann.EntropyTaylor
import QICLean.Algebra.Matrix.TraceMoments
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Moment expansion of conditional information

Combine the four scalar entropy remainders before taking a limit.
The state need only have a continuous first divided difference.
For split directions, an additional continuous second divided
difference determines the fourth-order coefficient.
-/

@[expose] public section

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody.GlobalMarkov

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {D E S : Finset V} {H K : Matrix (Config X) (Config X) ℂ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

private theorem polynomial (t : ℝ) (M : Op) :
    Matrix.entropyTaylor 3 (t • M) =
      -(t * M.trace.re) - t ^ 2 * (M ^ 2).trace.re / 2 +
        t ^ 3 * (M ^ 3).trace.re / 6 - t ^ 4 * (M ^ 4).trace.re / 12 := by
  simp only [Matrix.entropyTaylor, Finset.sum_range_succ, Finset.sum_range_zero,
    smul_pow, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  norm_num
  ring

section Expansion

variable {F Y : ℝ → Matrix (Config X) (Config X) ℂ}
    (hp : ∀ t, (F t).PosSemidef) (he : ∀ t, F t = 1 + t • Y t) (hy : ContinuousAt Y 0)

include he hy in
/-- Fourth-order expansion in the displacement of an unnormalized
positive curve from the identity. The coefficients are moments of
its continuous divided difference `Y(t)`. -/
theorem tendsto_entropyDifference_sub_moments (D E : Finset V) :
    Tendsto (fun t : ℝ ↦ (entropyDifference D E (F t) (hp t).isHermitian -
      (t ^ 2 * jointMoment D E (Y t) 2 / 2 - t ^ 3 * jointMoment D E (Y t) 3 / 6 +
      t ^ 4 * jointMoment D E (Y t) 4 / 12)) / t ^ 4) (𝓝[≠] 0) (𝓝 0) := by
  have ht (S : Finset V) := tendsto_vonNeumannEntropy_sub_entropyTaylor
    (F := fun t ↦ regionExpectation S (F t)) (Y := fun t ↦ regionExpectation S (Y t))
    (fun t ↦ posSemidef_regionExpectation (hp t))
    (by intro t; rw [he, regionExpectation_add, regionExpectation_one, regionExpectation_real_smul])
    ((regionExpectationCLM S).continuous.continuousAt.comp hy) 3
  have ht' := (((ht D).add (ht E)).sub (ht (D ∩ E))).sub
    (tendsto_vonNeumannEntropy_sub_entropyTaylor hp he hy 3)
  simp only [add_zero, sub_zero] at ht'
  refine ht'.congr (fun t ↦ ?_)
  simp only [polynomial, entropyDifference, jointMoment, trace_regionExpectation]
  ring

include he hy in
/-- The joint fluctuation controls the quadratic term along arbitrary
positive paths through the identity. -/
theorem tendsto_entropyDifference_div_sq (D E : Finset V) :
    Tendsto (fun t : ℝ ↦ entropyDifference D E (F t) (hp t).isHermitian / t ^ 2)
      (𝓝[≠] 0) (𝓝 (((jointFluctuation D E (Y 0)) ^ 2).trace.re / 2)) := by
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hm (i : ℕ) := ((continuous_jointMoment (X := X) D E i).continuousAt.comp hy).tendsto
    |>.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have h := (((((ht.pow 2).mul (tendsto_entropyDifference_sub_moments hp he hy D E)).add
    ((hm 2).div_const 2)).sub ((ht.mul (hm 3)).div_const 6)).add
    (((ht.pow 2).mul (hm 4)).div_const 12))
  simp only [Function.comp_apply, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div, zero_add,
    sub_zero, add_zero, jointMoment_two] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  change t ≠ 0 at ht'
  field_simp
  ring

end Expansion

section Higher

variable {W : ℝ → Matrix (Config X) (Config X) ℂ}

private theorem tendsto_cube (H : Op) (hw : ContinuousAt W 0) :
    Tendsto (fun t : ℝ ↦ (((H + t • W t) ^ 3).trace.re - (H ^ 3).trace.re) / t)
      (𝓝[≠] 0) (𝓝 (3 * (H ^ 2 * W 0).trace.re)) := by
  have hc : ContinuousAt (fun t : ℝ ↦ 3 * (H ^ 2 * W t).trace.re +
      3 * t * (H * (W t) ^ 2).trace.re + t ^ 2 * ((W t) ^ 3).trace.re) 0 := by
    fun_prop
  have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  simp only [trace_add_cube, smul_pow, Matrix.mul_smul, trace_smul, Complex.real_smul,
    Complex.add_re, Complex.re_ofReal_mul]
  norm_num [Complex.mul_re]
  simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  ring

/-- First variation of the cubic moment for a split direction. -/
theorem tendsto_jointMoment_three_div (h : jointFluctuation D E H = 0)
    (hw : ContinuousAt W 0) :
    Tendsto (fun t : ℝ ↦ jointMoment D E (H + t • W t) 3 / t) (𝓝[≠] 0)
      (𝓝 (3 * (jointFluctuation D E (H ^ 2) * W 0).trace.re)) := by
  have hs (S : Finset V) := tendsto_cube (regionExpectation S H)
    (W := fun t ↦ regionExpectation S (W t))
    ((regionExpectationCLM S).continuous.continuousAt.comp hw)
  have hb (S : Finset V) :
      (regionExpectation S H ^ 2 * regionExpectation S (W 0)).trace =
      (regionExpectation S H ^ 2 * W 0).trace := by
    rw [trace_mul_comm, trace_regionExpectation_mul _
      (pow_mem (regionExpectation_mem_supportedOperators _ _) _), trace_mul_comm]
  have ht := (((tendsto_cube H hw).sub (hs D)).sub (hs E)).add (hs (D ∩ E))
  have he : H ^ 2 - regionExpectation D H ^ 2 - regionExpectation E H ^ 2 +
      regionExpectation (D ∩ E) H ^ 2 = jointFluctuation D E (H ^ 2) :=
    (alternating_sq_of_split h).trans (jointFluctuation_sq_of_split h).symm
  rw [← he, add_mul, sub_mul, sub_mul, trace_add, trace_sub, trace_sub, Complex.add_re,
    Complex.sub_re, Complex.sub_re]
  simp only [hb] at ht
  simp only [mul_add, mul_sub] at ht ⊢
  refine ht.congr (fun t ↦ ?_)
  have hz := jointMoment_three_of_split h
  rw [← sub_zero (jointMoment D E (_ + _) 3), ← hz]
  simp only [jointMoment, regionExpectation_add, regionExpectation_real_smul]
  ring

private theorem joint_add (D E : Finset V) (A B : Op) (t : ℝ) :
    jointFluctuation D E (A + t • B) =
      jointFluctuation D E A + t • jointFluctuation D E B := by
  simp only [jointFluctuation, regionExpectation_add, regionExpectation_real_smul,
    smul_add, smul_sub]
  abel

private theorem moment_center (D E : Finset V) (A B : Op) :
    jointMoment D E (A - (2 : ℝ)⁻¹ • B) 2 / 2 =
      jointMoment D E A 2 / 2 - (jointFluctuation D E B * A).trace.re / 2 +
        (jointFluctuation D E B ^ 2).trace.re / 8 := by
  have he : (jointFluctuation D E B * jointFluctuation D E A).trace =
      (jointFluctuation D E B * A).trace := by
    rw [← trace_jointFluctuation_mul, jointFluctuation_idem]
  rw [sub_eq_add_neg, ← neg_smul, jointMoment_two, jointMoment_two,
    joint_add, sq, sq, sq, add_mul, mul_add, mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_smul, Complex.add_re,
    Complex.real_smul, Complex.re_ofReal_mul]
  rw [trace_mul_comm (jointFluctuation D E A) (jointFluctuation D E B), he]
  ring

/-- **Fourth-order entropy difference along arbitrary positive paths.**
The coefficient is a sum of two squares. For a fixed split tangent
the exponential attains the smallest possible fourth-order cost.
A second-order perturbation of the logarithm only adds its joint
fluctuation. -/
theorem tendsto_entropyDifference_div_fourth {F : ℝ → Matrix (Config X) (Config X) ℂ}
    (hH : H.IsHermitian) (h : jointFluctuation D E H = 0)
    (hp : ∀ t, (F t).PosSemidef) (he : ∀ t, F t = 1 + t • (H + t • W t))
    (hw : ContinuousAt W 0) :
    Tendsto (fun t : ℝ ↦ entropyDifference D E (F t) (hp t).isHermitian / t ^ 4)
      (𝓝[≠] 0) (𝓝 (jointMoment D E (W 0 - (2 : ℝ)⁻¹ • H ^ 2) 2 / 2 +
        ((centeredCommutator D E H)ᴴ * centeredCommutator D E H).trace.re / 24)) := by
  have hy : ContinuousAt (fun t : ℝ ↦ H + t • W t) 0 := by fun_prop
  have ht := tendsto_entropyDifference_sub_moments hp he hy D E
  have hs := tendsto_jointMoment_three_div h hw
  have h₂ := ((continuous_jointMoment (X := X) D E 2).continuousAt.comp hw).tendsto
    |>.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have h₄ := ((continuous_jointMoment (X := X) D E 4).continuousAt.comp hy).tendsto
    |>.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have hu := (((ht.add (h₂.div_const 2)).sub (hs.div_const 6)).add (h₄.div_const 12))
  simp only [Function.comp_apply, zero_smul, add_zero, zero_add] at hu
  have hlim : jointMoment D E (W 0 - (2 : ℝ)⁻¹ • H ^ 2) 2 / 2 +
      ((centeredCommutator D E H)ᴴ * centeredCommutator D E H).trace.re / 24 =
      jointMoment D E (W 0) 2 / 2 - 3 * (jointFluctuation D E (H ^ 2) * W 0).trace.re / 6 +
        jointMoment D E H 4 / 12 := by
    rw [moment_center, ← jointMoment_four_sub_of_split hH h]
    ring
  rw [hlim]
  refine hu.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  change t ≠ 0 at ht'
  rw [jointMoment_two, joint_add, h, zero_add, smul_pow, trace_smul, Complex.real_smul,
    Complex.re_ofReal_mul, jointMoment_two]
  field_simp
  ring

/-- **Optimality at fixed tangent.** Every coefficient along such a curve
is at least the exponential one. Equality holds exactly when the quadratic
correction of the logarithm splits across the two regions. -/
theorem entropyDifference_fourth_minimum {F : ℝ → Matrix (Config X) (Config X) ℂ}
    (hH : H.IsHermitian) (h : jointFluctuation D E H = 0)
    (hp : ∀ t, (F t).PosSemidef) (he : ∀ t, F t = 1 + t • (H + t • W t))
    (hw : ContinuousAt W 0) {c : ℝ}
    (hc : Tendsto (fun t : ℝ ↦ entropyDifference D E (F t) (hp t).isHermitian / t ^ 4)
      (𝓝[≠] 0) (𝓝 c)) :
    let b := ((centeredCommutator D E H)ᴴ * centeredCommutator D E H).trace.re / 24
    b ≤ c ∧ (c = b ↔ jointFluctuation D E (W 0 - (2 : ℝ)⁻¹ • H ^ 2) = 0) := by
  have hW : (W 0).IsHermitian := by
    have ht := hw.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    refine tendsto_nhds_unique_of_eventuallyEq ht.star ht ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    change t ≠ 0 at ht'
    have htH := (hp t).isHermitian
    rw [he, IsHermitian, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
      conjTranspose_add, hH.eq, conjTranspose_smul, star_trivial, add_right_inj,
      (smul_right_injective (Matrix (Config X) (Config X) ℂ) ht').eq_iff,
      add_right_inj, (smul_right_injective (Matrix (Config X) (Config X) ℂ) ht').eq_iff] at htH
    exact htH
  let Z := jointFluctuation D E (W 0 - (2 : ℝ)⁻¹ • H ^ 2)
  have hZ : Z.IsHermitian := isHermitian_jointFluctuation _ _
    (hW.sub ((hH.pow 2).smul (IsSelfAdjoint.all _)))
  have hzz : (Z ^ 2).trace = (Zᴴ * Z).trace := by rw [hZ.eq, sq]
  have hpos := posSemidef_conjTranspose_mul_self Z
  rw [tendsto_nhds_unique hc (tendsto_entropyDifference_div_fourth hH h hp he hw),
    jointMoment_two, hzz]
  refine ⟨le_add_of_nonneg_left (div_nonneg (Complex.nonneg_iff.mp hpos.trace_nonneg).1
    (by norm_num)), ?_⟩
  rw [add_eq_right, div_eq_zero_iff, or_iff_left (by norm_num : (2 : ℝ) ≠ 0)]
  refine ⟨fun hh ↦ trace_conjTranspose_mul_self_eq_zero_iff.mp ?_, fun hh ↦ ?_⟩
  · rw [hpos.isHermitian.trace_eq_ofReal_re, hh, Complex.ofReal_zero]
  · change Z = 0 at hh
    simp [hh]


end Higher

end ManyBody.GlobalMarkov
