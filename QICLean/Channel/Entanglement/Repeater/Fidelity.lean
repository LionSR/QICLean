/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Majorization.RelayOverlap
public import QICLean.Channel.Entanglement.Repeater.Bridge
import QICLean.Channel.Schmidt.MaximalOverlap
import QICLean.Channel.Positive.NPositivityChainStrict
import QICLean.Algebra.Matrix.MatrixAux
import Mathlib.Tactic.FieldSimp

/-!
# A quantitative converse with adaptive endpoints

For a fixed target dimension `D`, suppose each possible interior
measurement matrix `B` has `‖B‖₁² ≤ b D ‖B‖₂²`. Under any trace-preserving
product Kraus family, the final overlap `F` with the maximally entangled
projector satisfies `F³ ≤ b`. This holds without bounding the number of
outcomes or the norms of the endpoint filters individually.
-/

@[expose] public section

noncomputable section
namespace QuantumInfo.Repeater

open Matrix Finset
open scoped Matrix

namespace Terminal

variable {D : ℕ} {J : Type} [Fintype J]
  {A B C : J → Matrix (Fin D) (Fin D) ℂ}

private theorem coeff (A B C : Matrix (Fin D) (Fin D) ℂ) :
    schmidtCoeffMatrix (branch A B C *ᵥ matchVec D) = A * B * C := by
  ext i j
  exact branch_apply _ _ _ (i, j)

/-- Sum of output masses before the normalization of the two links. -/
theorem output_mass (htp : Kraus.IsTP (fun i ↦ branch (A i) (B i) (C i))) :
    ∑ i, Relay.mass (A i * B i * C i) = (D : ℝ) ^ 2 := by
  let ψ := matchVec D
  have h := Kraus.trace_map_of_isTP _ htp (vecMulVec ψ (star ψ))
  have hm : (trace (vecMulVec ψ (star ψ))).re = (D : ℝ) ^ 2 := by
    rw [trace_vecMulVec]
    simp [dotProduct, ψ, matchVec, Fintype.sum_prod_type, Pair, sq]
  rw [← hm, ← h]
  simp only [Kraus.map, mul_vecMulVec_mul_conjTranspose, trace_sum, Complex.re_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [trace_vecMulVec, dotProduct_comm, star_dotProduct_eq_trace_conjTranspose_mul,
    show ψ = matchVec D from rfl, coeff]
  rfl

/-- The exact overlap of the final state is the sum of squared traces
of the three-factor products, divided by the normalization `D³`. -/
theorem output_overlap (A B C : J → Matrix (Fin D) (Fin D) ℂ) (hD : 0 < D) :
    (D : ℝ) ^ 3 * (trace (omegaProj D *
      Kraus.map (fun i ↦ branch (A i) (B i) (C i)) (input D))).re =
      ∑ i, Complex.normSq (A i * B i * C i).trace := by
  let K := fun i ↦ branch (A i) (B i) (C i)
  let M := vecMulVec (matchVec D) (star (matchVec D))
  have hm : Kraus.map K (input D) = ((D : ℂ) ^ 2)⁻¹ • Kraus.map K M :=
    map_smul (Kraus.mapLM K) _ _
  have hd : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [hm, Matrix.mul_smul, trace_smul, smul_eq_mul,
    show ((D : ℂ) ^ 2)⁻¹ = ((((D : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul]
  unfold M K
  simp only [Kraus.map, mul_vecMulVec_mul_conjTranspose,
    trace_sum, Complex.re_sum, Finset.mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [trace_mul_vecMulVec_star, omegaProj_quadraticForm, Complex.ofReal_re,
    norm_star_omegaVec_dotProduct_sq, coeff, Complex.normSq_eq_norm_sq]
  field_simp

/-- A uniform bound for the interior matrices remains a bound on the
cube of the final maximally entangled overlap under adaptive endpoints. -/
theorem overlap_le (hD : 0 < D)
    (htp : Kraus.IsTP (fun i ↦ branch (A i) (B i) (C i)))
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, traceNorm (B i) ^ 2 ≤ b * D * Relay.mass (B i)) :
    (trace (omegaProj D * Kraus.map (fun i ↦ branch (A i) (B i) (C i)) (input D))).re ^ 3 ≤ b := by
  let x := fun i ↦ Complex.normSq (A i * B i * C i).trace
  let y := fun i ↦ b * (D : ℝ) * (Relay.mass (A i) * Relay.mass (B i) * Relay.mass (C i))
  let z := fun i ↦ Relay.mass (A i * B i * C i)
  have hy (i : J) : 0 ≤ y i :=
    mul_nonneg (mul_nonneg hb (Nat.cast_nonneg _)) (mul_nonneg (mul_nonneg
      (Relay.mass_nonneg _) (Relay.mass_nonneg _)) (Relay.mass_nonneg _))
  have hxyz (i : J) : x i ^ 3 ≤ y i * z i ^ 2 := by
    refine (Relay.overlap (A i) (B i) (C i)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h i)
      (Relay.mass_nonneg _)) (Relay.mass_nonneg _)).trans_eq ?_
    unfold y
    ring
  have hs := Relay.sum_cube (fun i ↦ Complex.normSq_nonneg _) hy
    (fun i ↦ Relay.mass_nonneg _) hxyz
  have hp : (0 : ℝ) < D := by exact_mod_cast hD
  apply le_of_mul_le_mul_left _ (pow_pos (pow_pos hp 3) 3)
  rw [← mul_pow, output_overlap A B C hD]
  refine hs.trans_eq ?_
  unfold y
  rw [← Finset.mul_sum, total_mass htp, output_mass htp]
  ring

end Terminal


namespace Bridge

open Terminal

variable {D r : ℕ} {X Y L R H J : Type} [Fintype H] [DecidableEq H] [Fintype J]
  {e : Fin D ≃ X × Y} {f : Fin D ≃ L × R} {σ : Links D × Pair r ≃ H}
  {K : J → Matrix (Pair D) H ℂ}

/-- The bridge version with arbitrary four-party product Kraus operators.
The hypothesis only concerns matrices of product length at most `r`. -/
theorem overlap_le (hD : 0 < D) (hr : 0 < r)
    {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ B, Length e f r B → traceNorm B ^ 2 ≤ b * D * Relay.mass B)
    (hk : ∀ i, ProductBranch e f σ (K i)) (htp : Kraus.IsTP K) :
    (trace (omegaProj D * Kraus.map K (state σ))).re ^ 3 ≤ b := by
  choose A B C he h using fun i ↦ (hk i).effective
  have ht := effective_tp σ hr htp
  rw [← effective_map]
  rw [show (fun i ↦ K i * insert σ) = fun i ↦ branch (A i) (B i) (C i) from funext he]
    at ht ⊢
  exact Terminal.overlap_le hD ht hb fun i ↦ hs (B i) (h i)

end Bridge
end QuantumInfo.Repeater
