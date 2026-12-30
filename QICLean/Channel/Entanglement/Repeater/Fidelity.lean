/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Majorization.RelayOverlap
public import QICLean.Channel.Entanglement.Repeater.Bridge
import QICLean.Analysis.TraceInequality.ProductApproximation
import QICLean.Channel.Entanglement.Repeater.OneWay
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
open scoped Matrix Kronecker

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


section Dimensions

omit [Fintype H] [DecidableEq H] [Fintype J]

open ProductIsometry

variable [Fintype X] [Fintype Y] [Fintype L] [Fintype R] [Nonempty Y]
  {M : Matrix (Fin D) (Fin D) ℂ} {α β : ℕ}

private theorem approximation (hm : Length e f r M) (hr : 0 < r) (ha : 0 < α)
    (hl : (r - 1) * Fintype.card L + α ≤ Fintype.card X)
    (hh : Fintype.card R + β ≤ r * Fintype.card Y)
    (c : ℝ) {U : Matrix (Fin D) (Fin D) ℂ} (hu : Uᴴ * U = 1) :
    (α : ℝ) * β ≤ 24 * (r : ℝ) ^ 2 * Relay.mass ((c : ℂ) • M - U) := by
  classical
  obtain ⟨P, Q, h⟩ := hm
  let T := ((c : ℂ) • M).submatrix f.symm e.symm
  let W := U.submatrix f.symm e.symm
  have ht : T = ∑ i, ((c : ℂ) • P i) ⊗ₖ Q i := by
    ext p q
    simp only [T, h, submatrix_apply, Matrix.smul_apply, Equiv.apply_symm_apply,
      Matrix.sum_apply, kroneckerMap_apply, smul_eq_mul, mul_sum, mul_assoc]
  obtain ⟨s, hs, A, B, hT, hb⟩ := right_frame _ _ ht
  have hf : Frame B := by
    intro i j
    rw [← hb i j]
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]
    exact sum_comm
  have hw : Wᴴ * W = 1 := by
    rw [show W = U.submatrix f.symm e.symm from rfl, conjTranspose_submatrix,
      submatrix_mul_equiv, hu, submatrix_one_equiv]
  have hd := distance_lower hT hf hw hr hs ha hl hh
  have he : frobeniusNormSq (T - W) = Relay.mass ((c : ℂ) • M - U) := by
    rw [show T - W = ((c : ℂ) • M - U).submatrix f.symm e.symm from rfl,
      frobenius_gram, conjTranspose_submatrix, submatrix_mul_equiv, trace_submatrix_equiv]
    rfl
  rwa [he] at hd

omit [Fintype X] [Fintype Y] [Fintype L] [Fintype R] [Nonempty Y] in
private theorem projected_distance (hm : Relay.mass M ≠ 0)
    {U : Matrix (Fin D) (Fin D) ℂ} (hu : Uᴴ * U = 1)
    (ht : (Mᴴ * U).trace = (traceNorm M : ℂ)) :
    Relay.mass (((traceNorm M / Relay.mass M : ℝ) : ℂ) • M - U) * Relay.mass M =
      D * Relay.mass M - traceNorm M ^ 2 := by
  let c := traceNorm M / Relay.mass M
  have he (N : Matrix (Fin D) (Fin D) ℂ) : Relay.mass N = frobeniusNormSq N :=
    (frobenius_gram N).symm
  rw [he (_ - U), distance]
  simp only [frobenius_gram, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, hu, trace_one,
    Fintype.card_fin, Complex.natCast_re, Complex.re_ofReal_mul, ht, Complex.ofReal_re]
  change (c * (c * Relay.mass M) + (D : ℝ) - 2 * (c * traceNorm M)) * Relay.mass M = _
  unfold c
  field_simp
  ring

/-- **Loss of trace norm from a short product expansion.** The loss
in effective dimension is proportional to both dimension gaps. -/
theorem Length.trace_bound (hm : Length e f r M) (hr : 0 < r) (ha : 0 < α)
    (hl : (r - 1) * Fintype.card L + α ≤ Fintype.card X)
    (hh : Fintype.card R + β ≤ r * Fintype.card Y) :
    traceNorm M ^ 2 ≤ ((D : ℝ) - (α : ℝ) * β / (24 * (r : ℝ) ^ 2)) * Relay.mass M := by
  by_cases hm₀ : Relay.mass M = 0
  · have h := trace_sq M
    rw [Fintype.card_fin, frobenius_gram] at h
    rw [hm₀, mul_zero]
    simpa only [← show Relay.mass M = (Mᴴ * M).trace.re from rfl, hm₀, mul_zero] using h
  obtain ⟨U, hu, ht⟩ := exists_mem_unitaryGroup_trace_conjTranspose_mul_eq M
  have hp := approximation hm hr ha hl hh (traceNorm M / Relay.mass M) hu.1
  have hw := mul_le_mul_of_nonneg_right hp (Relay.mass_nonneg M)
  rw [mul_assoc (24 * _), projected_distance hm₀ hu.1 ht] at hw
  rw [sub_mul, div_mul_eq_mul_div, le_sub_comm, div_le_iff₀ (by positivity : (0 : ℝ) < 24 * r ^ 2)]
  exact hw.trans_eq (mul_comm _ _)


/-- The explicit overlap coefficient at the two dimension gaps. -/
def coefficient (D r α β : ℕ) : ℝ :=
  ((D : ℝ) - (α : ℝ) * β / (24 * (r : ℝ) ^ 2)) / D

omit [Fintype L] [Fintype R] [Nonempty Y] in
theorem coefficient_nonneg (e : Fin D ≃ X × Y) (hr : 0 < r)
    (ha : α ≤ Fintype.card X) (hb : β ≤ r * Fintype.card Y) :
    0 ≤ coefficient D r α β := by
  have he : Fintype.card X * Fintype.card Y = D := by
    simpa using (Fintype.card_congr e).symm
  have h : α * β ≤ (24 * r ^ 2) * D := by
    calc
      _ ≤ Fintype.card X * (r * Fintype.card Y) := Nat.mul_le_mul ha hb
      _ = r * D := by rw [← he]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith)
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sub_nonneg.mpr
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 24 * (r : ℝ) ^ 2), mul_comm (D : ℝ)]
  exact_mod_cast h

omit [Fintype X] [Fintype Y] [Fintype L] [Fintype R] [Nonempty Y] in
theorem coefficient_lt_one (hD : 0 < D) (hr : 0 < r) (ha : 0 < α) (hb : 0 < β) :
    coefficient D r α β < 1 := by
  rw [coefficient, div_lt_one (by positivity)]
  exact sub_lt_self _ (by positivity)

theorem Length.trace_coefficient (hm : Length e f r M) (hD : 0 < D) (hr : 0 < r) (ha : 0 < α)
    (hl : (r - 1) * Fintype.card L + α ≤ Fintype.card X)
    (hh : Fintype.card R + β ≤ r * Fintype.card Y) :
    traceNorm M ^ 2 ≤ coefficient D r α β * D * Relay.mass M := by
  rw [coefficient, div_mul_cancel₀ _ (by exact_mod_cast hD.ne')]
  exact hm.trace_bound hr ha hl hh

end Dimensions

/-- Every four-party separable protocol incurs a uniform fidelity
loss. When all four arm dimensions and both gaps grow by the same
factor, this upper bound is unchanged. -/
theorem quantitative [Fintype X] [Fintype Y] [Fintype L] [Fintype R] [Nonempty Y]
    {α β : ℕ} (hD : 0 < D) (hr : 0 < r) (ha : 0 < α)
    (hl : (r - 1) * Fintype.card L + α ≤ Fintype.card X)
    (hh : Fintype.card R + β ≤ r * Fintype.card Y)
    (hk : ∀ i, ProductBranch e f σ (K i)) (htp : Kraus.IsTP K) :
    (trace (omegaProj D * Kraus.map K (state σ))).re ^ 3 ≤ coefficient D r α β :=
  overlap_le hD hr (coefficient_nonneg e hr (by omega) (by omega))
    (fun _ h ↦ h.trace_coefficient hD hr ha hl hh) hk htp

end Bridge
end QuantumInfo.Repeater
