/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.ComplexTime
public import QICLean.ManyBody.Hamiltonian.PatchClustering

/-!
# Spectral bounds for the complex Heisenberg orbit of an observable

The two blocks crossing a band edge decay at the full spectral gap, in
opposite half-planes. The block entering the whole Hilbert space from the
band can grow only at the rate of the band width. In a flat band the
compression is constant in complex time.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody.IsLowEnergyPatch

variable {n : Type*} [Fintype n] [DecidableEq n] {H P : Matrix n n ℂ}
  {w γ : ℝ} {z : ℂ}

private theorem frame {W D : Matrix n n ℂ} (hW : Wᴴ * W = 1) (hP : P = W * D * Wᴴ) :
    P * W = W * D ∧ Wᴴ * P = D * Wᴴ ∧
      (1 - P) * W = W * (1 - D) ∧ Wᴴ * (1 - P) = (1 - D) * Wᴴ := by
  have hr : P * W = W * D := by rw [hP, mul_assoc, hW, mul_one]
  have hl : Wᴴ * P = D * Wᴴ := by rw [hP, ← mul_assoc, ← mul_assoc, hW, one_mul]
  exact ⟨hr, hl, by rw [sub_mul, mul_sub, hr, one_mul, mul_one],
    by rw [mul_sub, sub_mul, hl, mul_one, one_mul]⟩

omit [DecidableEq n] in
private theorem frame_block {W S T D F : Matrix n n ℂ} (hl : Wᴴ * S = D * Wᴴ)
    (hr : T * W = W * F) (M : Matrix n n ℂ) :
    Wᴴ * (S * M * T) * W = D * (Wᴴ * M * W) * F := by
  simp only [← Matrix.mul_assoc]
  rw [hl, mul_assoc _ T W, hr]
  simp only [Matrix.mul_assoc]

/-- Exciting the band costs a factor `exp(-γ Im z)` in the upper half-plane. -/
theorem norm_complexTime_out_le (hP : IsLowEnergyPatch H P w γ)
    (hH : H.IsHermitian) (A : Matrix n n ℂ) (hz : 0 ≤ z.im) :
    ‖(1 - P) * complexTime H A z * P‖ ≤ Real.exp (-γ * z.im) * ‖A‖ := by
  obtain ⟨W, a, b, hW, hW', hPd, hb, hHv, gap, -⟩ := hP.exists_diagonalization hH
  obtain ⟨hr, _, _, hl⟩ := frame hW hPd
  rw [← l2_opNorm_unitaryCompression_eq hW hW', ← l2_opNorm_unitaryCompression_eq hW hW' A]
  refine norm_phase_block_le hz (fun i ↦ b i = 0) (fun i ↦ b i = 1) a a
    (fun i j hi hj ↦ by linarith [gap j i hj hi]) _ _ fun i j ↦ ?_
  rw [frame_block hl hr, show (1 : Matrix n n ℂ) - diagonal (fun j ↦ (b j : ℂ)) =
    diagonal (fun j ↦ 1 - (b j : ℂ)) by rw [← diagonal_one, diagonal_sub],
    mul_diagonal, diagonal_mul, complexTime_apply hW hW' hHv]
  rcases hb i with hi | hi <;> rcases hb j with hj | hj <;>
    simp [hi, hj]

/-- The incoming block has the same estimate at the opposite complex time. -/
theorem norm_complexTime_in_le (hP : IsLowEnergyPatch H P w γ)
    (hH : H.IsHermitian) (A : Matrix n n ℂ) (hz : 0 ≤ z.im) :
    ‖P * complexTime H A (-z) * (1 - P)‖ ≤ Real.exp (-γ * z.im) * ‖A‖ := by
  obtain ⟨W, a, b, hW, hW', hPd, hb, hHv, gap, -⟩ := hP.exists_diagonalization hH
  obtain ⟨_, hl, hr, _⟩ := frame hW hPd
  rw [← l2_opNorm_unitaryCompression_eq hW hW', ← l2_opNorm_unitaryCompression_eq hW hW' A]
  refine norm_phase_block_le hz (fun i ↦ b i = 1) (fun i ↦ b i = 0)
    (fun i ↦ -a i) (fun j ↦ -a j)
    (fun i j hi hj ↦ by linarith [gap i j hi hj]) _ _ fun i j ↦ ?_
  rw [frame_block hl hr, show (1 : Matrix n n ℂ) - diagonal (fun j ↦ (b j : ℂ)) =
    diagonal (fun j ↦ 1 - (b j : ℂ)) by rw [← diagonal_one, diagonal_sub],
    mul_diagonal, diagonal_mul, complexTime_apply hW hW' hHv]
  rcases hb i with hi | hi <;> rcases hb j with hj | hj <;> try solve | simp [hi, hj]
  simp only [hi, hj, and_self, ↓reduceIte, Complex.ofReal_zero, sub_zero, Complex.ofReal_one,
    one_mul, mul_one]
  push_cast
  congr 2
  ring

/-- For vectors starting in the band, the width controls growth. -/
theorem norm_complexTime_mul_le (hP : IsLowEnergyPatch H P w γ)
    (hH : H.IsHermitian) (hγ : w ≤ γ) (A : Matrix n n ℂ) (hz : 0 ≤ z.im) :
    ‖complexTime H A z * P‖ ≤ Real.exp (w * z.im) * ‖A‖ := by
  obtain ⟨W, a, b, hW, hW', hPd, hb, hHv, gap, width⟩ := hP.exists_diagonalization hH
  have hr := (frame hW hPd).1
  rw [← l2_opNorm_unitaryCompression_eq hW hW', ← l2_opNorm_unitaryCompression_eq hW hW' A,
    ← neg_neg w]
  refine norm_phase_block_le hz (fun _ ↦ True) (fun i ↦ b i = 1) a a ?_ _ _ ?_
  · intro i j _ hj
    rcases hb i with hi | hi
    · linarith [gap j i hj hi, width j j hj hj]
    linarith [width j i hj hi]
  intro i j
  rw [← mul_assoc Wᴴ, mul_assoc _ P W, hr, ← mul_assoc, mul_diagonal,
    complexTime_apply hW hW' hHv]
  rcases hb j with hj | hj <;> simp [hj]

/-- In a flat band the compressed orbit is constant at all complex times. -/
theorem complexTime_compression (hP : IsLowEnergyPatch H P 0 γ)
    (hH : H.IsHermitian) (A : Matrix n n ℂ) (z : ℂ) :
    P * complexTime H A z * P = P * A * P := by
  obtain ⟨W, a, b, hW, hW', hPd, hb, hHv, _, width⟩ := hP.exists_diagonalization hH
  obtain ⟨hr, hl, _, _⟩ := frame hW hPd
  suffices h : Wᴴ * (P * complexTime H A z * P) * W = Wᴴ * (P * A * P) * W by
    have he (M : Matrix n n ℂ) : W * (Wᴴ * M * W) * Wᴴ = M := by
      rw [← mul_assoc W, ← mul_assoc W, hW', one_mul, mul_assoc, hW', mul_one]
    exact (he _).symm.trans ((congrArg (fun X ↦ W * X * Wᴴ) h).trans (he _))
  ext i j
  rw [frame_block hl hr, frame_block hl hr, mul_diagonal, mul_diagonal, diagonal_mul,
    diagonal_mul,
    complexTime_apply hW hW' hHv]
  rcases hb i with hi | hi <;> rcases hb j with hj | hj <;> simp [hi, hj]
  have heq : a i = a j := by linarith [width i j hi hj, width j i hj hi]
  simp [heq]

end ManyBody.IsLowEnergyPatch
