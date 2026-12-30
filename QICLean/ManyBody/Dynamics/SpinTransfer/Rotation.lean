/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.HeisenbergEvolution
public import QICLean.Analysis.Spin.BinomialRotation
public import QICLean.Analysis.Spin.Clifford
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Heisenberg transport on a Clifford ladder

The dynamics of a sum of generators reduce to rotations on adjacent
coordinates. The spin weights realize the exact binomial packet, in any
finite-dimensional representation.
-/

@[expose] public section

open Finset Matrix SpinRotation
open scoped Matrix Matrix.Norms.L2Operator

namespace ManyBody

variable {d : Type*} [Fintype d] [DecidableEq d] {H A : Matrix d d ℂ}

local notation "Op" => Matrix d d ℂ

/-- Uniqueness of a Heisenberg trajectory by going into the moving frame. -/
theorem heisenbergEvolution_eq_of_hasDerivAt {f : ℝ → Matrix d d ℂ} (h₀ : f 0 = A)
    (hf : ∀ t, HasDerivAt f (Complex.I • (H * f t - f t * H)) t) (t : ℝ) :
    heisenbergEvolution H t A = f t := by
  let g (s : ℝ) := heisenbergEvolution H s (f (-s))
  have hg (s : ℝ) : HasDerivAt g 0 s := by
    have h := (hf (-s)).scomp s (hasDerivAt_neg s)
    refine (hasDerivAt_heisenbergEvolution_variable H h).congr_deriv ?_
    simp [heisenbergEvolution]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
    (fun s ↦ (hg s).deriv) (-t) 0
  simp only [g, neg_neg, neg_zero, heisenbergEvolution_zero, h₀] at hconst
  rw [← hconst, ← heisenbergEvolution_time_add, add_neg_cancel, heisenbergEvolution_zero]

namespace SpinTransfer

variable {n : ℕ} {C : Fin (n + 1) → Matrix d d ℂ}

/-- Hamiltonian with angular speeds `w` on successive coordinate planes. -/
noncomputable def generator (C : Fin (n + 1) → Op) (w : Fin n → ℝ) : Op :=
  ∑ i : Fin n, w i • cliffordPlane C i.castSucc i.succ

theorem isHermitian_generator (hC : IsCliffordFamily C) (w : Fin n → ℝ) :
    (generator C w).IsHermitian := by
  rw [IsHermitian, generator, conjTranspose_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  exact ((hC.isHermitian_plane (show i.castSucc ≠ i.succ by simp [Fin.ext_iff])).smul (k := w i)
    (by simp [IsSelfAdjoint])).eq

theorem plane_sum (hC : IsCliffordFamily C) (a : Fin (n + 1) → ℝ) (i : Fin n) :
    Complex.I • (cliffordPlane C i.castSucc i.succ * (∑ j, a j • C j) -
      (∑ j, a j • C j) * cliffordPlane C i.castSucc i.succ) =
      a i.castSucc • C i.succ - a i.succ • C i.castSucc := by
  rw [mul_sum, sum_mul, ← sum_sub_distrib, Finset.smul_sum]
  simp_rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm Complex.I,
    hC.plane_commutator (show i.castSucc ≠ i.succ by simp [Fin.ext_iff]), smul_sub]
  simp [sum_sub_distrib]

/-- Infinitesimal action at arbitrary real edge weights. -/
theorem generator_sum (hC : IsCliffordFamily C) (w : Fin n → ℝ) (a : Fin (n + 1) → ℝ) :
    Complex.I • (generator C w * (∑ j, a j • C j) -
      (∑ j, a j • C j) * generator C w) =
      ∑ i : Fin n, w i • (a i.castSucc • C i.succ - a i.succ • C i.castSucc) := by
  rw [generator, sum_mul, mul_sum, ← sum_sub_distrib, Finset.smul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_comm Complex.I, plane_sum hC]

/-- Exact evolution of the first Clifford generator. -/
theorem rotate (hC : IsCliffordFamily C) (t : ℝ) :
    heisenbergEvolution (generator C fun i ↦ spinWeight n i) t (C 0) = packet C t := by
  refine heisenbergEvolution_eq_of_hasDerivAt (packet_zero _) (fun s ↦ ?_) t
  exact (hasDerivAt_packet C s).congr_deriv (generator_sum hC _
    (fun i ↦ amplitude n i s)).symm

/-- Perfect transfer to the opposite endpoint. -/
theorem transfer (hC : IsCliffordFamily C) :
    heisenbergEvolution (generator C fun i ↦ spinWeight n i) (Real.pi / 2) (C 0) =
      C (Fin.last n) := by
  rw [rotate hC, packet_pi_div_two]

end SpinTransfer
end ManyBody
