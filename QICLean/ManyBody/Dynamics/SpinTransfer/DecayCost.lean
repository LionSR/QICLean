/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.SpinTransfer.Evolution
public import QICLean.Analysis.Real.LinearCone.Geometry
public import QICLean.Analysis.Spin.MomentGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Testing a propagation estimate on the moving binomial packet

A putative bound is tested only between an initial string and one
single-site detector, at positive times. Convert this assumption to
a moment estimate for the exactly solved packet. It is important to
start the packet at a freely chosen angle, even though the dynamics
are autonomous.
-/

@[expose] public section

open Matrix Finset SpinRotation
open scoped Matrix Matrix.Norms.L2Operator

namespace ManyBody.SpinTransfer

variable {n : ℕ}
local notation "Site" => Fin (n + 1)
local notation "Spins" => (fun _ : Site ↦ Bool)
local notation "Ω" => Config Spins
local notation "Op" => Matrix Ω Ω ℂ

open Real LinearCone

/-- Tests on separated strings and individual spins, allowing any
fixed polynomial prefactor in the number of sites. -/
def StringBound (n : ℕ) (a α v C : ℝ) (p : ℕ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ j k : Fin (n + 1), j < k →
    let A := heisenbergEvolution (hamiltonian n) t (stringOp j)
    ‖A * detector k - detector k * A‖ ≤
      2 * C * ((n : ℝ) + 1) ^ p * profile a α (v * t) (k.val - (j.val : ℝ))

variable {a α v C t : ℝ} {p : ℕ}

private theorem StringBound.tilted (h : StringBound n a α v C p)
    (ha : 0 < a) (hα : 0 < α) (hα' : α ≤ 1) (hv : 0 ≤ v) (hC : 1 ≤ C)
    (ht : 0 < t) (j k : Site) :
    let A := heisenbergEvolution (hamiltonian n) t (stringOp j)
    exp (tilt a α n * k.val) * ‖A * detector k - detector k * A‖ ≤
      2 * C * ((n : ℝ) + 1) ^ p * exp (tilt a α n * v * t) * exp (tilt a α n * j.val) := by
  intro A
  let d := (k.val : ℝ) - j.val
  have hD : ‖A * detector k - detector k * A‖ ≤
      2 * C * ((n : ℝ) + 1) ^ p * profile a α (v * t) d := by
    rcases lt_or_ge j k with hj | hj
    · exact h t ht j k hj
    have hd : d ≤ v * t := (sub_nonpos.mpr
      (Nat.cast_le.mpr (Fin.le_def.mp hj))).trans (mul_nonneg hv ht.le)
    rw [profile_of_le a hα hd, mul_one]
    refine (norm_sub_le _ _).trans ?_
    rw [CStarRing.norm_mul_mem_unitary _ (detector_unitary k),
      CStarRing.norm_mem_unitary_mul _ (detector_unitary k)]
    unfold A
    rw [norm_heisenbergEvolution (hermitian n), (clifford n).norm, one_add_one_eq_two]
    exact (le_mul_of_one_le_right zero_le_two hC).trans
      (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by simp)))
  have hdist : d - v * t ≤ n + 1 := by
    have hk : (k.val : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
    unfold d
    linarith [mul_nonneg hv ht.le, Nat.cast_nonneg (α := ℝ) j.val]
  have he : exp (tilt a α n * k.val) * profile a α (v * t) d ≤
      exp (tilt a α n * v * t) * exp (tilt a α n * j.val) := by
    rw [profile, ← exp_add, ← exp_add, exp_le_exp]
    have hu := tilt_le ha hα' hdist
    unfold d at *
    linarith
  refine (mul_le_mul_of_nonneg_left hD (exp_pos _).le).trans ?_
  rw [mul_left_comm, mul_assoc (2 * C * _)]
  exact mul_le_mul_of_nonneg_left he (by have := zero_lt_one.trans_le hC; positivity)

private theorem packet_detector (s t : ℝ) (k : Site) :
    2 * |amplitude n k (s + t)| ≤
      ∑ j : Site, |amplitude n j s| *
        ‖heisenbergEvolution (hamiltonian n) (time n t) (stringOp j) * detector k -
          detector k * heisenbergEvolution (hamiltonian n) (time n t) (stringOp j)‖ := by
  have h : |amplitude n k (s + t)| ≤ ‖tailOp (fun j : Site ↦ amplitude n j (s + t)) k‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sq_abs, norm_tailOp_sq]
    exact single_le_sum (f := fun j : Site ↦ amplitude n j (s + t) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (mem_Ici.mpr le_rfl)
  refine (mul_le_mul_of_nonneg_left h zero_le_two).trans ?_
  rw [← norm_sum_detector, ← packet, ← evolution_packet]
  let B := fun j : Site ↦ heisenbergEvolution (hamiltonian n) (time n t) (stringOp j)
  have he : heisenbergEvolution (hamiltonian n) (time n t) (packet stringOp s) =
      ∑ j : Site, amplitude n j s • B j := by
    simp only [heisenbergEvolution, packet, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, B]
  rw [he, sum_mul, mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, norm_smul, Real.norm_eq_abs]

/-- A velocity in a uniform stretched-exponential estimate must exceed
or equal two. For pure exponential decay at rate `a` it must be at least
`2 sinh(a)/a`. This holds for polynomially large prefactors as well. -/
theorem speed_le_of_stringBound (ha : 0 < a) (hα : 0 < α) (hα' : α ≤ 1) (hv : 0 ≤ v)
    (hC : 1 ≤ C) (h : ∀ n, StringBound n a α v C p) :
    speed (limitTilt a α) ≤ v := by
  have hc := zero_lt_one.trans_le hC
  refine speed_le_of_amplitude (k := p + 1) ha hα hα' hc ?_
  intro s t ht n k
  let u := tilt a α n
  let L := C * ((n : ℝ) + 1) ^ p * exp (u * v * time n t) * √(moment s u ^ n)
  have ht' : 0 < time n t := by unfold time; positivity
  apply (mul_le_mul_iff_right₀ zero_lt_two).mp
  rw [mul_left_comm (2 : ℝ)]
  refine (mul_le_mul_of_nonneg_left (packet_detector s t k) (exp_pos _).le).trans ?_
  rw [Finset.mul_sum]
  refine (sum_le_card_nsmul _ _ (2 * L) fun j _ ↦ ?_).trans ?_
  · rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left ((h n).tilted ha hα hα' hv hC ht' j k)
      (abs_nonneg _)).trans ?_
    rw [mul_left_comm, mul_comm |amplitude n j s|]
    refine (mul_le_mul_of_nonneg_left (amplitude_le_sqrt_moment u s j)
      (by positivity : 0 ≤ 2 * C * ((n : ℝ) + 1) ^ p * exp (u * v * time n t))).trans_eq ?_
    unfold L u
    ring
  rw [nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one, pow_succ]
  unfold L u time
  exact le_of_eq (by ring)

end ManyBody.SpinTransfer
