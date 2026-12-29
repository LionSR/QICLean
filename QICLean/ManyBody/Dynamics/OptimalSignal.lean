/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.StateTransfer
public import QICLean.ManyBody.Sites.Product.ProductVector
import QICLean.Analysis.Order.DensityMatrix
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.ManyBody.Dynamics.CommutatorRecursion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Time and signal strength in a chain with variable couplings

With arbitrary local dimensions and controls the optimal normalized commutator
is attained up to a universal time dilation by one sweep of two-qubit pulses.
For every cap M, let W be the sum of min(M, 1/Jᵢ) and F the product of min(1, M Jᵢ).
The signal is at most F by time W/(16e), and at least F is possible in time πW/4.
This compares even very small signals. A classical bit encoded by a local flip
on a pure product input realizes the full commutator bias at every receiver.
The comparison also bounds remote readout on mixed inputs. Transfer of an
unknown quantum state requires a separate argument.

## Main results

* `IsEvolution.comm_le_signalProfile` bounds arbitrary time-dependent controls.
* `exists_product_signal` realizes the exact product of sines on a qubit path.
* `exists_dominating_signal` compares a single experiment with all controls at once.
* `exists_profile_signal` gives simultaneous product-state readout.
* `SignalBound.trace_change_le` bounds a receiver's bias for a mixed input.
* `SignalBound.profile_le` tests a proposed bound on qubit chains.

## References

* C. L. Baldwin, A. Ehrenberg, A. Y. Guo and A. V. Gorshkov, *Disordered Lieb-Robinson
  bounds in one dimension*, arXiv:2208.05509, (38) and Appendix C.
* C.-F. Chen and A. Lucas, *Operator growth bounds from graph theory*, arXiv:1905.03682,
  (59)–(63), for a related continuous-time Pauli string construction.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody.WeakLink

/-- The time budget that gives each bond its reciprocal strength or a common
cap M, whichever is smaller. Column b is the final column. -/
noncomputable def cappedTime (J : ℕ → ℝ) (a b : ℕ) (M : ℝ) : ℝ :=
  ∑ i ∈ Finset.Ioc a b, min M (J i)⁻¹

/-- The product of the fractions of the full pulses in the capped schedule. -/
noncomputable def signalProfile (J : ℕ → ℝ) (a b : ℕ) (M : ℝ) : ℝ :=
  ∏ i ∈ Finset.Ioc a b, min 1 (M * J i)

variable {J : ℕ → ℝ} {a b : ℕ} {M : ℝ}

private theorem nonneg_cappedTime (hJ : ∀ i, 0 ≤ J i) (hM : 0 ≤ M) :
    0 ≤ cappedTime J a b M :=
  Finset.sum_nonneg fun i _ ↦ le_min hM (inv_nonneg.mpr (hJ i))

private theorem frac_eq {j : ℝ} (hj : 0 < j) :
    j * min M j⁻¹ = min 1 (M * j) := by
  rw [mul_min_of_nonneg _ _ hj.le, mul_inv_cancel₀ hj.ne', mul_comm j M, min_comm]

private theorem weighted_log {j : ℝ} (hj : 0 < j) :
    Real.log (min 1 (M * j)) * min M j⁻¹ = M * Real.log (min 1 (M * j)) := by
  rcases le_total M j⁻¹ with h | h
  · rw [min_eq_left h, mul_comm]
  have hs : 1 ≤ M * j := by
    simpa only [inv_mul_cancel₀ hj.ne'] using mul_le_mul_of_nonneg_right h hj.le
  rw [min_eq_left hs, Real.log_one, mul_zero, zero_mul]

section UpperBound

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)] {p : V → ℕ} {T t : ℝ}
  {U : ℝ → Matrix (Config X) (Config X) ℂ} {A B : Matrix (Config X) (Config X) ℂ}

/-- The upper and lower time bounds have the same dependence on the desired
signal, including signals much smaller than one. Use gains 1 on full pulses
and 1 minus the logarithm of the fraction on partial pulses. -/
theorem IsEvolution.comm_le_signalProfile (hu : IsEvolution p J T U)
    (hJ : ∀ i, 0 ≤ J i) (hj : ∀ i ∈ Finset.Ioc a b, 0 < J i)
    (h₀ : U 0 = 1) (ht : t ∈ Icc 0 T) (hM : 0 < M)
    (hbudget : 16 * Real.exp 1 * t ≤ cappedTime J a b M)
    (hA : A ∈ supportedOperators X (left p (a + 1)))
    (hB : B ∈ supportedOperators X (left p b)ᶜ) :
    ‖evolve U A t * B - B * evolve U A t‖ ≤ 2 * ‖A‖ * ‖B‖ * signalProfile J a b M := by
  let C := 16 * Real.exp 1
  let w (i : ℕ) := min M (J i)⁻¹
  let f (i : ℕ) := min 1 (M * J i)
  let g (i : ℕ) := 1 - Real.log (f i)
  have hc : 0 < C := by unfold C; positivity
  have hg (i : ℕ) : 0 ≤ g i :=
    sub_nonneg.mpr ((Real.log_nonpos
      (le_min zero_le_one (mul_nonneg hM.le (hJ i))) (min_le_left _ _)).trans zero_le_one)
  have hs : Finset.Ioo a (b + 1) = Finset.Ioc a b := Finset.Ioo_succ_right_eq_Ioc a b
  have hw (i : ℕ) (hi : i ∈ Finset.Ioo a (b + 1)) :
      0 ≤ w i / C ∧ w i / C ≤ M / C ∧ 16 * J i * (w i / C) ≤ Real.exp (-(g i)) := by
    rw [hs] at hi
    have hj' := hj i hi
    have hp : 0 < f i := lt_min zero_lt_one (mul_pos hM hj')
    refine ⟨div_nonneg (le_min hM.le (inv_nonneg.mpr hj'.le)) hc.le,
      div_le_div_of_nonneg_right (min_le_left _ _) hc.le, le_of_eq ?_⟩
    unfold g
    rw [neg_sub, Real.exp_sub, Real.exp_log hp, ← mul_div_assoc, mul_assoc, frac_eq hj']
    unfold C f
    field_simp
  have h := bounds_of_weights hu hJ hg (div_pos hM hc) hw
  have hb := h.comm_le hu h₀ ht hA hB
  let S := ∑ i ∈ Finset.Ioc a b, Real.log (f i)
  have he : (∑ i ∈ Finset.Ioo a (b + 1), g i * (w i / C)) =
      (cappedTime J a b M - M * S) / C := by
    unfold cappedTime S
    rw [hs, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    unfold g w f
    rw [← mul_div_assoc, sub_mul, one_mul, weighted_log (hj i hi)]
  have hprod : Real.exp S = signalProfile J a b M := by
    unfold S signalProfile
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i hi ↦ Real.exp_log (lt_min zero_lt_one (mul_pos hM (hj i hi)))
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← hprod, Real.exp_le_exp, he, div_div_eq_mul_div, div_div_div_cancel_right₀ hc.ne',
    ← sub_div, div_le_iff₀ hM]
  change C * t ≤ _ at hbudget
  linarith only [hbudget]

end UpperBound

universe u v

variable {t : ℝ}

private theorem saturation (hj : ∀ i ∈ Finset.Ioc a b, 0 < J i) :
    let S := ∑ i ∈ Finset.Ioc a b, (J i)⁻¹
    0 ≤ S ∧ cappedTime J a b S = S ∧ signalProfile J a b S = 1 := by
  let S := ∑ i ∈ Finset.Ioc a b, (J i)⁻¹
  have hi (i : ℕ) (h : i ∈ Finset.Ioc a b) : 0 ≤ (J i)⁻¹ := inv_nonneg.mpr (hj i h).le
  have h₁ (i : ℕ) (h : i ∈ Finset.Ioc a b) : (J i)⁻¹ ≤ S :=
    Finset.single_le_sum hi h
  refine ⟨Finset.sum_nonneg hi, Finset.sum_congr rfl fun i h ↦ min_eq_right (h₁ i h),
    Finset.prod_eq_one fun i h ↦ min_eq_left ?_⟩
  simpa only [inv_mul_cancel₀ (hj i h).ne'] using mul_le_mul_of_nonneg_right (h₁ i h) (hj i h).le

/-- A single cutoff dominates all signals up to time t on arbitrary finite
systems with the prescribed bond strengths. The capped schedule costs at most
16e times the available time, even if the target signal is arbitrarily weak. -/
theorem exists_signalProfile (hJ : ∀ i, 0 ≤ J i) (hj : ∀ i ∈ Finset.Ioc a b, 0 < J i)
    (ht : 0 ≤ t) :
    ∃ M : ℝ, 0 ≤ M ∧ cappedTime J a b M ≤ 16 * Real.exp 1 * t ∧
      SignalBound.{u, v} J a (b + 1) t (signalProfile J a b M) := by
  let S := ∑ i ∈ Finset.Ioc a b, (J i)⁻¹
  have hi (i : ℕ) (_ : i ∈ Finset.Ioc a b) : 0 ≤ (J i)⁻¹ := inv_nonneg.mpr (hJ i)
  obtain ⟨hS, hs, he⟩ := saturation hj
  rcases le_or_gt S (16 * Real.exp 1 * t) with h | h
  · refine ⟨S, hS, hs.le.trans h, ?_⟩
    intro V _ _ X _ _ p U T hu _ r hr _ A B _ _
    have hv := hu.unitary _ hr
    refine (norm_commutator_le _ _).trans_eq ?_
    rw [he, mul_one, evolve, ← star_eq_conjTranspose,
      CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hv),
      CStarRing.norm_mem_unitary_mul _ hv, mul_right_comm]
  have hz : cappedTime J a b 0 = 0 :=
    Finset.sum_eq_zero fun i h' ↦ min_eq_left (hi i h')
  have hc : Continuous (cappedTime J a b) :=
    continuous_finsetSum _ fun _ _ ↦ continuous_id.min continuous_const
  obtain ⟨M, hM, he⟩ := intermediate_value_Icc hS hc.continuousOn
    (show 16 * Real.exp 1 * t ∈ Icc _ _ by rw [hz, hs]; exact ⟨by positivity, h.le⟩)
  refine ⟨M, hM.1, he.le, ?_⟩
  intro V _ _ X _ _ p U T hu h₀ r hr hrt A B hA hB
  rw [Nat.add_sub_cancel] at hB
  rcases hM.1.eq_or_lt with hm | hm
  · have ht0 : t = 0 := by
      rw [← hm, hz] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (by positivity)
    have hab : a < b := by
      by_contra! hf
      simp [S, Finset.Ioc_eq_empty_of_le hf, ht0] at h
    have hd : Disjoint (left p (a + 1)) (left p b)ᶜ := by
      simp only [Finset.disjoint_left, left, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_compl]
      exact fun v hv hn ↦ hn (hv.trans_le hab)
    have hc' := commute_of_mem_supportedOperators_of_disjoint hA hB hd
    rw [show r = 0 from le_antisymm (hrt.trans ht0.le) hr.1, evolve, h₀, conjTranspose_one,
      mul_one, one_mul, hc'.eq, sub_self, norm_zero]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦
      le_min zero_le_one (mul_nonneg hM.1 (hJ i)))
  exact hu.comm_le_signalProfile hJ hj h₀ hr hm
    ((mul_le_mul_of_nonneg_left hrt (by positivity)).trans he.ge) hA hB

section Propagation

variable {n : Type*} [Fintype n] [DecidableEq n] {S B Y X Z : Matrix n n ℂ}

private theorem pulse_sq (hS : S * S = 1) (j t : ℝ) :
    involutionPulse S j t * involutionPulse S j t =
      (Real.cos (j * t) ^ 2 - Real.sin (j * t) ^ 2) • (1 : Matrix n n ℂ) +
        Real.sin (2 * (j * t)) • (Complex.I • S) := by
  let A := Complex.I • S
  let c := Real.cos (j * t)
  let s := Real.sin (j * t)
  have ha : A * A = -1 := by simp [A, smul_smul, hS]
  rw [Real.sin_two_mul]
  change (c • (1 : Matrix n n ℂ) + s • A) * (c • (1 : Matrix n n ℂ) + s • A) =
    (c ^ 2 - s ^ 2) • (1 : Matrix n n ℂ) + (2 * s * c) • A
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one, ha, smul_add, smul_smul, smul_neg]
  rw [mul_comm s c, ← sq, ← sq, sub_smul, mul_assoc 2, mul_comm s c, two_mul, add_smul]
  abel

private theorem flip_pulse (hS : S.IsHermitian) (hB : S * B = -(B * S)) (j t : ℝ) :
    (involutionPulse S j t)ᴴ * B = B * involutionPulse S j t := by
  simp [involutionPulse, hS.eq, add_mul, mul_add, hB]

/-- A pulse generated by a Hermitian involution rotates an anticommuting
observable by twice the pulse angle. -/
theorem conjugate_pulse (hS : S.IsHermitian) (hs : S * S = 1)
    (hB : S * B = -(B * S)) (j t : ℝ) :
    let P := involutionPulse S j t
    Pᴴ * B * P = Real.cos (2 * (j * t)) • B +
      Real.sin (2 * (j * t)) • (Complex.I • (B * S)) := by
  dsimp only
  rw [flip_pulse hS hB, mul_assoc B, pulse_sq hs, mul_add, mul_smul_comm,
    mul_one, mul_smul_comm, mul_smul_comm, Real.cos_two_mul']

private theorem comm_rotate (hU : S ∈ unitary (Matrix n n ℂ)) (Y B : Matrix n n ℂ) :
    ‖S * Y * Sᴴ * B - B * (S * Y * Sᴴ)‖ =
      ‖Y * (Sᴴ * B * S) - (Sᴴ * B * S) * Y‖ := by
  have he : S * Sᴴ = 1 := Unitary.mul_star_self_of_mem hU
  rw [← CStarRing.norm_mem_unitary_mul (Y * _ - _ * Y) hU,
    ← CStarRing.norm_mul_mem_unitary (S * _) (Unitary.star_mem hU),
    Matrix.star_eq_conjTranspose, mul_sub, sub_mul]
  simp only [← mul_assoc, he, one_mul]
  congr 2
  rw [mul_assoc _ S, he, mul_one]

/-- An exact one-step identity for the endpoint commutator. The new site
carries the anticommuting operators X and B, and Z is the old endpoint test.
The coupling is their product Z X. -/
theorem comm_pulse_eq (hS : (Z * X).IsHermitian) (hs : Z * X * (Z * X) = 1)
    (hB : B ∈ unitary (Matrix n n ℂ)) (hX : X ∈ unitary (Matrix n n ℂ))
    (hb : Z * X * B = -(B * (Z * X))) (hy : Commute Y B) (hz : Commute Y X)
    (j t : ℝ) :
    let P := involutionPulse (Z * X) j t
    ‖P * Y * Pᴴ * B - B * (P * Y * Pᴴ)‖ =
      |Real.sin (2 * (j * t))| * ‖Y * Z - Z * Y‖ := by
  dsimp only
  rw [comm_rotate (involutionPulse_mem_unitary hS hs _ _), conjugate_pulse hS hs hb]
  have h : Y * (B * (Z * X)) - B * (Z * X) * Y = B * (Y * Z - Z * Y) * X := by
    rw [← mul_assoc Y B, hy.eq, mul_sub, sub_mul]
    simp only [mul_assoc, ← hz.eq]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hy.eq,
    add_sub_add_left_eq_sub, ← smul_sub]
  rw [h, norm_smul, norm_smul, Complex.norm_I, one_mul, Real.norm_eq_abs,
    CStarRing.norm_mul_mem_unitary _ hX, CStarRing.norm_mem_unitary_mul _ hB]

end Propagation

section Compression

variable {n : Type*} [Fintype n] [DecidableEq n] {Z X B : Matrix n n ℂ}

/-- Expectation in a pure state given by its column of coefficients. -/
noncomputable def meanIn (A : Matrix n n ℂ) (φ : n → ℂ) : ℂ :=
  star φ ⬝ᵥ A *ᵥ φ

omit [DecidableEq n] in
private theorem meanIn_conj (P B : Matrix n n ℂ) (φ : n → ℂ) :
    meanIn B (P *ᵥ φ) = meanIn (Pᴴ * B * P) φ := by
  unfold meanIn
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mul_assoc]

private theorem meanIn_fixed {P : Matrix n n ℂ} (hp : P ∈ unitary (Matrix n n ℂ))
    (hc : Commute B P) (φ : n → ℂ) : meanIn B (P *ᵥ φ) = meanIn B φ := by
  rw [meanIn_conj, mul_assoc, hc.eq, ← mul_assoc, ← Matrix.star_eq_conjTranspose,
    Unitary.star_mul_self_of_mem hp, one_mul]

/-- A bit propagates without auxiliary entanglement. If the fresh site is
prepared in the +1 eigenspace of i B X, the mean of B after the pulse is
the old mean of Z times the signed sine, even with spectators. -/
theorem mean_pulse_eq (hS : (Z * X).IsHermitian) (hs : Z * X * (Z * X) = 1)
    (hb : B.IsHermitian) (hx : X.IsHermitian)
    (ha : B * X = -(X * B)) (hc : Commute Z B)
    {φ : n → ℂ} (hφ : (Complex.I • (B * X)) *ᵥ φ = φ) (j t : ℝ) :
    let ψ := involutionPulse (Z * X) j t *ᵥ φ
    meanIn B ψ = Real.sin (2 * (j * t)) • meanIn Z φ := by
  let R := Complex.I • (B * X)
  have hr : Rᴴ = R := by simp [R, hx.eq, hb.eq, ha]
  have hneg : R * B = -(B * R) := by
    unfold R
    rw [smul_mul_assoc, mul_assoc, mul_smul_comm, ha, mul_neg, smul_neg, neg_neg]
  have h0 : star φ ⬝ᵥ B *ᵥ φ = 0 := by
    apply neg_eq_self.mp
    calc
      _ = star φ ⬝ᵥ (R * B) *ᵥ φ := by
        rw [hneg, neg_mulVec, ← mulVec_mulVec, show R *ᵥ φ = φ from hφ, dotProduct_neg]
      _ = star (R *ᵥ φ) ⬝ᵥ B *ᵥ φ := by
        rw [star_mulVec, hr, ← dotProduct_mulVec, mulVec_mulVec]
      _ = _ := by rw [show R *ᵥ φ = φ from hφ]
  have ha' : Z * X * B = -(B * (Z * X)) := by
    rw [← mul_assoc B, ← hc.eq, mul_assoc, mul_assoc, ha, mul_neg, neg_neg]
  have he : Complex.I • (B * (Z * X)) = Z * R := by
    rw [← mul_assoc B, ← hc.eq, mul_assoc]
    exact (mul_smul_comm _ _ _).symm
  dsimp only
  rw [meanIn_conj, meanIn, meanIn, conjugate_pulse hS hs ha', he, add_mulVec,
    smul_mulVec, smul_mulVec,
    ← mulVec_mulVec, show R *ᵥ φ = φ from hφ, dotProduct_add, dotProduct_smul,
    dotProduct_smul, h0, smul_zero, zero_add]

end Compression

section Qubits

variable {V : Type*} [Fintype V] [DecidableEq V] {p : V → ℕ} {x y : V}
  {X Z : Matrix (Fin 2) (Fin 2) ℂ}

local notation "Q" => (fun _ : V ↦ Fin 2)
local notation "Op" => Matrix (Config Q) (Config Q) ℂ

/-- The oriented two-site coupling with Z at the old endpoint and X at the new. -/
noncomputable def directedCoupling (X Z : Matrix (Fin 2) (Fin 2) ℂ) (x y : V) : Op :=
  placeAt x Z * placeAt y X

/-- The ordered product of one directed pulse on each consecutive pair of
a path. This records the gate order so that a physical network can implement
the same product on a subspace with initialized auxiliary qubits. -/
inductive Sweep (X Z : Matrix (Fin 2) (Fin 2) ℂ) (v : ℕ → V) (J τ : ℕ → ℝ)
    (a : ℕ) : ℕ → Op → Prop
  | nil : Sweep X Z v J τ a a 1
  | step {b : ℕ} {R : Op} : Sweep X Z v J τ a b R →
      Sweep X Z v J τ a (b + 1)
        (involutionPulse (directedCoupling X Z (v b) (v (b + 1))) (J (b + 1)) (τ (b + 1)) * R)

private theorem placed_unitary {P : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : P ∈ unitaryGroup (Fin 2) ℂ) (x : V) : placeAt (X := Q) x P ∈ unitary Op :=
  placeAt_mem_unitaryGroup hP

private theorem coupling_properties (hX : X ∈ unitaryGroup (Fin 2) ℂ)
    (hZ : Z ∈ unitaryGroup (Fin 2) ℂ) (hx : X.IsHermitian) (hz : Z.IsHermitian)
    (hxy : x ≠ y) :
    (directedCoupling X Z x y).IsHermitian ∧ directedCoupling X Z x y ∈ unitary Op ∧
      directedCoupling X Z x y ∈ supportedOperators Q {x, y} := by
  have h₁ := placeAt_mem_supportedOperators (X := Q) x Z
  have h₂ := placeAt_mem_supportedOperators (X := Q) y X
  refine ⟨?_, mul_mem (placed_unitary hZ _) (placed_unitary hX _),
    mul_mem (supportedOperators_mono (by simp) h₁) (supportedOperators_mono (by simp) h₂)⟩
  unfold directedCoupling Matrix.IsHermitian
  rw [conjTranspose_mul, (isHermitian_placeAt (X := Q) (v := y) hx).eq,
    (isHermitian_placeAt (X := Q) (v := x) hz).eq]
  exact (commute_of_mem_supportedOperators_of_disjoint h₁ h₂ (by simpa)).eq.symm

/-- An involution pulse is supported wherever its generator is supported. -/
theorem pulse_supported {D : Finset V} {S : Op} (hS : S ∈ supportedOperators Q D)
    (j t : ℝ) : involutionPulse S j t ∈ supportedOperators Q D := by
  unfold involutionPulse
  rw [← Complex.coe_smul, ← Complex.coe_smul]
  exact add_mem ((supportedOperators Q D).smul_mem (one_mem _) _)
    ((supportedOperators Q D).smul_mem ((supportedOperators Q D).smul_mem hS _) _)

private theorem coupling_anti (h : Z * X = -(X * Z)) (hxy : x ≠ y) :
    directedCoupling X Z x y * placeAt y Z = -(placeAt y Z * directedCoupling X Z x y) := by
  have hc := commute_of_mem_supportedOperators_of_disjoint
    (placeAt_mem_supportedOperators (X := Q) x Z) (placeAt_mem_supportedOperators y Z) (by simpa)
  unfold directedCoupling
  rw [← mul_assoc (placeAt (X := Q) y Z), ← hc.eq, mul_assoc, mul_assoc, ← placeAt_mul,
    ← placeAt_mul, h, placeAt_neg, mul_neg, neg_neg]

private theorem extend_pulse (hX : X ∈ unitaryGroup (Fin 2) ℂ)
    (hZ : Z ∈ unitaryGroup (Fin 2) ℂ) (hx : X.IsHermitian) (hz : Z.IsHermitian)
    (h : Z * X = -(X * Z)) {edge : V → V → ℝ → Prop} {j t T : ℝ}
    {U : ℝ → Op} (hu : EdgeControl (directedCoupling X Z) edge T U) (hT : 0 ≤ T)
    (hxy : edge x y j) (hj : 0 < j) (ht : 0 ≤ t)
    (h₁ : p x = b) (h₂ : p y = b + 1) {A : Op}
    (hU : U T ∈ supportedOperators Q (left p (b + 1)))
    (hA : A ∈ supportedOperators Q (left p (b + 1))) :
    ∃ W : ℝ → Op, EdgeControl (directedCoupling X Z) edge (T + t) W ∧
      W (T + t) = involutionPulse (directedCoupling X Z x y) j t * U T ∧
      W (T + t) ∈ supportedOperators Q (left p (b + 1 + 1)) ∧
      ‖evolve W A (T + t) * placeAt y Z - placeAt y Z * evolve W A (T + t)‖ =
        |Real.sin (2 * (j * t))| * ‖evolve U A T * placeAt x Z - placeAt x Z * evolve U A T‖ ∧
      (∀ z, p z ≤ b →
        ‖evolve W A (T + t) * placeAt z Z - placeAt z Z * evolve W A (T + t)‖ =
          ‖evolve U A T * placeAt z Z - placeAt z Z * evolve U A T‖ ∧
        ∀ φ : Config Q → ℂ,
        meanIn (placeAt z Z) (W (T + t) *ᵥ φ) = meanIn (placeAt z Z) (U T *ᵥ φ)) ∧
      ∀ φ : Config Q → ℂ, placeAt y (Complex.I • (Z * X)) *ᵥ φ = φ →
        meanIn (placeAt y Z) (W (T + t) *ᵥ φ) =
          Real.sin (2 * (j * t)) • meanIn (placeAt x Z) (U T *ᵥ φ) := by
  have hn : x ≠ y := by rintro rfl; omega
  obtain ⟨hS, huS, hD⟩ := coupling_properties hX hZ hx hz hn
  have hs : directedCoupling X Z x y * directedCoupling X Z x y = 1 := by
    simpa only [star_eq_conjTranspose, hS.eq] using Unitary.mul_star_self_of_mem huS
  obtain ⟨W, hw, he⟩ := hu.append hT hxy hj hS hs ht
  let P := involutionPulse (directedCoupling X Z x y) j t
  have hd : Disjoint (left p (b + 1)) {y} := by
    simp [Finset.disjoint_singleton_right, left, h₂]
  refine ⟨W, hw, he, ?_, ?_, ?_, ?_⟩
  · have hp : P ∈ supportedOperators Q (left p (b + 1 + 1)) := by
      refine pulse_supported (supportedOperators_mono ?_ hD) j t
      simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, left, h₁, h₂]
    have hi : left p (b + 1) ⊆ left p (b + 1 + 1) := by
      simp only [Finset.subset_iff, left, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [he]
    exact mul_mem hp (supportedOperators_mono hi hU)
  · have he' : evolve W A (T + t) = P * evolve U A T * Pᴴ := by
      simp only [evolve, he, conjTranspose_mul, P, mul_assoc]
    have hA' : evolve U A T ∈ supportedOperators Q (left p (b + 1)) :=
      mul_mem (mul_mem hU hA) (star_mem hU)
    rw [he']
    exact comm_pulse_eq hS hs (placed_unitary hZ y) (placed_unitary hX y)
      (coupling_anti h hn)
      (commute_of_mem_supportedOperators_of_disjoint hA' (placeAt_mem_supportedOperators _ _) hd)
      (commute_of_mem_supportedOperators_of_disjoint hA' (placeAt_mem_supportedOperators _ _) hd)
      j t
  · intro z hz'
    have hzx : Commute (placeAt (X := Q) z Z) (placeAt x Z) := by
      by_cases hzx : z = x
      · rw [hzx]
      exact commute_of_mem_supportedOperators_of_disjoint (placeAt_mem_supportedOperators _ _)
        (placeAt_mem_supportedOperators _ _) (Finset.disjoint_singleton.mpr hzx)
    have hzy : z ≠ y := by rintro rfl; omega
    have hc : Commute (placeAt z Z) (directedCoupling X Z x y) :=
      hzx.mul_right (commute_of_mem_supportedOperators_of_disjoint
        (placeAt_mem_supportedOperators _ _) (placeAt_mem_supportedOperators _ _)
        (Finset.disjoint_singleton.mpr hzy))
    have hp : Commute (placeAt z Z) P := by
      unfold Commute SemiconjBy P involutionPulse
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hc.eq]
    have hp' : P ∈ unitary Op := involutionPulse_mem_unitary hS hs _ _
    constructor
    · have he' : evolve W A (T + t) = P * evolve U A T * Pᴴ := by
        simp only [evolve, he, conjTranspose_mul, P, mul_assoc]
      rw [he', comm_rotate hp', mul_assoc Pᴴ, hp.eq, ← mul_assoc Pᴴ,
        show Pᴴ * P = 1 from Unitary.star_mul_self_of_mem hp', one_mul]
    intro φ
    rw [he, ← mulVec_mulVec]
    exact meanIn_fixed hp' hp _
  · intro φ hφ
    have hc := commute_of_mem_supportedOperators_of_disjoint hU
      (placeAt_mem_supportedOperators y (Complex.I • (Z * X))) hd
    rw [he, ← mulVec_mulVec]
    refine mean_pulse_eq hS hs (isHermitian_placeAt hz) (isHermitian_placeAt hx) ?_
      (commute_of_mem_supportedOperators_of_disjoint (placeAt_mem_supportedOperators _ _)
        (placeAt_mem_supportedOperators _ _) (Finset.disjoint_singleton.mpr hn)) ?_ _ _
    · rw [← placeAt_mul, ← placeAt_mul, h, placeAt_neg]
    · rw [← placeAt_mul, ← placeAt_smul, mulVec_mulVec, ← hc.eq, ← mulVec_mulVec, hφ]

/-- **Exact end-to-end commutator** for one directed pulse per edge, in order.
The same experiment transmits the input mean to every receiver up to the
signed product for its own prefix. The signal survives all subsequent pulses. -/
theorem exists_product_signal (hX : X ∈ unitaryGroup (Fin 2) ℂ)
    (hZ : Z ∈ unitaryGroup (Fin 2) ℂ) (hx : X.IsHermitian) (hz : Z.IsHermitian)
    (h : Z * X = -(X * Z)) {edge : V → V → ℝ → Prop}
    (v : ℕ → V) (hab : a ≤ b) (hv : ∀ i ∈ Finset.Icc a b, p (v i) = i)
    {τ : ℕ → ℝ} (hs : ∀ i ∈ Finset.Ioc a b,
      edge (v (i - 1)) (v i) (J i) ∧ 0 < J i ∧ 0 ≤ τ i) :
    let T := ∑ i ∈ Finset.Ioc a b, τ i
    ∃ U : ℝ → Op, EdgeControl (directedCoupling X Z) edge T U ∧
      Sweep X Z v J τ a b (U T) ∧ U T ∈ supportedOperators Q (left p (b + 1)) ∧
      ∀ k ∈ Finset.Icc a b,
        ‖evolve U (placeAt (v a) X) T * placeAt (v k) Z -
          placeAt (v k) Z * evolve U (placeAt (v a) X) T‖ =
          2 * ∏ i ∈ Finset.Ioc a k, |Real.sin (2 * (J i * τ i))| ∧
        ∀ φ : Config Q → ℂ,
          (∀ i ∈ Finset.Ioc a k, placeAt (v i) (Complex.I • (Z * X)) *ᵥ φ = φ) →
          meanIn (placeAt (v k) Z) (U T *ᵥ φ) =
            (∏ i ∈ Finset.Ioc a k, Real.sin (2 * (J i * τ i))) • meanIn (placeAt (v a) Z) φ := by
  dsimp only
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Ioc_self, Finset.sum_empty]
    refine ⟨_, EdgeControl.zero _ _, .nil, one_mem _, fun k hk ↦ ?_⟩
    rw [show k = a by simpa using hk, Finset.Ioc_self, Finset.prod_empty, Finset.prod_empty]
    constructor
    · simp only [evolve, one_mul, conjTranspose_one, mul_one]
      rw [← placeAt_mul, ← placeAt_mul, h, placeAt_neg, sub_neg_eq_add, ← two_smul ℝ,
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        CStarRing.norm_of_mem_unitary (placed_unitary (mul_mem hX hZ) _), mul_one]
    · intro φ _
      rw [one_smul, one_mulVec]
  | succ b hab ih =>
    have hcc := Finset.Icc_subset_Icc (le_refl a) (Nat.le_succ b)
    have hoc := Finset.Ioc_subset_Ioc_right (a := a) (Nat.le_succ b)
    obtain ⟨U, hu, hseq, hU, hread⟩ := ih (fun i hi ↦ hv i (hcc hi)) (fun i hi ↦ hs i (hoc hi))
    have hT := Finset.sum_nonneg fun i hi ↦ (hs i (hoc hi)).2.2
    obtain ⟨hedge, hj, ht⟩ := hs (b + 1)
      (Finset.mem_Ioc.mpr ⟨Nat.lt_succ_of_le hab, le_rfl⟩)
    rw [Nat.add_sub_cancel] at hedge
    have h₁ := hv b (Finset.mem_Icc.mpr ⟨hab, Nat.le_succ _⟩)
    have h₂ := hv (b + 1) (Finset.mem_Icc.mpr ⟨hab.trans (Nat.le_succ _), le_rfl⟩)
    have hA : placeAt (X := Q) (v a) X ∈ supportedOperators Q (left p (b + 1)) := by
      refine supportedOperators_mono ?_ (placeAt_mem_supportedOperators _ _)
      simp [Finset.singleton_subset_iff, left, hv a (hcc (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)), hab]
    obtain ⟨W, hw, heq, hW, he', hOld, hNew⟩ :=
      extend_pulse hX hZ hx hz h hu hT hedge hj ht h₁ h₂ hU hA
    rw [Finset.sum_Ioc_succ_top hab]
    refine ⟨W, hw, by rw [heq]; exact hseq.step, hW, fun k hk ↦ ?_⟩
    obtain ⟨hak, hkb⟩ := Finset.mem_Icc.mp hk
    rcases hkb.eq_or_lt with rfl | hkb
    · obtain ⟨he, hm⟩ := hread b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)
      refine ⟨he'.trans ?_, fun φ hφ ↦ ?_⟩
      · rw [he, Finset.prod_Ioc_succ_top hab, mul_comm, mul_assoc]
      rw [hNew φ (hφ (b + 1) (Finset.mem_Ioc.mpr ⟨Nat.lt_succ_of_le hab, le_rfl⟩)),
        hm φ (fun i hi ↦ hφ i (hoc hi)), smul_smul,
        Finset.prod_Ioc_succ_top hab, mul_comm]
    · obtain ⟨he, hm⟩ := hread k (Finset.mem_Icc.mpr ⟨hak, Nat.le_of_lt_succ hkb⟩)
      obtain ⟨hc, ho⟩ := hOld (v k) (by rw [hv k hk]; exact Nat.le_of_lt_succ hkb)
      exact ⟨hc.trans he, fun φ hφ ↦ (ho φ).trans (hm φ hφ)⟩

end Qubits

section Operational

variable {n : Type*} [Fintype n] [DecidableEq n] {U A B : Matrix n n ℂ} {φ : n → ℂ}

private theorem unitary_norm (ha : A ∈ unitary (Matrix n n ℂ)) (hφ : star φ ⬝ᵥ φ = 1) :
    star (A *ᵥ φ) ⬝ᵥ (A *ᵥ φ) = 1 := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose,
    Unitary.star_mul_self_of_mem ha, one_mulVec, hφ]

/-- In the Heisenberg picture the difference of the two readout operators
has exactly the same norm as the signal commutator. -/
theorem norm_change_eq_comm (hu : U ∈ unitary (Matrix n n ℂ))
    (ha : A ∈ unitary (Matrix n n ℂ)) (B : Matrix n n ℂ) :
    ‖Aᴴ * (Uᴴ * B * U) * A - Uᴴ * B * U‖ =
      ‖U * A * Uᴴ * B - B * (U * A * Uᴴ)‖ := by
  let D := Uᴴ * B * U
  have hs : Aᴴ * A = 1 := Unitary.star_mul_self_of_mem ha
  have he : Aᴴ * D * A - D = Aᴴ * (D * A - A * D) := by
    rw [mul_sub, ← mul_assoc Aᴴ A D, hs, one_mul, ← mul_assoc Aᴴ D A]
  rw [comm_rotate hu, he, ← star_eq_conjTranspose A,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem ha), norm_sub_rev]

/-- A local unitary encoding, even on an entangled pure input, changes the
receiver's mean by at most the commutator norm. -/
theorem mean_change_le_comm (hu : U ∈ unitary (Matrix n n ℂ))
    (ha : A ∈ unitary (Matrix n n ℂ)) (hφ : star φ ⬝ᵥ φ = 1) (B : Matrix n n ℂ) :
    ‖meanIn B (U *ᵥ (A *ᵥ φ)) - meanIn B (U *ᵥ φ)‖ ≤
      ‖U * A * Uᴴ * B - B * (U * A * Uᴴ)‖ := by
  rw [← norm_change_eq_comm hu ha, meanIn_conj, meanIn_conj, meanIn_conj, meanIn,
    meanIn, ← dotProduct_sub, ← sub_mulVec]
  refine (Matrix.norm_star_dotProduct_mulVec_le _ _).trans_eq ?_
  have hnorm : ∑ i, ‖φ i‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq (WithLp.toLp 2 φ : EuclideanSpace ℂ n),
      EuclideanSpace.norm_toLp_eq_one_of_star_dotProduct hφ, one_pow]
  rw [hnorm, mul_one]

end Operational

section Readout

variable {ε : ℝ} {V : Type u} [Fintype V] [DecidableEq V] {Y : V → Type v}
  [∀ x, Fintype (Y x)] [∀ x, DecidableEq (Y x)] {p : V → ℕ}
  {U : ℝ → Matrix (Config Y) (Config Y) ℂ} {T s : ℝ}
  {A B : Matrix (Config Y) (Config Y) ℂ}

/-- The same signal bound controls classical messages encoded by a local
unitary and read out by a remote observable. Spectator systems are allowed. -/
theorem SignalBound.mean_change_le (h : SignalBound.{u, v} J a b t ε)
    (hu : IsEvolution p J T U) (h₀ : U 0 = 1) (hs : s ∈ Icc 0 T) (hst : s ≤ t)
    (ha : A ∈ unitary _) (hA : A ∈ supportedOperators Y (left p (a + 1)))
    (hB : B ∈ supportedOperators Y (left p (b - 1))ᶜ)
    {φ : Config Y → ℂ} (hφ : star φ ⬝ᵥ φ = 1) :
    ‖meanIn B (U s *ᵥ (A *ᵥ φ)) - meanIn B (U s *ᵥ φ)‖ ≤ 2 * ‖B‖ * ε := by
  have : Nonempty (Config Y) := by
    by_contra hn
    have := not_nonempty_iff.mp hn
    simp [dotProduct] at hφ
  have hc := h hu h₀ s hs hst A B hA hB
  rw [CStarRing.norm_of_mem_unitary ha, mul_one] at hc
  exact (mean_change_le_comm (hu.unitary _ hs) ha hφ B).trans hc

open scoped ComplexOrder in
/-- With a mixed input of trace one, read the difference in the Heisenberg
picture. No factor depending on the number of sites or their dimensions occurs. -/
theorem SignalBound.trace_change_le (h : SignalBound.{u, v} J a b t ε)
    (hu : IsEvolution p J T U) (h₀ : U 0 = 1) (hs : s ∈ Icc 0 T) (hst : s ≤ t)
    (ha : A ∈ unitary _) (hA : A ∈ supportedOperators Y (left p (a + 1)))
    (hB : B ∈ supportedOperators Y (left p (b - 1))ᶜ)
    {ρ : Matrix (Config Y) (Config Y) ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    let D := (U s)ᴴ * B * U s
    ‖(ρ * (Aᴴ * D * A)).trace - (ρ * D).trace‖ ≤ 2 * ‖B‖ * ε := by
  have : Nonempty (Config Y) := by
    by_contra hn
    have := not_nonempty_iff.mp hn
    simp [Matrix.trace] at htr
  have hc := h hu h₀ s hs hst A B hA hB
  rw [CStarRing.norm_of_mem_unitary ha, mul_one] at hc
  dsimp only
  rw [← trace_sub, ← mul_sub]
  refine (hρ.norm_trace_mul_le _).trans ?_
  rw [htr, Complex.one_re, one_mul, norm_change_eq_comm (hu.unitary _ hs) ha]
  exact hc

end Readout

section Input

variable {V : Type*} [Fintype V] [DecidableEq V] {X Z : Matrix (Fin 2) (Fin 2) ℂ}

local notation "Q" => (fun _ : V ↦ Fin 2)
local notation "Op" => Matrix (Config Q) (Config Q) ℂ

private theorem plus_vec (hX : X ∈ unitaryGroup (Fin 2) ℂ) (hz : Z.IsHermitian)
    (hs : Z * Z = 1) (h : Z * X = -(X * Z)) :
    ∃ φ : Fin 2 → ℂ, star φ ⬝ᵥ φ = 1 ∧ Z *ᵥ φ = φ := by
  let φ := (hz.eigenvectorBasis 0).ofLp
  let c := hz.eigenvalues 0
  have hφ : star φ ⬝ᵥ φ = 1 := hz.star_eigenvectorBasis_dotProduct_self 0
  have he : Z *ᵥ φ = c • φ := hz.mulVec_eigenvectorBasis 0
  have hn : φ ≠ 0 := by
    intro hf
    simp [hf] at hφ
  have hc : (c ^ 2 - 1) • φ = 0 := by
    rw [sub_smul, one_smul, sq, ← smul_smul, ← he, ← mulVec_smul, ← he,
      mulVec_mulVec, hs, one_mulVec, sub_self]
  rcases sq_eq_one_iff.mp (sub_eq_zero.mp ((smul_eq_zero.mp hc).resolve_right hn)) with hp | hp
  · exact ⟨φ, hφ, by rw [he, hp, one_smul]⟩
  refine ⟨X *ᵥ φ, unitary_norm hX hφ, ?_⟩
  rw [mulVec_mulVec, h, neg_mulVec, ← mulVec_mulVec, he, hp, neg_smul, one_smul, mulVec_neg,
    neg_neg]

open QuantumCircuit

private theorem fixed_product (x : V) (A : Matrix (Fin 2) (Fin 2) ℂ) (φ : V → Fin 2 → ℂ)
    (hx : A *ᵥ φ x = φ x) :
    placeAt (X := Q) x A *ᵥ productVector (X := Q) φ = productVector (X := Q) φ := by
  rw [placeAt_eq_piKronecker, piKronecker_mulVec_productVector]
  refine congrArg (productVector (X := Q)) ?_
  funext y
  by_cases h : y = x
  · subst y
    simpa using hx
  · rw [Function.update_of_ne h, one_mulVec]

private theorem receiver_state (hX : X ∈ unitaryGroup (Fin 2) ℂ)
    (hZ : Z ∈ unitaryGroup (Fin 2) ℂ) (hx : X.IsHermitian) (hz : Z.IsHermitian)
    (h : Z * X = -(X * Z)) :
    ∃ φ : Fin 2 → ℂ, star φ ⬝ᵥ φ = 1 ∧ (Complex.I • (Z * X)) *ᵥ φ = φ := by
  have hs : Z * Z = 1 := by
    simpa only [star_eq_conjTranspose, hz.eq] using Unitary.mul_star_self_of_mem hZ
  have hs' : X * X = 1 := by
    simpa only [star_eq_conjTranspose, hx.eq] using Unitary.mul_star_self_of_mem hX
  have hzx : Z * X * Z = -X := by rw [h, neg_mul, mul_assoc, hs, mul_one]
  refine plus_vec hX ?_ ?_ ?_
  · simp [Matrix.IsHermitian, hx.eq, hz.eq, h]
  · rw [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
      neg_smul, one_smul, ← mul_assoc, hzx, neg_mul, hs', neg_neg]
  · rw [smul_mul_assoc, mul_smul_comm, mul_assoc, hs', mul_one, h, mul_neg,
      ← mul_assoc, hs', one_mul, smul_neg, neg_neg]

/-- A normalized product input and its encoding by the single-site flip X.
The source means are +1 and -1. All other sites are in the same +1
eigenspace of i Z X for either choice of bit. -/
theorem exists_product_inputs (x : V) (hX : X ∈ unitaryGroup (Fin 2) ℂ)
    (hZ : Z ∈ unitaryGroup (Fin 2) ℂ) (hx : X.IsHermitian) (hz : Z.IsHermitian)
    (h : Z * X = -(X * Z)) :
    ∃ f : V → Fin 2 → ℂ, (∀ z, star (f z) ⬝ᵥ f z = 1) ∧
      let φ := productVector (X := Q) f
      let ψ := placeAt (X := Q) x X *ᵥ φ
      star φ ⬝ᵥ φ = 1 ∧ star ψ ⬝ᵥ ψ = 1 ∧
      meanIn (placeAt x Z) φ = 1 ∧ meanIn (placeAt x Z) ψ = -1 ∧
      ∀ y ≠ x, placeAt y (Complex.I • (Z * X)) *ᵥ φ = φ ∧
        placeAt y (Complex.I • (Z * X)) *ᵥ ψ = ψ := by
  have hs : Z * Z = 1 := by
    simpa only [star_eq_conjTranspose, hz.eq] using Unitary.mul_star_self_of_mem hZ
  obtain ⟨q, hq, hq'⟩ := plus_vec hX hz hs h
  obtain ⟨r, hr, hr'⟩ := receiver_state hX hZ hx hz h
  let f (z : V) := if z = x then q else r
  let φ := productVector (X := Q) f
  have hf (z : V) : star (f z) ⬝ᵥ f z = 1 := by unfold f; split <;> assumption
  have hφ : star φ ⬝ᵥ φ = 1 :=
    (star_productVector_dotProduct (X := Q) f f).trans (Finset.prod_eq_one fun z _ ↦ hf z)
  have hψ := unitary_norm (placed_unitary hX x) hφ
  have he := fixed_product x Z f (by simpa [f] using hq')
  refine ⟨f, hf, hφ, hψ, ?_, ?_, fun y hy ↦ ?_⟩
  · rw [meanIn, he, hφ]
  · rw [meanIn, mulVec_mulVec, ← placeAt_mul, h, placeAt_neg, neg_mulVec, placeAt_mul,
      ← mulVec_mulVec, he, dotProduct_neg, hψ]
  · have hy' := fixed_product y (Complex.I • (Z * X)) f (by simpa [f, hy] using hr')
    have hc := commute_of_mem_supportedOperators_of_disjoint
      (placeAt_mem_supportedOperators (X := Q) y (Complex.I • (Z * X)))
      (placeAt_mem_supportedOperators x X) (Finset.disjoint_singleton.mpr hy)
    exact ⟨hy', by rw [mulVec_mulVec, hc.eq, ← mulVec_mulVec, hy']⟩

variable {p : V → ℕ}

/-- The receiver's two means are opposite. Their difference attains the
operator commutator norm for the given encoding and readout. -/
def ReadsBit {n : Type*} [Fintype n] [DecidableEq n] (U A B : Matrix n n ℂ)
    (φ : n → ℂ) (r : ℝ) : Prop :=
  meanIn B (U *ᵥ φ) = (r : ℂ) ∧ meanIn B (U *ᵥ (A *ᵥ φ)) = -(r : ℂ) ∧
    ‖U * A * Uᴴ * B - B * (U * A * Uᴴ)‖ = 2 * r

private theorem pulse_angle (hM : 0 ≤ M) {j : ℝ} (hj : 0 < j) :
    min 1 (M * j) ≤ Real.sin (2 * (j * (Real.pi / 4 * min M j⁻¹))) := by
  have ht : 2 * (j * (Real.pi / 4 * min M j⁻¹)) = Real.pi / 2 * min 1 (M * j) := by
    rw [← frac_eq hj]
    ring
  have h₁ := le_min zero_le_one (mul_nonneg hM hj.le)
  have h₂ := min_le_left (1 : ℝ) (M * j)
  rw [ht]
  refine le_trans ?_ (Real.mul_le_sin (mul_nonneg (by positivity) h₁)
    (mul_le_of_le_one_right (by positivity) h₂))
  exact le_of_eq (by field_simp)

/-- A single sweep of Pauli pulses, with durations π/4 times the capped
reciprocals, broadcasts a classical bit. Each receiver at the final time
attains the profile for its own prefix, using the same product input. -/
theorem exists_profile_signal (v : ℕ → V) (hab : a ≤ b)
    (hv : ∀ i ∈ Finset.Icc a b, p (v i) = i) (hJ : ∀ i, 0 ≤ J i)
    (hj : ∀ i ∈ Finset.Ioc a b, 0 < J i) (hM : 0 ≤ M) :
    let T := Real.pi / 4 * cappedTime J a b M
    ∃ (U : ℝ → Op) (X Z : Matrix (Fin 2) (Fin 2) ℂ) (f : V → Fin 2 → ℂ),
      IsEvolution p J T U ∧ U 0 = 1 ∧
      X ∈ unitaryGroup (Fin 2) ℂ ∧ Z ∈ unitaryGroup (Fin 2) ℂ ∧ X.IsHermitian ∧ Z.IsHermitian ∧
      Z * X = -(X * Z) ∧ (∀ z, star (f z) ⬝ᵥ f z = 1) ∧
      Sweep X Z v J (fun i ↦ Real.pi / 4 * min M (J i)⁻¹) a b (U T) ∧
      (∀ y ≠ v a, placeAt (X := Q) y (Complex.I • (Z * X)) *ᵥ productVector f =
        productVector (X := Q) f) ∧
      ∀ k ∈ Finset.Icc a b, ∃ r : ℝ, signalProfile J a k M ≤ r ∧
        ReadsBit (U T) (placeAt (v a) X) (placeAt (v k) Z) (productVector f) r := by
  obtain ⟨X, Z, hX, hZ, h, hx, hz⟩ := anticommuting_paulis
  let edge (x y : V) (j : ℝ) := p y = p x + 1 ∧ j = J (p y)
  let τ (i : ℕ) := Real.pi / 4 * min M (J i)⁻¹
  have hs (i : ℕ) (hi : i ∈ Finset.Ioc a b) :
      edge (v (i - 1)) (v i) (J i) ∧ 0 < J i ∧ 0 ≤ τ i := by
    refine ⟨?_, hj i hi, mul_nonneg (by positivity)
      (le_min hM (inv_nonneg.mpr (hJ i)))⟩
    have hi' := Finset.mem_Ioc.mp hi
    unfold edge
    rw [hv i (Finset.Ioc_subset_Icc_self hi), hv (i - 1) (Finset.mem_Icc.mpr
      ⟨by omega, by omega⟩)]
    exact ⟨by omega, rfl⟩
  obtain ⟨U, hu, hseq, _, hread⟩ := exists_product_signal hX hZ hx hz h v hab hv hs
  have ht : 0 ≤ ∑ i ∈ Finset.Ioc a b, τ i := Finset.sum_nonneg fun i hi ↦ (hs i hi).2.2
  have hevo := hu.isEvolution (p := p) ht hJ
    (fun _ _ _ he ↦ Or.inr (Or.inl ⟨he.1, he.2.le⟩))
    (fun x y _ he ↦ coupling_properties hX hZ hx hz
      (by rintro rfl; exact (Nat.ne_of_lt (Nat.lt_succ_self _)) he.1))
  dsimp only [cappedTime]
  rw [Finset.mul_sum]
  obtain ⟨f, hf, _, _, hq, hr, hp⟩ := exists_product_inputs (v a) hX hZ hx hz h
  refine ⟨U, X, Z, f, hevo, hu.start, hX, hZ, hx, hz, h, hf, hseq,
    fun y hy ↦ (hp y hy).1, fun k hk ↦ ?_⟩
  obtain ⟨hc, hm⟩ := hread k hk
  let r (i : ℕ) := Real.sin (2 * (J i * τ i))
  have hj' (i : ℕ) (hi : i ∈ Finset.Ioc a k) : 0 < J i :=
    hj i (Finset.Ioc_subset_Ioc_right (Finset.mem_Icc.mp hk).2 hi)
  have hp' (i : ℕ) (hi : i ∈ Finset.Ioc a k) := hp (v i) (by
    intro he
    have h₁ := hv i (Finset.Ioc_subset_Icc_self
      (Finset.Ioc_subset_Ioc_right (Finset.mem_Icc.mp hk).2 hi))
    rw [he, hv a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)] at h₁
    exact (Finset.mem_Ioc.mp hi).1.ne h₁)
  refine ⟨∏ i ∈ Finset.Ioc a k, r i, Finset.prod_le_prod₀
    (fun i _ ↦ le_min zero_le_one (mul_nonneg hM (hJ i)))
    (fun i hi ↦ pulse_angle hM (hj' i hi)), ?_, ?_, ?_⟩
  · exact (hm _ (fun i hi ↦ (hp' i hi).1)).trans (by rw [hq, Complex.real_smul, mul_one])
  · exact (hm _ (fun i hi ↦ (hp' i hi).2)).trans (by rw [hr, Complex.real_smul, mul_neg, mul_one])
  · refine hc.trans (congrArg (2 * ·) (Finset.prod_congr rfl fun i hi ↦ abs_of_nonneg ?_))
    exact (le_min zero_le_one (mul_nonneg hM (hJ i))).trans (pulse_angle hM (hj' i hi))

/-- **Comparison at every signal strength.** One sweep on qubits dominates
the normalized commutator of *every* admissible experiment up to time t,
with time dilation at most 4πe. Its full signal can be read by a single
receiver given a product input, flipped or left alone at the sender. -/
theorem exists_dominating_signal (w : ℕ → V) (hab : a ≤ b)
    (hw : ∀ i ∈ Finset.Icc a b, p (w i) = i) (hJ : ∀ i, 0 ≤ J i)
    (hj : ∀ i ∈ Finset.Ioc a b, 0 < J i) (ht : 0 ≤ t) :
    ∃ (s : ℝ) (U : ℝ → Op) (A B : Op) (f : V → Fin 2 → ℂ) (r : ℝ),
      0 ≤ s ∧ s ≤ 4 * Real.pi * Real.exp 1 * t ∧ IsEvolution p J s U ∧ U 0 = 1 ∧
      A ∈ supportedOperators Q {w a} ∧ B ∈ supportedOperators Q {w b} ∧
      A.IsHermitian ∧ B.IsHermitian ∧ A ∈ unitary Op ∧ B ∈ unitary Op ∧
      (∀ z, star (f z) ⬝ᵥ f z = 1) ∧ ReadsBit (U s) A B (productVector f) r ∧
      SignalBound.{u, v} J a (b + 1) t r := by
  obtain ⟨M, hM, hs, hb⟩ := exists_signalProfile.{u, v} hJ hj ht
  obtain ⟨U, X, Z, f, hu, h₀, hX, hZ, hx, hz, _, hf, _, _, hread⟩ :=
    exists_profile_signal w hab hw hJ hj hM
  obtain ⟨r, hr, he⟩ := hread b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)
  refine ⟨_, U, placeAt (w a) X, placeAt (w b) Z, f, r,
    mul_nonneg (by positivity) (nonneg_cappedTime hJ hM), ?_, hu, h₀,
    placeAt_mem_supportedOperators _ _, placeAt_mem_supportedOperators _ _,
    isHermitian_placeAt hx, isHermitian_placeAt hz, placed_unitary hX _, placed_unitary hZ _,
    hf, he, hb.mono le_rfl hr⟩
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ Real.pi / 4)).trans_eq ?_
  ring

end Input

/-- Any bound on qubit experiments must include the capped pulse profile
whenever its duration is within the available time. -/
theorem SignalBound.profile_le {ε : ℝ} (h : SignalBound.{0, 0} J a (b + 1) t ε)
    (hab : a ≤ b) (hJ : ∀ i, 0 ≤ J i) (hj : ∀ i ∈ Finset.Ioc a b, 0 < J i)
    (hM : 0 ≤ M) (ht : Real.pi / 4 * cappedTime J a b M ≤ t) :
    signalProfile J a b M ≤ ε := by
  let w : ℕ → Fin (b + 1) := fun i ↦ ⟨min i b, by omega⟩
  have hw (i : ℕ) (hi : i ∈ Finset.Icc a b) : (w i).val = i :=
    min_eq_left (Finset.mem_Icc.mp hi).2
  obtain ⟨U, X, Z, f, hu, h₀, hX, hZ, _, _, _, _, _, _, hread⟩ :=
    exists_profile_signal (p := Fin.val) w hab hw hJ hj hM
  obtain ⟨r, hr', _, _, he⟩ := hread b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)
  have hl : ({w a} : Finset (Fin (b + 1))) ⊆ left Fin.val (a + 1) := by
    simp [Finset.singleton_subset_iff, left, hw a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)]
  have hr : ({w b} : Finset (Fin (b + 1))) ⊆ (left Fin.val (b + 1 - 1))ᶜ := by
    simp [Finset.singleton_subset_iff, left, hw b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)]
  have hx := placeAt_mem_supportedOperators (X := fun _ : Fin (b + 1) ↦ Fin 2) (w a) X
  have hz := placeAt_mem_supportedOperators (X := fun _ : Fin (b + 1) ↦ Fin 2) (w b) Z
  have hc := h hu h₀ _ ⟨mul_nonneg (by positivity) (nonneg_cappedTime hJ hM), le_rfl⟩
    ht _ _ (supportedOperators_mono hl hx) (supportedOperators_mono hr hz)
  rw [CStarRing.norm_of_mem_unitary (placed_unitary hX (w a)),
    CStarRing.norm_of_mem_unitary (placed_unitary hZ (w b)), mul_one, mul_one] at hc
  exact hr'.trans (le_of_mul_le_mul_left (he.ge.trans hc) (by norm_num))

/-- A uniform signal bound with error strictly below one must end before
half the time of the sequential swap protocol. -/
theorem SignalBound.lt_half_swapTime {ε : ℝ} (h : SignalBound.{0, 0} J a b t ε)
    (hab : a < b) (hε : ε < 1)
    (hJ : ∀ i, 0 ≤ J i) (hj : ∀ i ∈ Finset.Ioc a (b - 1), 0 < J i) :
    t < swapTime J a (b - 1) / 2 := by
  by_contra! ht
  obtain ⟨hS, hs, he⟩ := saturation hj
  have h' : SignalBound.{0, 0} J a (b - 1 + 1) t ε := by rwa [Nat.sub_add_cancel (by omega)]
  refine hε.not_ge (he.ge.trans (h'.profile_le (by omega) hJ hj hS ?_))
  rw [hs]
  unfold swapTime at ht
  linarith only [ht]

end ManyBody.WeakLink
