/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Adiabatic.Coefficients
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The adiabatic theorem with almost exponential error decay

Let `G(s)`, `s ∈ [0, 1]`, be a smooth path of self-adjoint operators on a finite-dimensional
Hilbert space with a one-dimensional kernel and gap at least `Δ`. Suppose that all derivatives of
`G` vanish at `s = 0` and `s = 1` and that
`‖G⁽ᵏ⁾‖ ≤ K cᵏ (k!)^(1+α) / (k+1)²` for `k ≥ 1`. The solution of `ψ' = -i τ G ψ` that starts in
the kernel ends, up to a phase, within

`8 c e (K/Δ) (4π²/3)³ exp(-((1/(4ec²)) (3/(4π²))⁵ τ Δ³/K²)^(1/(1+α)))`

of the kernel. This is Theorem `thm:AT_Gevrey` of Ge, Molnár and Cirac, arXiv:1508.00570v2,
Supplemental Material, after Nenciu and Hagedorn–Joye.

**Local fix (size of `K` and `c`):** the printed proof uses `Δ ≤ (8π²/3) K` and `2Δ ≤ c K` without
stating them, and the printed bound fails for small `K`. Both conditions hold after enlarging `K`
and `c`, which weakens the Gevrey hypothesis; `Adiabatic.exists_phase_norm_sub_le_max` is the
resulting statement without side conditions. See `docs/paper-gaps/gmc15_gevrey_constants.tex`.

## Main results

* `Adiabatic.exists_phase_norm_sub_le` — the theorem.
* `Adiabatic.exists_phase_norm_sub_le_max` — the form without conditions on `K` and `c`.
* `Adiabatic.exists_phase_norm_sub_le_of_runtime` — the sufficient runtime, Eq. `eq:expErrorT`.
-/

@[expose] public section

open Set MeasureTheory Gevrey
open scoped ContDiff InnerProductSpace

namespace Adiabatic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {g : ℕ → ℝ → E →L[ℂ] E} {p : ℝ → E →L[ℂ] E} {q : ℕ → ℝ → E →L[ℂ] E}
  {φ : ℕ → ℝ → E}

/-! ### The recursion -/

theorem GappedPath.p_ground (h : GappedPath g p q) (hφ : GroundPath g q φ) {s : ℝ} (hs : s ∈ J) :
    p s (φ 0 s) = φ 0 s := by
  have := congrArg (fun T : E →L[ℂ] E ↦ T (φ 0 s)) (h.reduced s hs).q_mul_g
  simp only [mul_apply_eq_comp, hφ.ground s hs, map_zero, sub_apply, one_apply_eq_self] at this
  exact (sub_eq_zero.mp this.symm).symm

theorem GappedPath.inner_ground_q (h : GappedPath g p q) (hφ : GroundPath g q φ) {s : ℝ}
    (hs : s ∈ J) (x : E) : ⟪φ 0 s, q 0 s x⟫_ℂ = 0 := by
  have h2 := congrArg (fun T : E →L[ℂ] E ↦ T (φ 0 s)) (h.reduced s hs).q_mul_p
  simp only [mul_apply_eq_comp, h.p_ground hφ hs, zero_apply] at h2
  have h3 := h.symm_q s hs (φ 0 s) x
  simp only [ContinuousLinearMap.coe_coe, h2, inner_zero_left] at h3
  exact h3.symm

/-- The kernel projection is the rank-one projection onto the ground vector. -/
theorem GappedPath.p_apply (h : GappedPath g p q) (hφ : GroundPath g q φ)
    (hker : ∀ s ∈ J, ∀ x, g 0 s x = 0 → ∃ z : ℂ, x = z • φ 0 s) {s : ℝ} (hs : s ∈ J) {x : E}
    (hx : ⟪φ 0 s, x⟫_ℂ = 0) : p s x = 0 := by
  have h1 : g 0 s (p s x) = 0 := by
    have := congrArg (fun T : E →L[ℂ] E ↦ T x) (h.reduced s hs).g_mul_p
    simpa using this
  obtain ⟨z, hz⟩ := hker s hs _ h1
  have h2 := congrArg (fun T : E →L[ℂ] E ↦ T x) (h.reduced s hs).g_mul_q
  simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self] at h2
  have h3 : ⟪φ 0 s, x - p s x⟫_ℂ = 0 := by
    rw [← h2]
    have := h.symm s hs (φ 0 s) (q 0 s x)
    simp only [ContinuousLinearMap.coe_coe, hφ.ground s hs, inner_zero_left] at this
    exact this.symm
  rw [inner_sub_right, hx, zero_sub, neg_eq_zero, hz, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hφ.norm_eq s hs] at h3
  have : z = 0 := by simpa using h3
  rw [hz, this, zero_smul]

/-- `⟪φ, φ_j'⟫ = 0`: the phases `β_j` are chosen for this. -/
theorem inner_ground_coeff (h : GappedPath g p q) (hφ : GroundPath g q φ)
    (hjet : ∀ j, IsJet J (coeff q φ j)) (j : ℕ) {s : ℝ} (hs : s ∈ J) :
    ⟪φ 0 s, coeff q φ j 1 s⟫_ℂ = 0 := by
  have h0 : ⟪φ 0 s, φ 1 s⟫_ℂ = 0 := by
    rw [hφ.succ 0 s hs]
    simp [transport, h.inner_ground_q hφ hs]
  rcases j with _ | j
  · exact h0
  · set ψ := coeff q φ j
    have hu := isJet_resolventStep h.jet_q (hjet j)
    have h1 : ⟪φ 0 s, resolventStep q ψ 1 s⟫_ℂ + ⟪φ 1 s, resolventStep q ψ 0 s⟫_ℂ = 0 := by
      have hd := HasDerivWithinAt.inner ℂ (hφ.jet 0 s hs) (hu 0 s hs)
      have hz : ∀ t ∈ J, ⟪φ 0 t, resolventStep q ψ 0 t⟫_ℂ = 0 := fun t ht ↦ by
        simp [resolventStep, h.inner_ground_q hφ ht]
      exact (uniqueDiffOn_J s hs).eq_deriv _ hd
        ((hasDerivWithinAt_const s J (0 : ℂ)).congr hz (hz s hs))
    have hn : ⟪φ 0 s, φ 0 s⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hφ.norm_eq s hs]; simp
    rw [coeff_succ]
    have e : step q φ ψ 1 s = phase q φ ψ 0 s • φ 1 s + phase q φ ψ 1 s • φ 0 s +
        Complex.I • resolventStep q ψ 1 s := by
      simp [step, bilin, Finset.sum_range_succ]
    rw [e, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, h0, hn, mul_zero, zero_add, mul_one]
    have e2 : phase q φ ψ 1 s = Complex.I * ⟪φ 1 s, resolventStep q ψ 0 s⟫_ℂ := by
      simp [phase, phaseRate]
    rw [e2, ← mul_add, add_comm, h1, mul_zero]

/-- The coefficients solve the recursion `G φ_{j+1} = i φ_j'`. -/
theorem apply_coeff_succ (h : GappedPath g p q) (hφ : GroundPath g q φ)
    (hker : ∀ s ∈ J, ∀ x, g 0 s x = 0 → ∃ z : ℂ, x = z • φ 0 s)
    (hjet : ∀ j, IsJet J (coeff q φ j)) (j : ℕ) {s : ℝ} (hs : s ∈ J) :
    g 0 s (coeff q φ (j + 1) 0 s) = Complex.I • coeff q φ j 1 s := by
  rw [coeff_succ]
  have h1 := congrArg (fun T : E →L[ℂ] E ↦ T (coeff q φ j 1 s)) (h.reduced s hs).g_mul_q
  simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self,
    h.p_apply hφ hker hs (inner_ground_coeff h hφ hjet j hs), sub_zero] at h1
  simp [step, resolventStep, hφ.ground s hs, h1]

/-! ### Endpoints -/

/-- **Lemma `lem:parallel`** of arXiv:1508.00570v2 (Supplemental Material), for the parallel
transported ground vector: where all derivatives of `G` vanish, so do those of every `φ_j`. -/
theorem coeff_deriv_eq_zero (hφ : GroundPath g q φ) {s : ℝ} (hs : s ∈ J)
    (hg : ∀ k, g (k + 1) s = 0) (j k : ℕ) : coeff q φ j (k + 1) s = 0 := by
  have hφ0 : ∀ k, φ (k + 1) s = 0 := by
    intro k
    rw [hφ.succ k s hs]
    simp [bilin, transport, hg]
  induction j generalizing k with
  | zero => exact hφ0 k
  | succ j ih =>
    rw [coeff_succ]
    have hu : ∀ k, resolventStep q (coeff q φ j) k s = 0 := fun k ↦ by
      simp [resolventStep, bilin, ih]
    have hb : ∀ k, phase q φ (coeff q φ j) (k + 1) s = 0 := fun k ↦ by
      simp [phase, phaseRate, bilin, hφ0]
    simp only [step, hu, map_zero, add_zero, bilin]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    rcases l with _ | l
    · simp [hφ0]
    · simp [hb]

theorem coeff_succ_endpoint (hφ : GroundPath g q φ) {s : ℝ} (hs : s ∈ J)
    (hg : ∀ k, g (k + 1) s = 0) (j : ℕ) :
    coeff q φ (j + 1) 0 s = phase q φ (coeff q φ j) 0 s • φ 0 s := by
  rw [coeff_succ]
  simp [step, resolventStep, coeff_deriv_eq_zero hφ hs hg]

theorem coeff_succ_zero (hφ : GroundPath g q φ) (hg : ∀ k, g (k + 1) 0 = 0) (j : ℕ) :
    coeff q φ (j + 1) 0 0 = 0 := by
  rw [coeff_succ_endpoint hφ ⟨le_rfl, zero_le_one⟩ hg]
  simp [phase]

/-! ### Comparison with the Schrödinger evolution -/

theorem isSymmetric_ofReal_smul {T : E →L[ℂ] E} (hT : (T : E →ₗ[ℂ] E).IsSymmetric) (τ : ℝ) :
    (((τ : ℂ) • T : E →L[ℂ] E) : E →ₗ[ℂ] E).IsSymmetric := by
  intro x y
  have h1 := hT x y
  simp only [ContinuousLinearMap.coe_coe] at h1
  change ⟪(τ : ℂ) • T x, y⟫_ℂ = ⟪x, (τ : ℂ) • T y⟫_ℂ
  rw [inner_smul_left, inner_smul_right, h1, Complex.conj_ofReal]

theorem exists_phase_norm_sub_le_of_bound (h : GappedPath g p q) (hφ : GroundPath g q φ)
    (hker : ∀ s ∈ J, ∀ x, g 0 s x = 0 → ∃ z : ℂ, x = z • φ 0 s)
    (hjet : ∀ j, IsJet J (coeff q φ j)) (hg0 : ∀ k, g (k + 1) 0 = 0) (hg1 : ∀ k, g (k + 1) 1 = 0)
    {τ : ℝ} (hτ : 0 < τ) {ψ : ℝ → E} (hψ0 : ψ 0 = φ 0 0)
    (hψ : ∀ s ∈ J, HasDerivWithinAt ψ (-Complex.I • (τ : ℂ) • g 0 s (ψ s)) J s) (n : ℕ) {B : ℝ}
    (hB : ∀ s ∈ J, ‖coeff q φ n 1 s‖ ≤ B) :
    ∃ θ : ℝ, ‖ψ 1 - Complex.exp (θ * Complex.I) • φ 0 1‖ ≤ 2 * (τ⁻¹ ^ n * B) := by
  have hτ' : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have h01 : (0 : ℝ) ∈ J := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ J := ⟨zero_le_one, le_rfl⟩
  let χ : ℝ → E := fun s ↦ ∑ j ∈ Finset.range (n + 1), (τ : ℂ)⁻¹ ^ j • coeff q φ j 0 s
  have hχ : ∀ s ∈ J, HasDerivWithinAt χ
      (∑ j ∈ Finset.range (n + 1), (τ : ℂ)⁻¹ ^ j • coeff q φ j 1 s) J s := fun s hs ↦
    HasDerivWithinAt.fun_sum fun j _ ↦ (hjet j 0 s hs).const_smul _
  -- the defect of the truncated expansion
  have hdef : ∀ s ∈ J, ∑ j ∈ Finset.range (n + 1), (τ : ℂ)⁻¹ ^ j • coeff q φ j 1 s =
      -Complex.I • (τ : ℂ) • g 0 s (χ s) + (τ : ℂ)⁻¹ ^ n • coeff q φ n 1 s := by
    intro s hs
    have e : (τ : ℂ) • g 0 s (χ s) =
        Complex.I • ∑ j ∈ Finset.range n, (τ : ℂ)⁻¹ ^ j • coeff q φ j 1 s := by
      simp only [χ, map_sum, map_smul]
      rw [Finset.sum_range_succ', coeff_zero, hφ.ground s hs, smul_zero, add_zero,
        Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [apply_coeff_succ h hφ hker hjet j hs, smul_smul, smul_smul, smul_smul, pow_succ]
      congr 1
      field_simp
    rw [e, Finset.sum_range_succ, smul_smul]
    simp
  have hχ0 : χ 0 = φ 0 0 := by
    simp only [χ]
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun j _ ↦ by
      rw [coeff_succ_zero hφ hg0, smul_zero]]
    simp [coeff_zero]
  have hest : ‖ψ 1 - χ 1‖ ≤ τ⁻¹ ^ n * B := by
    have := LinearEvolution.norm_le_of_forced (b := 1) (B := τ⁻¹ ^ n * B)
      (h := fun s ↦ (τ : ℂ) • g 0 s) (x := fun s ↦ ψ s - χ s)
      (r := fun s ↦ -((τ : ℂ)⁻¹ ^ n • coeff q φ n 1 s))
      (fun s hs ↦ isSymmetric_ofReal_smul (h.symm s hs) τ)
      (fun s hs ↦ by
        refine ((hψ s hs).fun_sub (hχ s hs)).congr_deriv ?_
        rw [hdef s hs]
        simp only [smul_apply, map_sub, smul_sub]
        abel)
      (fun s hs ↦ by
        rw [norm_neg, norm_smul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hτ.le]
        gcongr
        exact hB s hs) h11
    simpa [hψ0, hχ0] using this
  -- at the end of the path the expansion is a multiple of the ground vector
  obtain ⟨z, hz⟩ : ∃ z : ℂ, χ 1 = z • φ 0 1 := by
    refine ⟨∑ j ∈ Finset.range n, (τ : ℂ)⁻¹ ^ (j + 1) * phase q φ (coeff q φ j) 0 1 + 1, ?_⟩
    simp only [χ]
    rw [Finset.sum_range_succ', add_smul, Finset.sum_smul]
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [coeff_succ_endpoint hφ h11 hg1, smul_smul]]
    simp [coeff_zero]
  have hψ1 : ‖ψ 1‖ = 1 := by
    have := LinearEvolution.norm_eq_of_selfAdjoint (b := 1) (h := fun s ↦ (τ : ℂ) • g 0 s) (x := ψ)
      (fun s hs ↦ isSymmetric_ofReal_smul (h.symm s hs) τ)
      (fun s hs ↦ by simpa using hψ s hs) h11
    rw [this, hψ0, hφ.norm_eq 0 h01]
  refine ⟨Complex.arg z, ?_⟩
  have h2 : ‖χ 1 - Complex.exp (Complex.arg z * Complex.I) • φ 0 1‖ = |‖χ 1‖ - 1| := by
    have h3 : χ 1 - Complex.exp (Complex.arg z * Complex.I) • φ 0 1 =
        (((‖z‖ - 1 : ℝ) : ℂ) * Complex.exp (Complex.arg z * Complex.I)) • φ 0 1 := by
      rw [hz, ← sub_smul]
      congr 1
      have h5 := Complex.norm_mul_exp_arg_mul_I z
      push_cast
      rw [sub_mul, h5, one_mul]
    rw [h3, norm_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, hφ.norm_eq 1 h11, mul_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs, hz, norm_smul, hφ.norm_eq 1 h11, mul_one]
  have h4 : |‖χ 1‖ - 1| ≤ ‖ψ 1 - χ 1‖ := by
    have h5 := abs_norm_sub_norm_le (χ 1) (ψ 1)
    rwa [hψ1, norm_sub_rev] at h5
  calc _ ≤ ‖ψ 1 - χ 1‖ + ‖χ 1 - Complex.exp (Complex.arg z * Complex.I) • φ 0 1‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ τ⁻¹ ^ n * B + τ⁻¹ ^ n * B := by rw [h2]; exact add_le_add hest (h4.trans hest)
    _ = _ := by ring

/-! ### Choice of the order -/

private theorem factorial_succ_le_pow {n : ℕ} (hn : 3 ≤ n) : (n + 1).factorial ≤ n ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h1 : 2 * n ^ n ≤ (n + 1) ^ n := by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have h2 := one_add_mul_le_pow (a := 1 / (n : ℝ))
        (by have : (0 : ℝ) < 1 / n := by positivity
            linarith) n
      rw [mul_one_div_cancel hn0.ne'] at h2
      have h3 : (2 : ℝ) * (n : ℝ) ^ n ≤ ((n : ℝ) + 1) ^ n := by
        calc (2 : ℝ) * (n : ℝ) ^ n ≤ (1 + 1 / (n : ℝ)) ^ n * (n : ℝ) ^ n := by gcongr; linarith
          _ = _ := by rw [← mul_pow]; congr 1; field_simp
      exact_mod_cast h3
    calc (n + 1 + 1).factorial = (n + 2) * (n + 1).factorial := Nat.factorial_succ _
      _ ≤ (n + 2) * n ^ n := by gcongr
      _ ≤ (n + 1) * (2 * n ^ n) := by nlinarith [Nat.zero_le (n ^ n)]
      _ ≤ (n + 1) * (n + 1) ^ n := by gcongr
      _ = _ := by ring

/-- The choice of the order of the expansion. The value `⌊y⌋` of the source is replaced by `0` for
`y < 2`; then the estimate holds for every `α ≥ 0`. -/
theorem exists_order {α x : ℝ} (hα : 0 ≤ α) (hx : 0 < x) :
    ∃ n : ℕ, ((Real.exp 1 * x)⁻¹) ^ n * weight α (n + 1) ≤
      Real.exp 1 * Real.exp (-x ^ (1 / (1 + α))) := by
  have ha : 0 < 1 + α := by linarith
  set y := x ^ (1 / (1 + α)) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hx _
  have hxy : x = y ^ (1 + α) := by
    rw [hy, ← Real.rpow_mul hx.le, one_div, inv_mul_cancel₀ ha.ne', Real.rpow_one]
  have he := Real.exp_one_lt_d9
  have he' := Real.exp_one_gt_d9
  -- the left side when `(n + 1).factorial ≤ y ^ n`
  have key : ∀ n : ℕ, ((n + 1).factorial : ℝ) ≤ y ^ n →
      ((Real.exp 1 * x)⁻¹) ^ n * weight α (n + 1) ≤ Real.exp (-n) / ((n : ℝ) + 2) ^ 2 := by
    intro n hn
    have h1 : ((n + 1).factorial : ℝ) ^ (1 + α) ≤ x ^ n := by
      calc ((n + 1).factorial : ℝ) ^ (1 + α) ≤ (y ^ n) ^ (1 + α) := by gcongr
        _ = x ^ n := by
          rw [hxy, ← Real.rpow_natCast y n, ← Real.rpow_mul hy0.le, mul_comm, Real.rpow_mul hy0.le,
            Real.rpow_natCast]
    have h2 : Real.exp (-n) = (Real.exp 1 ^ n)⁻¹ := by
      rw [Real.exp_neg, ← Real.exp_natCast_mul, mul_one]
    rw [h2, weight, mul_inv, mul_pow, inv_pow, inv_pow]
    push_cast
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring, mul_div_assoc', mul_assoc]
    gcongr
    calc (Real.exp 1 ^ n)⁻¹ * ((x ^ n)⁻¹ * ((n + 1).factorial : ℝ) ^ (1 + α)) ≤
          (Real.exp 1 ^ n)⁻¹ * ((x ^ n)⁻¹ * x ^ n) := by gcongr
      _ = _ := by rw [inv_mul_cancel₀ (by positivity), mul_one]
  rw [← Real.exp_add]
  rcases lt_or_ge y 2 with h2 | h2
  · refine ⟨0, ?_⟩
    rw [pow_zero, one_mul, zero_add, weight_one]
    calc (1 : ℝ) / 4 ≤ Real.exp (-1) := by
          rw [Real.exp_neg, one_div]; gcongr; linarith
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · rcases lt_or_ge y 3 with h3 | h3
    · refine ⟨1, (key 1 (by simpa using h2)).trans ?_⟩
      calc Real.exp (-(1 : ℕ)) / (((1 : ℕ) : ℝ) + 2) ^ 2 = Real.exp (-1) / 9 := by norm_num
        _ ≤ Real.exp (-2) := by
          rw [div_le_iff₀ (by norm_num), show (-1 : ℝ) = -2 + 1 by norm_num, Real.exp_add]
          gcongr; linarith
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    · have hn3 : 3 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast h3)
      have hfl : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0.le
      refine ⟨⌊y⌋₊, (key _ ?_).trans ?_⟩
      · calc ((⌊y⌋₊ + 1).factorial : ℝ) ≤ (⌊y⌋₊ : ℝ) ^ ⌊y⌋₊ := by
              exact_mod_cast factorial_succ_le_pow hn3
          _ ≤ _ := by gcongr
      · calc Real.exp (-⌊y⌋₊) / ((⌊y⌋₊ : ℝ) + 2) ^ 2 ≤ Real.exp (-⌊y⌋₊) := by
              refine div_le_self (Real.exp_pos _).le ?_
              nlinarith [Nat.cast_nonneg (α := ℝ) ⌊y⌋₊]
          _ ≤ _ := Real.exp_le_exp.mpr (by linarith [Nat.lt_floor_add_one y])

/-! ### The reduced resolvent of a gapped self-adjoint operator -/

section Resolvent

/-- The rank-one projection onto the line of `v`. -/
noncomputable def lineProj (v : E) : E →L[ℂ] E := (innerSL ℂ v).smulRight v

@[simp] theorem lineProj_apply (v x : E) : lineProj v x = ⟪v, x⟫_ℂ • v := by
  simp [lineProj]

private theorem norm_sq_line_add {v y : E} (hv : ‖v‖ = 1) (hy : ⟪v, y⟫_ℂ = 0) (b : ℂ) :
    ‖b • v + y‖ ^ 2 = ‖b‖ ^ 2 + ‖y‖ ^ 2 := by
  have h : ⟪b • v, y⟫_ℂ = 0 := by rw [inner_smul_left, hy, mul_zero]
  have := norm_add_pow_two (𝕜 := ℂ) (b • v) y
  rw [h] at this
  simpa [norm_smul, hv] using this

variable [FiniteDimensional ℂ E]

/-- An operator on a finite-dimensional space bounded below by `m > 0` has an inverse of norm at
most `1 / m`. -/
theorem exists_inverse_of_bounded_below {T : E →L[ℂ] E} {m : ℝ} (hm : 0 < m)
    (h : ∀ x, m * ‖x‖ ≤ ‖T x‖) : ∃ r : E →L[ℂ] E, T * r = 1 ∧ r * T = 1 ∧ ‖r‖ ≤ 1 / m := by
  have hinj : Function.Injective (T : E →ₗ[ℂ] E) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 := h x
    rw [show T x = 0 from hx, norm_zero] at h1
    exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg x])
  let e := (LinearEquiv.ofInjectiveEndo (T : E →ₗ[ℂ] E) hinj).toContinuousLinearEquiv
  have he (x : E) : T (e.symm x) = x := e.apply_symm_apply x
  refine ⟨e.symm, ContinuousLinearMap.ext he, ContinuousLinearMap.ext fun x ↦ e.symm_apply_apply x,
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_⟩
  have h1 := h (e.symm x)
  rw [he] at h1
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hm, mul_comm]
  exact h1

theorem exists_reducedResolvent {T : E →L[ℂ] E} (hT : (T : E →ₗ[ℂ] E).IsSymmetric) {v : E}
    (hv : ‖v‖ = 1) (hTv : T v = 0) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x, ⟪v, x⟫_ℂ = 0 → Δ * ‖x‖ ≤ ‖T x‖) :
    ∃ q : E →L[ℂ] E, IsReducedResolvent T (lineProj v) q ∧ (q : E →ₗ[ℂ] E).IsSymmetric ∧
      ‖q‖ ≤ 1 / Δ ∧ ∀ z ∈ Metric.sphere (0 : ℂ) (Δ / 2), ∃ r : E →L[ℂ] E,
        (T - z • 1) * r = 1 ∧ r * (T - z • 1) = 1 ∧ ‖r‖ ≤ 2 / Δ := by
  set P := lineProj v with hP
  have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
  have hvT (x : E) : ⟪v, T x⟫_ℂ = 0 := by
    have := hT v x
    simp only [ContinuousLinearMap.coe_coe, hTv, inner_zero_left] at this
    exact this.symm
  have hsplit (x : E) : x = ⟪v, x⟫_ℂ • v + (x - ⟪v, x⟫_ℂ • v) := by abel
  have hperp (x : E) : ⟪v, x - ⟪v, x⟫_ℂ • v⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, hvv, mul_one, sub_self]
  have hTP : T * P = 0 := by ext x; simp [hP, hTv]
  have hPT : P * T = 0 := by ext x; simp [hP, hvT]
  have hPP : P * P = P := by ext x; simp [hP, hv]
  -- lower bound for `T + b P` with `b` a number at distance from zero
  have hlow : ∀ (z b : ℂ) (m : ℝ), 0 ≤ m → m ≤ ‖b‖ → m + ‖z‖ ≤ Δ → ∀ x,
      m * ‖x‖ ≤ ‖T x - z • (x - ⟪v, x⟫_ℂ • v) + (b * ⟪v, x⟫_ℂ) • v‖ := by
    intro z b m hm hb hz x
    set a := ⟪v, x⟫_ℂ
    set y := x - a • v
    have hy : ⟪v, y⟫_ℂ = 0 := hperp x
    have hTy : T x = T y := by simp [y, hTv]
    have h1 : m * ‖y‖ ≤ ‖T y - z • y‖ := by
      have h2 := norm_sub_norm_le (T y) (z • y)
      rw [norm_smul] at h2
      have h3 := hgap y hy
      nlinarith [norm_nonneg y]
    have h2 : ⟪v, T y - z • y⟫_ℂ = 0 := by
      rw [inner_sub_right, hvT, inner_smul_right, hy, mul_zero, sub_zero]
    have h3 := norm_sq_line_add hv h2 (b * a)
    have h4 := norm_sq_line_add hv hy a
    rw [← hsplit x] at h4
    rw [hTy, add_comm]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [h3, mul_pow, h4, norm_mul]
    have h5 : (m * ‖a‖) ^ 2 ≤ (‖b‖ * ‖a‖) ^ 2 := by gcongr
    have h6 : (m * ‖y‖) ^ 2 ≤ ‖T y - z • y‖ ^ 2 := by gcongr
    linarith
  have hsymP : (P : E →ₗ[ℂ] E).IsSymmetric := by
    intro x y
    simp only [ContinuousLinearMap.coe_coe, hP, lineProj_apply, inner_smul_left, inner_smul_right,
      inner_conj_symm]
    ring
  obtain ⟨r, hr1, hr2, hr3⟩ := exists_inverse_of_bounded_below (T := T + (Δ : ℂ) • P) hΔ fun x ↦ by
    have := hlow 0 Δ Δ hΔ.le (by simp [abs_of_pos hΔ]) (by simp) x
    simpa only [zero_smul, sub_zero, add_apply, smul_apply, hP, lineProj_apply, smul_smul]
      using this
  have hPr : P * r = (Δ : ℂ)⁻¹ • P := by
    have h1 : P * (T + (Δ : ℂ) • P) = (Δ : ℂ) • P := by
      rw [mul_add, hPT, zero_add, mul_smul_comm, hPP]
    have h2 : P = (Δ : ℂ) • (P * r) := by
      rw [← smul_mul_assoc, ← h1, mul_assoc, hr1, mul_one]
    conv_rhs => rw [h2]
    rw [ smul_smul, inv_mul_cancel₀ (by exact_mod_cast hΔ.ne'), one_smul]
  have hrP : r * P = (Δ : ℂ)⁻¹ • P := by
    have h1 : (T + (Δ : ℂ) • P) * P = (Δ : ℂ) • P := by
      rw [add_mul, hTP, zero_add, smul_mul_assoc, hPP]
    have h2 : P = (Δ : ℂ) • (r * P) := by
      rw [← mul_smul_comm, ← h1, ← mul_assoc, hr2, one_mul]
    conv_rhs => rw [h2]
    rw [ smul_smul, inv_mul_cancel₀ (by exact_mod_cast hΔ.ne'), one_smul]
  have hΔP : (Δ : ℂ) • (P * r) = P := by
    rw [hPr, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hΔ.ne'), one_smul]
  have hTr : T * r = 1 - P := by
    rw [add_mul, smul_mul_assoc, hΔP] at hr1
    exact eq_sub_of_add_eq hr1
  have hrT : r * T = 1 - P := by
    rw [mul_add, mul_smul_comm, hrP, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hΔ.ne'),
      one_smul] at hr2
    exact eq_sub_of_add_eq hr2
  have hPP' : (1 - P) * (1 - P) = 1 - P := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hPP, sub_self, sub_zero]
  have hred : IsReducedResolvent T P (r * (1 - P)) := by
    refine ⟨hTP, by rw [← mul_assoc, hTr, hPP'], ?_, ?_, ?_⟩
    · rw [mul_assoc, sub_mul, one_mul, hPT, sub_zero, hrT]
    · rw [← mul_assoc, hPr, smul_mul_assoc, mul_sub, mul_one, hPP, sub_self, smul_zero]
    · rw [mul_assoc, sub_mul, one_mul, hPP, sub_self, mul_zero]
  refine ⟨r * (1 - P), hred, ?_, ?_, ?_⟩
  · set q := r * (1 - P)
    intro x y
    simp only [ContinuousLinearMap.coe_coe]
    have e1 (x : E) : x = T (q x) + P x := by
      have := congrArg (fun S : E →L[ℂ] E ↦ S x) hred.g_mul_q
      simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self] at this
      rw [this]; abel
    have e2 (x : E) : P (q x) = 0 := by
      have := congrArg (fun S : E →L[ℂ] E ↦ S x) hred.p_mul_q
      simpa only [mul_apply_eq_comp, zero_apply] using this
    have h1 : ⟪q x, P y⟫_ℂ = 0 := by
      have := hsymP (q x) y
      simp only [ContinuousLinearMap.coe_coe, e2, inner_zero_left] at this
      exact this.symm
    have h2 : ⟪P x, q y⟫_ℂ = 0 := by
      have := hsymP x (q y)
      simpa only [ContinuousLinearMap.coe_coe, e2, inner_zero_right] using this
    have h3 := hT (q x) (q y)
    simp only [ContinuousLinearMap.coe_coe] at h3
    calc ⟪q x, y⟫_ℂ = ⟪q x, T (q y) + P y⟫_ℂ := by rw [← e1 y]
      _ = ⟪T (q x) + P x, q y⟫_ℂ := by rw [inner_add_right, inner_add_left, h1, h2, h3]
      _ = ⟪x, q y⟫_ℂ := by rw [← e1 x]
  · have h1 : ‖(1 - P : E →L[ℂ] E)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      have h4 := norm_sq_line_add hv (hperp x) ⟪v, x⟫_ℂ
      rw [← hsplit x] at h4
      rw [one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [h4]
      simp [hP]
    calc _ ≤ ‖r‖ * ‖(1 - P : E →L[ℂ] E)‖ := norm_mul_le _ _
      _ ≤ 1 / Δ * 1 := by gcongr
      _ = _ := mul_one _
  · intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    obtain ⟨r', h1, h2, h3⟩ := exists_inverse_of_bounded_below (T := T - z • 1)
      (m := Δ / 2) (by positivity) fun x ↦ by
        have := hlow z (-z) (Δ / 2) (by positivity) (by rw [norm_neg, hz]) (by rw [hz]; linarith) x
        convert this using 2
        simp only [sub_apply, smul_apply, one_apply_eq_self, smul_sub, smul_smul, neg_mul, neg_smul]
        abel
    exact ⟨r', h1, h2, h3.trans_eq (by rw [one_div_div])⟩

end Resolvent

/-! ### The theorem -/

section Main

/-- The hypotheses of Theorem `thm:AT_Gevrey` of arXiv:1508.00570v2: `G` is a smooth path of
self-adjoint operators on `[0, 1]`, its kernel is a line with `‖G(s) x‖ ≥ Δ ‖x‖` on the orthogonal
complement, all derivatives vanish at both ends, and
`‖G⁽ᵏ⁾(s)‖ ≤ K cᵏ (k!)^(1+α) / (k+1)²` for `k ≥ 1`. -/
structure IsGappedGevreyPath (α K c Δ : ℝ) (G : ℝ → E →L[ℂ] E) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ G J
  symm : ∀ s ∈ J, (G s : E →ₗ[ℂ] E).IsSymmetric
  α_nonneg : 0 ≤ α
  c_nonneg : 0 ≤ c
  Δ_pos : 0 < Δ
  gap : ∀ s ∈ J, ∃ v : E, ‖v‖ = 1 ∧ G s v = 0 ∧ ∀ x, ⟪v, x⟫_ℂ = 0 → Δ * ‖x‖ ≤ ‖G s x‖
  deriv_zero : ∀ k, 1 ≤ k → iteratedDerivWithin k G J 0 = 0
  deriv_one : ∀ k, 1 ≤ k → iteratedDerivWithin k G J 1 = 0
  bound : ∀ k, 1 ≤ k → ∀ s ∈ J, ‖iteratedDerivWithin k G J s‖ ≤
    K * c ^ k * ((k.factorial : ℝ) ^ (1 + α) / ((k : ℝ) + 1) ^ 2)

variable [FiniteDimensional ℂ E]

/-- **The adiabatic theorem with almost exponential error decay**, Theorem `thm:AT_Gevrey` of
arXiv:1508.00570v2 (Supplemental Material), for constants with `Δ ≤ (8π²/3) K` and `2Δ ≤ c K`. The
kernel of `G(s)` is the line of a unit vector, and `G(s)` is bounded below by `Δ` on its orthogonal
complement; positivity of `G(s)` is not needed. -/
theorem exists_phase_norm_sub_le {G : ℝ → E →L[ℂ] E} {α K c Δ τ : ℝ}
    (hpG : IsGappedGevreyPath α K c Δ G) (hK : 0 ≤ K) (hτ : 0 < τ)
    (hΔK : Δ ≤ 8 * Real.pi ^ 2 / 3 * K) (hΔcK : 2 * Δ ≤ c * K) {φ₀ φ₁ : E}
    (hφ₀ : G 0 φ₀ = 0) (hφ₀n : ‖φ₀‖ = 1) (hφ₁ : G 1 φ₁ = 0) (hφ₁n : ‖φ₁‖ = 1) {ψ : ℝ → E}
    (hψ0 : ψ 0 = φ₀)
    (hψ : ∀ s ∈ J, HasDerivWithinAt ψ (-Complex.I • (τ : ℂ) • G s (ψ s)) J s) :
    ∃ θ : ℝ, ‖ψ 1 - Complex.exp (θ * Complex.I) • φ₁‖ ≤
      8 * c * Real.exp 1 * (K / Δ) * (4 * Real.pi ^ 2 / 3) ^ 3 *
        Real.exp (-(1 / (4 * Real.exp 1 * c ^ 2) * (3 / (4 * Real.pi ^ 2)) ^ 5 *
          (τ * (Δ ^ 3 / K ^ 2))) ^ (1 / (1 + α))) := by
  obtain ⟨hG, hsymm, hα, hc, hΔ, hgap, hG0, hG1, hGev⟩ := hpG
  have h01 : (0 : ℝ) ∈ J := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ J := ⟨zero_le_one, le_rfl⟩
  choose! v hv1 hv2 hv3 using hgap
  have hex : ∀ s ∈ J, _ := fun s hs ↦
    exists_reducedResolvent (hsymm s hs) (hv1 s hs) (hv2 s hs) hΔ (hv3 s hs)
  choose! q0 hq1 hq2 hq3 hq4 using hex
  obtain ⟨g, hg, hgG, hgz⟩ : ∃ g : ℕ → ℝ → E →L[ℂ] E, IsJet J g ∧ g 0 = G ∧
      ∀ k, g k = iteratedDerivWithin k G J :=
    ⟨fun k ↦ iteratedDerivWithin k G J, isJet_iteratedDerivWithin uniqueDiffOn_J hG, by simp,
      fun _ ↦ rfl⟩
  have hbound : ∀ k, ∀ s ∈ J, ‖g (k + 1) s‖ ≤ K * c ^ (k + 1) * weight α (k + 1) := by
    intro k s hs
    rw [hgz]
    exact hGev (k + 1) (by omega) s hs
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hΔK' : Δ ≤ 2 * sumConst * K := hΔK.trans_eq (by unfold sumConst; ring)
  obtain ⟨q, hqj, hq0, hqb⟩ := exists_isJet_reducedResolvent hα uniqueDiffOn_J hg
    (p := fun s ↦ lineProj (v s)) (q := q0) hΔ hK hc (fun s hs ↦ by rw [hgG]; exact hq1 s hs) hq3
    (fun s hs ↦ by rw [hgG]; exact hq4 s hs) hbound hΔK'
  have hpath : GevreyPath α K c Δ g (fun s ↦ lineProj (v s)) q :=
    { jet := hg
      jet_q := hqj
      symm := fun s hs ↦ by rw [hgG]; exact hsymm s hs
      symm_q := fun s hs ↦ by rw [hq0 hs]; exact hq2 s hs
      reduced := fun s hs ↦ by rw [hq0 hs, hgG]; exact hq1 s hs
      α_nonneg := hα
      K_nonneg := hK
      c_nonneg := hc
      Δ_pos := hΔ
      gap_le_K := hΔK'
      gap_le := hΔcK
      bound := hbound
      bound_q := hqb }
  -- the kernel is a line
  have hline : ∀ s ∈ J, ∀ x y : E, G s x = 0 → ‖x‖ = 1 → G s y = 0 → ∃ z : ℂ, y = z • x := by
    intro s hs x y hx hxn hy
    have hz : ∀ w, G s w = 0 → w = ⟪v s, w⟫_ℂ • v s := by
      intro w hw
      have h1 : ⟪v s, w - ⟪v s, w⟫_ℂ • v s⟫_ℂ = 0 := by
        rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hv1 s hs]; simp
      have h2 := hv3 s hs _ h1
      rw [map_sub, map_smul, hw, hv2 s hs, smul_zero, sub_zero, norm_zero] at h2
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (w - ⟪v s, w⟫_ℂ • v s)]))
    have hx0 : ⟪v s, x⟫_ℂ ≠ 0 := by
      intro h0
      have := hz x hx
      rw [h0, zero_smul] at this
      rw [this, norm_zero] at hxn
      exact zero_ne_one hxn
    refine ⟨⟪v s, y⟫_ℂ * (⟪v s, x⟫_ℂ)⁻¹, ?_⟩
    conv_rhs => rw [hz x hx]
    rw [smul_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, hv1 s hs]
    simp only [Complex.coe_algebraMap, Complex.ofReal_one, one_pow, mul_one,
      inv_mul_cancel_right₀ hx0]
    exact hz y hy
  obtain ⟨φ, hφ, hφ00⟩ := hpath.toGappedPath.exists_groundPath (φ₀ := φ₀)
    (by rw [hgG]; exact hφ₀) hφ₀n
  have hKp := hpath.K_pos
  have hcp := hpath.c_pos
  have hA3 := hpath.constA₃_pos
  have hA2 := hpath.constA₂_pos
  have hS := sumConst_pos
  set x := 1 / (4 * Real.exp 1 * c ^ 2) * (3 / (4 * Real.pi ^ 2)) ^ 5 * (τ * (Δ ^ 3 / K ^ 2))
    with hx
  have hx0 : 0 < x := by positivity
  have hpi := Real.pi_pos
  have hxA : τ⁻¹ * constA₂ K c Δ = (Real.exp 1 * x)⁻¹ := by
    rw [hx]; unfold constA₂ sumConst
    field_simp
  obtain ⟨n, hn⟩ := exists_order hα hx0
  obtain ⟨θ, hθ⟩ := exists_phase_norm_sub_le_of_bound hpath.toGappedPath hφ
    (fun s hs y hy ↦ hline s hs (φ 0 s) y (by rw [← hgG]; exact hφ.ground s hs)
      (hφ.norm_eq s hs) (by rw [← hgG]; exact hy))
    (fun j ↦ (bound_coeff hpath hφ j).1)
    (fun k ↦ by rw [hgz]; exact hG0 _ (by omega)) (fun k ↦ by rw [hgz]; exact hG1 _ (by omega)) hτ
    (ψ := ψ) (by rw [hψ0, hφ00]) (by rw [hgG]; exact hψ) n
    (fun s hs ↦ (bound_coeff hpath hφ n).2 1 s hs)
  -- replace the transported vector by the given one
  obtain ⟨z, hz⟩ := hline 1 h11 φ₁ (φ 0 1) hφ₁ hφ₁n (by rw [← hgG]; exact hφ.ground 1 h11)
  have hz1 : ‖z‖ = 1 := by
    have := hφ.norm_eq 1 h11
    rwa [hz, norm_smul, hφ₁n, mul_one] at this
  refine ⟨θ + Complex.arg z, ?_⟩
  have hzexp : Complex.exp (Complex.arg z * Complex.I) = z := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz1, Complex.ofReal_one, one_mul] at this
  have hphase : Complex.exp (((θ + Complex.arg z : ℝ) : ℂ) * Complex.I) • φ₁ =
      Complex.exp (θ * Complex.I) • φ 0 1 := by
    rw [hz, smul_smul, Complex.ofReal_add, add_mul, Complex.exp_add, hzexp]
  rw [hphase]
  refine hθ.trans ?_
  calc 2 * (τ⁻¹ ^ n * (constA₁ * constA₂ K c Δ ^ n * constA₃ K c Δ ^ 1 * weight α (1 + n))) =
        2 * constA₁ * constA₃ K c Δ * ((τ⁻¹ * constA₂ K c Δ) ^ n * weight α (n + 1)) := by
        rw [mul_pow, pow_one, add_comm 1 n]; ring
    _ ≤ 2 * constA₁ * constA₃ K c Δ * (Real.exp 1 * Real.exp (-x ^ (1 / (1 + α)))) := by
        rw [hxA]
        have : 0 ≤ constA₁ := by unfold constA₁; positivity
        gcongr
    _ = _ := by unfold constA₁ constA₃ sumConst; ring

/-- The adiabatic theorem without conditions on `K` and `c`: the constants are replaced by
`K' = max K Δ` and `c' = max c 2`. -/
theorem exists_phase_norm_sub_le_max {G : ℝ → E →L[ℂ] E} {α K c Δ τ : ℝ}
    (hpG : IsGappedGevreyPath α K c Δ G) (hτ : 0 < τ) {φ₀ φ₁ : E}
    (hφ₀ : G 0 φ₀ = 0) (hφ₀n : ‖φ₀‖ = 1) (hφ₁ : G 1 φ₁ = 0) (hφ₁n : ‖φ₁‖ = 1) {ψ : ℝ → E}
    (hψ0 : ψ 0 = φ₀)
    (hψ : ∀ s ∈ J, HasDerivWithinAt ψ (-Complex.I • (τ : ℂ) • G s (ψ s)) J s) :
    ∃ θ : ℝ, ‖ψ 1 - Complex.exp (θ * Complex.I) • φ₁‖ ≤
      8 * max c 2 * Real.exp 1 * (max K Δ / Δ) * (4 * Real.pi ^ 2 / 3) ^ 3 *
        Real.exp (-(1 / (4 * Real.exp 1 * max c 2 ^ 2) * (3 / (4 * Real.pi ^ 2)) ^ 5 *
          (τ * (Δ ^ 3 / max K Δ ^ 2))) ^ (1 / (1 + α))) := by
  obtain ⟨hG, hsymm, hα, hc, hΔ, hgap, hG0, hG1, hGev⟩ := hpG
  have hK' : 0 < max K Δ := lt_max_of_lt_right hΔ
  refine exists_phase_norm_sub_le ⟨hG, hsymm, hα, by positivity, hΔ, hgap, hG0, hG1,
    fun k hk s hs ↦ (hGev k hk s hs).trans ?_⟩ hK'.le hτ ?_ ?_ hφ₀ hφ₀n hφ₁ hφ₁n hψ0 hψ
  · gcongr
    · exact le_max_left _ _
    · exact le_max_left _ _
  · have h1 : (1 : ℝ) ≤ 8 * Real.pi ^ 2 / 3 := by nlinarith [Real.pi_gt_three]
    calc Δ ≤ max K Δ := le_max_right _ _
      _ = 1 * max K Δ := (one_mul _).symm
      _ ≤ _ := by gcongr
  · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) hΔ.le (by positivity)

/-- The runtime of Eq. (11) of arXiv:1508.00570v2 suffices for a given error `ε ≤ A`: if
`τ B ≥ log^{1+α} (A / ε)`, then `A exp (-(B τ)^{1/(1+α)}) ≤ ε`. -/
theorem mul_exp_neg_rpow_le_of_log_rpow_le {A x ε α : ℝ} (hα : 0 ≤ α) (hε : 0 < ε) (hεA : ε ≤ A)
    (hx : Real.log (A / ε) ^ (1 + α) ≤ x) : A * Real.exp (-x ^ (1 / (1 + α))) ≤ ε := by
  have hA : 0 < A := hε.trans_le hεA
  have hlog : 0 ≤ Real.log (A / ε) := Real.log_nonneg ((one_le_div hε).mpr hεA)
  have h1 : Real.log (A / ε) ≤ x ^ (1 / (1 + α)) := by
    calc Real.log (A / ε) = (Real.log (A / ε) ^ (1 + α)) ^ (1 / (1 + α)) := by
          rw [← Real.rpow_mul hlog, mul_one_div_cancel (by positivity), Real.rpow_one]
      _ ≤ _ := by gcongr
  calc A * Real.exp (-x ^ (1 / (1 + α))) ≤ A * Real.exp (-Real.log (A / ε)) := by gcongr
    _ = ε := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp

/-- **The sufficient runtime**, Eq. (11) (`eq:expErrorT`) of arXiv:1508.00570v2, with explicit
constants: `τ = O(log^{1+α}(K/(εΔ)) K²/Δ³)` gives error at most `ε`. -/
theorem exists_phase_norm_sub_le_of_runtime {G : ℝ → E →L[ℂ] E} {α K c Δ τ ε : ℝ}
    (hpG : IsGappedGevreyPath α K c Δ G) (hε : 0 < ε) (hε1 : ε ≤ 1) (hτ0 : 0 < τ)
    (hτ : 4 * Real.exp 1 * max c 2 ^ 2 * (4 * Real.pi ^ 2 / 3) ^ 5 * (max K Δ ^ 2 / Δ ^ 3) *
      Real.log (8 * max c 2 * Real.exp 1 * (max K Δ / Δ) * (4 * Real.pi ^ 2 / 3) ^ 3 / ε) ^
        (1 + α) ≤ τ) {φ₀ φ₁ : E}
    (hφ₀ : G 0 φ₀ = 0) (hφ₀n : ‖φ₀‖ = 1) (hφ₁ : G 1 φ₁ = 0) (hφ₁n : ‖φ₁‖ = 1) {ψ : ℝ → E}
    (hψ0 : ψ 0 = φ₀)
    (hψ : ∀ s ∈ J, HasDerivWithinAt ψ (-Complex.I • (τ : ℂ) • G s (ψ s)) J s) :
    ∃ θ : ℝ, ‖ψ 1 - Complex.exp (θ * Complex.I) • φ₁‖ ≤ ε := by
  obtain ⟨θ, hθ⟩ := exists_phase_norm_sub_le_max hpG hτ0 hφ₀ hφ₀n hφ₁ hφ₁n hψ0 hψ
  have hΔ := hpG.Δ_pos
  have hK' : 0 < max K Δ := lt_max_of_lt_right hΔ
  have hc' : 0 < max c 2 := lt_max_of_lt_right two_pos
  have hpi := Real.pi_pos
  refine ⟨θ, hθ.trans (mul_exp_neg_rpow_le_of_log_rpow_le hpG.α_nonneg hε ?_ ?_)⟩
  · refine hε1.trans ?_
    have h1 : 1 ≤ max K Δ / Δ := (one_le_div hΔ).mpr (le_max_right _ _)
    have h2 : (2 : ℝ) ≤ max c 2 := le_max_right _ _
    have h3 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h4 : (1 : ℝ) ≤ 4 * Real.pi ^ 2 / 3 := by nlinarith [Real.pi_gt_three]
    calc (1 : ℝ) = 1 * 1 * 1 * 1 ^ 3 := by norm_num
      _ ≤ 8 * max c 2 * Real.exp 1 * (max K Δ / Δ) * (4 * Real.pi ^ 2 / 3) ^ 3 := by
        gcongr
        nlinarith
  · set L := Real.log _ ^ (1 + α)
    calc L = 1 / (4 * Real.exp 1 * max c 2 ^ 2) * (3 / (4 * Real.pi ^ 2)) ^ 5 *
          ((4 * Real.exp 1 * max c 2 ^ 2 * (4 * Real.pi ^ 2 / 3) ^ 5 * (max K Δ ^ 2 / Δ ^ 3) * L) *
            (Δ ^ 3 / max K Δ ^ 2)) := by field_simp
      _ ≤ _ := by gcongr

end Main

end Adiabatic
