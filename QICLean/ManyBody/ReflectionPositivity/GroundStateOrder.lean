/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ReflectionPositivity.ContinuousSymmetryOrder
public import QICLean.Spectral.Projection.GroundProjection
import QICLean.ManyBody.ReflectionPositivity.LatticeSums

/-!
# Long-range order in the ground state in dimension two

On a fixed torus the correlations at inverse temperature `β` tend, as `β → ∞`, to the averages over
the ground states. The terms with `1/β` in the lower bounds of Theorem `thm LRO nn` vanish in this
limit, so the bounds are useful in dimension two as well. For nearest-neighbour couplings
`J³ = 1 ≥ J¹ ≥ -J² ≥ 0` this gives long-range order of the ground states in every dimension `d ≥ 2`,
for every spin `S ≥ 1`, and for `S = 1/2` if `d ≥ 3` or `-J² ≤ 0.109 J¹`.

## Main definitions

* `ManyBody.groundCorrelation`: the two-point function averaged over the ground states.
* `ManyBody.groundOrderParameter`, `ManyBody.groundStaggeredOrderParameter`.

## Main results

* `ManyBody.tendsto_spinCorrelation`: the limit of zero temperature.
* `ManyBody.exists_groundOrderParameter_ge`: long-range order in the ground state.
* `ManyBody.exists_groundOrderParameter_xy_ge`: the XY model, for every spin.
* `ManyBody.exists_groundStaggeredOrderParameter_heisenberg_ge`: Néel order in the ground state of
  the Heisenberg antiferromagnet.

## References

* J. E. Björnberg and D. Ueltschi, *Reflection positivity and infrared bounds for quantum spin
  systems*, arXiv:2204.12896, the discussion after Theorem `thm LRO nn`.
-/

@[expose] public section

open Filter Topology

namespace ManyBody

section Limit

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The correlation `⟨Sⁱₓ Sⁱᵧ⟩` averaged over the ground states, `Tr(P Sⁱₓ Sⁱᵧ) / Tr P` for the
projection `P` onto the eigenspace of the least eigenvalue of the Hamiltonian. -/
noncomputable def groundCorrelation (n : ℕ) (J : Fin 3 → V → V → ℝ) (i : Fin 3) (x y : V) : ℝ :=
  ((Matrix.groundProjection (spinHamiltonian n J 0)).trace.re)⁻¹ *
    (Matrix.groundProjection (spinHamiltonian n J 0) * (spinOp n i x * spinOp n i y)).trace.re

/-- The correlations in the ground state are the limits of the thermal ones as `β → ∞`. -/
theorem tendsto_spinCorrelation (n : ℕ) {J : Fin 3 → V → V → ℝ} (hJ : ∀ i x y, J i x y = J i y x)
    (i : Fin 3) (x y : V) :
    Tendsto (fun β ↦ spinCorrelation n β J 0 i x y) atTop (𝓝 (groundCorrelation n J i x y)) := by
  refine ((isHermitian_spinHamiltonian n hJ 0).tendsto_trace_exp_mul_div
    (spinOp n i x * spinOp n i y)).congr fun β ↦ ?_
  rw [spinCorrelation, GlobalMarkov.gibbsState, Matrix.smul_mul, Matrix.trace_smul,
    Complex.smul_re, smul_eq_mul]

end Limit

section Order

variable {d m : ℕ} [NeZero m]

/-- The long-range order parameter `ℓ^{-d} ∑ₓ ⟨S³₀S³ₓ⟩` of the ground states. -/
noncomputable def groundOrderParameter {ℓ : ℕ} [NeZero ℓ] (n : ℕ) (J : Fin 3 → Torus d ℓ → ℝ) : ℝ :=
  1 / (ℓ : ℝ) ^ d * ∑ x, groundCorrelation n (fun i x y ↦ J i (x - y)) 2 0 x

/-- The staggered order parameter `ℓ^{-d} ∑ₓ (-1)^{|x|} ⟨S³₀S³ₓ⟩` of the ground states. -/
noncomputable def groundStaggeredOrderParameter (n : ℕ) (J : Fin 3 → Torus d (2 * m) → ℝ) : ℝ :=
  1 / ((2 * m : ℕ) : ℝ) ^ d *
    ∑ x, siteSign x * groundCorrelation n (fun i x y ↦ J i (x - y)) 2 0 x

private theorem neighbourCoupling_symm {ℓ : ℕ} [NeZero ℓ] (c : Fin 3 → ℝ) (i : Fin 3)
    (x y : Torus d ℓ) : neighbourCoupling c i (x - y) = neighbourCoupling c i (y - x) := by
  rw [← neighbourCoupling_neg, neg_sub]

theorem tendsto_orderParameter {ℓ : ℕ} [NeZero ℓ] (n : ℕ) (c : Fin 3 → ℝ) :
    Tendsto (fun β ↦ orderParameter n β (neighbourCoupling (d := d) (ℓ := ℓ) c)) atTop
      (𝓝 (groundOrderParameter n (neighbourCoupling (d := d) (ℓ := ℓ) c))) :=
  (tendsto_finsetSum _ fun (x : Torus d ℓ) _ ↦
    tendsto_spinCorrelation n (neighbourCoupling_symm c) 2 0 x).const_mul _

theorem tendsto_staggeredOrderParameter (n : ℕ) (c : Fin 3 → ℝ) :
    Tendsto (fun β ↦ staggeredOrderParameter n β (neighbourCoupling (d := d) (ℓ := 2 * m) c)) atTop
      (𝓝 (groundStaggeredOrderParameter n (neighbourCoupling (d := d) (ℓ := 2 * m) c))) :=
  (tendsto_finsetSum _ fun (x : Torus d (2 * m)) _ ↦
    (tendsto_spinCorrelation n (neighbourCoupling_symm c) 2 0 x).const_mul _).const_mul _

/-- A lower bound for the order parameter of the ground states on a large two-dimensional torus. -/
private theorem groundOrderParameter_two_ge (n : ℕ) {c : Fin 3 → ℝ} (h2 : c 2 = 1) (h02 : c 0 ≤ 1)
    (h01 : -c 1 ≤ c 0) (h1 : 0 ≤ -c 1) {κ r t : ℝ}
    (hκ : κ ≤ (n : ℝ) / 2 * ((n : ℝ) / 2 + 1) / 3) (hr : -r ≤ c 1 / c 0)
    (hI : latticeSum 2 m ≤ 13934 / 10000) (hI' : latticeSumPos 2 m ≤ 6471 / 10000)
    (hm : 1000 ≤ m)
    (ht1 : 1 / 2 * (13934 / 10000 + 1 / 2000000) * t ≤ κ - 1 / 1000000)
    (ht0 : 1 / 2 * (6471 / 10000) ≤ t / (1 + r))
    (ht2 : 1 / 1000000 ≤ t * (t / (1 + r) - 1 / 2 * (6471 / 10000))) :
    1 / 1000000 ≤ groundOrderParameter n (neighbourCoupling (d := 2) (ℓ := 2 * m) c) := by
  have hη : √2 / ((2 * m : ℕ) : ℝ) ^ 2 ≤ 1 / 2000000 := by
    have h2 : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h3 : (2000 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2000 ≤ 2 * m)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  set K := 1 / (2 * ((2 * m : ℕ) : ℝ) ^ 2) *
    ∑ k : Torus 2 (2 * m) with k ≠ 0, 1 / dispersion nearestNeighbour k
  have hlim : Tendsto (fun β : ℝ ↦ 1 / 1000000 - K * β⁻¹) atTop (𝓝 (1 / 1000000)) := by
    simpa only [mul_zero, sub_zero] using
      (tendsto_inv_atTop_zero.const_mul K).const_sub (1 / 1000000)
  refine le_of_tendsto_of_tendsto hlim (tendsto_orderParameter n c) ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  refine orderParameter_ge_of_large (d := 2) (m := m) n hβ h2 h02 h01 h1 hκ hr hI hI' hη ht1 ht0 ht2
    (le_of_eq ?_)
  simp only [K]
  field_simp

/-- **Long-range order in the ground state.** In dimension `d ≥ 2` there is `c > 0` such that, for
every spin `S = n/2 ≥ 1/2`, all nearest-neighbour couplings `J³ = 1 ≥ J¹ ≥ -J² ≥ 0` and all tori of
even side length `ℓ = 2m`, the ground states satisfy `ℓ^{-d} ∑ₓ ⟨S³₀S³ₓ⟩ ≥ c`. For `d = 2` and
`S = 1/2` it is assumed that `-J² ≤ 0.109 J¹`, as in the source; this includes the XY model
(arXiv:2204.12896, the discussion after Theorem `thm LRO nn`). -/
theorem exists_groundOrderParameter_ge (hd : 2 ≤ d) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n → ∀ J : Fin 3 → ℝ, J 2 = 1 → J 0 ≤ 1 → -J 1 ≤ J 0 → 0 ≤ -J 1 →
      (d = 2 → n = 1 → -J 1 ≤ 109 / 1000 * J 0) → ∀ (m : ℕ) [NeZero m],
        c ≤ groundOrderParameter n (neighbourCoupling (d := d) (ℓ := 2 * m) J) := by
  rcases hd.eq_or_lt with rfl | hd
  · obtain ⟨m₀, hm₀⟩ := exists_latticeSum_two_le
    set N : ℕ := max m₀ 1000 with hN
    have hNpos : (0 : ℝ) < ((2 * N : ℕ) : ℝ) ^ 2 := by
      have : 0 < N := by omega
      positivity
    refine ⟨min (1 / 1000000) (1 / 4 / ((2 * N : ℕ) : ℝ) ^ 2), lt_min (by norm_num) (by positivity),
      fun n hn J h2 h02 h01 h1 h m _ ↦ ?_⟩
    have hL : (0 : ℝ) < ((2 * m : ℕ) : ℝ) ^ 2 := by have := NeZero.pos m; positivity
    rcases le_total m N with hmN | hmN
    · -- finitely many tori
      refine (min_le_right _ _).trans (ge_of_tendsto (tendsto_orderParameter n J) ?_)
      filter_upwards [eventually_ge_atTop 0] with β hβ
      refine le_trans ?_ (orderParameter_ge_div n hβ h1 h01 (h2.symm ▸ h02))
      have hle : ((2 * m : ℕ) : ℝ) ^ 2 ≤ ((2 * N : ℕ) : ℝ) ^ 2 := by gcongr
      exact div_le_div₀ (by positivity) (casimir_ge hn) hL hle
    · obtain ⟨hI, hI'⟩ := hm₀ m ((le_max_left _ _).trans hmN)
      have hm : 1000 ≤ m := (le_max_right _ _).trans hmN
      refine (min_le_left _ _).trans ?_
      rcases hn.eq_or_lt with hn1 | hn2
      · refine groundOrderParameter_two_ge n h2 h02 h01 h1 (casimir_ge hn) (r := 109 / 1000)
          (t := 358825 / 1000000) ?_ hI hI' hm (by norm_num) (by norm_num) (by norm_num)
        have h3 := h rfl hn1.symm
        rcases (h1.trans h01).eq_or_lt with h0 | h0
        · rw [← h0, div_zero]; norm_num
        · rw [le_div_iff₀ h0]; linarith
      · have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        exact groundOrderParameter_two_ge n h2 h02 h01 h1 (κ := 2 / 3) (by nlinarith)
          (neg_one_le_div h01 h1) (t := 8 / 10) hI hI' hm (by norm_num) (by norm_num) (by norm_num)
  · obtain ⟨β₀, -, c, hc, h⟩ := exists_orderParameter_ge (d := d) hd
    refine ⟨c, hc, fun n hn J h2 h02 h01 h1 _ m _ ↦
      ge_of_tendsto (tendsto_orderParameter n J) ?_⟩
    filter_upwards [eventually_ge_atTop β₀] with β hβ using h n hn J h2 h02 h01 h1 m β hβ

/-- **Long-range order in the ground state of the XY model** in dimension `d ≥ 2`, for every spin:
the couplings are `(J¹, J², J³) = (1, 0, 1)`. -/
theorem exists_groundOrderParameter_xy_ge (hd : 2 ≤ d) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n → ∀ (m : ℕ) [NeZero m],
      c ≤ groundOrderParameter n (neighbourCoupling (d := d) (ℓ := 2 * m) ![1, 0, 1]) := by
  obtain ⟨c, hc, h⟩ := exists_groundOrderParameter_ge hd
  exact ⟨c, hc, fun n hn m _ ↦ h n hn _ (by simp) (by simp) (by simp) (by simp)
    (fun _ _ ↦ by norm_num) m⟩

/-- **Néel order in the ground state of the Heisenberg antiferromagnet** in dimension `d ≥ 2`, for
every spin `S = n/2 ≥ 1`, and for `S = 1/2` if `d ≥ 3`: the couplings are `J¹ = J² = J³ = -1`
between nearest neighbours and `ℓ^{-d} ∑ₓ (-1)^{|x|} ⟨S³₀S³ₓ⟩ ≥ c` for even `ℓ = 2m`
(arXiv:2204.12896, Section `sec LRO`). -/
theorem exists_groundStaggeredOrderParameter_heisenberg_ge (hd : 2 ≤ d) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n → (d = 2 → 2 ≤ n) → ∀ (m : ℕ) [NeZero m],
      c ≤ groundStaggeredOrderParameter n
        (neighbourCoupling (d := d) (ℓ := 2 * m) fun _ ↦ -1) := by
  obtain ⟨c, hc, h⟩ := exists_groundOrderParameter_ge hd
  refine ⟨c, hc, fun n hn hn2 m _ ↦ ?_⟩
  have h1 := tendsto_staggeredOrderParameter (d := d) (m := m) n fun _ ↦ -1
  simp only [staggeredOrderParameter_eq] at h1
  rw [tendsto_nhds_unique h1 (tendsto_orderParameter n _)]
  exact h n hn _ (by simp) (by simp) (by simp) (by simp)
    (fun hd2 hn1 ↦ by have := hn2 hd2; omega) m

end Order

end ManyBody
