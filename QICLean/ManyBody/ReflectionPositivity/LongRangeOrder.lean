/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ReflectionPositivity.InfraredBound
import QICLean.ManyBody.ReflectionPositivity.CorrelationInequality

/-!
# Lower bounds for the long-range order parameter

For a quantum spin system on the torus of even side length `ℓ` with reflection positive couplings
`J¹, -J², J³` and `J³ ≥ J¹ ≥ -J² ≥ 0`, the long-range order parameter `ℓ^{-d} ∑ₓ ⟨S³₀S³ₓ⟩` is at
least `S(S+1)/3` minus the sum over the nonzero wave vectors of the infrared bounds. For
nearest-neighbour couplings, two sharper bounds involve the nearest-neighbour correlation.

## Main definitions

* `ManyBody.orderParameter`: `ℓ^{-d} ∑ₓ ⟨S³₀S³ₓ⟩`.
* `ManyBody.neighbourCoupling`: the nearest-neighbour couplings.
* `ManyBody.latticeSum`, `ManyBody.latticeSumPos`: the sums `I_ℓ` and `Ĩ_ℓ`.
* `ManyBody.neighbourEnergy`: the quantity `α_ℓ(β)`.

## Main results

* `ManyBody.orderParameter_ge`: the general lower bound.
* `ManyBody.orderParameter_neighbour_ge`, `ManyBody.orderParameter_neighbour_ge'`: the two lower
  bounds for nearest-neighbour couplings.

## References

* J. E. Björnberg and D. Ueltschi, *Reflection positivity and infrared bounds for quantum spin
  systems*, arXiv:2204.12896, Theorems `thm LRO` and `thm LRO nn`.
-/

@[expose] public section

namespace ManyBody

section Couplings

variable {d ℓ : ℕ} [NeZero ℓ]

/-- The long-range order parameter `ℓ^{-d} ∑ₓ ⟨S³₀S³ₓ⟩` of the spin system without magnetic field
on the torus. -/
noncomputable def orderParameter (n : ℕ) (β : ℝ) (J : Fin 3 → Torus d ℓ → ℝ) : ℝ :=
  1 / (ℓ : ℝ) ^ d * ∑ x, spinCorrelation n β (fun i x y ↦ J i (x - y)) 0 2 0 x

private theorem cosTransform_zero (f : Torus d ℓ → ℝ) : cosTransform f 0 = ∑ x, f x := by
  simp [cosTransform]

/-- The order parameter as `⟨S³₀S³_z⟩` minus the contribution of the nonzero wave vectors. -/
private theorem orderParameter_eq (n : ℕ) (β : ℝ) (J : Fin 3 → Torus d ℓ → ℝ) (z : Torus d ℓ) :
    orderParameter n β J = spinCorrelation n β (fun i x y ↦ J i (x - y)) 0 2 0 z -
      1 / (ℓ : ℝ) ^ d * ∑ k with k ≠ 0, torusCos k z *
        cosTransform (spinCorrelation n β (fun i x y ↦ J i (x - y)) 0 2 0) k := by
  have hL : (ℓ : ℝ) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne ℓ))
  have h := sum_torusCos_mul_cosTransform (spinCorrelation_zero_neg n β J 2) z
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), torusCos_zero_left, one_mul,
    cosTransform_zero, ← Finset.filter_ne' Finset.univ 0] at h
  rw [orderParameter, eq_sub_of_add_eq h]
  field_simp

end Couplings

section General

variable {d m : ℕ} [NeZero m]

/-- **Lower bound for the long-range order parameter** (arXiv:2204.12896, Theorem `thm LRO`, for
reflection positive couplings). On the torus of even side length `ℓ = 2m`, let the couplings
satisfy `J³ ≥ J¹ ≥ -J² ≥ 0`, let `J¹, -J², J³` be reflection positive, and let `ε(k) > 0` for
`k ≠ 0`. Then
`ℓ^{-d} ∑ₓ ⟨S³₀S³ₓ⟩ ≥ S(S+1)/3 - ℓ^{-d} ∑_{k≠0} √(e(k)/(2ε(k))) - (2βℓ^d)^{-1} ∑_{k≠0} 1/ε(k)`.
For the couplings of the source see `isReflectionPositiveCoupling_nearestNeighbour`. -/
theorem orderParameter_ge (n : ℕ) {β : ℝ} (hβ : 0 < β) {J : Fin 3 → Torus d (2 * m) → ℝ}
    (h0 : IsReflectionPositiveCoupling (J 0)) (h1 : IsReflectionPositiveCoupling fun z ↦ -J 1 z)
    (h2 : IsReflectionPositiveCoupling (J 2)) (hsymm : ∀ i z, J i (-z) = J i z)
    (h10 : ∀ z, J 1 z ≤ 0) (h01 : ∀ z, -J 1 z ≤ J 0 z) (h02 : ∀ z, J 0 z ≤ J 2 z)
    (hε : ∀ k, k ≠ 0 → 0 < dispersion (J 2) k) :
    (n : ℝ) / 2 * ((n : ℝ) / 2 + 1) / 3 -
        1 / ((2 * m : ℕ) : ℝ) ^ d * ∑ k with k ≠ 0,
          √(commutatorSymbol n β J k / (2 * dispersion (J 2) k)) -
        1 / (2 * β * ((2 * m : ℕ) : ℝ) ^ d) * ∑ k with k ≠ 0, 1 / dispersion (J 2) k ≤
      orderParameter n β J := by
  have hs : ∀ i x y, J i (x - y) = J i (y - x) := fun i x y ↦ by rw [← hsymm, neg_sub]
  have hcas := casimir_div_three_le n hβ.le (J := fun i x y ↦ J i (x - y)) hs
    (fun x y ↦ by rw [abs_of_nonpos (h10 _)]; exact h01 _) (fun x y ↦ h02 _) 0
  have hL : (0 : ℝ) < ((2 * m : ℕ) : ℝ) ^ d := by have := NeZero.pos m; positivity
  have hsum : ∑ k with k ≠ 0, torusCos k 0 *
      cosTransform (spinCorrelation n β (fun i x y ↦ J i (x - y)) 0 2 0) k ≤
      ∑ k with k ≠ 0, √(commutatorSymbol n β J k / (2 * dispersion (J 2) k)) +
        1 / (2 * β) * ∑ k with k ≠ 0, 1 / dispersion (J 2) k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [torusCos_zero_right, one_mul]
    refine (cosTransform_spinCorrelation_le n hβ h0 h1 h2 hsymm
      (hε k (Finset.mem_filter.mp hk).2)).trans (le_of_eq ?_)
    rw [div_mul_div_comm, one_mul]
  have h := mul_le_mul_of_nonneg_left hsum (one_div_pos.mpr hL).le
  rw [orderParameter_eq n β J 0]
  have e : 1 / (2 * β * ((2 * m : ℕ) : ℝ) ^ d) = 1 / ((2 * m : ℕ) : ℝ) ^ d * (1 / (2 * β)) := by
    rw [div_mul_div_comm, one_mul, mul_comm (2 * β)]
  rw [e]
  linarith

end General

/-! ### Nearest-neighbour couplings -/

section Neighbours

variable {d ℓ : ℕ}

/-- The couplings `Jⁱ` between nearest neighbours. -/
noncomputable def neighbourCoupling (c : Fin 3 → ℝ) (i : Fin 3) (z : Torus d ℓ) : ℝ :=
  c i * nearestNeighbour z

theorem sum_nearestNeighbour_mul [NeZero ℓ] (f : Torus d ℓ → ℝ) :
    ∑ z, nearestNeighbour z * f z = ∑ j, (f (Pi.single j 1) + f (-Pi.single j 1)) := by
  simp only [nearestNeighbour, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

theorem neighbourCoupling_neg (c : Fin 3 → ℝ) (i : Fin 3) (z : Torus d ℓ) :
    neighbourCoupling c i (-z) = neighbourCoupling c i z := by
  rw [neighbourCoupling, nearestNeighbour_neg, neighbourCoupling]

variable [NeZero ℓ]

/-- The mean `d⁻¹ ∑ⱼ cos kⱼ` of the cosines of the components of a wave vector. -/
noncomputable def meanCos (k : Torus d ℓ) : ℝ :=
  1 / (d : ℝ) * ∑ j, torusCos k (Pi.single j 1)

theorem meanCos_zero [NeZero d] : meanCos (0 : Torus d ℓ) = 1 := by
  have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp [meanCos, this]

/-- `ε(k) = 2J³ ∑ⱼ (1 - cos kⱼ)`. -/
theorem dispersion_neighbourCoupling [NeZero d] (c : Fin 3 → ℝ) (i : Fin 3) (k : Torus d ℓ) :
    dispersion (neighbourCoupling c i) k = c i * (2 * d * (1 - meanCos k)) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have h : dispersion (neighbourCoupling c i) k =
      c i * ∑ z, nearestNeighbour z * (1 - torusCos k z) := by
    rw [dispersion, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [neighbourCoupling, mul_assoc]
  rw [h, sum_nearestNeighbour_mul]
  simp only [torusCos_neg, ← two_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, meanCos]
  field_simp

theorem abs_torusCos_le_one (k x : Torus d ℓ) : |torusCos k x| ≤ 1 :=
  abs_le_one_iff_mul_self_le_one.mpr (by
    nlinarith [torusCos_sq_add_torusSin_sq k x, sq_nonneg (torusSin k x)])

theorem abs_meanCos_le_one (k : Torus d ℓ) : |meanCos k| ≤ 1 := by
  rw [meanCos, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (d : ℝ))]
  have h : |∑ j, torusCos k (Pi.single j 1)| ≤ d :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun j _ ↦ abs_torusCos_le_one k _).trans (by simp)
  rcases eq_or_ne (d : ℝ) 0 with hd | hd
  · simp [hd]
  · calc 1 / (d : ℝ) * _ ≤ 1 / d * d := by gcongr
      _ = 1 := by field_simp

/-- `d⁻¹ ∑ⱼ cos kⱼ < 1` for `k ≠ 0`. -/
theorem meanCos_lt_one {k : Torus d ℓ} (hk : k ≠ 0) : meanCos k < 1 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr j.pos
  have hlt : torusCos k (Pi.single j 1) < 1 := by
    refine lt_of_le_of_ne (torusCos_le_one _ _) fun h ↦ hj ?_
    have hs : torusSin k (Pi.single j 1) = 0 := by
      have := torusCos_sq_add_torusSin_sq k (Pi.single j 1)
      rw [h] at this
      exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have hp : torusPhase k (Pi.single j 1) = 1 := Complex.ext h hs
    have hsum : ∑ i, k i * (Pi.single j 1 : Torus d ℓ) i = k j := by
      rw [Finset.sum_eq_single j (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, mul_zero])
        (fun h ↦ (h (Finset.mem_univ j)).elim), Pi.single_eq_same, mul_one]
    rw [torusPhase, hsum, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := ℓ))] at hp
    exact ZMod.injective_stdAddChar hp
  have h : ∑ i, torusCos k (Pi.single i 1) < d := by
    have h1 : ∑ i, torusCos k (Pi.single i 1) < ∑ _i : Fin d, (1 : ℝ) :=
      Finset.sum_lt_sum (fun i _ ↦ torusCos_le_one _ _) ⟨j, Finset.mem_univ j, hlt⟩
    simpa using h1
  calc meanCos k < 1 / d * d := by rw [meanCos]; gcongr
    _ = 1 := by field_simp

theorem dispersion_neighbourCoupling_pos [NeZero d] {c : Fin 3 → ℝ} {i : Fin 3} (hc : 0 < c i)
    {k : Torus d ℓ} (hk : k ≠ 0) : 0 < dispersion (neighbourCoupling c i) k := by
  rw [dispersion_neighbourCoupling]
  have := meanCos_lt_one hk
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have h : 0 < 1 - meanCos k := by linarith
  positivity

/-- The two-point function of the nearest-neighbour model does not depend on the direction of the
bond. -/
private theorem spinCorrelation_single (n : ℕ) (β : ℝ) (c : Fin 3 → ℝ) (i : Fin 3) (j j' : Fin d) :
    spinCorrelation n β (fun i (x y : Torus d ℓ) ↦ neighbourCoupling c i (x - y)) 0 i 0
        (Pi.single j 1) =
      spinCorrelation n β (fun i (x y : Torus d ℓ) ↦ neighbourCoupling c i (x - y)) 0 i 0
        (Pi.single j' 1) := by
  let π := Equiv.swap j j'
  let e : Torus d ℓ ≃ Torus d ℓ := Equiv.arrowCongr π (Equiv.refl _)
  have he : ∀ x i, e x i = x (π i) := fun x i ↦ rfl
  have hsingle : ∀ a, e (Pi.single a 1) = Pi.single (π a) 1 := fun a ↦ by
    funext i
    rw [he, Pi.single_apply, Pi.single_apply]
    exact if_congr (Equiv.swap_apply_eq_iff) rfl rfl
  have hsub : ∀ x y, e x - e y = e (x - y) := fun x y ↦ rfl
  have hneg : ∀ x, e (-x) = -e x := fun x ↦ rfl
  have hnn : ∀ z, nearestNeighbour (e z) = nearestNeighbour z := fun z ↦ by
    simp only [nearestNeighbour]
    rw [← Equiv.sum_comp π]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← hsingle, ← hneg, if_congr e.apply_eq_iff_eq rfl rfl, if_congr e.apply_eq_iff_eq rfl rfl]
  have h := spinCorrelation_equiv n β (J := fun i (x y : Torus d ℓ) ↦ neighbourCoupling c i (x - y))
    (h := 0) e (fun i x y ↦ by rw [hsub, neighbourCoupling, hnn, neighbourCoupling])
    (fun _ ↦ rfl) i 0 (Pi.single j 1)
  rw [hsingle, Equiv.swap_apply_left] at h
  exact h.symm

variable [NeZero d]

/-- The two-point function `⟨Sⁱ₀Sⁱ_{e₁}⟩` of nearest neighbours. -/
noncomputable def neighbourCorrelation (d ℓ : ℕ) [NeZero ℓ] [NeZero d] (n : ℕ) (β : ℝ)
    (c : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  spinCorrelation n β (fun i (x y : Torus d ℓ) ↦ neighbourCoupling c i (x - y)) 0 i 0
    (Pi.single 0 1)

/-- The quantity `α_ℓ(β) = J¹⟨S¹₀S¹_{e₁}⟩ + J²⟨S²₀S²_{e₁}⟩` (arXiv:2204.12896, before Theorem
`thm LRO nn`). -/
noncomputable def neighbourEnergy (d ℓ : ℕ) [NeZero ℓ] [NeZero d] (n : ℕ) (β : ℝ)
    (c : Fin 3 → ℝ) : ℝ :=
  c 0 * neighbourCorrelation d ℓ n β c 0 + c 1 * neighbourCorrelation d ℓ n β c 1

/-- `e(k)` for nearest-neighbour couplings. -/
private theorem commutatorSymbol_neighbour (n : ℕ) (β : ℝ) (c : Fin 3 → ℝ) (k : Torus d ℓ) :
    commutatorSymbol n β (neighbourCoupling c) k = d * (neighbourEnergy d ℓ n β c -
      (c 1 * neighbourCorrelation d ℓ n β c 0 + c 0 * neighbourCorrelation d ℓ n β c 1) *
        meanCos k) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  set G : Fin 3 → Torus d ℓ → ℝ := fun i ↦
    spinCorrelation n β (fun i x y ↦ neighbourCoupling c i (x - y)) 0 i 0 with hG
  have h1 : ∀ i j, G i (Pi.single j 1) = neighbourCorrelation d ℓ n β c i := fun i j ↦
    spinCorrelation_single n β c i j 0
  have h2 : ∀ i j, G i (-Pi.single j 1) = neighbourCorrelation d ℓ n β c i := fun i j ↦ by
    rw [← h1 i j]; exact spinCorrelation_zero_neg n β (neighbourCoupling c) i _
  have h : commutatorSymbol n β (neighbourCoupling c) k = 1 / 2 * ∑ z, nearestNeighbour z *
      ((c 0 - c 1 * torusCos k z) * G 0 z + (c 1 - c 0 * torusCos k z) * G 1 z) := by
    rw [commutatorSymbol]
    congr 1
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [neighbourCoupling, hG]
    ring
  rw [h, sum_nearestNeighbour_mul]
  simp only [torusCos_neg, h1, h2]
  set g0 := neighbourCorrelation d ℓ n β c 0
  set g1 := neighbourCorrelation d ℓ n β c 1
  have hterm : ∀ j : Fin d, (c 0 - c 1 * torusCos k (Pi.single j 1)) * g0 +
      (c 1 - c 0 * torusCos k (Pi.single j 1)) * g1 +
      ((c 0 - c 1 * torusCos k (Pi.single j 1)) * g0 +
        (c 1 - c 0 * torusCos k (Pi.single j 1)) * g1) =
      2 * (c 0 * g0 + c 1 * g1) - 2 * (c 1 * g0 + c 0 * g1) * torusCos k (Pi.single j 1) :=
    fun j ↦ by ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, neighbourEnergy, meanCos]
  field_simp
  rfl

end Neighbours

section NeighbourBounds

variable {d m : ℕ} [NeZero m]

/-- The wave vector `(π, …, π)`. -/
def antiferromagneticVector (d m : ℕ) : Torus d (2 * m) := fun _ ↦ m

omit [NeZero m] in
private theorem two_antiferromagneticVector :
    antiferromagneticVector d m + antiferromagneticVector d m = 0 := by
  funext j
  have : ((2 * m : ℕ) : ZMod (2 * m)) = 0 := ZMod.natCast_self _
  push_cast at this
  simp only [Pi.add_apply, antiferromagneticVector, Pi.zero_apply]
  linear_combination this

private theorem torusCos_antiferromagneticVector (j : Fin d) :
    torusCos (antiferromagneticVector d m) (Pi.single j 1) = -1 := by
  have hm := NeZero.pos m
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [torusCos_single, antiferromagneticVector, ZMod.val_natCast_of_lt (by omega), ← Real.cos_pi]
  congr 1
  push_cast
  field_simp

/-- `cos(kⱼ + π) = -cos kⱼ`. -/
theorem meanCos_add_antiferromagneticVector (k : Torus d (2 * m)) :
    meanCos (k + antiferromagneticVector d m) = -meanCos k := by
  rw [meanCos, meanCos, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hs : torusSin (antiferromagneticVector d m) (Pi.single j 1) = 0 := by
    have h := torusCos_sq_add_torusSin_sq (antiferromagneticVector d m) (Pi.single j 1)
    rw [torusCos_antiferromagneticVector] at h
    exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have hs' : torusSin (Pi.single j 1) (antiferromagneticVector d m) = 0 := by
    rw [torusSin, torusPhase_comm]; exact hs
  rw [torusCos_comm, torusCos_add, hs', torusCos_comm _ (antiferromagneticVector d m),
    torusCos_antiferromagneticVector, torusCos_comm _ k]
  ring

/-- The sum `I_ℓ = ℓ^{-d} ∑_{k≠0} √(ε(k+π)/ε(k))` (arXiv:2204.12896, before equation
`I and I`), with `ε(k) = 2 ∑ⱼ (1 - cos kⱼ)` and `ℓ = 2m`. -/
noncomputable def latticeSum (d m : ℕ) [NeZero m] : ℝ :=
  1 / ((2 * m : ℕ) : ℝ) ^ d * ∑ k : Torus d (2 * m) with k ≠ 0,
    √(dispersion nearestNeighbour (k + antiferromagneticVector d m) /
      dispersion nearestNeighbour k)

/-- The sum `Ĩ_ℓ = ℓ^{-d} ∑_{k≠0} √(ε(k+π)/ε(k)) (d⁻¹ ∑ⱼ cos kⱼ)₊` (arXiv:2204.12896, before
equation `I and I`). -/
noncomputable def latticeSumPos (d m : ℕ) [NeZero m] : ℝ :=
  1 / ((2 * m : ℕ) : ℝ) ^ d * ∑ k : Torus d (2 * m) with k ≠ 0,
    √(dispersion nearestNeighbour (k + antiferromagneticVector d m) /
      dispersion nearestNeighbour k) * max (meanCos k) 0

variable [NeZero d]

theorem dispersion_nearestNeighbour {ℓ : ℕ} [NeZero ℓ] (k : Torus d ℓ) :
    dispersion nearestNeighbour k = 2 * d * (1 - meanCos k) := by
  have h := dispersion_neighbourCoupling (fun _ ↦ 1) 0 k
  have h1 : neighbourCoupling (fun _ ↦ 1) 0 = (nearestNeighbour : Torus d ℓ → ℝ) :=
    funext fun z ↦ one_mul _
  rwa [h1, one_mul] at h

/-- `ε(k+π)/ε(k) = (1 + u)/(1 - u)` with `u = d⁻¹ ∑ⱼ cos kⱼ`. -/
theorem dispersion_ratio (k : Torus d (2 * m)) :
    dispersion nearestNeighbour (k + antiferromagneticVector d m) / dispersion nearestNeighbour k =
      (1 + meanCos k) / (1 - meanCos k) := by
  have hd : (2 * d : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne d))
  rw [dispersion_nearestNeighbour, dispersion_nearestNeighbour, meanCos_add_antiferromagneticVector,
    mul_div_mul_left _ _ hd, sub_neg_eq_add]

/-- The inequality behind `I_ℓ(r) ≤ I_ℓ(1)`: the terms of `k` and `k + π` together. -/
private theorem sqrt_pair_le {a g u : ℝ} (hg : |g| ≤ a) (hu : |u| < 1) :
    √((a - g * u) / (1 - u)) + √((a + g * u) / (1 + u)) ≤
      √a * (√((1 + u) / (1 - u)) + √((1 - u) / (1 + u))) := by
  obtain ⟨hu1, hu2⟩ := abs_lt.mp hu
  have ha : 0 ≤ a := (abs_nonneg g).trans hg
  have hp : 0 < 1 + u := by linarith
  have hq : 0 < 1 - u := by linarith
  have hgu : |g * u| ≤ a := by
    rw [abs_mul]; nlinarith [abs_nonneg g, abs_nonneg u]
  obtain ⟨hgu1, hgu2⟩ := abs_le.mp hgu
  have hX : 0 ≤ a - g * u := by linarith
  have hY : 0 ≤ a + g * u := by linarith
  have hpq : 0 < √((1 + u) * (1 - u)) := Real.sqrt_pos.mpr (mul_pos hp hq)
  have e1 : ∀ X, (X : ℝ) / (1 - u) = X * (1 + u) / ((1 + u) * (1 - u)) := fun X ↦ by field_simp
  have e2 : ∀ X, (X : ℝ) / (1 + u) = X * (1 - u) / ((1 + u) * (1 - u)) := fun X ↦ by field_simp
  rw [e1, e1, e2, e2, Real.sqrt_div (mul_nonneg hX hp.le), Real.sqrt_div (mul_nonneg hY hq.le),
    Real.sqrt_div (mul_nonneg hp.le hp.le), Real.sqrt_div (mul_nonneg hq.le hq.le),
    Real.sqrt_mul_self hp.le, Real.sqrt_mul_self hq.le, ← add_div, ← add_div, ← mul_div_assoc]
  gcongr
  rw [show 1 + u + (1 - u) = 2 by ring, Real.sqrt_mul hX, Real.sqrt_mul hY]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt ha]
  nlinarith [Real.sq_sqrt hX, Real.sq_sqrt hY, Real.sq_sqrt hp.le, Real.sq_sqrt hq.le,
    sq_nonneg (√(a - g * u) * √(1 - u) - √(a + g * u) * √(1 + u))]

/-- `∑_{k≠0} √((a - g u)/(1 - u)) ≤ √a (∑_{k≠0} √((1 + u)/(1 - u)) + 1)` if `|g| ≤ a`. -/
private theorem sum_sqrt_le {a g : ℝ} (hg : |g| ≤ a) :
    ∑ k : Torus d (2 * m) with k ≠ 0, √((a - g * meanCos k) / (1 - meanCos k)) ≤
      √a * (∑ k : Torus d (2 * m) with k ≠ 0, √((1 + meanCos k) / (1 - meanCos k)) + 1) := by
  set π := antiferromagneticVector d m with hπ
  have ha : 0 ≤ a := (abs_nonneg g).trans hg
  have hππ : π + π = 0 := two_antiferromagneticVector
  have huπ : meanCos π = -1 := by
    have := meanCos_add_antiferromagneticVector (0 : Torus d (2 * m))
    rwa [zero_add, meanCos_zero] at this
  have hπ0 : π ≠ 0 := fun h ↦ by rw [h, meanCos_zero] at huπ; norm_num at huπ
  set s : Finset (Torus d (2 * m)) := (Finset.univ.filter (· ≠ 0)).erase π with hs
  have hmem : ∀ k, k ∈ s ↔ k ≠ π ∧ k ≠ 0 := fun k ↦ by simp [hs]
  have hshift : ∀ f : Torus d (2 * m) → ℝ, ∑ k ∈ s, f (k + π) = ∑ k ∈ s, f k := fun f ↦ by
    refine Finset.sum_nbij' (· + π) (· + π) (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k _ ↦ ?_)
      (fun k _ ↦ ?_) (fun k _ ↦ rfl)
    · rw [hmem] at hk ⊢
      exact ⟨fun h ↦ hk.2 (by simpa using h), fun h ↦ hk.1 (by
        rw [eq_neg_of_add_eq_zero_left h, neg_eq_of_add_eq_zero_left hππ])⟩
    · rw [hmem] at hk ⊢
      exact ⟨fun h ↦ hk.2 (by simpa using h), fun h ↦ hk.1 (by
        rw [eq_neg_of_add_eq_zero_left h, neg_eq_of_add_eq_zero_left hππ])⟩
    · simp only [add_assoc, hππ, add_zero]
    · simp only [add_assoc, hππ, add_zero]
  have hle : ∑ k ∈ s, √((a - g * meanCos k) / (1 - meanCos k)) ≤
      √a * ∑ k ∈ s, √((1 + meanCos k) / (1 - meanCos k)) := by
    have h1 := hshift fun k ↦ √((a - g * meanCos k) / (1 - meanCos k))
    have h2 := hshift fun k ↦ √((1 + meanCos k) / (1 - meanCos k))
    simp only [hπ, meanCos_add_antiferromagneticVector, mul_neg, sub_neg_eq_add,
      ← sub_eq_add_neg] at h1 h2
    have h3 : ∑ k ∈ s, (√((a - g * meanCos k) / (1 - meanCos k)) +
        √((a + g * meanCos k) / (1 + meanCos k))) ≤ ∑ k ∈ s, √a *
          (√((1 + meanCos k) / (1 - meanCos k)) + √((1 - meanCos k) / (1 + meanCos k))) := by
      refine Finset.sum_le_sum fun k hk ↦ sqrt_pair_le hg (abs_lt.mpr ⟨?_, ?_⟩)
      · have hk' : k + π ≠ 0 := fun h ↦ ((hmem k).mp hk).1 (by
          rw [eq_neg_of_add_eq_zero_left h, neg_eq_of_add_eq_zero_left hππ])
        have := meanCos_lt_one hk'
        rw [hπ, meanCos_add_antiferromagneticVector] at this
        linarith
      · exact meanCos_lt_one ((hmem k).mp hk).2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, h1, h2] at h3
    linarith
  have hπmem : π ∈ Finset.univ.filter (fun k : Torus d (2 * m) ↦ k ≠ 0) := by simp [hπ0]
  rw [← Finset.add_sum_erase _ _ hπmem, ← Finset.add_sum_erase _ _ hπmem, huπ]
  have hπle : √((a - g * -1) / (1 - -1)) ≤ √a :=
    Real.sqrt_le_sqrt (by linarith [(abs_le.mp hg).2])
  have : √(((1 : ℝ) + -1) / (1 - -1)) = 0 := by norm_num
  rw [this]
  linarith

omit [NeZero d] in
private theorem isReflectionPositiveCoupling_neighbourCoupling {c : Fin 3 → ℝ} {i : Fin 3}
    (h : 0 ≤ c i) : IsReflectionPositiveCoupling (neighbourCoupling (d := d) (ℓ := 2 * m) c i) :=
  isReflectionPositiveCoupling_nearestNeighbour h

omit [NeZero d] in
private theorem isReflectionPositiveCoupling_neg_neighbourCoupling {c : Fin 3 → ℝ} {i : Fin 3}
    (h : c i ≤ 0) :
    IsReflectionPositiveCoupling fun z ↦ -neighbourCoupling (d := d) (ℓ := 2 * m) c i z := by
  have := isReflectionPositiveCoupling_nearestNeighbour (d := d) (m := m) (neg_nonneg.mpr h)
  simpa only [neighbourCoupling, neg_mul] using this

/-- The relations between the nearest-neighbour correlations in the three directions. -/
private theorem neighbourCorrelation_le (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) {c : Fin 3 → ℝ}
    (h1 : c 1 ≤ 0) (h01 : -c 1 ≤ c 0) (h02 : c 0 ≤ c 2) :
    |neighbourCorrelation d (2 * m) n β c 1| ≤ neighbourCorrelation d (2 * m) n β c 0 ∧
      neighbourCorrelation d (2 * m) n β c 0 ≤ neighbourCorrelation d (2 * m) n β c 2 := by
  have hs : ∀ i (x y : Torus d (2 * m)), neighbourCoupling c i (x - y) =
      neighbourCoupling c i (y - x) := fun i x y ↦ by rw [← neighbourCoupling_neg, neg_sub]
  constructor
  · refine abs_spinCorrelation_one_le n hβ hs (fun x y ↦ ?_) 0 _ _
    rw [neighbourCoupling, neighbourCoupling, abs_mul, abs_of_nonpos h1,
      abs_of_nonneg (nearestNeighbour_nonneg _)]
    exact mul_le_mul_of_nonneg_right h01 (nearestNeighbour_nonneg _)
  · refine (abs_le.mp (abs_spinCorrelation_zero_le_two n hβ hs (fun x y ↦ ?_) _ _)).2
    rw [neighbourCoupling, neighbourCoupling, abs_mul,
      abs_of_nonneg ((neg_nonneg.mpr h1).trans h01), abs_of_nonneg (nearestNeighbour_nonneg _)]
    exact mul_le_mul_of_nonneg_right h02 (nearestNeighbour_nonneg _)

/-- `|J²⟨S¹S¹⟩ + J¹⟨S²S²⟩| ≤ α`. -/
private theorem abs_le_neighbourEnergy (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) {c : Fin 3 → ℝ}
    (h1 : c 1 ≤ 0) (h01 : -c 1 ≤ c 0) (h02 : c 0 ≤ c 2) :
    |c 1 * neighbourCorrelation d (2 * m) n β c 0 + c 0 * neighbourCorrelation d (2 * m) n β c 1| ≤
      neighbourEnergy d (2 * m) n β c := by
  obtain ⟨h, -⟩ := neighbourCorrelation_le (d := d) (m := m) n hβ h1 h01 h02
  obtain ⟨ha, hb⟩ := abs_le.mp h
  rw [neighbourEnergy, abs_le]
  constructor <;> nlinarith

/-- `√(e(k)/(2ε(k)))` for nearest-neighbour couplings with `J³ = 1`. -/
private theorem sqrt_commutatorSymbol_div (n : ℕ) (β : ℝ) {c : Fin 3 → ℝ} (h2 : c 2 = 1)
    (k : Torus d (2 * m)) :
    √(commutatorSymbol n β (neighbourCoupling c) k / (2 * dispersion (neighbourCoupling c 2) k)) =
      1 / 2 * √((neighbourEnergy d (2 * m) n β c -
        (c 1 * neighbourCorrelation d (2 * m) n β c 0 +
          c 0 * neighbourCorrelation d (2 * m) n β c 1) * meanCos k) / (1 - meanCos k)) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [commutatorSymbol_neighbour, dispersion_neighbourCoupling, h2, one_mul]
  have h4 : (1 / 2 : ℝ) = √(1 / 4) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4, ← Real.sqrt_mul (by norm_num)]
  congr 1
  rw [show 2 * (2 * (d : ℝ) * (1 - meanCos k)) = d * (4 * (1 - meanCos k)) by ring,
    mul_div_mul_left _ _ hd, div_mul_div_comm, one_mul]

omit [NeZero d] in
private theorem neighbourCoupling_two {ℓ : ℕ} {c : Fin 3 → ℝ} (h2 : c 2 = 1) :
    neighbourCoupling c 2 = (nearestNeighbour : Torus d ℓ → ℝ) :=
  funext fun z ↦ by rw [neighbourCoupling, h2, one_mul]

/-- **First lower bound for nearest-neighbour couplings** (arXiv:2204.12896, Theorem
`thm LRO nn`). On the torus of even side length `ℓ = 2m`, let the nearest-neighbour couplings
satisfy `J³ = 1 ≥ J¹ ≥ -J² ≥ 0`. Then
`ℓ^{-d} ∑ₓ ⟨S³₀S³ₓ⟩ ≥ S(S+1)/3 - ½ (I_ℓ + √2/ℓ^d) √α_ℓ(β) - (2βℓ^d)^{-1} ∑_{k≠0} 1/ε(k)`. -/
theorem orderParameter_neighbour_ge (n : ℕ) {β : ℝ} (hβ : 0 < β) {c : Fin 3 → ℝ} (h2 : c 2 = 1)
    (h02 : c 0 ≤ 1) (h01 : -c 1 ≤ c 0) (h1 : 0 ≤ -c 1) :
    (n : ℝ) / 2 * ((n : ℝ) / 2 + 1) / 3 -
        1 / 2 * (latticeSum d m + √2 / ((2 * m : ℕ) : ℝ) ^ d) *
          √(neighbourEnergy d (2 * m) n β c) -
        1 / (2 * β * ((2 * m : ℕ) : ℝ) ^ d) *
          ∑ k : Torus d (2 * m) with k ≠ 0, 1 / dispersion nearestNeighbour k ≤
      orderParameter n β (neighbourCoupling (d := d) (ℓ := 2 * m) c) := by
  have h1' : c 1 ≤ 0 := neg_nonneg.mp h1
  have h02' : c 0 ≤ c 2 := h2 ▸ h02
  have h := orderParameter_ge (d := d) (m := m) n hβ (J := neighbourCoupling c)
    (isReflectionPositiveCoupling_neighbourCoupling (h1.trans h01))
    (isReflectionPositiveCoupling_neg_neighbourCoupling h1')
    (isReflectionPositiveCoupling_neighbourCoupling (h2 ▸ zero_le_one)) (neighbourCoupling_neg c)
    (fun z ↦ mul_nonpos_of_nonpos_of_nonneg h1' (nearestNeighbour_nonneg z))
    (fun z ↦ by
      rw [neighbourCoupling, neighbourCoupling, ← neg_mul]
      exact mul_le_mul_of_nonneg_right h01 (nearestNeighbour_nonneg z))
    (fun z ↦ mul_le_mul_of_nonneg_right h02' (nearestNeighbour_nonneg z))
    (fun k hk ↦ dispersion_neighbourCoupling_pos (h2 ▸ one_pos) hk)
  simp only [sqrt_commutatorSymbol_div (d := d) (m := m) n β h2, ← Finset.mul_sum] at h
  simp only [neighbourCoupling_two h2] at h
  refine le_trans ?_ h
  have hL : (0 : ℝ) < ((2 * m : ℕ) : ℝ) ^ d := by have := NeZero.pos m; positivity
  have hs := sum_sqrt_le (d := d) (m := m)
    (abs_le_neighbourEnergy (d := d) (m := m) n hβ.le h1' h01 h02')
  have hI : latticeSum d m = 1 / ((2 * m : ℕ) : ℝ) ^ d *
      ∑ k : Torus d (2 * m) with k ≠ 0, √((1 + meanCos k) / (1 - meanCos k)) := by
    simp only [latticeSum, dispersion_ratio]
  rw [hI]
  set α := neighbourEnergy d (2 * m) n β c
  set L : ℝ := ((2 * m : ℕ) : ℝ) ^ d
  set R := ∑ k : Torus d (2 * m) with k ≠ 0, √((1 + meanCos k) / (1 - meanCos k))
  have h12 : 1 ≤ √2 := Real.one_le_sqrt.mpr one_le_two
  have hfin : 1 / L * (1 / 2 * (√α * (R + 1))) ≤ 1 / 2 * (1 / L * R + √2 / L) * √α := by
    calc _ ≤ 1 / L * (1 / 2 * (√α * (R + √2))) := by gcongr
      _ = _ := by ring
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (one_div_pos.mpr hL).le
  linarith

/-- **Second lower bound for nearest-neighbour couplings** (arXiv:2204.12896, Theorem
`thm LRO nn`). On the torus of even side length `ℓ = 2m`, let the nearest-neighbour couplings
satisfy `J³ = 1 ≥ J¹ ≥ -J² ≥ 0`. Then
`ℓ^{-d} ∑ₓ ⟨S³₀S³ₓ⟩ ≥ √α_ℓ(β) (√α_ℓ(β)/(1 - J²/J¹) - ½ Ĩ_ℓ)
  - (2βℓ^d)^{-1} ∑_{k≠0} (d⁻¹ ∑ⱼ cos kⱼ)₊/ε(k)`.
If `J¹ = 0`, then `J² = 0` and `α_ℓ(β) = 0`, and the quotient `J²/J¹` is read as `0`. -/
theorem orderParameter_neighbour_ge' (n : ℕ) {β : ℝ} (hβ : 0 < β) {c : Fin 3 → ℝ} (h2 : c 2 = 1)
    (h02 : c 0 ≤ 1) (h01 : -c 1 ≤ c 0) (h1 : 0 ≤ -c 1) :
    √(neighbourEnergy d (2 * m) n β c) *
          (√(neighbourEnergy d (2 * m) n β c) / (1 - c 1 / c 0) - 1 / 2 * latticeSumPos d m) -
        1 / (2 * β * ((2 * m : ℕ) : ℝ) ^ d) *
          ∑ k : Torus d (2 * m) with k ≠ 0,
            1 / dispersion nearestNeighbour k * max (meanCos k) 0 ≤
      orderParameter n β (neighbourCoupling (d := d) (ℓ := 2 * m) c) := by
  have h1' : c 1 ≤ 0 := neg_nonneg.mp h1
  have h0 : 0 ≤ c 0 := h1.trans h01
  have h02' : c 0 ≤ c 2 := h2 ▸ h02
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hL : (0 : ℝ) < ((2 * m : ℕ) : ℝ) ^ d := by have := NeZero.pos m; positivity
  obtain ⟨hg1, hg2⟩ := neighbourCorrelation_le (d := d) (m := m) n hβ.le h1' h01 h02'
  have hγ := abs_le_neighbourEnergy (d := d) (m := m) n hβ.le h1' h01 h02'
  have hsq := sqrt_commutatorSymbol_div (d := d) (m := m) n β h2
  set α := neighbourEnergy d (2 * m) n β c with hα
  set g0 := neighbourCorrelation d (2 * m) n β c 0
  set g1 := neighbourCorrelation d (2 * m) n β c 1
  set g2 := neighbourCorrelation d (2 * m) n β c 2 with hg2def
  set γ := c 1 * g0 + c 0 * g1
  have hα0 : 0 ≤ α := (abs_nonneg _).trans hγ
  -- the nearest-neighbour correlation in the third direction
  have hg3 : α / (1 - c 1 / c 0) ≤ g2 := by
    have hαle : α ≤ (c 0 - c 1) * g2 := by
      have : α ≤ (c 0 - c 1) * g0 := by
        have := (abs_le.mp hg1).1
        rw [hα, neighbourEnergy]
        change c 0 * g0 + c 1 * g1 ≤ _
        nlinarith
      exact this.trans (mul_le_mul_of_nonneg_left hg2 (by linarith))
    have hg20 : 0 ≤ g2 := (abs_nonneg _).trans (hg1.trans hg2)
    rcases h0.eq_or_lt with h | h
    · have hc1 : c 1 = 0 := by linarith
      rw [← h, hc1] at hαle
      have : α = 0 := le_antisymm (by linarith) hα0
      rw [this, zero_div]; exact hg20
    · have hpos : 0 < 1 - c 1 / c 0 := by
        have : c 1 / c 0 ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1' h0
        linarith
      rw [div_le_iff₀ hpos]
      have hle : c 0 - c 1 ≤ 1 - c 1 / c 0 := by
        have : c 1 / c 0 ≤ c 1 := by
          rw [div_le_iff₀ h]; nlinarith
        linarith
      calc α ≤ (c 0 - c 1) * g2 := hαle
        _ ≤ (1 - c 1 / c 0) * g2 := by gcongr
        _ = _ := mul_comm _ _
  -- average of the inversion formula over the bond directions
  set Ĝ := cosTransform (spinCorrelation n β
    (fun i (x y : Torus d (2 * m)) ↦ neighbourCoupling c i (x - y)) 0 2 0) with hĜ
  have havg : orderParameter n β (neighbourCoupling (d := d) (ℓ := 2 * m) c) =
      g2 - 1 / ((2 * m : ℕ) : ℝ) ^ d * ∑ k with k ≠ 0, meanCos k * Ĝ k := by
    have hj : ∀ j : Fin d, orderParameter n β (neighbourCoupling (d := d) (ℓ := 2 * m) c) =
        g2 - 1 / ((2 * m : ℕ) : ℝ) ^ d * ∑ k with k ≠ 0, torusCos k (Pi.single j 1) * Ĝ k :=
      fun j ↦ by
        rw [orderParameter_eq n β _ (Pi.single j 1), spinCorrelation_single n β c 2 j 0]
        rfl
    have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin d)) = _) fun j _ ↦ hj j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    rw [Finset.sum_comm] at hsum
    simp only [← Finset.sum_mul] at hsum
    have hm : ∀ k : Torus d (2 * m), ∑ j, torusCos k (Pi.single j 1) = d * meanCos k := fun k ↦ by
      rw [meanCos]; field_simp
    simp only [hm, mul_assoc, ← Finset.mul_sum] at hsum
    refine mul_left_cancel₀ hd.ne' (hsum.trans ?_)
    ring
  have hterm : ∑ k : Torus d (2 * m) with k ≠ 0, meanCos k * Ĝ k ≤
      1 / 2 * √α * ∑ k : Torus d (2 * m) with k ≠ 0,
        √((1 + meanCos k) / (1 - meanCos k)) * max (meanCos k) 0 +
      1 / (2 * β) * ∑ k : Torus d (2 * m) with k ≠ 0,
        1 / dispersion nearestNeighbour k * max (meanCos k) 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk0 : k ≠ 0 := (Finset.mem_filter.mp hk).2
    have hĜ0 : 0 ≤ Ĝ k :=
      cosTransform_spinCorrelation_nonneg n β (neighbourCoupling_neg c) k
    have hε : 0 < dispersion (neighbourCoupling c 2) k :=
      dispersion_neighbourCoupling_pos (h2 ▸ one_pos) hk0
    have hĜle : Ĝ k ≤ _ := cosTransform_spinCorrelation_le n hβ (J := neighbourCoupling c)
      (isReflectionPositiveCoupling_neighbourCoupling h0)
      (isReflectionPositiveCoupling_neg_neighbourCoupling h1')
      (isReflectionPositiveCoupling_neighbourCoupling (h2 ▸ zero_le_one))
      (neighbourCoupling_neg c) hε
    rw [hsq, neighbourCoupling_two h2] at hĜle
    have hu1 := meanCos_lt_one hk0
    have hu : 0 < 1 - meanCos k := by linarith
    rcases le_total (meanCos k) 0 with hneg | hpos
    · rw [max_eq_right hneg]
      have := mul_nonpos_of_nonpos_of_nonneg hneg hĜ0
      simpa using this
    · rw [max_eq_left hpos]
      have hroot : √((α - γ * meanCos k) / (1 - meanCos k)) ≤
          √α * √((1 + meanCos k) / (1 - meanCos k)) := by
        rw [← Real.sqrt_mul hα0, ← mul_div_assoc]
        refine Real.sqrt_le_sqrt ?_
        gcongr
        nlinarith [(abs_le.mp hγ).1]
      calc meanCos k * Ĝ k ≤ meanCos k * (1 / 2 * (√α * √((1 + meanCos k) / (1 - meanCos k))) +
            1 / (2 * β * dispersion nearestNeighbour k)) := by
            gcongr
            exact hĜle.trans (by gcongr)
        _ = _ := by rw [one_div_mul_eq_div (2 * β), ← div_div]; ring
  have hItilde : latticeSumPos d m = 1 / ((2 * m : ℕ) : ℝ) ^ d *
      ∑ k : Torus d (2 * m) with k ≠ 0,
        √((1 + meanCos k) / (1 - meanCos k)) * max (meanCos k) 0 := by
    simp only [latticeSumPos, dispersion_ratio]
  rw [havg, hItilde]
  have h := mul_le_mul_of_nonneg_left hterm (one_div_pos.mpr hL).le
  have e1 : ∀ x : ℝ, √α * (√α / x) = α / x := fun x ↦ by
    rw [← mul_div_assoc, Real.mul_self_sqrt hα0]
  have e2 : ∀ x : ℝ, 1 / (2 * β * ((2 * m : ℕ) : ℝ) ^ d) * x =
      1 / ((2 * m : ℕ) : ℝ) ^ d * (1 / (2 * β) * x) := fun x ↦ by
    rw [← mul_assoc, div_mul_div_comm, one_mul, mul_comm (2 * β)]
  rw [mul_sub, e1, e2]
  linarith

end NeighbourBounds

end ManyBody
