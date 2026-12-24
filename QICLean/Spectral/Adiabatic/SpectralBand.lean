/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.Irreducible
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances

/-!
# A finite band of the spectrum and the commutator equation

Let `h` be a self-adjoint element of a C⋆-algebra whose spectrum in `[a, b]` is a finite set `S` at
distance at least `g > 0` from the rest of the spectrum, and let `p` be the spectral projection of
`[a, b]`. The equation `h z - z h = x` for `x` in the block `(1 - p) A p` has exactly one solution
`z` in this block, and `‖z‖ ≤ √m ‖x‖ / g`, where `m` is the number of elements of `S`.

## Main results

* `Adiabatic.IsBand.norm_le_of_commutator` — the bound on `z`.
* `Adiabatic.IsBand.isUnit_blockCommutator` — the solution depends on `h`, `p` and `x` through the
  inverse of one operator on `A`.

## References

* S. Jansen, M.-B. Ruskai, R. Seiler, *Bounds for the adiabatic approximation with applications to
  quantum computation*, J. Math. Phys. 48, 102111 (2007), arXiv:quant-ph/0603175, Section III.B and
  Lemma 8 (there the solution is a contour integral).
-/

@[expose] public section

open Set Filter Topology

namespace Adiabatic

variable {A : Type*} [CStarAlgebra A]

/-- The spectral projection of `h` for the interval `[a, b]`. -/
noncomputable def bandProj (h : A) (a b : ℝ) : A := cfc (indicator (Icc a b) (1 : ℝ → ℝ)) h

/-- The spectrum of the self-adjoint element `h` in `[a, b]` is the finite set `S`, at distance at
least `g > 0` from the rest of the spectrum. -/
structure IsBand (h : A) (a b : ℝ) (S : Finset ℝ) (g : ℝ) : Prop where
  selfAdjoint : IsSelfAdjoint h
  mem_iff : ∀ x, x ∈ S ↔ x ∈ spectrum ℝ h ∧ x ∈ Icc a b
  gap_pos : 0 < g
  gap : ∀ x ∈ S, ∀ y ∈ spectrum ℝ h, y ∉ Icc a b → g ≤ |y - x|

/-- The operator `y ↦ y - q y p + q (h₁ y - y h₂) p`. -/
noncomputable def blockCommutator (h₁ q h₂ p : A) : A →L[ℂ] A :=
  1 - ContinuousLinearMap.mulLeftRight ℂ A q p +
    (ContinuousLinearMap.mulLeftRight ℂ A (q * h₁) p -
      ContinuousLinearMap.mulLeftRight ℂ A q (h₂ * p))

theorem blockCommutator_apply (h₁ q h₂ p y : A) :
    blockCommutator h₁ q h₂ p y = y - q * y * p + q * (h₁ * y - y * h₂) * p := by
  simp [blockCommutator, mul_assoc, mul_sub, sub_mul]

variable {h : A} {a b g : ℝ} {S : Finset ℝ}

/-- The spectral projection of one value. -/
noncomputable def pointProj (h : A) (x : ℝ) : A := cfc (indicator {x} (1 : ℝ → ℝ)) h

/-- The resolvent at `x` of the part of `h` outside `[a, b]`. -/
noncomputable def outerResolvent (h : A) (a b x : ℝ) : A :=
  cfc (indicator (Icc a b)ᶜ fun y ↦ (y - x)⁻¹) h

namespace IsBand

/-- A function is continuous on the spectrum if it is continuous outside the band. -/
theorem continuousOn (hB : IsBand h a b S g) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)ᶜ) :
    ContinuousOn f (spectrum ℝ h) := by
  intro x hx
  by_cases hxI : x ∈ Icc a b
  · have hxS : x ∈ S := (hB.mem_iff x).mpr ⟨hx, hxI⟩
    have h1 : ∀ᶠ y in 𝓝 x, y ∉ (S.erase x : Set ℝ) :=
      (S.erase x).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    have h2 : ∀ᶠ y in 𝓝[spectrum ℝ h] x, f y = f x := by
      filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds (Metric.ball_mem_nhds x hB.gap_pos),
        self_mem_nhdsWithin] with y hy1 hy2 hy3
      by_cases hyI : y ∈ Icc a b
      · have := (hB.mem_iff y).mpr ⟨hy3, hyI⟩
        have hyx : y = x := by
          by_contra hne
          exact hy1 (by simp [hne, this])
        rw [hyx]
      · exact absurd (Metric.mem_ball.mp hy2) (by
          rw [Real.dist_eq]; exact not_lt.mpr (hB.gap x hxS y hy3 hyI))
    exact tendsto_const_nhds.congr' (h2.mono fun y hy ↦ hy.symm)
  · exact (hf.continuousAt (isClosed_Icc.isOpen_compl.mem_nhds hxI)).continuousWithinAt

theorem continuousOn_band (hB : IsBand h a b S g) :
    ContinuousOn (indicator (Icc a b) (1 : ℝ → ℝ)) (spectrum ℝ h) :=
  hB.continuousOn ((continuousOn_const (c := (0 : ℝ))).congr fun _ hx ↦ indicator_of_notMem hx _)

theorem continuousOn_point (hB : IsBand h a b S g) {x : ℝ} (hx : x ∈ S) :
    ContinuousOn (indicator {x} (1 : ℝ → ℝ)) (spectrum ℝ h) :=
  hB.continuousOn ((continuousOn_const (c := (0 : ℝ))).congr fun y hy ↦
    indicator_of_notMem (fun hyx ↦ hy (by
      rw [mem_singleton_iff.mp hyx]; exact ((hB.mem_iff x).mp hx).2)) _)

theorem continuousOn_outer (hB : IsBand h a b S g) {x : ℝ} (hx : x ∈ S) :
    ContinuousOn (indicator (Icc a b)ᶜ fun y ↦ (y - x)⁻¹) (spectrum ℝ h) := by
  refine hB.continuousOn (ContinuousOn.congr (f := fun y ↦ (y - x)⁻¹) ?_ fun y hy ↦
    indicator_of_mem hy _)
  refine (continuousOn_id.sub continuousOn_const).inv₀ fun y hy h0 ↦ hy ?_
  have h1 : y = x := sub_eq_zero.mp h0
  rw [h1]
  exact ((hB.mem_iff x).mp hx).2

theorem bandProj_selfAdjoint : IsSelfAdjoint (bandProj h a b) := cfc_predicate _ _

theorem pointProj_selfAdjoint (x : ℝ) : IsSelfAdjoint (pointProj h x) := cfc_predicate _ _

theorem bandProj_mul_self (hB : IsBand h a b S g) :
    bandProj h a b * bandProj h a b = bandProj h a b := by
  rw [bandProj, ← cfc_mul _ _ h hB.continuousOn_band hB.continuousOn_band]
  exact cfc_congr fun y _ ↦ by by_cases hy : y ∈ Icc a b <;> simp [hy]

theorem commute_cfc (f : ℝ → ℝ) : Commute h (cfc f h) := ((Commute.refl h).cfc_real f).symm

theorem commute_bandProj : Commute h (bandProj h a b) := commute_cfc _

theorem one_sub_bandProj (hB : IsBand h a b S g) :
    1 - bandProj h a b = cfc (indicator (Icc a b)ᶜ (1 : ℝ → ℝ)) h := by
  have hs := hB.selfAdjoint
  rw [bandProj, ← cfc_const_one ℝ h, ← cfc_sub _ _ h continuousOn_const hB.continuousOn_band]
  exact cfc_congr fun y _ ↦ by by_cases hy : y ∈ Icc a b <;> simp [hy]

theorem pointProj_mul_self (hB : IsBand h a b S g) {x : ℝ} (hx : x ∈ S) :
    pointProj h x * pointProj h x = pointProj h x := by
  rw [pointProj, ← cfc_mul _ _ h (hB.continuousOn_point hx) (hB.continuousOn_point hx)]
  exact cfc_congr fun y _ ↦ by by_cases hy : y = x <;> simp [hy]

theorem mul_pointProj (hB : IsBand h a b S g) {x : ℝ} (hx : x ∈ S) :
    h * pointProj h x = (x : ℂ) • pointProj h x := by
  have hs := hB.selfAdjoint
  have h1 : h * pointProj h x = cfc (fun y ↦ y * indicator {x} (1 : ℝ → ℝ) y) h := by
    rw [cfc_mul (fun y ↦ y) _ h continuousOn_id (hB.continuousOn_point hx), cfc_id' ℝ h,
      pointProj]
  rw [h1, Complex.coe_smul, pointProj, ← cfc_smul x _ h (hB.continuousOn_point hx)]
  exact cfc_congr fun y _ ↦ by by_cases hy : y = x <;> simp [hy]

theorem pointProj_mul (hB : IsBand h a b S g) {x : ℝ} (hx : x ∈ S) :
    pointProj h x * h = (x : ℂ) • pointProj h x := by
  rw [← hB.mul_pointProj hx]
  exact (commute_cfc _).eq.symm

theorem sum_pointProj (hB : IsBand h a b S g) : ∑ x ∈ S, pointProj h x = bandProj h a b := by
  simp only [pointProj]
  rw [← cfc_sum _ h S fun x hx ↦ hB.continuousOn_point hx, bandProj]
  refine cfc_congr fun y hy ↦ ?_
  simp only [Finset.sum_apply, indicator_apply, mem_singleton_iff, Pi.one_apply]
  by_cases hyI : y ∈ Icc a b
  · simp [hyI, (hB.mem_iff y).mpr ⟨hy, hyI⟩]
  · have : y ∉ S := fun h' ↦ hyI ((hB.mem_iff y).mp h').2
    simp [hyI, this]

theorem outerResolvent_mul (hB : IsBand h a b S g) {x : ℝ} (hx : x ∈ S) :
    outerResolvent h a b x * (h - (x : ℂ) • 1) = 1 - bandProj h a b := by
  have hs := hB.selfAdjoint
  have hc := hB.continuousOn_outer hx
  have h1 : h - (x : ℂ) • (1 : A) = cfc (fun y ↦ y - x) h := by
    rw [cfc_sub (fun y ↦ y) (fun _ ↦ x) h, cfc_id' ℝ h, cfc_const x h,
      Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
  rw [hB.one_sub_bandProj, h1, outerResolvent, ← cfc_mul _ _ h hc (by fun_prop)]
  refine cfc_congr fun y _ ↦ ?_
  by_cases hy : y ∈ Icc a b
  · simp [hy]
  · have : y - x ≠ 0 := fun h0 ↦ hy (by rw [sub_eq_zero.mp h0]; exact ((hB.mem_iff x).mp hx).2)
    simp [hy, this]

theorem mul_outerResolvent (hB : IsBand h a b S g) {x : ℝ} (hx : x ∈ S) :
    (h - (x : ℂ) • 1) * outerResolvent h a b x = 1 - bandProj h a b := by
  rw [← hB.outerResolvent_mul hx]
  refine Commute.sub_left (commute_cfc _) ?_
  exact (Commute.one_left _).smul_left _

theorem norm_outerResolvent_le (hB : IsBand h a b S g) {x : ℝ} (hx : x ∈ S) :
    ‖outerResolvent h a b x‖ ≤ 1 / g := by
  have hg := hB.gap_pos
  refine norm_cfc_le (by positivity) fun y hy ↦ ?_
  by_cases hyI : y ∈ Icc a b
  · rw [indicator_of_notMem (by simpa using hyI)]; simpa using hg.le
  · rw [indicator_of_mem hyI, norm_inv, Real.norm_eq_abs, one_div]
    exact inv_anti₀ hg (hB.gap x hx y hy hyI)

/-- The outer block is not changed by the outer resolvents. -/
theorem outer_mul_outerResolvent (hB : IsBand h a b S g) {x : ℝ} (hx : x ∈ S) :
    (1 - bandProj h a b) * outerResolvent h a b x = outerResolvent h a b x := by
  have hc : ContinuousOn (indicator (Icc a b)ᶜ (1 : ℝ → ℝ)) (spectrum ℝ h) :=
    hB.continuousOn ((continuousOn_const (c := (1 : ℝ))).congr fun _ hy ↦ indicator_of_mem hy _)
  rw [hB.one_sub_bandProj, outerResolvent, ← cfc_mul _ _ h hc (hB.continuousOn_outer hx)]
  exact cfc_congr fun y _ ↦ by by_cases hy : y ∈ Icc a b <;> simp [hy]

theorem pointProj_mul_bandProj (hB : IsBand h a b S g) {x : ℝ} (hx : x ∈ S) :
    pointProj h x * bandProj h a b = pointProj h x := by
  rw [bandProj, pointProj, ← cfc_mul _ _ h (hB.continuousOn_point hx) hB.continuousOn_band]
  refine cfc_congr fun y _ ↦ ?_
  by_cases hy : y = x
  · subst hy; simp [((hB.mem_iff y).mp hx).2]
  · simp [hy]

/-- The bound on the solution of the commutator equation. -/
theorem norm_le_of_commutator (hB : IsBand h a b S g) {z : A}
    (hz : (1 - bandProj h a b) * z * bandProj h a b = z) :
    ‖z‖ ≤ Real.sqrt S.card * ‖h * z - z * h‖ / g := by
  have hg := hB.gap_pos
  set p := bandProj h a b with hp
  set c := ‖h * z - z * h‖ with hc
  have hqz : (1 - p) * z = z := by
    have hpp : (1 - p) * (1 - p) = 1 - p := by
      have := hB.bandProj_mul_self
      rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, one_mul, this]; abel
    conv_lhs => rw [← hz, ← mul_assoc, ← mul_assoc, hpp]
    exact hz
  have hzp : z * p = z := by
    conv_lhs => rw [← hz, mul_assoc _ p p, hB.bandProj_mul_self]
    exact hz
  have h1 (x : ℝ) (hx : x ∈ S) : ‖z * pointProj h x‖ ≤ c / g := by
    have h2 : z * pointProj h x =
        outerResolvent h a b x * (h * z - z * h) * pointProj h x := by
      have h3 : (h * z - z * h) * pointProj h x = (h - (x : ℂ) • 1) * (z * pointProj h x) := by
        rw [sub_mul, sub_mul, mul_assoc z h, hB.mul_pointProj hx, mul_smul_comm, smul_mul_assoc,
          one_mul, mul_assoc]
      rw [mul_assoc, h3, ← mul_assoc, hB.outerResolvent_mul hx, ← mul_assoc, hqz]
    rw [h2]
    have h4 : ‖pointProj h x‖ ≤ 1 := by
      refine norm_cfc_le zero_le_one fun y _ ↦ ?_
      by_cases hy : y = x <;> simp [hy]
    calc _ ≤ ‖outerResolvent h a b x‖ * c * ‖pointProj h x‖ :=
          (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ 1 / g * c * 1 := by gcongr; exact hB.norm_outerResolvent_le hx
      _ = c / g := by ring
  have h5 : z * star z = ∑ x ∈ S, (z * pointProj h x) * star (z * pointProj h x) := by
    have h6 : z * star z = ∑ x ∈ S, z * pointProj h x * star z := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hB.sum_pointProj, hzp]
    rw [h6]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [star_mul, (pointProj_selfAdjoint x).star_eq, ← mul_assoc,
      mul_assoc z _ (pointProj h x), hB.pointProj_mul_self hx]
  have h7 : ‖z‖ ^ 2 ≤ S.card * (c / g) ^ 2 := by
    rw [sq, ← CStarRing.norm_self_mul_star, h5]
    calc _ ≤ ∑ x ∈ S, ‖(z * pointProj h x) * star (z * pointProj h x)‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ S, (c / g) ^ 2 := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          rw [CStarRing.norm_self_mul_star, ← sq]
          exact pow_le_pow_left₀ (norm_nonneg _) (h1 x hx) 2
      _ = _ := by simp
  have h8 : 0 ≤ c / g := by positivity
  calc ‖z‖ ≤ Real.sqrt (S.card * (c / g) ^ 2) := Real.le_sqrt_of_sq_le h7
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq h8]; ring

/-- The operator of the commutator equation is invertible. -/
theorem isUnit_blockCommutator (hB : IsBand h a b S g) :
    IsUnit (blockCommutator h (1 - bandProj h a b) h (bandProj h a b)) := by
  set p := bandProj h a b with hp
  set q := 1 - p with hq
  have hpp : p * p = p := hB.bandProj_mul_self
  have hqq : q * q = q := by
    rw [hq, mul_sub, sub_mul, sub_mul, one_mul, mul_one, one_mul, hpp]; abel
  have hhp : h * p = p * h := commute_bandProj
  have hhq : h * q = q * h := by rw [hq, mul_sub, sub_mul, hhp, one_mul, mul_one]
  let T := blockCommutator h q h p
  let sol : A →L[ℂ] A := ∑ x ∈ S, ContinuousLinearMap.mulLeftRight ℂ A (outerResolvent h a b x)
    (pointProj h x)
  have hsol (y : A) : sol y = ∑ x ∈ S, outerResolvent h a b x * y * pointProj h x := by
    simp [sol]
  have hs1 (y : A) : q * sol y * p = sol y := by
    rw [hsol, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [mul_assoc (outerResolvent h a b x), ← mul_assoc q, hB.outer_mul_outerResolvent hx,
      mul_assoc, mul_assoc, hB.pointProj_mul_bandProj hx]
  have hs2 (y : A) : h * sol y - sol y * h = q * y * p := by
    rw [hsol, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, hp, ← hB.sum_pointProj,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [mul_assoc _ _ h, hB.pointProj_mul hx, hq, hp, ← hB.mul_outerResolvent hx]
    simp only [sub_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_assoc]
  have hinj (y : A) (hy : T y = 0) : y = 0 := by
    have h1 : y - q * y * p + q * (h * y - y * h) * p = 0 := by
      rw [← blockCommutator_apply]; exact hy
    have h2 : q * y * p = y := by
      have h3 : y = q * y * p - q * (h * y - y * h) * p := by
        rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← h1]; abel
      rw [h3]
      simp only [mul_sub, sub_mul, ← mul_assoc, hqq]
      simp only [mul_assoc, hpp]
    have h4 : h * y - y * h = 0 := by
      have h5 : q * (h * y - y * h) * p = h * y - y * h := by
        conv_rhs => rw [← h2]
        simp only [mul_sub, sub_mul, mul_assoc, ← hhp]
        simp only [← mul_assoc, hhq]
      rw [h2, sub_self, zero_add, h5] at h1
      exact h1
    have h6 := hB.norm_le_of_commutator (z := y) h2
    rw [h4, norm_zero, mul_zero, zero_div] at h6
    exact norm_le_zero_iff.mp h6
  let N : A →L[ℂ] A := 1 - ContinuousLinearMap.mulLeftRight ℂ A q p + sol
  have hTN (y : A) : T (N y) = y := by
    have h1 : N y = y - q * y * p + sol y := by simp [N]
    have h2 : q * (y - q * y * p) * p = 0 := by
      simp only [mul_sub, sub_mul, ← mul_assoc, hqq]
      simp only [mul_assoc, hpp, sub_self]
    have h3 : q * (h * (y - q * y * p) - (y - q * y * p) * h) * p = 0 := by
      have e1 : q * (h * (y - q * y * p)) * p = h * (q * (y - q * y * p) * p) := by
        simp only [← mul_assoc, hhq]
      have e2 : q * ((y - q * y * p) * h) * p = q * (y - q * y * p) * p * h := by
        simp only [mul_assoc, hhp]
      rw [mul_sub, sub_mul, e1, e2, h2, mul_zero, zero_mul, sub_zero]
    have h4 : T (y - q * y * p) = y - q * y * p := by
      change blockCommutator h q h p _ = _
      rw [blockCommutator_apply, h2, h3, sub_zero, add_zero]
    have h5 : T (sol y) = q * y * p := by
      change blockCommutator h q h p _ = _
      rw [blockCommutator_apply, hs1, hs2, sub_self, zero_add, ← mul_assoc, ← mul_assoc, hqq,
        mul_assoc _ p p, hpp]
    rw [h1, map_add, h4, h5, sub_add_cancel]
  refine ⟨⟨T, N, ContinuousLinearMap.ext hTN, ContinuousLinearMap.ext fun y ↦ ?_⟩, rfl⟩
  refine sub_eq_zero.mp (hinj _ ?_)
  rw [map_sub]
  change T (N (T y)) - T y = 0
  rw [hTN, sub_self]

end IsBand

end Adiabatic
