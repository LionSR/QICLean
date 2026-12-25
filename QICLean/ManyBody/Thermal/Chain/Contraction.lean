/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.Chain.Transfer
import QICLean.Analysis.TraceInequality.TraceMulBound
import QICLean.ManyBody.Sites.Twirl
import QICLean.Channel.KrausMap.ConditionNumberInterpolation
import QICLean.Entropy.Relative.LiebTraceExponential
import QICLean.ManyBody.Thermal.Chain.RegionTrace
import QICLean.ManyBody.Thermal.GeneralizedCovariance

/-!
# Decay of correlations between neighbouring layers

The transfer map of a one-dimensional thermal state contracts the difference of two regular
operators of equal mass: subtracting from the image of one of them a fixed fraction of the image of
the other leaves a regular positive operator of smaller mass. Iterating this, the state on the
positions after a long gap does not depend on what is measured before the gap.

## Main definitions

* `ManyBody.Interaction.IsLayered`: a Hermitian interaction between equal or neighbouring positions,
  with bounded strength and bounded dimension at each position.

## Main results

* `ManyBody.Interaction.exists_norm_covariance_le`: exponential decay of correlations, with
  constants that depend only on the strength and the dimension bounds.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Finset Matrix Filter

namespace ManyBody.Interaction

/-- Choice of the regularity constant and of the length of a step. -/
private theorem exists_transfer_constants {u κ q θ K₀ : ℝ} (hu : 1 ≤ u) (hq : 0 ≤ q)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hqθ : q * θ < 1) :
    ∃ K : ℝ, 1 ≤ K ∧ 2 * K₀ ≤ K ∧ ∃ ℓ : ℕ, 0 < ℓ ∧
      (∃ n : ℕ, 0 < n ∧ 2 * u ^ 2 * (2 * u * κ * (u ^ 4 * q ^ (n + 1) +
        (u ^ 4 * q ^ (n + 1) + 1) * (K * θ ^ n)) + u ^ 2 * K * θ ^ ℓ) ≤ K / 2) ∧
      ∃ n N : ℕ, 0 < n ∧ 0 < N ∧ n + N + 2 ≤ ℓ ∧
        (u ^ 4)⁻¹ / 2 ≤ (u ^ 4)⁻¹ * (1 - K * θ ^ n) - u ^ 2 * (2 * u * κ * θ ^ N *
          (u ^ 4 * q ^ (n + 1) + (u ^ 4 * q ^ (n + 1) + 1) * (K * θ ^ n)) +
            u ^ 2 * (K * θ ^ n)) := by
  have hu0 : 0 < u := by linarith
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ1
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hq hθ.le) hqθ
  have h3 : Tendsto (fun n : ℕ ↦ 4 * u ^ 3 * κ * (u ^ 4 * q * (q * θ) ^ n + θ ^ n)) atTop
      (nhds 0) := by
    simpa using ((h2.const_mul (u ^ 4 * q)).add h1).const_mul (4 * u ^ 3 * κ)
  obtain ⟨n, hn, hn0⟩ := ((h3.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8)).and
    (eventually_gt_atTop 0)).exists
  set K := max 1 (max (2 * K₀) (32 * u ^ 3 * κ * (u ^ 4 * q ^ (n + 1))))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK2 : 2 * K₀ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK3 : 32 * u ^ 3 * κ * (u ^ 4 * q ^ (n + 1)) ≤ K :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hv : 0 < (u ^ 4)⁻¹ := by positivity
  obtain ⟨n', hn', hn0'⟩ := (((show Tendsto (fun n : ℕ ↦ ((u ^ 4)⁻¹ + u ^ 4) * K * θ ^ n) atTop
    (nhds 0) by simpa using h1.const_mul (((u ^ 4)⁻¹ + u ^ 4) * K)).eventually_le_const
      (by positivity : 0 < (u ^ 4)⁻¹ / 4)).and (eventually_gt_atTop 0)).exists
  set M := u ^ 4 * q ^ (n' + 1) + (u ^ 4 * q ^ (n' + 1) + 1) * (K * θ ^ n')
  obtain ⟨N, hN, hN0⟩ := (((show Tendsto (fun N : ℕ ↦ 2 * u ^ 3 * κ * M * θ ^ N) atTop
    (nhds 0) by simpa using h1.const_mul (2 * u ^ 3 * κ * M)).eventually_le_const
      (by positivity : 0 < (u ^ 4)⁻¹ / 4)).and (eventually_gt_atTop 0)).exists
  obtain ⟨ℓ, hℓ, hℓ0⟩ := (((show Tendsto (fun ℓ : ℕ ↦ 2 * u ^ 4 * θ ^ ℓ) atTop
    (nhds 0) by simpa using h1.const_mul (2 * u ^ 4)).eventually_le_const
      (by norm_num : (0 : ℝ) < 1 / 8)).and (eventually_ge_atTop (n' + N + 2))).exists
  refine ⟨K, hK1, hK2, ℓ, by omega, ⟨n, hn0, ?_⟩, n', N, hn0', hN0, hℓ0, ?_⟩
  · have e1 := mul_le_mul_of_nonneg_left hn (by linarith : 0 ≤ K)
    have e2 := mul_le_mul_of_nonneg_left hℓ (by linarith : 0 ≤ K)
    calc _ = 32 * u ^ 3 * κ * (u ^ 4 * q ^ (n + 1)) / 8 +
          K * (4 * u ^ 3 * κ * (u ^ 4 * q * (q * θ) ^ n + θ ^ n)) + K * (2 * u ^ 4 * θ ^ ℓ) := by
          rw [mul_pow]
          ring
      _ ≤ K / 8 + K * (1 / 8) + K * (1 / 8) := by gcongr
      _ ≤ _ := by linarith
  · calc (u ^ 4)⁻¹ / 2 ≤
          (u ^ 4)⁻¹ - ((u ^ 4)⁻¹ + u ^ 4) * K * θ ^ n' - 2 * u ^ 3 * κ * M * θ ^ N := by linarith
      _ = _ := by ring

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {S : ι → Finset V}
  {Φ : Interaction X S} {pos : V → ℕ} {J : ℝ} {k m : ℕ} {D : ℕ}

theorem IsRegular.mono (hΦ : ∀ i, (Φ.term i).IsHermitian) {θ K K' : ℝ} (hθ : 0 < θ) (h : K ≤ K')
    {G : Matrix (Config X) (Config X) ℂ} (hG : Φ.IsRegular pos θ K k G) :
    Φ.IsRegular pos θ K' k G := by
  refine ⟨hG.mem, hG.nonneg, fun N hN ↦ (hG.approx N hN).trans ?_⟩
  have h1 := mass_nonneg (Φ := Φ) (pos := pos) (k := k) hΦ hG.nonneg
  have h2 := mass_nonneg (Φ := Φ) (pos := pos) (k := k) hΦ zero_le_one
  gcongr

/-- The class of systems with given strength and dimension bounds. -/
structure IsLayered (Φ : Interaction X S) (pos : V → ℕ) (J : ℝ) (D : ℕ) : Prop where
  isHermitian : ∀ i, (Φ.term i).IsHermitian
  pos_le : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, pos x ≤ pos y + 1
  sum_norm_le : ∀ j, ∑ i with ∃ x ∈ S i, pos x = j, ‖Φ.term i‖ ≤ J
  prod_card_le : ∀ j, ∏ v with pos v = j, Fintype.card (X v) ≤ D

/-- The pairing of an operator from `k` on with an operator. -/
private noncomputable def pairing (Φ : Interaction X S) (pos : V → ℕ) (k : ℕ)
    (G C : Matrix (Config X) (Config X) ℂ) : ℂ :=
  (halfExp (Φ.fromHam pos k) * G * halfExp (Φ.fromHam pos k) * C).trace

private theorem mass_eq_of_pairing {G G' : Matrix (Config X) (Config X) ℂ} {k' : ℕ}
    (h : pairing Φ pos k G 1 = pairing Φ pos k' G' 1) : Φ.mass pos k G = Φ.mass pos k' G' := by
  simp only [pairing, mul_one] at h
  rw [mass, mass, normTr, normTr, h]

/-- One step of the contraction, with constants that depend only on `J` and `D`. -/
private theorem exists_contraction_step (hJ0 : 0 ≤ J) (hD0 : 0 < D) (K₀ : ℝ → ℝ) :
    ∃ θ K η : ℝ, ∃ ℓ : ℕ, 0 < θ ∧ θ < 1 ∧ 2 * K₀ θ ≤ K ∧ 0 < η ∧ η < 1 ∧ 0 < ℓ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {S : ι → Finset V} [Nonempty (Config X)]
        {Φ : Interaction X S} {pos : V → ℕ}, Φ.IsLayered pos J D → ∀ k : ℕ,
        ∀ F R : Matrix (Config X) (Config X) ℂ, Φ.IsRegular pos θ (K / 2) k F →
          Φ.IsRegular pos θ K k R → 0 < Φ.mass pos k F →
        ∃ F' R' : Matrix (Config X) (Config X) ℂ, ∃ a : ℝ,
          Φ.IsRegular pos θ (K / 2) (k + ℓ) F' ∧ Φ.IsRegular pos θ K (k + ℓ) R' ∧
          Φ.mass pos (k + ℓ) R' = (1 - η) * Φ.mass pos k R ∧
          ∀ C ∈ supportedOperators X (fromRegion pos (k + ℓ)),
            pairing Φ pos (k + ℓ) F' C = pairing Φ pos k F C ∧
            pairing Φ pos k R C = a * pairing Φ pos (k + ℓ) F' C + pairing Φ pos (k + ℓ) R' C := by
  set u := cutBound J
  have hu := one_le_cutBound hJ0
  set q := D * Real.exp (2 * J)
  have hq : 0 < q := by positivity
  set θ := 1 / (2 * (q + 1))
  have hθ : 0 < θ := by positivity
  have hθ1 : θ < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hqθ : q * θ < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  obtain ⟨K, hK1, hK2, ℓ, hℓ, ⟨n, hn, hreg⟩, n', N, hn', hN, hℓ', hlow⟩ :=
    exists_transfer_constants (K₀ := K₀ θ) (κ := cutTail J θ) hu hq.le hθ hθ1 hqθ
  set c := (u ^ 4)⁻¹ / 2
  have hc : 0 < c := by positivity
  set B := windowBound J D 2 + (windowBound J D 2 + 1) * (K * θ ^ 1)
  have hB : 0 ≤ B := by
    have := windowBound_nonneg J D 2
    positivity
  set η := min (1 / 3) (c / (B + 1))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη3 : η ≤ 1 / 3 := min_le_left _ _
  have hηB : η * B ≤ c := by
    calc η * B ≤ c / (B + 1) * (B + 1) := by
          gcongr
          · exact min_le_right _ _
          · linarith
      _ = c := div_mul_cancel₀ _ (by positivity)
  refine ⟨θ, K, η, ℓ, hθ, hθ1, hK2, hη, by linarith, hℓ, ?_⟩
  intro V _ _ X _ _ ι _ S _ Φ pos h k F R hF hR hFpos
  have hK0 : 0 ≤ K := by linarith
  have hΦ := h.isHermitian
  obtain ⟨T, hTsub, hTpair, hTreg, hTlow⟩ :=
    exists_transfer hΦ h.pos_le h.sum_norm_le h.prod_card_le k ℓ
  have hmass (G : Matrix (Config X) (Config X) ℂ) : Φ.mass pos (k + ℓ) (T G) = Φ.mass pos k G :=
    mass_eq_of_pairing (hTpair G 1 (one_mem _))
  have hTreg' (G : Matrix (Config X) (Config X) ℂ) (hG : Φ.IsRegular pos θ K k G) :
      Φ.IsRegular pos θ (K / 2) (k + ℓ) (T G) :=
    (hTreg θ K hθ hθ1.le hK0 G hG n hn).mono hΦ hθ hreg
  have hF' := hTreg' F (hF.mono hΦ hθ (by linarith))
  have hTR := hTreg' R hR
  have hw := mass_one_pos (Φ := Φ) (pos := pos) (k := k + ℓ) hΦ
  have hgR := mass_nonneg (Φ := Φ) (pos := pos) (k := k) hΦ hR.nonneg
  set f := Φ.mass pos k F
  set g := Φ.mass pos k R
  set w := Φ.mass pos (k + ℓ) 1
  have ha : 0 ≤ η * g / f := by positivity
  have hlowR : (c * (g / w)) • (1 : Matrix (Config X) (Config X) ℂ) ≤ T R := by
    refine (smul_le_smul_of_nonneg_right ?_ zero_le_one).trans
      (hTlow θ K hθ hθ1.le hK0 R hR n' N hn' hN hℓ')
    gcongr
    exact hlow
  have hupF : (η * g / f) • T F ≤ (c * (g / w)) • (1 : Matrix (Config X) (Config X) ℂ) := by
    have h1 := (hF'.mono hΦ hθ (by linarith : K / 2 ≤ K)).norm_le hΦ h.pos_le h.sum_norm_le
      h.prod_card_le one_pos
    rw [hmass] at h1
    have h2 := (nonneg_iff_posSemidef.1 hF'.nonneg).isHermitian.le_norm_smul_one
    refine (smul_le_smul_of_nonneg_left h2 ha).trans ?_
    rw [smul_smul]
    refine smul_le_smul_of_nonneg_right ?_ zero_le_one
    calc η * g / f * ‖T F‖ ≤ η * g / f * (B * (f / w)) := by gcongr
      _ = (η * B) * (g / w) := by field_simp
      _ ≤ _ := by gcongr
  refine ⟨T F, T R - (η * g / f) • T F, η * g / f, hF', ?_, ?_, fun C hC ↦ ⟨hTpair F C hC, ?_⟩⟩
  · have hm : Φ.mass pos (k + ℓ) (T R - (η * g / f) • T F) = (1 - η) * g := by
      rw [mass_sub, mass_smul, hmass, hmass, div_mul_cancel₀ _ hFpos.ne']
      ring
    refine ⟨sub_mem hTR.mem ?_, sub_nonneg.2 (hupF.trans hlowR), fun N hN ↦ ?_⟩
    · rw [← Complex.coe_smul]
      exact Subalgebra.smul_mem (supportedOperators X _).toSubalgebra hF'.mem _
    rw [hm]
    have h1 := hTR.approx N hN
    have h2 := hF'.approx N hN
    rw [hmass] at h1 h2
    have he : regionExpectation (betweenRegion pos (k + ℓ) (k + ℓ + N + 1))
        (T R - (η * g / f) • T F) =
        regionExpectation (betweenRegion pos (k + ℓ) (k + ℓ + N + 1)) (T R) -
          (η * g / f) • regionExpectation (betweenRegion pos (k + ℓ) (k + ℓ + N + 1)) (T F) := by
      rw [regionExpectation_sub, ← Complex.coe_smul, regionExpectation_smul, Complex.coe_smul]
    rw [he, sub_sub_sub_comm, ← smul_sub]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg ha]
    calc _ ≤ K / 2 * θ ^ N * (g / w) + η * g / f * (K / 2 * θ ^ N * (f / w)) := by gcongr
      _ = K * θ ^ N * (g / w) * ((1 + η) / 2) := by field_simp
      _ ≤ K * θ ^ N * (g / w) * (1 - η) := by
          gcongr
          linarith
      _ = _ := by ring
  · rw [mass_sub, mass_smul, hmass, hmass, div_mul_cancel₀ _ hFpos.ne']
    ring
  · rw [pairing, pairing, pairing, ← hTpair R C hC]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, trace_sub, trace_smul,
      Complex.real_smul]
    ring

private theorem norm_pairing_le [Nonempty (Config X)] (hΦ : ∀ i, (Φ.term i).IsHermitian)
    {G : Matrix (Config X) (Config X) ℂ} (hG : 0 ≤ G) (C : Matrix (Config X) (Config X) ℂ) :
    ‖pairing Φ pos k G C‖ ≤ Fintype.card (Config X) * Φ.mass pos k G * ‖C‖ := by
  have h := star_right_conjugate_nonneg hG (halfExp (Φ.fromHam pos k))
  rw [star_eq_conjTranspose, conjTranspose_halfExp (isHermitian_fromHam hΦ k)] at h
  refine ((nonneg_iff_posSemidef.1 h).norm_trace_mul_le C).trans_eq ?_
  rw [mass, normTr, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- **Exponential decoupling.** With constants that depend only on `J` and `D`: if two regular
operators at the cut `k` are paired with an operator `C` supported on the positions from `k + n ℓ`
on, then the ratio of the pairings depends on `C` through the total masses only, up to an error
proportional to `(1 - η)^n`. -/
private theorem exists_decoupling (hJ0 : 0 ≤ J) (hD0 : 0 < D) (K₀ : ℝ → ℝ) :
    ∃ θ η : ℝ, ∃ ℓ : ℕ, 0 < θ ∧ θ < 1 ∧ 0 < η ∧ η < 1 ∧ 0 < ℓ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {S : ι → Finset V} [Nonempty (Config X)]
        {Φ : Interaction X S} {pos : V → ℕ}, Φ.IsLayered pos J D → ∀ k : ℕ,
        ∀ F G : Matrix (Config X) (Config X) ℂ, Φ.IsRegular pos θ (K₀ θ) k F →
          Φ.IsRegular pos θ (K₀ θ) k G → 0 < Φ.mass pos k F → ∀ n : ℕ,
        ∀ C ∈ supportedOperators X (fromRegion pos (k + n * ℓ)),
          ‖pairing Φ pos k G C * pairing Φ pos k F 1 - pairing Φ pos k G 1 * pairing Φ pos k F C‖ ≤
            2 * (1 - η) ^ n * ‖C‖ * ((Fintype.card (Config X) * Φ.mass pos k G) *
              (Fintype.card (Config X) * Φ.mass pos k F)) := by
  obtain ⟨θ, K, η, ℓ, hθ, hθ1, hK, hη, hη1, hℓ, hstep⟩ := exists_contraction_step hJ0 hD0 K₀
  refine ⟨θ, η, ℓ, hθ, hθ1, hη, hη1, hℓ, ?_⟩
  intro V _ _ X _ _ ι _ S _ Φ pos h k F G hF hG hFpos n C hC
  have hΦ := h.isHermitian
  have hK' : K₀ θ ≤ K / 2 := by linarith
  have hw := mass_one_pos (Φ := Φ) (pos := pos) (k := k) hΦ
  have hKG : K₀ θ * θ ^ 1 * (Φ.mass pos k F / Φ.mass pos k 1) ≥ 0 :=
    (norm_nonneg _).trans (hF.approx 1 one_pos)
  have hK₀ : 0 ≤ K₀ θ := by
    have h1 : 0 < θ ^ 1 * (Φ.mass pos k F / Φ.mass pos k 1) := by positivity
    rw [mul_assoc] at hKG
    exact nonneg_of_mul_nonneg_left hKG h1
  have key : ∀ n : ℕ, ∃ F' R' : Matrix (Config X) (Config X) ℂ, ∃ a : ℝ,
      Φ.IsRegular pos θ (K / 2) (k + n * ℓ) F' ∧ Φ.IsRegular pos θ K (k + n * ℓ) R' ∧
      Φ.mass pos (k + n * ℓ) R' = (1 - η) ^ n * Φ.mass pos k G ∧
      0 < Φ.mass pos (k + n * ℓ) F' ∧
      ∀ C ∈ supportedOperators X (fromRegion pos (k + n * ℓ)),
        pairing Φ pos (k + n * ℓ) F' C = pairing Φ pos k F C ∧
        pairing Φ pos k G C =
          a * pairing Φ pos (k + n * ℓ) F' C + pairing Φ pos (k + n * ℓ) R' C := by
    intro n
    induction n with
    | zero =>
      rw [zero_mul, add_zero]
      exact ⟨F, G, 0, hF.mono hΦ hθ hK', hG.mono hΦ hθ (by linarith), by simp, hFpos,
        fun C _ ↦ ⟨rfl, by simp⟩⟩
    | succ n ih =>
      obtain ⟨F', R', a, h1, h2, h3, h4, h5⟩ := ih
      obtain ⟨F'', R'', a', g1, g2, g3, g5⟩ := hstep h (k + n * ℓ) F' R' h1 h2 h4
      rw [show k + (n + 1) * ℓ = k + n * ℓ + ℓ by ring]
      refine ⟨F'', R'', a + a', g1, g2, by rw [g3, h3]; ring, ?_, fun C hC ↦ ?_⟩
      · rwa [mass_eq_of_pairing (g5 1 (one_mem _)).1]
      · have hC' : C ∈ supportedOperators X (fromRegion pos (k + n * ℓ)) :=
          supportedOperators_mono (fun v hv ↦ by
            have := mem_fromRegion.1 hv
            exact mem_fromRegion.2 (by omega)) hC
        obtain ⟨e1, e2⟩ := h5 C hC'
        obtain ⟨e3, e4⟩ := g5 C hC
        refine ⟨e3.trans e1, ?_⟩
        rw [e2, e4, ← e3]
        push_cast
        ring
  obtain ⟨F', R', a, -, h2, h3, -, h5⟩ := key n
  obtain ⟨e1, e2⟩ := h5 C hC
  obtain ⟨e3, e4⟩ := h5 1 (one_mem _)
  rw [e2, e4, e1, e3]
  have hr (C : Matrix (Config X) (Config X) ℂ) :=
    norm_pairing_le (pos := pos) (k := k + n * ℓ) hΦ h2.nonneg C
  have hf (C : Matrix (Config X) (Config X) ℂ) :=
    norm_pairing_le (pos := pos) (k := k) hΦ hF.nonneg C
  simp only [h3] at hr
  have hg := mass_nonneg (Φ := Φ) (pos := pos) (k := k) hΦ hG.nonneg
  have hη' : 0 ≤ (1 - η) ^ n := pow_nonneg (by linarith) _
  calc _ = ‖pairing Φ pos (k + n * ℓ) R' C * pairing Φ pos k F 1 -
          pairing Φ pos (k + n * ℓ) R' 1 * pairing Φ pos k F C‖ := by
        congr 1
        ring
    _ ≤ ‖pairing Φ pos (k + n * ℓ) R' C‖ * ‖pairing Φ pos k F 1‖ +
          ‖pairing Φ pos (k + n * ℓ) R' 1‖ * ‖pairing Φ pos k F C‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ _ := add_le_add (mul_le_mul (hr C) (hf 1) (norm_nonneg _) (by positivity))
        (mul_le_mul (hr 1) (hf C) (norm_nonneg _) (by positivity))
    _ = _ := by
        rw [norm_one]
        ring

/-- The operator at the cut `m` that represents `e^{-H}` weighted by a positive operator on the
positions before `m`. -/
private theorem exists_initial [Nonempty (Config X)] (h : Φ.IsLayered pos J D) (m : ℕ)
    {Q : Matrix (Config X) (Config X) ℂ} (hQ : Q ∈ supportedOperators X (betweenRegion pos 0 m))
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ G : Matrix (Config X) (Config X) ℂ,
      Φ.IsRegular pos θ (4 * cutBound J ^ 3 * cutTail J θ) m G ∧
      ∀ C ∈ supportedOperators X (fromRegion pos m),
        pairing Φ pos m G C = (NormedSpace.exp (-Φ.hamiltonian) * (Qᴴ * Q * C)).trace := by
  have hΦ := h.isHermitian
  obtain ⟨U, U', hE, hUU, hUn, hUn', hUm, hW⟩ :=
    exists_cut (Φ := Φ) h.pos_le h.sum_norm_le (Nat.zero_le m)
  have hJ0 : 0 ≤ J := (sum_nonneg fun _ _ ↦ norm_nonneg _).trans (h.sum_norm_le 0)
  have hu1 := one_le_cutBound hJ0
  have hBh := conjTranspose_halfExp (isHermitian_betweenHam (pos := pos) hΦ 0 m)
  have hEm := conjTranspose_halfExp (isHermitian_fromHam (pos := pos) hΦ m)
  have hEk := conjTranspose_halfExp (isHermitian_fromHam (pos := pos) hΦ 0)
  have hc := commute_halfExp_between_from (Φ := Φ) (pos := pos) (k := 0) (m := m)
  have hBm : halfExp (Φ.betweenHam pos 0 m) ∈ supportedOperators X (betweenRegion pos 0 m) :=
    halfExp_mem (betweenHam_mem _ _)
  have hEmem : halfExp (Φ.fromHam pos m) ∈ supportedOperators X (fromRegion pos m) :=
    halfExp_mem (fromHam_mem _)
  have hd : Disjoint (betweenRegion pos 0 m) (fromRegion pos m) :=
    disjoint_betweenRegion_fromRegion _ _ _
  have hF2 : halfExp (Φ.fromHam pos 0) * halfExp (Φ.fromHam pos 0) =
      NormedSpace.exp (-Φ.hamiltonian) := by rw [halfExp_mul_halfExp, fromHam_zero]
  have hcutA := mass_cut_le hΦ h.pos_le h.sum_norm_le (Nat.zero_le m)
    (star_mul_self_nonneg Q) (mul_mem (star_mem hQ) hQ)
  have hwm := mass_one_pos (Φ := Φ) (pos := pos) (k := m) hΦ
  have hκ := cutTail_nonneg (J := J) hJ0
  rw [star_eq_conjTranspose] at hcutA
  have hmA : Φ.mass pos 0 (Qᴴ * Q) =
      normTr (NormedSpace.exp (-Φ.hamiltonian) * (Qᴴ * Q)) := by
    rw [mass, normTr_mul_comm, ← mul_assoc, hF2]
  set B := halfExp (Φ.betweenHam pos 0 m)
  set E := halfExp (Φ.fromHam pos m) with hEdef
  set F := halfExp (Φ.fromHam pos 0)
  set u := cutBound J
  set R := fromRegion pos m with hR
  have hQB : Q * B ∈ supportedOperators X (betweenRegion pos 0 m) := mul_mem hQ hBm
  have hQBE : Q * F = E * (Q * B) * U := by
    rw [hE, hc.eq, ← mul_assoc E Q,
      ← (commute_of_mem_supportedOperators_of_disjoint hQ hEmem hd).eq]
    simp only [mul_assoc]
  have hpair (C : Matrix (Config X) (Config X) ℂ) (hC : C ∈ supportedOperators X R) :
      pairing Φ pos m (regionExpectation R (Q * B * (U * 1 * Uᴴ) * (Q * B)ᴴ)) C =
        (NormedSpace.exp (-Φ.hamiltonian) * (Qᴴ * Q * C)).trace := by
    have h1 : E * regionExpectation R (Q * B * (U * 1 * Uᴴ) * (Q * B)ᴴ) * E =
        regionExpectation R (Q * F * (Q * F)ᴴ) := by
      rw [← regionExpectation_mul_mul hEmem hEmem]
      congr 1
      rw [hQBE, conjTranspose_mul (E * (Q * B)), conjTranspose_mul E, hEm]
      simp only [mul_assoc, one_mul]
    rw [pairing, h1, trace_regionExpectation_mul _ hC, conjTranspose_mul, hEk, ← hF2]
    have hQC' : Commute Q C := commute_of_mem_supportedOperators_of_disjoint hQ hC hd
    rw [show Q * F * (F * Qᴴ) * C = Q * (F * F * (Qᴴ * C)) by simp only [mul_assoc],
      trace_mul_comm Q, mul_assoc (F * F), mul_assoc Qᴴ, ← hQC'.eq, ← mul_assoc Qᴴ]
  refine ⟨regionExpectation R (Q * B * (U * 1 * Uᴴ) * (Q * B)ᴴ),
    ⟨regionExpectation_mem_supportedOperators _ _, ?_, fun N hN ↦ ?_⟩, hpair⟩
  · refine (posSemidef_regionExpectation (nonneg_iff_posSemidef.1 ?_)).nonneg
    exact star_right_conjugate_nonneg (star_right_conjugate_nonneg zero_le_one U) (Q * B)
  obtain ⟨W, W', hWm, hWW, hWn, hWn', hUW⟩ := hW N hN
  have hmG : Φ.mass pos m (regionExpectation R (Q * B * (U * 1 * Uᴴ) * (Q * B)ᴴ)) =
      Φ.mass pos 0 (Qᴴ * Q) := by
    have h1 := hpair 1 (one_mem _)
    rw [pairing, mul_one (E * _ * E), mul_one (Qᴴ * Q)] at h1
    rw [hmA, mass, normTr, h1, normTr]
  rw [hmG]
  set A := regionExpectation R (Q * B * (W * 1 * Wᴴ) * (Q * B)ᴴ)
  have hA : A ∈ supportedOperators X (betweenRegion pos m (m + N + 1)) := by
    have hWm' : W ∈ supportedOperators X (betweenRegion pos 0 (m + N + 1)) :=
      supportedOperators_mono (fun v hv ↦ by
        have h4 := mem_betweenRegion.1 (mem_inter.1 hv).2
        exact mem_betweenRegion.2 ⟨Nat.zero_le _, h4.2⟩) hWm
    have hB' : Q * B ∈ supportedOperators X (betweenRegion pos 0 (m + N + 1)) :=
      supportedOperators_mono (betweenRegion_mono (by omega)) hQB
    refine supportedOperators_mono (fun v hv ↦ ?_) (regionExpectation_mem_inter (D := R)
      (mul_mem (mul_mem hB' (mul_mem (mul_mem hWm' (one_mem _)) (star_mem hWm'))) (star_mem hB')))
    have h3 := mem_fromRegion.1 (mem_inter.1 hv).1
    have h4 := mem_betweenRegion.1 (mem_inter.1 hv).2
    exact mem_betweenRegion.2 ⟨h3, h4.2⟩
  have hb : normTr (Q * B * (Q * B)ᴴ) ≤ u ^ 2 * (Φ.mass pos 0 (Qᴴ * Q) / Φ.mass pos m 1) := by
    rw [normTr_mul_comm, conjTranspose_mul, hBh, ← mul_div_assoc]
    refine (le_div_iff₀ hwm).2 ?_
    have h1 := hcutA.1
    rwa [show B * (Qᴴ * Q) * B = B * Qᴴ * (Q * B) by simp only [mul_assoc]] at h1
  have hherm (U : Matrix (Config X) (Config X) ℂ) : (U * 1 * Uᴴ).IsHermitian :=
    isHermitian_mul_mul_conjTranspose U isHermitian_one
  have hY := norm_conj_sub_conj_le (G := 1) (G' := 1) hUn hWn (hUW θ hθ hθ1)
  rw [sub_self, norm_zero, mul_zero, add_zero, norm_one, mul_one (2 * u * _)] at hY
  have hdiff : ‖regionExpectation R (Q * B * (U * 1 * Uᴴ) * (Q * B)ᴴ) - A‖ ≤
      2 * u * (cutTail J θ * θ ^ N) *
        (u ^ 2 * (Φ.mass pos 0 (Qᴴ * Q) / Φ.mass pos m 1)) := by
    have h1 := norm_regionExpectation_conj_le (C := Q * B) hd (mul_mem hQB (star_mem hQB))
      ((hherm U).sub (hherm W))
    rw [mul_sub, sub_mul, regionExpectation_sub] at h1
    have := hκ θ
    have h2 : 0 ≤ normTr (Q * B * (Q * B)ᴴ) := normTr_nonneg (mul_star_self_nonneg (Q * B))
    have h3 : 0 ≤ 2 * u * (cutTail J θ * θ ^ N) := by positivity
    exact h1.trans (mul_le_mul hY hb h2 h3)
  refine (norm_sub_regionExpectation_le_two_mul_norm_sub _ _ A hA).trans ?_
  refine (mul_le_mul_of_nonneg_left hdiff zero_le_two).trans_eq ?_
  ring

/-- **Exponential decay of correlations in one dimension**, for interactions between neighbouring
positions. There are `c > 0` and `ξ > 0`, depending only on `J` and `D`, such that for operators `A`
before the position `a` and `C` from the position `b ≥ a` on,
`|Tr(e^{-H} A C) Tr e^{-H} - Tr(e^{-H} A) Tr(e^{-H} C)| ≤ c ‖A‖ ‖C‖ e^{-(b-a)/ξ} (Tr e^{-H})²`. -/
theorem exists_norm_covariance_le (hJ0 : 0 ≤ J) (hD0 : 0 < D) :
    ∃ c ξ : ℝ, 0 < c ∧ 0 < ξ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {S : ι → Finset V}
        {Φ : Interaction X S} {pos : V → ℕ}, Φ.IsLayered pos J D → ∀ a b : ℕ, a ≤ b →
        ∀ A ∈ supportedOperators X (betweenRegion pos 0 a),
        ∀ C ∈ supportedOperators X (fromRegion pos b),
          ‖(NormedSpace.exp (-Φ.hamiltonian) * (A * C)).trace *
              (NormedSpace.exp (-Φ.hamiltonian)).trace -
            (NormedSpace.exp (-Φ.hamiltonian) * A).trace *
              (NormedSpace.exp (-Φ.hamiltonian) * C).trace‖ ≤
            c * ‖A‖ * ‖C‖ * Real.exp (-((b - a : ℕ) / ξ)) *
              (NormedSpace.exp (-Φ.hamiltonian)).trace.re ^ 2 := by
  obtain ⟨θ, η, ℓ, hθ, hθ1, hη, hη1, hℓ, hdec⟩ :=
    exists_decoupling hJ0 hD0 fun θ ↦ 4 * cutBound J ^ 3 * cutTail J θ
  have hη' : 0 < 1 - η := by linarith
  have hlog : 0 < -Real.log (1 - η) := neg_pos.2 (Real.log_neg hη' (by linarith))
  refine ⟨8 * (1 - η)⁻¹, ℓ / -Real.log (1 - η), by positivity, by positivity, ?_⟩
  intro V _ _ X _ _ ι _ S Φ pos h a b hab A hA C hC
  rcases isEmpty_or_nonempty (Config X) with h0 | h0
  · simp [trace]
  have hΦ := h.isHermitian
  set H := NormedSpace.exp (-Φ.hamiltonian) with hH
  have hHpos : H.PosDef := (Φ.isHermitian_hamiltonian hΦ).neg.posDef_exp
  have hZ : 0 < H.trace.re := (Complex.lt_def.1 hHpos.trace_pos).1
  set n := (b - a) / ℓ
  -- the rate
  have hrate : (1 - η) ^ n ≤
      (1 - η)⁻¹ * Real.exp (-((b - a : ℕ) / (ℓ / -Real.log (1 - η)))) := by
    have h1 : ((b - a : ℕ) : ℝ) ≤ ℓ * (n + 1) := by
      exact_mod_cast (Nat.lt_mul_div_succ (b - a) hℓ).le
    have hℓ' : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ
    have h2 : ((b - a : ℕ) : ℝ) / ℓ ≤ n + 1 := (div_le_iff₀' hℓ').2 h1
    have h3 : (1 - η) ^ n = (1 - η)⁻¹ * Real.exp ((n + 1) * Real.log (1 - η)) := by
      rw [← Nat.cast_succ, Real.exp_natCast_mul, Real.exp_log hη', pow_succ']
      field_simp
    rw [h3]
    gcongr
    rw [div_div_eq_mul_div, mul_neg, neg_div, neg_neg, mul_div_right_comm]
    exact mul_le_mul_of_nonpos_right h2 (by linarith)
  -- the covariance numerator
  let cov : Matrix (Config X) (Config X) ℂ → ℂ := fun A ↦
    (H * (A * C)).trace * H.trace - (H * A).trace * (H * C).trace
  have hadd (A B : Matrix (Config X) (Config X) ℂ) : cov (A + B) = cov A + cov B := by
    simp only [cov, add_mul, mul_add, trace_add]
    ring
  have hsmul (z : ℂ) (A : Matrix (Config X) (Config X) ℂ) : cov (z • A) = z * cov A := by
    simp only [cov, smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul]
    ring
  have hone : cov 1 = 0 := by
    simp only [cov, one_mul, mul_one]
    ring
  -- positive operators
  have hpos (A : Matrix (Config X) (Config X) ℂ)
      (hA : A ∈ supportedOperators X (betweenRegion pos 0 a)) (hA0 : 0 ≤ A) :
      ‖cov A‖ ≤ 2 * (1 - η) ^ n * ‖C‖ * ‖A‖ * H.trace.re ^ 2 := by
    obtain ⟨Q, hQ, hQA⟩ : ∃ Q ∈ supportedOperators X (betweenRegion pos 0 a), Qᴴ * Q = A := by
      refine ⟨CFC.sqrt A, sqrt_mem_supportedOperators hA, ?_⟩
      rw [(nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian.eq,
        CFC.sqrt_mul_sqrt_self A hA0]
    obtain ⟨F, hF, hFp⟩ := exists_initial h a (one_mem _) hθ hθ1.le
    obtain ⟨G, hG, hGp⟩ := exists_initial h a hQ hθ hθ1.le
    simp only [conjTranspose_one, one_mul, ← hH] at hFp
    simp only [hQA, ← hH] at hGp
    have hcard : (0 : ℝ) < Fintype.card (Config X) := Nat.cast_pos.2 Fintype.card_pos
    have hmF : Fintype.card (Config X) * Φ.mass pos a F = H.trace.re := by
      have h1 := hFp 1 (one_mem _)
      rw [pairing, mul_one, mul_one] at h1
      rw [mass, normTr, h1, mul_div_cancel₀ _ hcard.ne']
    have hmG : Fintype.card (Config X) * Φ.mass pos a G = (H * A).trace.re := by
      have h1 := hGp 1 (one_mem _)
      rw [pairing, mul_one, mul_one] at h1
      rw [mass, normTr, h1, mul_div_cancel₀ _ hcard.ne']
    have hFpos : 0 < Φ.mass pos a F := pos_of_mul_pos_right (hmF ▸ hZ) hcard.le
    have hCa : C ∈ supportedOperators X (fromRegion pos (a + n * ℓ)) :=
      supportedOperators_mono (fun v hv ↦ by
        have h1 := mem_fromRegion.1 hv
        have h2 : n * ℓ ≤ b - a := Nat.div_mul_le_self (b - a) ℓ
        exact mem_fromRegion.2 (by omega)) hC
    have hCa' : C ∈ supportedOperators X (fromRegion pos a) :=
      supportedOperators_mono (fromRegion_anti (by omega)) hC
    have h1 := hdec h a F G hF hG hFpos n C hCa
    rw [hmF, hmG, hFp C hCa', hFp 1 (one_mem _), hGp C hCa', hGp 1 (one_mem _), mul_one,
      mul_one] at h1
    refine h1.trans ?_
    have h2 : (H * A).trace.re ≤ H.trace.re * ‖A‖ :=
      (Complex.re_le_norm _).trans (hHpos.posSemidef.norm_trace_mul_le A)
    have h3 : 0 ≤ (1 - η) ^ n := by positivity
    calc _ ≤ 2 * (1 - η) ^ n * ‖C‖ * (H.trace.re * ‖A‖ * H.trace.re) := by gcongr
      _ = _ := by ring
  have hherm (A : Matrix (Config X) (Config X) ℂ)
      (hA : A ∈ supportedOperators X (betweenRegion pos 0 a)) (hAh : A.IsHermitian) :
      ‖cov A‖ ≤ 4 * (1 - η) ^ n * ‖C‖ * ‖A‖ * H.trace.re ^ 2 := by
    have h1 := nonneg_add_smul_one_of_norm_le hAh le_rfl
    rw [← Complex.coe_smul] at h1
    have h2 := hpos _ (add_mem hA (Subalgebra.smul_mem (supportedOperators X _).toSubalgebra
      (one_mem _) _)) h1
    rw [hadd, hsmul, hone, mul_zero, add_zero] at h2
    refine h2.trans ?_
    have h3 : ‖A + ((‖A‖ : ℝ) : ℂ) • (1 : Matrix (Config X) (Config X) ℂ)‖ ≤ 2 * ‖A‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, norm_one, Complex.norm_real, norm_norm]
      ring
    calc _ ≤ 2 * (1 - η) ^ n * ‖C‖ * (2 * ‖A‖) * H.trace.re ^ 2 := by gcongr
      _ = _ := by ring
  have hstar : Aᴴ ∈ supportedOperators X (betweenRegion pos 0 a) := star_mem hA
  have hre := hherm _ (Subalgebra.smul_mem (supportedOperators X _).toSubalgebra
    (add_mem hA hstar) (1 / 2 : ℂ)) (by
      rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
      norm_num)
  have him := hherm _ (Subalgebra.smul_mem (supportedOperators X _).toSubalgebra
    (sub_mem hA hstar) (-Complex.I / 2 : ℂ)) (by
      rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose,
        ← neg_sub A, smul_neg, ← neg_smul]
      congr 1
      simp [neg_div])
  have hsplit : A = (1 / 2 : ℂ) • (A + Aᴴ) + Complex.I • (-Complex.I / 2 : ℂ) • (A - Aᴴ) := by
    rw [smul_smul, show Complex.I * (-Complex.I / 2) = 1 / 2 by
      rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg], ← smul_add]
    rw [show A + Aᴴ + (A - Aᴴ) = (2 : ℂ) • A by rw [two_smul]; abel, smul_smul]
    norm_num
  have hn1 : ‖(1 / 2 : ℂ) • (A + Aᴴ)‖ ≤ ‖A‖ := by
    rw [norm_smul]
    have h1 := norm_add_le A Aᴴ
    rw [l2_opNorm_conjTranspose] at h1
    norm_num
    linarith
  have hn2 : ‖(-Complex.I / 2 : ℂ) • (A - Aᴴ)‖ ≤ ‖A‖ := by
    rw [norm_smul]
    have h1 := norm_sub_le A Aᴴ
    rw [l2_opNorm_conjTranspose] at h1
    norm_num
    linarith
  have hη0 : 0 ≤ (1 - η) ^ n := by positivity
  calc _ = ‖cov A‖ := rfl
    _ ≤ ‖cov ((1 / 2 : ℂ) • (A + Aᴴ))‖ + ‖cov ((-Complex.I / 2 : ℂ) • (A - Aᴴ))‖ := by
        nth_rewrite 1 [hsplit]
        rw [hadd, hsmul Complex.I]
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ 4 * (1 - η) ^ n * ‖C‖ * ‖A‖ * H.trace.re ^ 2 +
          4 * (1 - η) ^ n * ‖C‖ * ‖A‖ * H.trace.re ^ 2 := by
        refine add_le_add (hre.trans ?_) (him.trans ?_) <;> gcongr
    _ = 8 * (1 - η) ^ n * ‖C‖ * ‖A‖ * H.trace.re ^ 2 := by ring
    _ ≤ 8 * ((1 - η)⁻¹ * Real.exp (-((b - a : ℕ) / (ℓ / -Real.log (1 - η))))) * ‖C‖ * ‖A‖ *
          H.trace.re ^ 2 := by gcongr
    _ = _ := by ring

end ManyBody.Interaction
