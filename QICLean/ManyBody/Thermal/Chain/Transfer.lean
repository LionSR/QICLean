/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.RegionExpectation
public import QICLean.ManyBody.Thermal.Chain.Mass
import QICLean.ManyBody.Sites.CutMatrix
import QICLean.ManyBody.Thermal.Chain.RegionTrace

/-!
# The transfer map of a one-dimensional thermal state

For the one-dimensional setting of `QICLean/ManyBody/Thermal/Chain/Cut.lean`, moving the cut from
`k` to `m = k + ℓ` is described by a positive map `T` from the operators on the positions from `k`
on to those from `m` on. An operator is regular if its restriction to finitely many positions
approximates it exponentially well, relative to its mass. The map `T` improves the regularity, and
its values on regular operators are bounded below by a multiple of the mass.

## Main definitions

* `ManyBody.Interaction.IsRegular`: regular positive operators on a half-line.

## Main results

* `ManyBody.Interaction.IsRegular.norm_le`: the norm of a regular operator is controlled by its
  mass.
* `ManyBody.Interaction.exists_transfer`: the transfer map, its regularity estimate and its lower
  bound.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Finset Matrix

namespace ManyBody.Interaction

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {S : ι → Finset V}

/-- A positive operator on the positions from `k` on is regular, with rate `θ` and constant `K`,
if its restriction to the first `N + 1` positions approximates it up to `K θ^N` times its
normalized mass. -/
structure IsRegular (Φ : Interaction X S) (pos : V → ℕ) (θ K : ℝ) (k : ℕ)
    (G : Matrix (Config X) (Config X) ℂ) : Prop where
  mem : G ∈ supportedOperators X (fromRegion pos k)
  nonneg : 0 ≤ G
  approx : ∀ N : ℕ, 0 < N → ‖G - regionExpectation (betweenRegion pos k (k + N + 1)) G‖ ≤
    K * θ ^ N * (Φ.mass pos k G / Φ.mass pos k 1)

/-- The constant comparing the norm and the mass of a positive operator on `n` positions. -/
noncomputable def windowBound (J : ℝ) (D n : ℕ) : ℝ :=
  cutBound J ^ 4 * (D * Real.exp (2 * J)) ^ n

theorem windowBound_nonneg (J : ℝ) (D n : ℕ) : 0 ≤ windowBound J D n := by
  unfold windowBound cutBound
  positivity

variable {Φ : Interaction X S} {pos : V → ℕ} {J : ℝ} {k m : ℕ} {D : ℕ}

omit [∀ v, DecidableEq (X v)] in
theorem card_regionConfig_between_le (hD : ∀ j, ∏ v with pos v = j, Fintype.card (X v) ≤ D)
    (k n : ℕ) : Fintype.card (RegionConfig X (betweenRegion pos k (k + n))) ≤ D ^ n := by
  rw [card_regionConfig, ← prod_fiberwise_of_maps_to (t := Ico k (k + n)) (g := pos)
    fun v hv ↦ mem_Ico.2 (mem_betweenRegion.1 hv)]
  calc _ ≤ ∏ _j ∈ Ico k (k + n), D := prod_le_prod fun j hj ↦ by
        refine le_of_eq_of_le (prod_congr (ext fun v ↦ ?_) fun _ _ ↦ rfl) (hD j)
        have := mem_Ico.1 hj
        simp only [mem_filter, mem_betweenRegion, mem_univ, true_and, and_iff_right_iff_imp]
        omega
    _ = _ := by simp

section Hermitian

variable [Nonempty (Config X)] (hΦ : ∀ i, (Φ.term i).IsHermitian)
  (hS : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, pos x ≤ pos y + 1)
  (hJ : ∀ j, ∑ i with ∃ x ∈ S i, pos x = j, ‖Φ.term i‖ ≤ J)
include hΦ hS hJ

/-- On finitely many positions the norm of a positive operator is controlled by its mass. -/
theorem norm_le_windowBound (hD : ∀ j, ∏ v with pos v = j, Fintype.card (X v) ≤ D) {n : ℕ}
    {P : Matrix (Config X) (Config X) ℂ} (hP : 0 ≤ P)
    (hPm : P ∈ supportedOperators X (betweenRegion pos k (k + n))) :
    ‖P‖ ≤ windowBound J D n * (Φ.mass pos k P / Φ.mass pos k 1) := by
  have h1 := norm_le_card_mul_normTr hPm hP
  have hcard : (Fintype.card (RegionConfig X (betweenRegion pos k (k + n))) : ℝ) ≤ (D : ℝ) ^ n := by
    exact_mod_cast card_regionConfig_between_le hD k n
  obtain ⟨hB, hB'⟩ := norm_exp_half_smul_le (norm_betweenHam_le (Φ := Φ) (pos := pos) hJ k n)
  have hBh := conjTranspose_halfExp (isHermitian_betweenHam (pos := pos) hΦ k (k + n))
  set B := halfExp (Φ.betweenHam pos k (k + n))
  set B' := NormedSpace.exp ((1 / 2 : ℂ) • Φ.betweenHam pos k (k + n))
  have hBB : B * B' = 1 := halfExp_mul_exp _
  have hBB' : B' * B = 1 := exp_mul_halfExp _
  have hB'h : B'ᴴ = B' := by
    calc B'ᴴ = B'ᴴ * (B * B') := by rw [hBB, mul_one]
      _ = (B * B')ᴴ * B' := by rw [conjTranspose_mul, hBh, mul_assoc]
      _ = B' := by rw [hBB, conjTranspose_one, one_mul]
  have hBP : 0 ≤ B * P * B := by
    have h := star_right_conjugate_nonneg hP B
    rwa [star_eq_conjTranspose, hBh] at h
  have he : Real.exp (n * J / 2) ^ 2 = Real.exp (n * J) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h2 : normTr P ≤ Real.exp (n * J) * normTr (B * P * B) := by
    have h : P = B' * (B * P * B) * B'ᴴ := by
      rw [hB'h, show B' * (B * P * B) * B' = (B' * B) * P * (B * B') by simp only [mul_assoc],
        hBB, hBB', one_mul, mul_one]
    nth_rewrite 1 [h]
    refine (normTr_conj_le B' hBP).trans ?_
    rw [← he]
    have := normTr_nonneg hBP
    gcongr
  have hw := mass_one_pos (Φ := Φ) (pos := pos) (k := k) hΦ
  have hw' := mass_one_pos (Φ := Φ) (pos := pos) (k := k + n) hΦ
  have h3 := (mass_cut_le hΦ hS hJ (Nat.le_add_right k n) hP hPm).1
  have h4 := (mass_cut_le hΦ hS hJ (Nat.le_add_right k n) (P := 1) zero_le_one (one_mem _)).2
  have h5 : normTr (B * 1 * B) ≤ Real.exp (n * J) := by
    have h := normTr_conj_le B (zero_le_one (α := Matrix (Config X) (Config X) ℂ))
    rw [hBh, normTr_one, mul_one (‖B‖ ^ 2)] at h
    refine h.trans ?_
    rw [← he]
    gcongr
  set u := cutBound J
  set w := Φ.mass pos k 1
  set w' := Φ.mass pos (k + n) 1
  have hmP := mass_nonneg (Φ := Φ) (pos := pos) (k := k) hΦ hP
  have h6 : w ≤ u ^ 2 * (Real.exp (n * J) * w') := h4.trans (by gcongr)
  have h8 : 1 / w' ≤ u ^ 2 * Real.exp (n * J) / w := by
    rw [div_le_div_iff₀ hw' hw, one_mul]
    linarith
  have h7 : normTr (B * P * B) ≤ u ^ 2 * Φ.mass pos k P * (u ^ 2 * Real.exp (n * J) / w) := by
    calc normTr (B * P * B) ≤ u ^ 2 * Φ.mass pos k P / w' := (le_div_iff₀ hw').2 h3
      _ = u ^ 2 * Φ.mass pos k P * (1 / w') := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h8 (by positivity)
  have hn0 := normTr_nonneg hP
  calc ‖P‖ ≤ (D : ℝ) ^ n * (Real.exp (n * J) *
        (u ^ 2 * Φ.mass pos k P * (u ^ 2 * Real.exp (n * J) / w))) := by
        refine h1.trans ?_
        gcongr
        exact h2.trans (by gcongr)
    _ = _ := by
        have : Real.exp (2 * J) ^ n = Real.exp (n * J) * Real.exp (n * J) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]
          congr 1
          ring
        rw [windowBound, mul_pow, this]
        ring

/-- The norm of a regular operator is controlled by its mass, with a constant in which the
regularity constant is multiplied by a small factor when `n` is large. -/
theorem IsRegular.norm_le (hD : ∀ j, ∏ v with pos v = j, Fintype.card (X v) ≤ D) {θ K : ℝ}
    {G : Matrix (Config X) (Config X) ℂ} (hG : Φ.IsRegular pos θ K k G) {n : ℕ} (hn : 0 < n) :
    ‖G‖ ≤ (windowBound J D (n + 1) + (windowBound J D (n + 1) + 1) * (K * θ ^ n)) *
      (Φ.mass pos k G / Φ.mass pos k 1) := by
  set P := regionExpectation (betweenRegion pos k (k + n + 1)) G
  have hP : 0 ≤ P := (posSemidef_regionExpectation (nonneg_iff_posSemidef.1 hG.nonneg)).nonneg
  have h1 := norm_le_windowBound (n := n + 1) hΦ hS hJ hD hP
    (regionExpectation_mem_supportedOperators _ _)
  have h2 := hG.approx n hn
  have hw := mass_one_pos (Φ := Φ) (pos := pos) (k := k) hΦ
  have h3 : Φ.mass pos k P / Φ.mass pos k 1 ≤ Φ.mass pos k G / Φ.mass pos k 1 + ‖G - P‖ := by
    rw [div_add' _ _ _ hw.ne']
    gcongr
    have h := (abs_le.1 (abs_mass_le (Φ := Φ) (pos := pos) (k := k) hΦ (G - P))).1
    rw [mass_sub] at h
    linarith
  have hC := windowBound_nonneg J D (n + 1)
  calc ‖G‖ ≤ ‖P‖ + ‖G - P‖ := by simpa using norm_add_le P (G - P)
    _ ≤ windowBound J D (n + 1) * (Φ.mass pos k G / Φ.mass pos k 1 +
          K * θ ^ n * (Φ.mass pos k G / Φ.mass pos k 1)) +
        K * θ ^ n * (Φ.mass pos k G / Φ.mass pos k 1) := by
        refine add_le_add (h1.trans ?_) h2
        gcongr
        exact h3.trans (by gcongr)
    _ = _ := by ring

omit [Nonempty (Config X)] hΦ hS hJ in
/-- Let `C` be supported on the positions in `[k, m)`, `W` near the cut at `m` and `G'` on the
positions in `[k, m + N]`. The partial trace of `C (U G Uᴴ) Cᴴ` onto the positions from `m` on is
approximated by its restriction to the first `N + 1` of these positions, up to the distance of
`U G Uᴴ` from `W G' Wᴴ`. -/
theorem norm_conj_sub_regionExpectation_le {N : ℕ} {C U W G G' : Matrix (Config X) (Config X) ℂ}
    (hC : C ∈ supportedOperators X (betweenRegion pos k m))
    (hW : W ∈ supportedOperators X (fromRegion pos k ∩ betweenRegion pos (m - 1 - N) (m + N + 1)))
    (hG' : G' ∈ supportedOperators X (betweenRegion pos k (m + N + 1)))
    (hG : G.IsHermitian) (hG'h : G'.IsHermitian) :
    ‖regionExpectation (fromRegion pos m) (C * (U * G * Uᴴ) * Cᴴ) -
        regionExpectation (betweenRegion pos m (m + N + 1))
          (regionExpectation (fromRegion pos m) (C * (U * G * Uᴴ) * Cᴴ))‖ ≤
      2 * (‖U * G * Uᴴ - W * G' * Wᴴ‖ * normTr (C * Cᴴ)) := by
  have hW' : W ∈ supportedOperators X (betweenRegion pos k (m + N + 1)) :=
    supportedOperators_mono (fun v hv ↦ mem_betweenRegion.2
      ⟨mem_fromRegion.1 (mem_inter.1 hv).1, (mem_betweenRegion.1 (mem_inter.1 hv).2).2⟩) hW
  have hC' : C ∈ supportedOperators X (betweenRegion pos k (m + N + 1)) :=
    supportedOperators_mono (betweenRegion_mono (by omega)) hC
  have hA : regionExpectation (fromRegion pos m) (C * (W * G' * Wᴴ) * Cᴴ) ∈
      supportedOperators X (betweenRegion pos m (m + N + 1)) :=
    supportedOperators_mono (fun v hv ↦ mem_betweenRegion.2
      ⟨mem_fromRegion.1 (mem_inter.1 hv).1, (mem_betweenRegion.1 (mem_inter.1 hv).2).2⟩)
      (regionExpectation_mem_inter
        (mul_mem (mul_mem hC' (mul_mem (mul_mem hW' hG') (star_mem hW'))) (star_mem hC')))
  refine (norm_sub_regionExpectation_le_two_mul_norm_sub _ _ _ hA).trans
    (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  have h := norm_regionExpectation_conj_le (C := C) (disjoint_betweenRegion_fromRegion _ _ _)
    (mul_mem hC (star_mem hC)) ((isHermitian_mul_mul_conjTranspose U hG).sub
      (isHermitian_mul_mul_conjTranspose W hG'h))
  rwa [mul_sub, sub_mul, regionExpectation_sub] at h

/-- **The transfer across a cut.** Let `e^{-H_{[k,∞)}/2} = B E U` with `B = e^{-H_{[k,m)}/2}` and
`E = e^{-H_{[m,∞)}/2}`, and let `Q` be supported on the positions in `[k, m)`. The partial trace of
`Q B (U G Uᴴ) (Q B)ᴴ` onto the positions from `m` on has the same pairing with the operators `C`
there as `G` with `Qᴴ Q C`. The normalized trace of `Q B (Q B)ᴴ` is controlled by the mass of
`Qᴴ Q`. -/
theorem trace_transfer_cut (hkm : k ≤ m) {Q U : Matrix (Config X) (Config X) ℂ}
    (hQ : Q ∈ supportedOperators X (betweenRegion pos k m))
    (hU : halfExp (Φ.fromHam pos k) =
      halfExp (Φ.betweenHam pos k m) * halfExp (Φ.fromHam pos m) * U) :
    (∀ G, ∀ C ∈ supportedOperators X (fromRegion pos m),
      (halfExp (Φ.fromHam pos m) * regionExpectation (fromRegion pos m)
        (Q * halfExp (Φ.betweenHam pos k m) * (U * G * Uᴴ) *
          (Q * halfExp (Φ.betweenHam pos k m))ᴴ) * halfExp (Φ.fromHam pos m) * C).trace =
        (halfExp (Φ.fromHam pos k) * G * halfExp (Φ.fromHam pos k) * (Qᴴ * Q * C)).trace) ∧
      normTr (Q * halfExp (Φ.betweenHam pos k m) * (Q * halfExp (Φ.betweenHam pos k m))ᴴ) ≤
        cutBound J ^ 2 * (Φ.mass pos k (Qᴴ * Q) / Φ.mass pos m 1) := by
  have hEm := conjTranspose_halfExp (isHermitian_fromHam (pos := pos) hΦ m)
  have hEk := conjTranspose_halfExp (isHermitian_fromHam (pos := pos) hΦ k)
  have hc := commute_halfExp_between_from (Φ := Φ) (pos := pos) (k := k) (m := m)
  have hE : halfExp (Φ.fromHam pos m) ∈ supportedOperators X (fromRegion pos m) :=
    halfExp_mem (fromHam_mem _)
  have hd := disjoint_betweenRegion_fromRegion pos k m
  refine ⟨fun G C hC ↦ ?_, ?_⟩
  · set B := halfExp (Φ.betweenHam pos k m)
    set E := halfExp (Φ.fromHam pos m)
    set F := halfExp (Φ.fromHam pos k)
    have hF : E * (Q * B) * U = Q * F := by
      rw [hU, hc.eq, ← mul_assoc E Q, ← (commute_of_mem_supportedOperators_of_disjoint hQ hE hd).eq]
      simp only [mul_assoc]
    have h : E * regionExpectation (fromRegion pos m) (Q * B * (U * G * Uᴴ) * (Q * B)ᴴ) * E =
        regionExpectation (fromRegion pos m) (Q * F * G * (Q * F)ᴴ) := by
      rw [← regionExpectation_mul_mul hE hE, ← hF, conjTranspose_mul (E * (Q * B)),
        conjTranspose_mul E, hEm]
      simp only [mul_assoc]
    rw [h, trace_regionExpectation_mul _ hC, conjTranspose_mul, hEk,
      show Q * F * G * (F * Qᴴ) * C = Q * (F * G * F * (Qᴴ * C)) by simp only [mul_assoc],
      trace_mul_comm Q, mul_assoc (F * G * F), mul_assoc Qᴴ C,
      ← (commute_of_mem_supportedOperators_of_disjoint hQ hC hd).eq, ← mul_assoc Qᴴ]
  · have h := (mass_cut_le hΦ hS hJ hkm (star_mul_self_nonneg Q) (mul_mem (star_mem hQ) hQ)).1
    rw [normTr_mul_comm, conjTranspose_mul,
      conjTranspose_halfExp (isHermitian_betweenHam (pos := pos) hΦ k m), ← mul_div_assoc]
    refine (le_div_iff₀ (mass_one_pos hΦ)).2 ?_
    simpa only [star_eq_conjTranspose, mul_assoc] using h

/-- **One step of the transfer map.** For `m = k + ℓ` there is a map `T` from the operators on the
positions from `k` on to those from `m` on that preserves the pairing with every operator from `m`
on. It improves the regularity of an operator up to an additive constant, and the image of a regular
operator is bounded below by a multiple of its mass when `ℓ` is large. -/
theorem exists_transfer (hD : ∀ j, ∏ v with pos v = j, Fintype.card (X v) ≤ D) (k ℓ : ℕ) :
    ∃ T : Matrix (Config X) (Config X) ℂ → Matrix (Config X) (Config X) ℂ,
      (∀ (G G' : Matrix (Config X) (Config X) ℂ) (a : ℝ), T (G - a • G') = T G - a • T G') ∧
      (∀ G, ∀ C ∈ supportedOperators X (fromRegion pos (k + ℓ)),
        (halfExp (Φ.fromHam pos (k + ℓ)) * T G * halfExp (Φ.fromHam pos (k + ℓ)) * C).trace =
          (halfExp (Φ.fromHam pos k) * G * halfExp (Φ.fromHam pos k) * C).trace) ∧
      (∀ θ K : ℝ, 0 < θ → θ ≤ 1 → 0 ≤ K → ∀ G, Φ.IsRegular pos θ K k G → ∀ n : ℕ, 0 < n →
        Φ.IsRegular pos θ (2 * cutBound J ^ 2 * (2 * cutBound J * cutTail J θ *
          (windowBound J D (n + 1) + (windowBound J D (n + 1) + 1) * (K * θ ^ n)) +
            cutBound J ^ 2 * K * θ ^ ℓ)) (k + ℓ) (T G)) ∧
      (∀ θ K : ℝ, 0 < θ → θ ≤ 1 → 0 ≤ K → ∀ G, Φ.IsRegular pos θ K k G → ∀ n N : ℕ, 0 < n →
        0 < N → n + N + 2 ≤ ℓ →
        (((cutBound J ^ 4)⁻¹ * (1 - K * θ ^ n) - cutBound J ^ 2 *
          (2 * cutBound J * cutTail J θ * θ ^ N *
            (windowBound J D (n + 1) + (windowBound J D (n + 1) + 1) * (K * θ ^ n)) +
              cutBound J ^ 2 * (K * θ ^ n))) *
          (Φ.mass pos k G / Φ.mass pos (k + ℓ) 1)) •
            (1 : Matrix (Config X) (Config X) ℂ) ≤ T G) := by
  obtain ⟨U, U', hE, hUU, hUn, hUn', hUm, hW⟩ :=
    exists_cut (Φ := Φ) hS hJ (Nat.le_add_right k ℓ)
  have hJ0 : 0 ≤ J := (sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hJ 0)
  have hu1 := one_le_cutBound hJ0
  have hBh := conjTranspose_halfExp (isHermitian_betweenHam (pos := pos) hΦ k (k + ℓ))
  have hBm : halfExp (Φ.betweenHam pos k (k + ℓ)) ∈
    supportedOperators X (betweenRegion pos k (k + ℓ)) := halfExp_mem (betweenHam_mem _ _)
  have hd : Disjoint (betweenRegion pos k (k + ℓ)) (fromRegion pos (k + ℓ)) :=
    disjoint_betweenRegion_fromRegion _ _ _
  have hwk := mass_one_pos (Φ := Φ) (pos := pos) (k := k) hΦ
  have hwm := mass_one_pos (Φ := Φ) (pos := pos) (k := k + ℓ) hΦ
  have hκ := cutTail_nonneg (J := J) hJ0
  have hC0 (n : ℕ) := windowBound_nonneg J D n
  obtain ⟨hpair, hb⟩ := trace_transfer_cut hΦ hS hJ (Nat.le_add_right k ℓ) (one_mem _) hE
  simp only [one_mul, conjTranspose_one] at hpair hb
  set B := halfExp (Φ.betweenHam pos k (k + ℓ))
  set u := cutBound J
  set R := fromRegion pos (k + ℓ)
  let T : Matrix (Config X) (Config X) ℂ → Matrix (Config X) (Config X) ℂ :=
    fun G ↦ regionExpectation R (B * (U * G * Uᴴ) * Bᴴ)
  have hmass (G : Matrix (Config X) (Config X) ℂ) :
      Φ.mass pos (k + ℓ) (T G) = Φ.mass pos k G := by
    have h := hpair G 1 (one_mem _)
    rw [mul_one, mul_one] at h
    rw [mass, normTr, h, mass, normTr]
  have hmap (Y : Matrix (Config X) (Config X) ℂ) (hY : Y.IsHermitian) :
      ‖regionExpectation R (B * Y * Bᴴ)‖ ≤
        ‖Y‖ * (u ^ 2 * (Φ.mass pos k 1 / Φ.mass pos (k + ℓ) 1)) := by
    refine (norm_regionExpectation_conj_le hd (mul_mem hBm (star_mem hBm)) hY).trans ?_
    gcongr
  have hherm (U G : Matrix (Config X) (Config X) ℂ) (hG : 0 ≤ G) : (U * G * Uᴴ).IsHermitian :=
    isHermitian_mul_mul_conjTranspose U (nonneg_iff_posSemidef.1 hG).isHermitian
  refine ⟨T, fun G G' a ↦ ?_, hpair, fun θ K hθ hθ1 hK G hG n hn ↦ ?_,
    fun θ K hθ hθ1 hK G hG n N hn hN hℓ ↦ ?_⟩
  · dsimp only [T]
    rw [← Complex.coe_smul a (regionExpectation R _), ← regionExpectation_smul,
      ← regionExpectation_sub]
    congr 1
    rw [Complex.coe_smul]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  · have hTG : 0 ≤ T G := by
      refine (posSemidef_regionExpectation (nonneg_iff_posSemidef.1 ?_)).nonneg
      exact star_right_conjugate_nonneg (star_right_conjugate_nonneg hG.nonneg U) B
    refine ⟨regionExpectation_mem_supportedOperators _ _, hTG, fun N hN ↦ ?_⟩
    obtain ⟨W, W', hWm, hWW, hWn, hWn', hUW⟩ := hW N hN
    set G' := regionExpectation (betweenRegion pos k (k + (ℓ + N) + 1)) G
    have hG' : 0 ≤ G' :=
      (posSemidef_regionExpectation (nonneg_iff_posSemidef.1 hG.nonneg)).nonneg
    have h1 := hG.approx (ℓ + N) (by omega)
    have h2 := hG.norm_le hΦ hS hJ hD hn
    have hGm' : G' ∈ supportedOperators X (betweenRegion pos k (k + ℓ + N + 1)) :=
      supportedOperators_mono (betweenRegion_mono (by omega))
        (regionExpectation_mem_supportedOperators _ G)
    have hY := norm_conj_sub_conj_le (G := G) (G' := G') hUn hWn (hUW θ hθ hθ1)
    refine (norm_conj_sub_regionExpectation_le hBm hWm hGm'
      (nonneg_iff_posSemidef.1 hG.nonneg).isHermitian
      (nonneg_iff_posSemidef.1 hG').isHermitian).trans ?_
    rw [hmass]
    set M := windowBound J D (n + 1) + (windowBound J D (n + 1) + 1) * (K * θ ^ n)
    have hκθ := hκ θ
    calc 2 * (‖U * G * Uᴴ - W * G' * Wᴴ‖ * normTr (B * Bᴴ)) ≤ 2 * ((2 * u * (cutTail J θ * θ ^ N) *
          (M * (Φ.mass pos k G / Φ.mass pos k 1)) +
            u ^ 2 * (K * θ ^ (ℓ + N) * (Φ.mass pos k G / Φ.mass pos k 1))) *
              (u ^ 2 * (Φ.mass pos k 1 / Φ.mass pos (k + ℓ) 1))) := by
          refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_right (hY.trans ?_) (by positivity))) zero_le_two
          gcongr
      _ = _ := by
          rw [pow_add]
          field_simp
  · obtain ⟨W, W', hWm, hWW, hWn, hWn', hUW⟩ := hW N hN
    set G' := regionExpectation (betweenRegion pos k (k + n + 1)) G
    have hG' : 0 ≤ G' :=
      (posSemidef_regionExpectation (nonneg_iff_posSemidef.1 hG.nonneg)).nonneg
    have hGm : G' ∈ supportedOperators X (betweenRegion pos k (k + n + 1)) :=
      regionExpectation_mem_supportedOperators _ G
    have hGm' : G' ∈ supportedOperators X (betweenRegion pos k (k + ℓ)) :=
      supportedOperators_mono (betweenRegion_mono (by omega)) hGm
    have h1 := hG.approx n hn
    have h2 := hG.norm_le hΦ hS hJ hD hn
    have hY := norm_conj_sub_conj_le (G := G) (G' := G') hUn hWn (hUW θ hθ hθ1)
    have hmG := mass_nonneg (Φ := Φ) (pos := pos) (k := k) hΦ hG.nonneg
    have hκθ := hκ θ
    set M := windowBound J D (n + 1) + (windowBound J D (n + 1) + 1) * (K * θ ^ n)
    set g := Φ.mass pos k G
    set w := Φ.mass pos k 1
    set w' := Φ.mass pos (k + ℓ) 1
    -- `W` acts away from `G'`
    have hWG : Commute W G' := commute_of_mem_supportedOperators_of_disjoint hWm hGm
      (disjoint_left.2 fun v hv hv' ↦ by
        have h3 := mem_betweenRegion.1 (mem_inter.1 hv).2
        have h4 := mem_betweenRegion.1 hv'
        omega)
    have hlow1 : (u ^ 2)⁻¹ • G' ≤ W * G' * Wᴴ :=
      inv_sq_smul_le_conj hG' hWG hWW hWn' (by linarith)
    have hlow2 : ((u ^ 2)⁻¹ * normTr (B * G' * Bᴴ)) • (1 : Matrix (Config X) (Config X) ℂ) ≤
        regionExpectation R (B * (W * G' * Wᴴ) * Bᴴ) := by
      have h6 : regionExpectation R (B * G' * Bᴴ) =
          normTr (B * G' * Bᴴ) • (1 : Matrix (Config X) (Config X) ℂ) :=
        regionExpectation_of_disjoint hd (mul_mem (mul_mem hBm hGm') (star_mem hBm))
          (hherm B G' hG')
      have h3 := regionExpectation_mono (D := R) (star_right_conjugate_le_conjugate hlow1 B)
      refine le_of_eq_of_le ?_ h3
      rw [mul_smul_comm, smul_mul_assoc, ← Complex.coe_smul (u ^ 2)⁻¹ (B * G' * star B),
        regionExpectation_smul, star_eq_conjTranspose, h6, Complex.coe_smul, smul_smul]
    have hmG' : (1 - K * θ ^ n) * g ≤ Φ.mass pos k G' := by
      have h := (abs_le.1 (abs_mass_le (Φ := Φ) (pos := pos) (k := k) hΦ (G - G'))).2
      rw [mass_sub] at h
      have h3 : ‖G - G'‖ * w ≤ K * θ ^ n * (g / w) * w := by gcongr
      rw [mul_assoc _ (g / w), div_mul_cancel₀ _ hwk.ne'] at h3
      linarith
    have hlow3 : (u ^ 4)⁻¹ * (1 - K * θ ^ n) * (g / w') ≤
        (u ^ 2)⁻¹ * normTr (B * G' * Bᴴ) := by
      have h3 := hmG'.trans
        (mass_cut_le hΦ hS hJ (Nat.le_add_right k ℓ) hG' hGm').2
      rw [hBh]
      rw [show (u ^ 4)⁻¹ * (1 - K * θ ^ n) * (g / w') =
        (u ^ 2)⁻¹ * ((1 - K * θ ^ n) * g / (u ^ 2 * w')) by field_simp]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hdiff : ‖T G - regionExpectation R (B * (W * G' * Wᴴ) * Bᴴ)‖ ≤
        (2 * u * (cutTail J θ * θ ^ N) * (M * (g / w)) + u ^ 2 * (K * θ ^ n * (g / w))) *
          (u ^ 2 * (w / w')) := by
      have h := hmap (U * G * Uᴴ - W * G' * Wᴴ) ((hherm U G hG.nonneg).sub (hherm W G' hG'))
      rw [mul_sub, sub_mul, regionExpectation_sub] at h
      refine h.trans (mul_le_mul_of_nonneg_right (hY.trans ?_) (by positivity))
      gcongr
    have hTh : (T G - regionExpectation R (B * (W * G' * Wᴴ) * Bᴴ)).IsHermitian :=
      (isHermitian_regionExpectation (isHermitian_mul_mul_conjTranspose B
        (hherm U G hG.nonneg))).sub (isHermitian_regionExpectation
          (isHermitian_mul_mul_conjTranspose B (hherm W G' hG')))
    have h5 := add_le_add ((smul_le_smul_of_nonneg_right hlow3 zero_le_one).trans hlow2)
      ((neg_le_neg (smul_le_smul_of_nonneg_right hdiff zero_le_one)).trans
        hTh.neg_norm_smul_one_le)
    rw [add_sub_cancel, ← neg_smul, ← add_smul] at h5
    refine le_of_eq_of_le ?_ h5
    congr 1
    field_simp
    ring

end Hermitian

end ManyBody.Interaction
