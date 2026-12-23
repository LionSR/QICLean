/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import QICLean.Analysis.Order.SuperoperatorResolvent
public import QICLean.Channel.Convexity.OperatorMonotoneSplitting

/-!
# Krein--Milman integral representation on `[0, ∞)` for operator-monotone functions

This file proves the Krein--Milman integral representation on `[0, ∞)` in Hansen's proof of
Loewner's theorem (Wolf, *Quantum Channels & Operations*, Chapter 5):

1. **Elementary kernels (`Matrix.loewnerElem`):** for `u ∈ [0, 1]`, the normalized function
   `t ↦ t / ((1 - u) + u * t)` on `(0, ∞)` (extended by `0` on `(-∞, 0]`) is operator monotone
   on `[0, ∞)`.
2. **Compact convex slice (`Matrix.loewnerSlice`):** the set `K` of operator-monotone functions
   `h` on `[0, ∞)` with `h 0 = 0`, `h 1 = 1`, and `h x = 0` for `x < 0` is compact and convex in
   the product topology on `ℝ → ℝ`, and every extreme point of `K` equals `loewnerElem u` for some
   `u ∈ [0, 1]` (via Hansen's splitting lemma
   `Matrix.IsOperatorMonotoneOn.exists_dividedDiff_split`).
3. **Krein--Milman representation (`Matrix.exists_loewnerElem_integral_of_mem_loewnerSlice`):**
   by the Krein--Milman theorem and Prokhorov compactness of probability measures on `[0, 1]`,
   every `h ∈ K` is a probability-measure average of `{loewnerElem u : u ∈ [0, 1]}`.

## Main results

* `Matrix.isOperatorMonotoneOn_neg_inv_add`: `x ↦ -(x + c)⁻¹` is operator monotone wherever
  `0 < x + c`.
* `Matrix.loewnerElem` and `Matrix.isOperatorMonotoneOn_loewnerElem`: elementary normalized
  operator-monotone kernels on `[0, ∞)`.
* `Matrix.exists_loewnerElem_integral_of_mem_loewnerSlice`: Krein--Milman representation on
  `[0, ∞)`.

## References

* F. Hansen, *The fast track to Löwner's theorem*, Linear Algebra Appl. 438 (2013), 4557–4571.
* M. M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 5, Theorem 5.9.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set Topology
open scoped Matrix ComplexOrder MatrixOrder ENNReal NNReal

namespace Matrix

/-! ### Elementary operator-monotone kernels -/

section ElementaryKernels

private theorem posDef_add_const_smul_one {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) {c : ℝ} (hpos : ∀ x ∈ spectrum ℝ M, 0 < x + c) :
    (M + (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef := by
  have hH : (M + (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal, hM.eq]
  rw [hH.posDef_iff_eigenvalues_pos]
  intro i
  have hmem : hH.eigenvalues i ∈ spectrum ℝ (M + (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) :=
    hH.eigenvalues_mem_spectrum_real i
  have hspec := spectrum_add_smul_one_subset (A := M) (I := spectrum ℝ M) Set.Subset.rfl
    (J := {y : ℝ | 0 < y}) (fun x hx ↦ hpos x hx)
  exact hspec hmem

private theorem cfc_neg_inv_add_eq {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian)
    {c : ℝ} (hpos : ∀ x ∈ spectrum ℝ M, 0 < x + c) :
    cfc (fun x : ℝ ↦ -(x + c)⁻¹) M = -(M + (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))⁻¹ := by
  have hinv : cfc (fun x : ℝ ↦ (x + c)⁻¹) M =
      (M + (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))⁻¹ := by
    symm
    apply inv_eq_left_inv
    have hM_eq : M + (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
        (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
          diagonal (fun i ↦ ((hM.eigenvalues i + c : ℝ) : ℂ)) *
          star (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := by
      have hU : (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
          star (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = 1 :=
        Unitary.coe_mul_star_self hM.eigenvectorUnitary
      have hdiag_c : diagonal (fun _ : Fin d ↦ (c : ℂ)) =
          (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      have h1 : (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
          (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
            diagonal (fun _ ↦ (c : ℂ)) *
            star (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := by
        rw [hdiag_c, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]
      conv_lhs => rw [hM.spectral_theorem, h1]
      simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc]
      rw [← Matrix.mul_add, ← Matrix.add_mul]
      congr 2
      ext i j
      by_cases hij : i = j <;> simp [hij, Complex.ofReal_add]
    rw [hM.cfc_eq, hM.cfc_form, hM_eq]
    have hU' : star (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = 1 :=
      Unitary.coe_star_mul_self hM.eigenvectorUnitary
    have hU : (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        star (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = 1 :=
      Unitary.coe_mul_star_self hM.eigenvectorUnitary
    calc ((hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
            diagonal (fun i ↦ (((hM.eigenvalues i + c)⁻¹ : ℝ) : ℂ)) *
            star (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) *
          ((hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
            diagonal (fun i ↦ ((hM.eigenvalues i + c : ℝ) : ℂ)) *
            star (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ))
        = (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
            (diagonal (fun i ↦ (((hM.eigenvalues i + c)⁻¹ : ℝ) : ℂ)) *
              (star (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
                (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) *
              diagonal (fun i ↦ ((hM.eigenvalues i + c : ℝ) : ℂ))) *
            star (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := by
            simp only [Matrix.mul_assoc]
      _ = (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
            diagonal (fun _ ↦ (1 : ℂ)) *
            star (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := by
            rw [hU', Matrix.mul_one, diagonal_mul_diagonal]
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij
              simp only [diagonal_apply_eq]
              have hi : hM.eigenvalues i + c ≠ 0 :=
                (hpos _ (hM.eigenvalues_mem_spectrum_real i)).ne'
              exact_mod_cast inv_mul_cancel₀ hi
            · simp [diagonal_apply_ne _ hij]
      _ = 1 := by rw [diagonal_one, Matrix.mul_one, hU]
  rw [← hinv, cfc_neg (fun x : ℝ ↦ (x + c)⁻¹) M]

/-- The shifted negative reciprocal `x ↦ -(x + c)⁻¹` is operator monotone on any set `I ⊆ ℝ`
where `x + c > 0`. -/
theorem isOperatorMonotoneOn_neg_inv_add {I : Set ℝ} {c : ℝ}
    (hc : ∀ x ∈ I, 0 < x + c) :
    IsOperatorMonotoneOn I (fun x : ℝ ↦ -(x + c)⁻¹) := by
  intro d A B hA hB hspA hspB hAB
  have hApos : ∀ x ∈ spectrum ℝ A, 0 < x + c := fun x hx ↦ hc x (hspA hx)
  have hBpos : ∀ x ∈ spectrum ℝ B, 0 < x + c := fun x hx ↦ hc x (hspB hx)
  rw [cfc_neg_inv_add_eq hA hApos, cfc_neg_inv_add_eq hB hBpos]
  have hle_shift : A + (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ≤
      B + (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [Matrix.le_iff] at hAB ⊢
    simpa [add_sub_add_right_eq_sub] using hAB
  have hinv := PosDef.inv_le_inv_of_le (posDef_add_const_smul_one hA hApos)
    (posDef_add_const_smul_one hB hBpos) hle_shift
  rw [Matrix.le_iff] at hinv ⊢
  simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using hinv

/-- Elementary normalized operator-monotone kernel on `[0, ∞)` parameterized by `u ∈ [0, 1]`,
extended by `0` on `(-∞, 0]`: `loewnerElem u t = t / ((1 - u) + u * t)` for `t > 0`. -/
noncomputable def loewnerElem (u t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else t / ((1 - u) + u * t)

theorem loewnerElem_zero (u : ℝ) : loewnerElem u 0 = 0 := by simp [loewnerElem]

theorem loewnerElem_one (u : ℝ) : loewnerElem u 1 = 1 := by
  simp [loewnerElem, show ¬((1 : ℝ) ≤ 0) by norm_num]

theorem loewnerElem_of_nonpos (u : ℝ) {t : ℝ} (ht : t ≤ 0) : loewnerElem u t = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

theorem loewnerElem_denom_pos {u t : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (ht : 0 < t) :
    0 < (1 - u) + u * t := by
  rcases eq_or_lt_of_le hu.1 with rfl | hupos
  · simp
  · nlinarith [hu.2]

theorem continuous_loewnerElem_param (t : ℝ) :
    Continuous (fun u : Set.Icc (0 : ℝ) 1 ↦ loewnerElem u.val t) := by
  by_cases ht : t ≤ 0
  · simp only [loewnerElem, ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]
    exact continuous_const
  · have htpos : 0 < t := lt_of_not_ge ht
    simp only [loewnerElem, ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]
    refine continuous_const.div ?_ fun u ↦ (loewnerElem_denom_pos u.property htpos).ne'
    exact (continuous_const.sub continuous_subtypeVal).add
      (continuous_subtypeVal.mul continuous_const)

private theorem isOperatorMonotoneOn_loewnerElem_Ioo {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) (loewnerElem v) := by
  have hc : 0 < (1 - v) / v := div_pos (sub_pos.mpr hv.2) hv.1
  have hbase : IsOperatorMonotoneOn (Set.Ici (0 : ℝ))
      (fun t : ℝ ↦ ((1 - v) / v ^ 2) * (-(t + (1 - v) / v)⁻¹) + v⁻¹) :=
    ((isOperatorMonotoneOn_neg_inv_add (I := Set.Ici (0 : ℝ)) (c := (1 - v) / v)
      fun t ht ↦ by have : 0 ≤ t := ht; linarith).const_mul
        (div_nonneg (sub_nonneg.mpr hv.2.le) (sq_nonneg v))).add_const v⁻¹
  refine hbase.congr fun t ht ↦ ?_
  have hv0 : v ≠ 0 := hv.1.ne'
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht) with rfl | htpos
  · simp only [loewnerElem, le_refl, ↓reduceIte, zero_add]
    have h1v : 1 - v ≠ 0 := (sub_pos.mpr hv.2).ne'
    field_simp [hv0, h1v]
    ring
  · simp only [loewnerElem, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr htpos))]
    have hden2 : 1 - v + v * t ≠ 0 := (loewnerElem_denom_pos ⟨hv.1.le, hv.2.le⟩ htpos).ne'
    have hsum : t + (1 - v) / v = (1 - v + v * t) / v := by field_simp [hv0]; ring
    rw [hsum]
    field_simp [hv0, hden2]
    ring

/-- For every `u ∈ [0, 1]`, the elementary kernel `loewnerElem u` is operator monotone on
`[0, ∞)`. -/
theorem isOperatorMonotoneOn_loewnerElem {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) (loewnerElem u) := by
  rcases eq_or_lt_of_le hu.1 with rfl | hupos
  · refine (isOperatorMonotoneOn_id (Set.Ici (0 : ℝ))).congr fun t ht ↦ ?_
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht) with rfl | htpos
    · simp [loewnerElem]
    · simp [loewnerElem, not_le.mpr htpos]
  · rcases eq_or_lt_of_le hu.2 with rfl | hult
    · let uSeq : ℕ → ℝ := fun k ↦ 1 - ((k : ℝ) + 2)⁻¹
      have huSeq_mem : ∀ k, uSeq k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ by
        have hpos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
        have hlt : ((k : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        exact ⟨by dsimp [uSeq]; linarith, by dsimp [uSeq]; linarith⟩
      refine isOperatorMonotoneOn_of_tendsto (l := atTop) (f := fun k ↦ loewnerElem (uSeq k))
        (Eventually.of_forall fun k ↦ isOperatorMonotoneOn_loewnerElem_Ioo (huSeq_mem k))
        fun t ht ↦ ?_
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht) with rfl | htpos
      · simp [loewnerElem]
      · have hu_lim : Tendsto uSeq atTop (𝓝 1) := by
          have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [uSeq] using tendsto_const_nhds.sub hinv
        have hden_lim : Tendsto (fun k ↦ (1 - uSeq k) + uSeq k * t) atTop (𝓝 t) := by
          have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hu_lim).add
            (hu_lim.mul (tendsto_const_nhds (x := t)))
          simpa using h1
        have hdiv : Tendsto (fun k ↦ t / ((1 - uSeq k) + uSeq k * t)) atTop (𝓝 1) := by
          have h0 := (tendsto_const_nhds (x := t)).div hden_lim htpos.ne'
          rw [div_self htpos.ne'] at h0
          exact h0
        simpa [loewnerElem, not_le.mpr htpos, div_self htpos.ne'] using hdiv
    · exact isOperatorMonotoneOn_loewnerElem_Ioo ⟨hupos, hult⟩

end ElementaryKernels

/-! ### Compact convex slice and its extreme points -/

section LoewnerSlice

/-- The compact convex slice of normalized operator-monotone functions on `[0, ∞)` extended by
`0` on `(-∞, 0)`. -/
def loewnerSlice : Set (ℝ → ℝ) :=
  {h : ℝ → ℝ | IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) h ∧ h 0 = 0 ∧ h 1 = 1 ∧ ∀ x < 0, h x = 0}

private theorem loewnerElem_mem_loewnerSlice {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    loewnerElem u ∈ loewnerSlice :=
  ⟨isOperatorMonotoneOn_loewnerElem hu, loewnerElem_zero u, loewnerElem_one u,
    fun _ hx ↦ loewnerElem_of_nonpos u hx.le⟩

private theorem convex_loewnerSlice : Convex ℝ loewnerSlice := by
  intro h₁ hh₁ h₂ hh₂ a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((hh₁.1.const_mul ha).add (hh₂.1.const_mul hb)).congr fun x _ ↦ rfl
  · simp [hh₁.2.1, hh₂.2.1]
  · simp [hh₁.2.2.1, hh₂.2.2.1, hab]
  · intro x hx
    simp [hh₁.2.2.2 x hx, hh₂.2.2.2 x hx]

private theorem isCompact_loewnerSlice : IsCompact loewnerSlice := by
  have hsub : loewnerSlice ⊆ Set.pi Set.univ (fun x : ℝ ↦ Set.Icc (0 : ℝ) (max 1 x)) := by
    intro h hh x _
    by_cases hx0 : x < 0
    · rw [hh.2.2.2 x hx0]
      exact ⟨le_rfl, le_trans zero_le_one (le_max_left 1 x)⟩
    · have hx : 0 ≤ x := not_lt.mp hx0
      have hge0 : 0 ≤ h x := by
        rw [← hh.2.1]
        exact hh.1.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
      refine ⟨hge0, ?_⟩
      by_cases hx1 : x ≤ 1
      · have hle1 : h x ≤ 1 := by
          rw [← hh.2.2.1]
          exact hh.1.monotoneOn (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr zero_le_one) hx1
        exact le_trans hle1 (le_max_left 1 x)
      · have hxgt : 1 < x := not_le.mp hx1
        have hslope := slope_antitone_of_opMon hh.1 hh.2.1
          (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr (by linarith)) hxgt.le
        dsimp only at hslope
        rw [hh.2.2.1, div_one] at hslope
        have hlex : h x ≤ x := (div_le_iff₀ (by linarith)).mp hslope |>.trans_eq (one_mul x)
        exact le_trans hlex (le_max_right 1 x)
  have hclosed : IsClosed loewnerSlice := by
    rw [← closure_subset_iff_isClosed]
    intro h hh
    have hnb : (𝓝 h ⊓ 𝓟 loewnerSlice).NeBot := mem_closure_iff_nhds.mp hh |> fun H ↦
      Filter.inf_principal_neBot_iff.mpr fun U hU ↦ H U hU
    have hpt : ∀ x : ℝ, Tendsto (fun g : ℝ → ℝ ↦ g x) (𝓝 h ⊓ 𝓟 loewnerSlice) (𝓝 (h x)) :=
      fun x ↦ ((continuous_apply x).tendsto h).mono_left inf_le_left
    have hev : ∀ᶠ g in 𝓝 h ⊓ 𝓟 loewnerSlice, g ∈ loewnerSlice :=
      Filter.eventually_inf_principal.mpr (Eventually.of_forall fun _ hg ↦ hg)
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact isOperatorMonotoneOn_of_tendsto (hev.mono fun _ hg ↦ hg.1) fun x _ ↦ hpt x
    · exact tendsto_nhds_unique (hpt 0)
        (tendsto_const_nhds.congr' (hev.mono fun _ hg ↦ hg.2.1.symm))
    · exact tendsto_nhds_unique (hpt 1)
        (tendsto_const_nhds.congr' (hev.mono fun _ hg ↦ hg.2.2.1.symm))
    · intro x hx
      exact tendsto_nhds_unique (hpt x)
        (tendsto_const_nhds.congr' (hev.mono fun _ hg ↦ (hg.2.2.2 x hx).symm))
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

private theorem concaveOn_Ici_of_isOperatorMonotoneOn {h : ℝ → ℝ}
    (hh : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) h) : ConcaveOn ℝ (Set.Ici (0 : ℝ)) h := by
  have hconv := hh.isOperatorConvexOn_neg
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hA : (diagonal (fun _ : Fin 1 ↦ (x : ℂ))).IsHermitian := isHermitian_diagonal_ofReal _
  have hB : (diagonal (fun _ : Fin 1 ↦ (y : ℂ))).IsHermitian := isHermitian_diagonal_ofReal _
  have hspA : spectrum ℝ (diagonal (fun _ : Fin 1 ↦ (x : ℂ))) ⊆ Set.Ici 0 := by
    rw [spectrum_real_diagonal_ofReal]; rintro _ ⟨_, rfl⟩; exact hx
  have hspB : spectrum ℝ (diagonal (fun _ : Fin 1 ↦ (y : ℂ))) ⊆ Set.Ici 0 := by
    rw [spectrum_real_diagonal_ofReal]; rintro _ ⟨_, rfl⟩; exact hy
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  have hmat := hconv 1 _ _ hA hB hspA hspB a ha_mem
  have hcomb : a • diagonal (fun _ : Fin 1 ↦ (x : ℂ)) +
      (1 - a) • diagonal (fun _ : Fin 1 ↦ (y : ℂ)) =
      diagonal (fun _ : Fin 1 ↦ ((a * x + (1 - a) * y : ℝ) : ℂ)) := by
    ext i j
    fin_cases i; fin_cases j
    simp [Complex.real_smul]
  rw [hcomb, Matrix.cfc_diagonal _ _ ((Set.finite_range _).continuousOn _),
    Matrix.cfc_diagonal _ _ ((Set.finite_range _).continuousOn _),
    Matrix.cfc_diagonal _ _ ((Set.finite_range _).continuousOn _)] at hmat
  have hpsd := Matrix.le_iff.mp hmat
  have h00 := hpsd.diag_nonneg (i := (0 : Fin 1))
  have hval : (a • diagonal (fun _ : Fin 1 ↦ ((-h x : ℝ) : ℂ)) +
      (1 - a) • diagonal (fun _ : Fin 1 ↦ ((-h y : ℝ) : ℂ)) -
      diagonal (fun _ : Fin 1 ↦ ((-h (a * x + (1 - a) * y) : ℝ) : ℂ))) 0 0 =
      (((a * (-h x) + (1 - a) * (-h y) - (-h (a * x + (1 - a) * y))) : ℝ) : ℂ) := by
    simp [Complex.real_smul]
  rw [hval, Complex.zero_le_real] at h00
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  simpa [smul_eq_mul] using show a * h x + (1 - a) * h y ≤ h (a * x + (1 - a) * y) by linarith

/-- An operator-monotone function on `[0, ∞)` vanishing at `0` and `1` vanishes identically on
`[0, ∞)`. -/
theorem eq_zero_of_opMon_zero_one {p : ℝ → ℝ}
    (hp : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) p) (hp0 : p 0 = 0) (hp1 : p 1 = 0) :
    ∀ t ≥ 0, p t = 0 := by
  intro t ht
  have hge0 : 0 ≤ p t := by
    rw [← hp0]; exact hp.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  by_cases ht1 : t ≤ 1
  · have hle0 : p t ≤ 0 := by
      rw [← hp1]; exact hp.monotoneOn (Set.mem_Ici.mpr ht) (Set.mem_Ici.mpr zero_le_one) ht1
    linarith
  · have htgt : 1 < t := not_le.mp ht1
    have hslope := slope_antitone_of_opMon hp hp0
      (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr (by linarith)) htgt.le
    dsimp only at hslope
    rw [hp1, zero_div] at hslope
    have hle0 : p t ≤ 0 := (div_nonpos_iff.mp hslope).elim (fun h ↦ by linarith) (fun h ↦ h.1)
    linarith

set_option linter.longDeclaration false in
private theorem extremePoints_loewnerSlice_subset :
    loewnerSlice.extremePoints ℝ ⊆ Set.range (fun u : Set.Icc (0 : ℝ) 1 ↦ loewnerElem u.val) := by
  intro h hh_ext
  have hh : h ∈ loewnerSlice := hh_ext.1
  obtain ⟨hh_mon, hh0, hh1, hh_neg⟩ := hh
  let c₀ : ℝ := sInf (h '' Set.Ioi (0 : ℝ))
  have hbdd : BddBelow (h '' Set.Ioi (0 : ℝ)) := ⟨0, by
    rintro _ ⟨x, hx, rfl⟩
    rw [← hh0]
    exact hh_mon.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt hx)) (le_of_lt hx)⟩
  have hne : (h '' Set.Ioi (0 : ℝ)).Nonempty := ⟨h 1, 1, Set.mem_Ioi.mpr zero_lt_one, rfl⟩
  have hc₀_nonneg : 0 ≤ c₀ := le_csInf hne fun _ ⟨x, hx, hxe⟩ ↦ by
    subst hxe; rw [← hh0]
    exact hh_mon.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt hx)) (le_of_lt hx)
  have hc₀_le_one : c₀ ≤ 1 := by
    rw [← hh1]; exact csInf_le hbdd ⟨1, Set.mem_Ioi.mpr zero_lt_one, rfl⟩
  have hc₀_le : ∀ x > 0, c₀ ≤ h x := fun x hx ↦ csInf_le hbdd ⟨x, hx, rfl⟩
  have hlim_c₀ : Tendsto h (𝓝[>] (0 : ℝ)) (𝓝 c₀) := by
    rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with x hx using lt_of_lt_of_le ha (hc₀_le x hx)
    · obtain ⟨_, ⟨δ, hδpos, rfl⟩, hδlt⟩ := exists_lt_of_csInf_lt hne hb
      filter_upwards [Ioo_mem_nhdsGT hδpos] with x hx
      exact lt_of_le_of_lt (hh_mon.monotoneOn (Set.mem_Ici.mpr hx.1.le)
        (Set.mem_Ici.mpr hδpos.le) hx.2.le) hδlt
  rcases eq_or_lt_of_le hc₀_le_one with hc₀_one | hc₀_lt
  · refine ⟨⟨1, zero_le_one, le_rfl⟩, ?_⟩
    ext x
    by_cases hx0 : x ≤ 0
    · rcases eq_or_lt_of_le hx0 with rfl | hxlt
      · simp [loewnerElem, hh0]
      · simp [loewnerElem, hxlt.le, hh_neg x hxlt]
    · have hxpos : 0 < x := not_le.mp hx0
      simp only [loewnerElem, ite_eq_right_iff.mpr (fun hle ↦ absurd hle hx0)]
      have hge1 : 1 ≤ h x := by rw [← hc₀_one]; exact hc₀_le x hxpos
      by_cases hx1 : x ≤ 1
      · have hle1 : h x ≤ 1 := by
          rw [← hh1]
          exact hh_mon.monotoneOn (Set.mem_Ici.mpr hxpos.le) (Set.mem_Ici.mpr zero_le_one) hx1
        have : h x = 1 := le_antisymm hle1 hge1
        rw [this]; field_simp; ring
      · have hxgt : 1 < x := not_le.mp hx1
        have hhalf : h (1 / 2) = 1 := by
          have h1 : 1 ≤ h (1 / 2) :=
            calc (1 : ℝ) = c₀ := hc₀_one.symm
              _ ≤ h (1 / 2) := hc₀_le (1 / 2) (by norm_num)
          have h2 : h (1 / 2) ≤ 1 :=
            calc h (1 / 2) ≤ h 1 := hh_mon.monotoneOn (Set.mem_Ici.mpr (by norm_num))
                  (Set.mem_Ici.mpr zero_le_one) (by norm_num)
              _ = 1 := hh1
          linarith
        have hconc := concaveOn_Ici_of_isOperatorMonotoneOn hh_mon
        let t : ℝ := (1 / 2 : ℝ) / (x - 1 / 2)
        have htpos : 0 < t := div_pos (by norm_num) (by linarith)
        have htlt : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have hcomb : (1 - t) * (1 / 2 : ℝ) + t * x = 1 := by
          have hne2 : 2 * x - 1 ≠ 0 := by linarith
          have ht_eq : t = (2 * x - 1)⁻¹ := by
            dsimp [t]; field_simp [show x - 1 / 2 ≠ 0 by linarith]
          rw [ht_eq]; field_simp [hne2]; ring
        have hci := hconc.2 (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
          (Set.mem_Ici.mpr hxpos.le) (sub_nonneg.mpr htlt.le) htpos.le (by ring)
        simp only [smul_eq_mul, hcomb, hh1, hhalf, mul_one] at hci
        have hle1 : h x ≤ 1 := by nlinarith
        have : h x = 1 := le_antisymm hle1 hge1
        rw [this]; field_simp; ring
  · rcases eq_or_lt_of_le hc₀_nonneg with hc₀_zero | hc₀_pos
    · have hcont0 : ContinuousWithinAt h (Set.Ici (0 : ℝ)) 0 := by
        rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        have hlim0 : Tendsto h (𝓝[>] (0 : ℝ)) (𝓝 (h 0)) := by
          simpa [hh0, ← hc₀_zero] using hlim_c₀
        obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim0 ε hε
        refine ⟨δ, hδ, fun x hx hxd ↦ ?_⟩
        rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from hx) with rfl | hxpos
        · simpa using hε
        · exact hball hxpos hxd
      obtain ⟨α, hα, h1g_mon, htg_mon⟩ := hh_mon.exists_dividedDiff_split hcont0 hh0 hh1
      let g : ℝ → ℝ := fun t ↦ if t = 1 then α else (h t - 1) / (t - 1)
      let p₁ : ℝ → ℝ := fun t ↦ if t < 0 then 0 else 1 - g t
      let p₂ : ℝ → ℝ := fun t ↦ if t < 0 then 0 else t * g t
      have hp₁_mon : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) p₁ :=
        h1g_mon.congr fun t ht ↦ by simp [p₁, g, not_lt.mpr (show (0 : ℝ) ≤ t from ht)]
      have hp₂_mon : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) p₂ :=
        htg_mon.congr fun t ht ↦ by simp [p₂, g, not_lt.mpr (show (0 : ℝ) ≤ t from ht)]
      have hp₁0 : p₁ 0 = 0 := by simp [p₁, g, hh0]
      have hp₂0 : p₂ 0 = 0 := by simp [p₂]
      have hp₁1 : p₁ 1 = 1 - α := by simp [p₁, g]
      have hp₂1 : p₂ 1 = α := by simp [p₂, g]
      have hsum : ∀ t : ℝ, p₁ t + p₂ t = h t := fun t ↦ by
        by_cases ht0 : t < 0
        · simp [p₁, p₂, ht0, hh_neg t ht0]
        · by_cases ht1 : t = 1
          · subst ht1; simp [p₁, p₂, g, hh1, show ¬((1 : ℝ) < 0) by norm_num]
          · simp only [p₁, p₂, g, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt ht0),
              ite_eq_right_iff.mpr (fun heq ↦ absurd heq ht1)]
            have hne1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
            field_simp [hne1]
            ring
      rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
      · have hp₂z := eq_zero_of_opMon_zero_one hp₂_mon hp₂0 hp₂1
        refine ⟨⟨1, zero_le_one, le_rfl⟩, ?_⟩
        ext t
        by_cases ht0 : t ≤ 0
        · rcases eq_or_lt_of_le ht0 with rfl | htlt
          · simp [loewnerElem, hh0]
          · simp [loewnerElem, htlt.le, hh_neg t htlt]
        · have htpos : 0 < t := not_le.mp ht0
          by_cases ht1 : t = 1
          · subst ht1; simp [loewnerElem, hh1]
          · have h0 := hp₂z t htpos.le
            simp only [p₂, g, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt.mpr htpos.le)),
              ite_eq_right_iff.mpr (fun heq ↦ absurd heq ht1)] at h0
            have hdiv0 : (h t - 1) / (t - 1) = 0 :=
              (mul_eq_zero.mp h0).resolve_left htpos.ne'
            have hht : h t = 1 := sub_eq_zero.mp ((div_eq_zero_iff.mp hdiv0).resolve_right
              (sub_ne_zero.mpr ht1))
            rw [hht]; simp [loewnerElem, ht0, htpos.ne']
      · rcases eq_or_lt_of_le hα.2 with rfl | hα_lt
        · have hp₁z := eq_zero_of_opMon_zero_one hp₁_mon hp₁0 (by linarith [hp₁1])
          refine ⟨⟨0, le_rfl, zero_le_one⟩, ?_⟩
          ext t
          by_cases ht0 : t ≤ 0
          · rcases eq_or_lt_of_le ht0 with rfl | htlt
            · simp [loewnerElem, hh0]
            · simp [loewnerElem, htlt.le, hh_neg t htlt]
          · have htpos : 0 < t := not_le.mp ht0
            by_cases ht1 : t = 1
            · subst ht1; simp [loewnerElem, hh1]
            · have h0 := hp₁z t htpos.le
              simp only [p₁, g, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt.mpr htpos.le)),
                ite_eq_right_iff.mpr (fun heq ↦ absurd heq ht1)] at h0
              have hdiv1 : (h t - 1) / (t - 1) = 1 := by linarith
              have hht : h t = t := by
                have := (div_eq_iff (sub_ne_zero.mpr ht1)).mp hdiv1
                linarith
              rw [hht]; simp [loewnerElem, ht0]
        · let h₁ : ℝ → ℝ := (1 - α)⁻¹ • p₁
          let h₂ : ℝ → ℝ := α⁻¹ • p₂
          have hh₁_mem : h₁ ∈ loewnerSlice := by
            refine ⟨(hp₁_mon.const_mul (by positivity)).congr fun _ _ ↦ rfl, ?_, ?_, ?_⟩
            · simp [h₁, hp₁0]
            · simp [h₁, hp₁1, inv_mul_cancel₀ (by linarith : 1 - α ≠ 0)]
            · intro x hx; simp [h₁, p₁, hx]
          have hh₂_mem : h₂ ∈ loewnerSlice := by
            refine ⟨(hp₂_mon.const_mul (by positivity)).congr fun _ _ ↦ rfl, ?_, ?_, ?_⟩
            · simp [h₂, hp₂0]
            · simp [h₂, hp₂1, inv_mul_cancel₀ hα_pos.ne']
            · intro x hx; simp [h₂, p₂, hx]
          have hseg : h ∈ openSegment ℝ h₁ h₂ :=
            ⟨1 - α, α, sub_pos.mpr hα_lt, hα_pos, by ring, by
              ext t
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h₁, h₂]
              rw [← mul_assoc, mul_inv_cancel₀ (by linarith : 1 - α ≠ 0), one_mul,
                ← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul]
              exact hsum t⟩
          have heq₂ : h₂ = h := hh_ext.2 hh₂_mem hh₁_mem (openSegment_symm ℝ h₁ h₂ ▸ hseg)
          refine ⟨⟨1 - α, sub_nonneg.mpr hα_lt.le, by linarith⟩, ?_⟩
          ext t
          by_cases ht0 : t ≤ 0
          · rcases eq_or_lt_of_le ht0 with rfl | htlt
            · simp [loewnerElem, hh0]
            · simp [loewnerElem, htlt.le, hh_neg t htlt]
          · have htpos : 0 < t := not_le.mp ht0
            by_cases ht1 : t = 1
            · subst ht1; simp [loewnerElem, hh1]
            · have hpt := congrFun heq₂ t
              simp only [h₂, Pi.smul_apply, smul_eq_mul, p₂, g,
                ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt.mpr htpos.le)),
                ite_eq_right_iff.mpr (fun heq ↦ absurd heq ht1)] at hpt
              have hne1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
              have hmul : t * (h t - 1) = α * (t - 1) * h t := by
                have h1 : t * ((h t - 1) / (t - 1)) = α * h t := by
                  have := congrArg (α * ·) hpt
                  rwa [← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul] at this
                have h2 : t * (h t - 1) / (t - 1) = α * h t := by rwa [← mul_div_assoc] at h1
                have := (div_eq_iff hne1).mp h2
                linarith
              have hden : 1 - (1 - α) + (1 - α) * t > 0 := by nlinarith
              simp only [loewnerElem, ite_eq_right_iff.mpr (fun hle ↦ absurd hle ht0)]
              rw [div_eq_iff hden.ne']
              linarith
    · exfalso
      let h₂ : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else (h x - c₀) / (1 - c₀)
      have hh₂_Ioi : IsOperatorMonotoneOn (Set.Ioi (0 : ℝ)) h₂ := by
        have h1 := ((hh_mon.subset Set.Ioi_subset_Ici_self).add_const (-c₀)).const_mul
          (inv_nonneg.mpr (sub_pos.mpr hc₀_lt).le)
        refine h1.congr fun x hx ↦ ?_
        have hxpos : 0 < x := hx
        simp only [h₂, ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr hxpos))]
        ring
      have hh₂_cont : ContinuousOn h₂ (Set.Ici (0 : ℝ)) := by
        intro x hx
        rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from hx) with rfl | hxpos
        · have hlim0 : Tendsto h₂ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            have h1 : Tendsto (fun t ↦ (h t - c₀) / (1 - c₀)) (𝓝[>] (0 : ℝ))
                (𝓝 ((c₀ - c₀) / (1 - c₀))) :=
              (hlim_c₀.sub tendsto_const_nhds).div_const (1 - c₀)
            simp only [sub_self, zero_div] at h1
            refine h1.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with t ht
            simp [h₂, not_le.mpr (show (0 : ℝ) < t from ht)]
          rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
          intro ε hε
          obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim0 ε hε
          refine ⟨δ, hδ, fun t ht htd ↦ ?_⟩
          rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht) with rfl | htpos
          · simpa [h₂] using hε
          · simpa [h₂] using hball htpos htd
        · exact (hh₂_Ioi.continuousOn_Ioi_of_Ioi.continuousAt
            (isOpen_Ioi.mem_nhds hxpos)).continuousWithinAt
      have hh₂_mem : h₂ ∈ loewnerSlice :=
        ⟨hh₂_Ioi.Ici_of_Ioi_continuousOn hh₂_cont, by simp [h₂],
          by simp [h₂, show ¬((1 : ℝ) ≤ 0) by norm_num, hh1,
            div_self (sub_pos.mpr hc₀_lt).ne'],
          fun x hx ↦ by simp [h₂, hx.le]⟩
      have hseg : h ∈ openSegment ℝ (loewnerElem 1) h₂ :=
        ⟨c₀, 1 - c₀, hc₀_pos, sub_pos.mpr hc₀_lt, by ring, by
          ext x
          by_cases hx0 : x ≤ 0
          · rcases eq_or_lt_of_le hx0 with rfl | hxlt
            · simp [loewnerElem, h₂, hh0]
            · simp [loewnerElem, h₂, hxlt.le, hh_neg x hxlt]
          · have hxpos : 0 < x := not_le.mp hx0
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, loewnerElem, h₂,
              ite_eq_right_iff.mpr (fun hle ↦ absurd hle hx0)]
            have h1c : 1 - c₀ ≠ 0 := (sub_pos.mpr hc₀_lt).ne'
            field_simp [hxpos.ne', h1c]
            ring⟩
      have heq₁ : loewnerElem 1 = h :=
        hh_ext.2 (loewnerElem_mem_loewnerSlice ⟨zero_le_one, le_rfl⟩) hh₂_mem hseg
      have hc1 : c₀ = 1 := by
        have himg : h '' Set.Ioi (0 : ℝ) = {1} := by
          ext y
          simp only [Set.mem_image, Set.mem_Ioi, Set.mem_singleton_iff]
          constructor
          · rintro ⟨x, hx, rfl⟩
            rw [← heq₁]; simp [loewnerElem, not_le.mpr hx, hx.ne']
          · rintro rfl
            exact ⟨1, zero_lt_one, hh1⟩
        simp [c₀, himg]
      linarith

/-- **Krein--Milman representation on `[0, ∞)`:** every normalized operator-monotone function
`h ∈ loewnerSlice` is the average of the elementary kernels `loewnerElem u` against a Borel
probability measure on `[0, 1]`. -/
theorem exists_loewnerElem_integral_of_mem_loewnerSlice {h : ℝ → ℝ} (hh : h ∈ loewnerSlice) :
    ∃ ν : ProbabilityMeasure (Set.Icc (0 : ℝ) 1),
      ∀ t : ℝ, h t = ∫ u : Set.Icc (0 : ℝ) 1, loewnerElem u.val t ∂(ν : Measure _) := by
  let Φ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) → (ℝ → ℝ) :=
    fun ν t ↦ ∫ u : Set.Icc (0 : ℝ) 1, loewnerElem u.val t ∂(ν : Measure _)
  have hΦ_cont : Continuous Φ :=
    continuous_pi fun t ↦ ProbabilityMeasure.continuous_integral_continuousMap
      (⟨fun u ↦ loewnerElem u.val t, continuous_loewnerElem_param t⟩ :
        C(Set.Icc (0 : ℝ) 1, ℝ))
  have hrange_closed : IsClosed (Set.range Φ) := by
    have hcomp : IsCompact (Set.range Φ) := by
      rw [← Set.image_univ]; exact isCompact_univ.image hΦ_cont
    exact hcomp.isClosed
  have hrange_conv : Convex ℝ (Set.range Φ) := by
    rintro _ ⟨ν₁, rfl⟩ _ ⟨ν₂, rfl⟩ a b ha hb hab
    let m₁ : Measure (Set.Icc (0 : ℝ) 1) := ENNReal.ofReal a • (ν₁ : Measure (Set.Icc (0 : ℝ) 1))
    let m₂ : Measure (Set.Icc (0 : ℝ) 1) := ENNReal.ofReal b • (ν₂ : Measure (Set.Icc (0 : ℝ) 1))
    let m : Measure (Set.Icc (0 : ℝ) 1) := m₁ + m₂
    have hm₁_fin : IsFiniteMeasure m₁ := ⟨by
      simp only [m₁, smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top⟩
    have hm₂_fin : IsFiniteMeasure m₂ := ⟨by
      simp only [m₂, smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top⟩
    have hm_prob : IsProbabilityMeasure m := ⟨by
      simp only [m, m₁, m₂, add_apply, smul_apply, smul_eq_mul, measure_univ,
        mul_one]
      rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩
    refine ⟨⟨m, hm_prob⟩, ?_⟩
    ext t
    have hint : ∀ μ : Measure (Set.Icc (0 : ℝ) 1), IsFiniteMeasure μ →
        Integrable (fun u : Set.Icc (0 : ℝ) 1 ↦ loewnerElem u.val t) μ := fun μ _ ↦
      (continuous_loewnerElem_param t).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change ∫ u : Set.Icc (0 : ℝ) 1, loewnerElem u.val t ∂m =
      a * (∫ u : Set.Icc (0 : ℝ) 1, loewnerElem u.val t ∂(ν₁ : Measure (Set.Icc (0 : ℝ) 1))) +
      b * (∫ u : Set.Icc (0 : ℝ) 1, loewnerElem u.val t ∂(ν₂ : Measure (Set.Icc (0 : ℝ) 1)))
    rw [integral_add_measure (hint m₁ hm₁_fin) (hint m₂ hm₂_fin),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
    rfl
  have hextr_sub : loewnerSlice.extremePoints ℝ ⊆ Set.range Φ := by
    intro g hg
    obtain ⟨u, rfl⟩ := extremePoints_loewnerSlice_subset hg
    refine ⟨MeasureTheory.diracProba u, ?_⟩
    ext t
    change ∫ x : Set.Icc (0 : ℝ) 1, loewnerElem x.val t ∂(Measure.dirac u) = loewnerElem u.val t
    exact integral_dirac (fun x : Set.Icc (0 : ℝ) 1 ↦ loewnerElem x.val t) u
  have hsub : loewnerSlice ⊆ Set.range Φ := by
    rw [← closure_convexHull_extremePoints isCompact_loewnerSlice convex_loewnerSlice]
    exact closure_minimal (convexHull_min hextr_sub hrange_conv) hrange_closed
  obtain ⟨ν, hν⟩ := hsub hh
  exact ⟨ν, fun t ↦ (congrFun hν t).symm⟩

end LoewnerSlice

end Matrix
