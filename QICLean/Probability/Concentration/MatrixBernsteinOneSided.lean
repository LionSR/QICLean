/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Probability.Concentration.MatrixCumulantSubadditivity

/-!
# Unrestricted matrix cumulant subadditivity and the one-sided Hermitian matrix Bernstein inequality

This module removes the two-sided norm-boundedness restriction from the Hermitian matrix
Laplace transform method of Tropp 2012.

First, for any almost surely Hermitian random matrix `Y` whose matrix moment generating function
`E e^Y` exists (that is, `e^Y` is Bochner integrable), the expectation `E e^Y` is positive
definite, so `log E e^Y` is defined without any lower bound on `Y`. Clamping the spectrum of
every summand to `[-m, m]` reduces the general case to the norm-bounded theorems of
`QICLean.Probability.Concentration.MatrixCumulantSubadditivity`: as `m → ∞`, the clamped
exponentials are dominated by `1 + ‖e^Y‖`, so `E e^{Y_k^{(m)}} → E e^{Y_k}` by dominated
convergence and `log E e^{Y_k^{(m)}} → log E e^{Y_k}` by continuity of the continuous functional
calculus on positive definite matrices, while Fatou's lemma passes to the limit on the left-hand
side. This establishes Tropp 2012, Corollary 3.3 and Lemma 3.4, under the sole hypothesis that
the matrix moment generating functions exist.

Second, for independent, centred, almost surely Hermitian random matrices `Y_k` with integrable
squares and the one-sided upper bound `Y_k ≤ R 1` almost surely, `e^{θ Y_k}` is bounded by
`e^{θ R}` in operator norm for every `θ ≥ 0` and hence integrable. Combined with the transfer
rule `e^{θ Y_k} ≤ 1 + θ Y_k + g(θ) Y_k²` and the unrestricted subadditivity lemma, this yields
Tropp 2012, Lemma 6.7, Corollary 3.7, and the one-sided Hermitian matrix Bernstein inequality
(Tropp 2012, Theorems 1.4 and 6.1).

## Main results

* `Matrix.posDef_integral_exp`: positivity of the matrix moment generating function `E e^Y`.
* `Matrix.integral_re_trace_exp_add_le_of_integrable_exp`: the Jensen step under integrable
  matrix moment generating function (Tropp 2012, Corollary 3.3).
* `Matrix.integral_re_trace_exp_add_sum_le_of_integrable_exp`: subadditivity of matrix cumulant
  generating functions under integrable matrix moment generating functions (Tropp 2012,
  Lemma 3.4).
* `Matrix.integral_re_trace_exp_smul_sum_le_of_le_smul_one`: trace moment generating function
  bound under the one-sided bound `Y_k ≤ R 1` (Tropp 2012, Lemma 6.7 and Corollary 3.7).
* `Matrix.measureReal_exists_le_mem_spectrum_sum_le_of_le_smul_one`: the one-sided Hermitian
  matrix Bernstein inequality (Tropp 2012, Theorems 1.4 and 6.1).

## References

* J. A. Tropp, *User-friendly tail bounds for sums of random matrices*,
  Found. Comput. Math. 12 (2012) 389–434, Corollary 3.3, Lemma 3.4, Corollary 3.7,
  Lemma 6.7, Theorems 1.4 and 6.1.
* J. A. Tropp, *An Introduction to Matrix Concentration Inequalities*,
  Found. Trends Mach. Learn. 8 (2015), Chapters 3 and 6.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder ENNReal

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Spectral clamping and continuity of the matrix logarithm -/

/-- Two-sided spectral clamping of a matrix to `[-c, c]` via the continuous functional calculus.
On non-Hermitian inputs this returns zero. -/
private noncomputable def spectralClamp (c : ℝ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc (fun x : ℝ ↦ max (-c) (min x c)) A

private lemma isHermitian_spectralClamp (c : ℝ) (A : Matrix n n ℂ) :
    (spectralClamp c A).IsHermitian :=
  (IsSelfAdjoint.cfc (f := fun x : ℝ ↦ max (-c) (min x c)) (a := A)).isHermitian

private lemma measurable_spectralClamp (c : ℝ) : Measurable (spectralClamp (n := n) c) := by
  have hset : MeasurableSet {A : Matrix n n ℂ | A.IsHermitian} :=
    (show IsClosed {A : Matrix n n ℂ | Aᴴ = A} from
      isClosed_eq continuous_id.matrix_conjTranspose continuous_id).measurableSet
  apply measurable_of_restrict_of_restrict_compl hset
  · exact (Continuous.cfc_of_mem_nhdsSet (s := Set.univ) (fun x : ℝ ↦ max (-c) (min x c))
      (by simp) continuous_subtype_val (fun A ↦ A.property.isSelfAdjoint)
      (by fun_prop)).measurable
  · have heq : (fun A : {A : Matrix n n ℂ // ¬ A.IsHermitian} ↦
        spectralClamp c A.val) = fun _ ↦ 0 := by
      funext A
      exact cfc_apply_of_not_predicate A.val fun h ↦ A.property h.isHermitian
    change Measurable (fun A : {A : Matrix n n ℂ // ¬ A.IsHermitian} ↦ spectralClamp c A.val)
    rw [heq]
    exact measurable_const

private lemma norm_spectralClamp_le {c : ℝ} (hc : 0 ≤ c) (A : Matrix n n ℂ) :
    ‖spectralClamp c A‖ ≤ c := by
  refine norm_cfc_le hc fun x _ ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private lemma IsHermitian.spectralClamp_eq_self {A : Matrix n n ℂ} (hA : A.IsHermitian) {c : ℝ}
    (hc : ‖A‖ ≤ c) : spectralClamp c A = A := by
  have hspec : spectrum ℝ A ⊆ Set.Icc (-c) c :=
    hA.spectrum_subset_Icc ⟨hA.neg_smul_one_le_of_norm_le hc, hA.le_smul_one_of_norm_le hc⟩
  calc spectralClamp c A = cfc (fun x : ℝ ↦ x) A := by
        refine cfc_congr fun x hx ↦ ?_
        rw [min_eq_left (hspec hx).2, max_eq_right (hspec hx).1]
    _ = A := cfc_id' ℝ A

private lemma IsHermitian.eventually_spectralClamp_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∀ᶠ m : ℕ in atTop, spectralClamp (m : ℝ) A = A := by
  filter_upwards [eventually_ge_atTop ⌈‖A‖⌉₊] with m hm
  exact hA.spectralClamp_eq_self ((Nat.le_ceil ‖A‖).trans (by exact_mod_cast hm))

private lemma IsHermitian.norm_exp_spectralClamp_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {c : ℝ}
    (hc : 0 ≤ c) : ‖NormedSpace.exp (spectralClamp c A)‖ ≤ 1 + ‖NormedSpace.exp A‖ := by
  have hsc : (spectralClamp c A).IsHermitian := isHermitian_spectralClamp c A
  have hnonneg : 0 ≤ NormedSpace.exp (spectralClamp c A) := hsc.isSelfAdjoint.exp_nonneg
  rw [CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity) hnonneg,
    Algebra.algebraMap_eq_smul_one]
  have hexp_sc : NormedSpace.exp (spectralClamp c A) =
      cfc (fun x : ℝ ↦ Real.exp (max (-c) (min x c))) A := by
    rw [← CFC.real_exp_eq_normedSpace_exp hsc.isSelfAdjoint, spectralClamp,
      ← cfc_comp' Real.exp (fun x : ℝ ↦ max (-c) (min x c)) A Real.continuous_exp.continuousOn
        (by fun_prop) hA.isSelfAdjoint]
  have hone_add : (1 : Matrix n n ℂ) + NormedSpace.exp A =
      cfc (fun x : ℝ ↦ 1 + Real.exp x) A := by
    rw [cfc_add .., cfc_const_one ℝ A, CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint]
  have hle1 : NormedSpace.exp (spectralClamp c A) ≤ 1 + NormedSpace.exp A := by
    rw [hexp_sc, hone_add]
    refine cfc_mono fun x _ ↦ ?_
    rcases le_total x 0 with hx | hx
    · have hle : max (-c) (min x c) ≤ 0 := max_le (by linarith) ((min_le_left x c).trans hx)
      linarith [Real.exp_le_exp.mpr hle, Real.exp_zero, Real.exp_pos x]
    · have hle : max (-c) (min x c) ≤ x := max_le (by linarith) (min_le_left x c)
      linarith [Real.exp_le_exp.mpr hle]
  have hexpH : (NormedSpace.exp A).IsHermitian := by
    rw [← CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint]
    exact (IsSelfAdjoint.cfc (f := Real.exp) (a := A)).isHermitian
  have hle2 : (1 : Matrix n n ℂ) + NormedSpace.exp A ≤ (1 + ‖NormedSpace.exp A‖) • 1 := by
    rw [add_smul, one_smul]
    exact add_le_add_right (hexpH.le_smul_one_of_norm_le le_rfl) 1
  exact hle1.trans hle2

private lemma IsHermitian.norm_exp_le_of_le_smul_one {Y : Matrix n n ℂ} (hY : Y.IsHermitian)
    {R : ℝ} (hYR : Y ≤ R • 1) : ‖NormedSpace.exp Y‖ ≤ Real.exp R := by
  have h0 : 0 ≤ NormedSpace.exp Y := hY.isSelfAdjoint.exp_nonneg
  rw [CStarAlgebra.norm_le_iff_le_algebraMap _ (Real.exp_pos R).le h0,
    Algebra.algebraMap_eq_smul_one]
  have hspec : ∀ x ∈ spectrum ℝ Y, x ≤ R := by
    rw [← Algebra.algebraMap_eq_smul_one] at hYR
    exact (le_algebraMap_iff_spectrum_le (a := Y) hY.isSelfAdjoint).mp hYR
  rw [← CFC.real_exp_eq_normedSpace_exp hY.isSelfAdjoint, ← Algebra.algebraMap_eq_smul_one,
    ← cfc_const (Real.exp R) Y]
  exact cfc_mono fun x hx ↦ Real.exp_le_exp.mpr (hspec x hx)

omit [Fintype n] in
private lemma posDef_exists_smul_one_le [Finite n] {L : Matrix n n ℂ} (hL : L.PosDef) :
    ∃ a : ℝ, 0 < a ∧ a • (1 : Matrix n n ℂ) ≤ L := by
  have : Fintype n := Fintype.ofFinite n
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨1, one_pos, le_of_eq (Subsingleton.elim _ _)⟩
  · refine ⟨Finset.univ.inf' Finset.univ_nonempty hL.isHermitian.eigenvalues, ?_, ?_⟩
    · exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hL.eigenvalues_pos i
    · rw [← Algebra.algebraMap_eq_smul_one,
        algebraMap_le_iff_le_spectrum (a := L) hL.isHermitian.isSelfAdjoint]
      intro x hx
      rw [hL.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      exact Finset.inf'_le _ (Finset.mem_univ i)

private lemma tendsto_log_of_tendsto_posDef {A : ℕ → Matrix n n ℂ} {L : Matrix n n ℂ}
    (hH : ∀ m, (A m).IsHermitian) (hL : L.PosDef) (ht : Tendsto A atTop (𝓝 L)) :
    Tendsto (fun m ↦ CFC.log (A m)) atTop (𝓝 (CFC.log L)) := by
  obtain ⟨a, ha, haL⟩ := posDef_exists_smul_one_le hL
  set b := ‖L‖ + a / 2
  have hL_le : L ≤ ‖L‖ • (1 : Matrix n n ℂ) := hL.isHermitian.le_smul_one_of_norm_le le_rfl
  have hL_Icc : L ∈ Set.Icc ((a / 2) • (1 : Matrix n n ℂ)) (b • 1) := by
    refine ⟨?_, hL_le.trans ?_⟩
    · exact (smul_le_smul_of_nonneg_right (by linarith) zero_le_one).trans haL
    · exact smul_le_smul_of_nonneg_right (show ‖L‖ ≤ b by dsimp [b]; linarith) zero_le_one
  have hspecL : spectrum ℝ L ⊆ Set.Icc (a / 2) b := hL.isHermitian.spectrum_subset_Icc hL_Icc
  have hspecA : ∀ᶠ m in atTop, spectrum ℝ (A m) ⊆ Set.Icc (a / 2) b := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (a / 2) (by positivity)
    filter_upwards [eventually_ge_atTop N] with m hm
    have hnorm : ‖A m - L‖ ≤ a / 2 := (dist_eq_norm (A m) L ▸ hN m hm).le
    have hdH : (A m - L).IsHermitian := (hH m).sub hL.isHermitian
    have hlo : (a / 2) • (1 : Matrix n n ℂ) ≤ A m := by
      have h1 := add_le_add haL (hdH.neg_smul_one_le_of_norm_le hnorm)
      have h2 : a • (1 : Matrix n n ℂ) + (-(a / 2)) • 1 = (a / 2) • 1 := by
        rw [← add_smul]; congr 1; ring
      rw [h2, add_sub_cancel] at h1
      exact h1
    have hhi : A m ≤ b • (1 : Matrix n n ℂ) := by
      have h1 := add_le_add hL_le (hdH.le_smul_one_of_norm_le hnorm)
      simpa [b, ← add_smul, sub_eq_add_neg, add_assoc] using h1
    exact (hH m).spectrum_subset_Icc ⟨hlo, hhi⟩
  exact ht.cfc isCompact_Icc Real.log hspecA (Eventually.of_forall fun m ↦ (hH m).isSelfAdjoint)
    hspecL hL.isHermitian.isSelfAdjoint (Real.continuousOn_log.mono fun x hx ↦ by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hx.1])

/-! ### Positivity of the matrix moment generating function and unrestricted subadditivity -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Positivity of the matrix moment generating function.** For an almost surely Hermitian
random matrix `Y` whose exponential `e^Y` is Bochner integrable, the expectation `E e^Y` is
positive definite, so `log E e^Y` is defined without any lower spectral bound on `Y`. -/
lemma posDef_integral_exp [IsProbabilityMeasure μ] {Y : Ω → Matrix n n ℂ}
    (hY : ∀ᵐ ω ∂μ, (Y ω).IsHermitian)
    (hInt : Integrable (fun ω ↦ NormedSpace.exp (Y ω)) μ) :
    (∫ ω, NormedSpace.exp (Y ω) ∂μ).PosDef := by
  have hexp_pd : ∀ᵐ ω ∂μ, (NormedSpace.exp (Y ω)).PosDef := by
    filter_upwards [hY] with ω hω
    exact posDef_of_smul_one_le (Real.exp_pos _) (hω.exp_mem_Icc_of_norm_le le_rfl).1
  let conjL : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := LinearMap.toContinuousLinearMap
    { toFun := conjTranspose
      map_add' := conjTranspose_add
      map_smul' := fun r A ↦ by simp [conjTranspose_smul] }
  have hM : (∫ ω, NormedSpace.exp (Y ω) ∂μ).IsHermitian := by
    change conjL (∫ ω, NormedSpace.exp (Y ω) ∂μ) = ∫ ω, NormedSpace.exp (Y ω) ∂μ
    rw [← conjL.integral_comp_comm hInt]
    refine integral_congr_ae ?_
    filter_upwards [hexp_pd] with ω hω using hω.isHermitian.eq
  refine PosDef.of_dotProduct_mulVec_pos hM fun x hx ↦ ?_
  let qx : Matrix n n ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ (star x ⬝ᵥ (A *ᵥ x)).re
      map_add' := fun A B ↦ by simp [add_mulVec, dotProduct_add]
      map_smul' := fun r A ↦ by simp [smul_mulVec, dotProduct_smul, Complex.real_smul] }
  have hpos_ae : ∀ᵐ ω ∂μ, 0 < qx (NormedSpace.exp (Y ω)) := by
    filter_upwards [hexp_pd] with ω hω
    exact (RCLike.pos_iff.mp (hω.dotProduct_mulVec_pos hx)).1
  have hnn : 0 ≤ᵐ[μ] fun ω ↦ qx (NormedSpace.exp (Y ω)) := hpos_ae.mono fun _ h ↦ h.le
  have hsupp_pos : 0 < μ (Function.support fun ω ↦ qx (NormedSpace.exp (Y ω))) := by
    have hcompl : μ (Function.support fun ω ↦ qx (NormedSpace.exp (Y ω)))ᶜ = 0 := by
      change μ {ω | ¬ (qx (NormedSpace.exp (Y ω)) ≠ 0)} = 0
      rw [← ae_iff]
      filter_upwards [hpos_ae] with ω hω using hω.ne'
    have h1 : (1 : ℝ≥0∞) ≤ μ (Function.support fun ω ↦ qx (NormedSpace.exp (Y ω))) := by
      calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
        _ = μ ((Function.support fun ω ↦ qx (NormedSpace.exp (Y ω))) ∪
              (Function.support fun ω ↦ qx (NormedSpace.exp (Y ω)))ᶜ) := by
            rw [Set.union_compl_self]
        _ ≤ μ (Function.support fun ω ↦ qx (NormedSpace.exp (Y ω))) +
              μ (Function.support fun ω ↦ qx (NormedSpace.exp (Y ω)))ᶜ := measure_union_le _ _
        _ = μ (Function.support fun ω ↦ qx (NormedSpace.exp (Y ω))) := by rw [hcompl, add_zero]
    exact zero_lt_one.trans_le h1
  have hre : 0 < (star x ⬝ᵥ ((∫ ω, NormedSpace.exp (Y ω) ∂μ) *ᵥ x)).re := by
    change 0 < qx (∫ ω, NormedSpace.exp (Y ω) ∂μ)
    rw [← qx.integral_comp_comm hInt,
      integral_pos_iff_support_of_nonneg_ae hnn (qx.integrable_comp hInt)]
    exact hsupp_pos
  have him : (star x ⬝ᵥ ((∫ ω, NormedSpace.exp (Y ω) ∂μ) *ᵥ x)).im = 0 := by
    have hstar : star (star x ⬝ᵥ ((∫ ω, NormedSpace.exp (Y ω) ∂μ) *ᵥ x)) =
        star x ⬝ᵥ ((∫ ω, NormedSpace.exp (Y ω) ∂μ) *ᵥ x) := by
      rw [← star_dotProduct, star_mulVec, hM.eq, dotProduct_mulVec]
    exact Complex.conj_eq_iff_im.mp hstar
  exact RCLike.pos_iff.mpr ⟨hre, him⟩

private lemma tendsto_log_integral_exp_spectralClamp [IsProbabilityMeasure μ]
    {Y : Ω → Matrix n n ℂ} (hYm : AEStronglyMeasurable Y μ)
    (hY : ∀ᵐ ω ∂μ, (Y ω).IsHermitian)
    (hInt : Integrable (fun ω ↦ NormedSpace.exp (Y ω)) μ) :
    Tendsto
      (fun m : ℕ ↦ CFC.log (∫ ω, NormedSpace.exp (spectralClamp (m : ℝ) (Y ω)) ∂μ))
      atTop (𝓝 (CFC.log (∫ ω, NormedSpace.exp (Y ω) ∂μ))) := by
  have ht : Tendsto (fun m : ℕ ↦ ∫ ω, NormedSpace.exp (spectralClamp (m : ℝ) (Y ω)) ∂μ)
      atTop (𝓝 (∫ ω, NormedSpace.exp (Y ω) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ 1 + ‖NormedSpace.exp (Y ω)‖)
      (fun m ↦ continuous_exp.comp_aestronglyMeasurable
        ((measurable_spectralClamp (m : ℝ)).comp_aemeasurable
          hYm.aemeasurable).aestronglyMeasurable)
      ((integrable_const (1 : ℝ)).add hInt.norm)
      (fun m ↦ by filter_upwards [hY] with ω hω using
        hω.norm_exp_spectralClamp_le (Nat.cast_nonneg m)) ?_
    filter_upwards [hY] with ω hω
    exact tendsto_const_nhds.congr' (hω.eventually_spectralClamp_eq.mono fun m hm ↦ by simp [hm])
  have hH : ∀ m : ℕ, (∫ ω, NormedSpace.exp (spectralClamp (m : ℝ) (Y ω)) ∂μ).IsHermitian := by
    intro m
    refine (posDef_integral_exp (Eventually.of_forall fun ω ↦ isHermitian_spectralClamp _ _)
      (integrable_exp ((measurable_spectralClamp (m : ℝ)).comp_aemeasurable
        hYm.aemeasurable).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ isHermitian_spectralClamp _ _)
        (Eventually.of_forall fun ω ↦ norm_spectralClamp_le (Nat.cast_nonneg m) _))).isHermitian
  exact tendsto_log_of_tendsto_posDef hH (posDef_integral_exp hY hInt) ht

private lemma integral_le_of_tendsto_bound {f : Ω → ℝ} {g : ℕ → Ω → ℝ} {R : ℕ → ℝ} {L : ℝ}
    (hf0 : 0 ≤ᵐ[μ] f) (hfm : AEStronglyMeasurable f μ)
    (hg0 : ∀ m, 0 ≤ᵐ[μ] g m) (hgi : ∀ m, Integrable (g m) μ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun m ↦ g m ω) atTop (𝓝 (f ω)))
    (hle : ∀ m, ∫ ω, g m ω ∂μ ≤ R m)
    (hR : Tendsto R atTop (𝓝 L)) (hL : 0 ≤ L) :
    ∫ ω, f ω ∂μ ≤ L := by
  have hmeas : ∀ m, AEMeasurable (fun ω ↦ ENNReal.ofReal (g m ω)) μ := fun m ↦
    ENNReal.measurable_ofReal.comp_aemeasurable (hgi m).aestronglyMeasurable.aemeasurable
  have hlim_eq : (fun ω ↦ ENNReal.ofReal (f ω)) =ᵐ[μ]
      fun ω ↦ liminf (fun m ↦ ENNReal.ofReal (g m ω)) atTop := by
    filter_upwards [hlim] with ω hω
    exact ((ENNReal.continuous_ofReal.tendsto _).comp hω).liminf_eq.symm
  have hfatou : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal L :=
    calc ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ
        = ∫⁻ ω, liminf (fun m ↦ ENNReal.ofReal (g m ω)) atTop ∂μ := lintegral_congr_ae hlim_eq
      _ ≤ liminf (fun m ↦ ∫⁻ ω, ENNReal.ofReal (g m ω) ∂μ) atTop := lintegral_liminf_le' hmeas
      _ ≤ liminf (fun m ↦ ENNReal.ofReal (R m)) atTop :=
          liminf_le_liminf (Eventually.of_forall fun m ↦ by
            rw [← ofReal_integral_eq_lintegral_ofReal (hgi m) (hg0 m)]
            exact ENNReal.ofReal_le_ofReal (hle m))
      _ = ENNReal.ofReal L := ((ENNReal.continuous_ofReal.tendsto L).comp hR).liminf_eq
  have hfi : Integrable f μ :=
    ⟨hfm, (hasFiniteIntegral_iff_ofReal hf0).mpr (hfatou.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hf0] at hfatou
  exact (ENNReal.ofReal_le_ofReal_iff hL).mp hfatou

/-- **The Jensen step of the matrix Laplace transform method** (Tropp 2012, Corollary 3.3).
For a fixed Hermitian matrix `H` and an almost surely Hermitian random matrix `Y` whose matrix
moment generating function `E e^Y` exists,
`E Tr exp (H + Y) ≤ Tr exp (H + log E e^Y)`.

The proof clamps the spectrum of `Y` to `[-m, m]`, applies the norm-bounded inequality
`integral_re_trace_exp_add_le`, and lets `m → ∞` using dominated convergence for `E e^{Y^{(m)}}`,
continuity of `log` at the positive definite matrix `E e^Y`, and Fatou's lemma on the left-hand
side. -/
theorem integral_re_trace_exp_add_le_of_integrable_exp [IsProbabilityMeasure μ]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {Y : Ω → Matrix n n ℂ}
    (hYm : AEStronglyMeasurable Y μ) (hY : ∀ᵐ ω ∂μ, (Y ω).IsHermitian)
    (hInt : Integrable (fun ω ↦ NormedSpace.exp (Y ω)) μ) :
    ∫ ω, (NormedSpace.exp (H + Y ω)).trace.re ∂μ ≤
      (NormedSpace.exp (H + CFC.log (∫ ω, NormedSpace.exp (Y ω) ∂μ))).trace.re := by
  have hc : Continuous fun A : Matrix n n ℂ ↦ (NormedSpace.exp (H + A)).trace.re :=
    Complex.continuous_re.comp (continuous_id.matrix_trace.comp
      (continuous_exp.comp (continuous_const.add continuous_id)))
  have hYm' : ∀ m : ℕ, AEStronglyMeasurable (fun ω ↦ spectralClamp (m : ℝ) (Y ω)) μ := fun m ↦
    ((measurable_spectralClamp (m : ℝ)).comp_aemeasurable hYm.aemeasurable).aestronglyMeasurable
  refine integral_le_of_tendsto_bound
    (g := fun m ω ↦ (NormedSpace.exp (H + spectralClamp (m : ℝ) (Y ω))).trace.re)
    (R := fun m ↦ (NormedSpace.exp (H +
      CFC.log (∫ ω, NormedSpace.exp (spectralClamp (m : ℝ) (Y ω)) ∂μ))).trace.re)
    (by filter_upwards [hY] with ω hω using (hH.add hω).re_trace_exp_nonneg)
    (hc.comp_aestronglyMeasurable hYm)
    (fun m ↦ Eventually.of_forall fun ω ↦
      (hH.add (isHermitian_spectralClamp _ _)).re_trace_exp_nonneg)
    (fun m ↦ integrable_re_trace_exp (R := ‖H‖ + m)
      ((continuous_const.add continuous_id).comp_aestronglyMeasurable (hYm' m))
      (Eventually.of_forall fun ω ↦ hH.add (isHermitian_spectralClamp _ _))
      (Eventually.of_forall fun ω ↦ (norm_add_le _ _).trans
        (add_le_add_right (norm_spectralClamp_le (Nat.cast_nonneg m) _) _)))
    (by
      filter_upwards [hY] with ω hω
      exact tendsto_const_nhds.congr'
        (hω.eventually_spectralClamp_eq.mono fun m hm ↦ by simp [hm]))
    (fun m ↦ integral_re_trace_exp_add_le hH (hYm' m)
      (Eventually.of_forall fun ω ↦ isHermitian_spectralClamp _ _)
      (Eventually.of_forall fun ω ↦ norm_spectralClamp_le (Nat.cast_nonneg m) _))
    ((hc.tendsto _).comp (tendsto_log_integral_exp_spectralClamp hYm hY hInt))
    (hH.add (IsSelfAdjoint.log
      (a := ∫ ω, NormedSpace.exp (Y ω) ∂μ)).isHermitian).re_trace_exp_nonneg

/-- **Subadditivity of matrix cumulant generating functions** (Tropp 2012, Lemma 3.4). Let
`Y_k` be independent, almost surely Hermitian random matrices whose matrix moment generating
functions `E e^{Y_k}` exist, and let `H` be Hermitian. For every finite set `s` of indices,
`E Tr exp (H + ∑_{k ∈ s} Y_k) ≤ Tr exp (H + ∑_{k ∈ s} log E e^{Y_k})`.

The proof clamps the spectrum of every summand to `[-m, m]`, applies the norm-bounded
subadditivity theorem `integral_re_trace_exp_add_sum_le`, and lets `m → ∞` using dominated
convergence and continuity of `log` on the right-hand side and Fatou's lemma on the left-hand
side. -/
theorem integral_re_trace_exp_add_sum_le_of_integrable_exp [IsProbabilityMeasure μ] {ι : Type*}
    {Y : ι → Ω → Matrix n n ℂ} (hind : iIndepFun Y μ) (hYm : ∀ k, Measurable (Y k))
    (hY : ∀ k, ∀ᵐ ω ∂μ, (Y k ω).IsHermitian)
    (hInt : ∀ k, Integrable (fun ω ↦ NormedSpace.exp (Y k ω)) μ)
    (s : Finset ι) {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ∫ ω, (NormedSpace.exp (H + ∑ k ∈ s, Y k ω)).trace.re ∂μ ≤
      (NormedSpace.exp (H + ∑ k ∈ s, CFC.log (∫ ω, NormedSpace.exp (Y k ω) ∂μ))).trace.re := by
  have hc : Continuous fun A : Matrix n n ℂ ↦ (NormedSpace.exp (H + A)).trace.re :=
    Complex.continuous_re.comp (continuous_id.matrix_trace.comp
      (continuous_exp.comp (continuous_const.add continuous_id)))
  have hSH : ∀ᵐ ω ∂μ, (∑ k ∈ s, Y k ω).IsHermitian := by
    filter_upwards [(ae_all_iff (ι := s)).mpr fun k ↦ hY k] with ω hω
    exact isSelfAdjoint_sum s fun k hk ↦ hω ⟨k, hk⟩
  have hSm : Measurable fun ω ↦ ∑ k ∈ s, Y k ω := Finset.measurable_sum s fun k _ ↦ hYm k
  have hlim_sum : Tendsto
      (fun m : ℕ ↦ ∑ k ∈ s, CFC.log (∫ ω, NormedSpace.exp (spectralClamp (m : ℝ) (Y k ω)) ∂μ))
      atTop (𝓝 (∑ k ∈ s, CFC.log (∫ ω, NormedSpace.exp (Y k ω) ∂μ))) :=
    tendsto_finsetSum s fun k _ ↦
      tendsto_log_integral_exp_spectralClamp (hYm k).aestronglyMeasurable (hY k) (hInt k)
  have hLH : (∑ k ∈ s, CFC.log (∫ ω, NormedSpace.exp (Y k ω) ∂μ)).IsHermitian :=
    (isSelfAdjoint_sum s fun k _ ↦ IsSelfAdjoint.log).isHermitian
  refine integral_le_of_tendsto_bound
    (g := fun m ω ↦ (NormedSpace.exp (H + ∑ k ∈ s, spectralClamp (m : ℝ) (Y k ω))).trace.re)
    (R := fun m ↦ (NormedSpace.exp (H + ∑ k ∈ s,
      CFC.log (∫ ω, NormedSpace.exp (spectralClamp (m : ℝ) (Y k ω)) ∂μ))).trace.re)
    (by filter_upwards [hSH] with ω hω using (hH.add hω).re_trace_exp_nonneg)
    (hc.comp_aestronglyMeasurable hSm.aestronglyMeasurable)
    (fun m ↦ Eventually.of_forall fun ω ↦ (hH.add (isSelfAdjoint_sum s fun k _ ↦
      (isHermitian_spectralClamp _ _).isSelfAdjoint).isHermitian).re_trace_exp_nonneg)
    (fun m ↦ integrable_re_trace_exp (R := ‖H‖ + s.card * (m : ℝ))
      ((continuous_const.add continuous_id).comp_aestronglyMeasurable
        (Finset.measurable_sum s fun k _ ↦
          (measurable_spectralClamp _).comp (hYm k)).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ hH.add (isSelfAdjoint_sum s fun k _ ↦
        (isHermitian_spectralClamp _ _).isSelfAdjoint).isHermitian)
      (Eventually.of_forall fun ω ↦ (norm_add_le _ _).trans (add_le_add_right
        ((norm_sum_le_of_le _ fun k _ ↦ norm_spectralClamp_le (Nat.cast_nonneg m) _).trans_eq
          (by simp)) _)))
    (by
      filter_upwards [(ae_all_iff (ι := s)).mpr fun k ↦ hY k] with ω hω
      have hev : ∀ᶠ m : ℕ in atTop, ∀ k ∈ s, spectralClamp (m : ℝ) (Y k ω) = Y k ω :=
        s.eventually_all.mpr fun k hk ↦ (hω ⟨k, hk⟩).eventually_spectralClamp_eq
      refine tendsto_const_nhds.congr' (hev.mono fun m hm ↦ ?_)
      rw [Finset.sum_congr rfl fun k hk ↦ (hm k hk).symm])
    (fun m ↦ integral_re_trace_exp_add_sum_le
      (hind.comp (fun _ ↦ spectralClamp (m : ℝ)) fun _ ↦ measurable_spectralClamp (m : ℝ))
      (fun k ↦ (measurable_spectralClamp (m : ℝ)).comp (hYm k))
      (fun k ↦ Eventually.of_forall fun ω ↦ isHermitian_spectralClamp _ _)
      (fun k ↦ Eventually.of_forall fun ω ↦ norm_spectralClamp_le (Nat.cast_nonneg m) _) s hH)
    ((hc.tendsto _).comp hlim_sum)
    (hH.add hLH).re_trace_exp_nonneg

/-! ### One-sided Hermitian matrix Bernstein inequality -/

private lemma integrable_exp_of_le_smul_one [IsFiniteMeasure μ] {Y : Ω → Matrix n n ℂ}
    (hYm : AEStronglyMeasurable Y μ) (hY : ∀ᵐ ω ∂μ, (Y ω).IsHermitian) {R : ℝ}
    (hR : ∀ᵐ ω ∂μ, Y ω ≤ R • 1) : Integrable (fun ω ↦ NormedSpace.exp (Y ω)) μ :=
  Integrable.of_bound (continuous_exp.comp_aestronglyMeasurable hYm) (Real.exp R) <| by
    filter_upwards [hY, hR] with ω h1 h2 using h1.norm_exp_le_of_le_smul_one h2

private lemma integrable_re_trace_exp_of_le_smul_one [IsFiniteMeasure μ] {Y : Ω → Matrix n n ℂ}
    (hYm : AEStronglyMeasurable Y μ) (hY : ∀ᵐ ω ∂μ, (Y ω).IsHermitian) {R : ℝ}
    (hR : ∀ᵐ ω ∂μ, Y ω ≤ R • 1) :
    Integrable (fun ω ↦ (NormedSpace.exp (Y ω)).trace.re) μ := by
  refine Integrable.of_bound ?_ (Fintype.card n * Real.exp R) ?_
  · have hc : Continuous fun A : Matrix n n ℂ ↦ (NormedSpace.exp A).trace.re :=
      Complex.continuous_re.comp (continuous_id.matrix_trace.comp continuous_exp)
    exact hc.comp_aestronglyMeasurable hYm
  · filter_upwards [hY, hR] with ω h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg h1.re_trace_exp_nonneg]
    exact h1.re_trace_exp_le_card_mul_exp_of_le h2

private lemma integrable_of_integrable_sq [IsFiniteMeasure μ] {Y : Ω → Matrix n n ℂ}
    (hYm : AEStronglyMeasurable Y μ) (hY : ∀ᵐ ω ∂μ, (Y ω).IsHermitian)
    (hSq : Integrable (fun ω ↦ Y ω ^ 2) μ) : Integrable Y μ := by
  refine ((integrable_const (1 : ℝ)).add hSq.norm).mono' hYm ?_
  filter_upwards [hY] with ω hω
  have hsq : ‖Y ω ^ 2‖ = ‖Y ω‖ ^ 2 := by
    rw [sq]
    exact hω.isSelfAdjoint.norm_mul_self
  rw [Pi.add_apply, hsq]
  nlinarith [sq_nonneg (‖Y ω‖ - 1 / 2)]

private lemma measureReal_le_mul_exp_of_integral_le [IsFiniteMeasure μ] {A : Set Ω} {f : Ω → ℝ}
    (hf0 : 0 ≤ᵐ[μ] f) (hfi : Integrable f μ) {d R σsq t θ : ℝ}
    (hA : ∀ᵐ ω ∂μ, ω ∈ A → Real.exp (θ * t) ≤ f ω)
    (hmgf : ∫ ω, f ω ∂μ ≤ d * Real.exp (Real.bernsteinFactor R θ * σsq))
    (hθ : -(θ * t) + Real.bernsteinFactor R θ * σsq ≤ -(t ^ 2 / 2 / (σsq + R * t / 3))) :
    μ.real A ≤ d * Real.exp (-(t ^ 2 / 2 / (σsq + R * t / 3))) := by
  have hle : μ.real A ≤ μ.real {ω | Real.exp (θ * t) ≤ f ω} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hA)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hf0 hfi (Real.exp (θ * t))
  have hpos := Real.exp_pos (θ * t)
  have h1 : μ.real A ≤ d * Real.exp (Real.bernsteinFactor R θ * σsq) / Real.exp (θ * t) := by
    rw [le_div_iff₀ hpos, mul_comm]
    exact (mul_le_mul_of_nonneg_left hle hpos.le).trans (hmarkov.trans hmgf)
  refine h1.trans ?_
  have hd : 0 ≤ d :=
    nonneg_of_mul_nonneg_left ((integral_nonneg_of_ae hf0).trans hmgf) (Real.exp_pos _)
  rw [mul_div_assoc, ← Real.exp_sub]
  gcongr
  linarith

/-- **One-sided trace moment generating function bound** (Tropp 2012, Lemma 6.7 with Lemma 3.4
and the proof of Corollary 3.7). Let `Y_k` be independent random matrices, almost surely
Hermitian, centred, with integrable squares and `Y_k ≤ R 1` almost surely for some `R > 0`.
For `θ ≥ 0`, `E Tr e^{θ ∑ₖ Y_k} ≤ d e^{g(θ) σ²}` with `σ² = ‖∑ₖ E Y_k²‖`,
`g = Real.bernsteinFactor R` and `d` the dimension. -/
theorem integral_re_trace_exp_smul_sum_le_of_le_smul_one [IsProbabilityMeasure μ] {ι : Type*}
    [Fintype ι] {Y : ι → Ω → Matrix n n ℂ} (hind : iIndepFun Y μ)
    (hYm : ∀ k, Measurable (Y k)) (hY : ∀ k, ∀ᵐ ω ∂μ, (Y k ω).IsHermitian)
    (hSq : ∀ k, Integrable (fun ω ↦ Y k ω ^ 2) μ) (hmean : ∀ k, ∫ ω, Y k ω ∂μ = 0)
    {R : ℝ} (hR0 : 0 < R) (hR : ∀ k, ∀ᵐ ω ∂μ, Y k ω ≤ R • 1) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ ω, (NormedSpace.exp (θ • ∑ k, Y k ω)).trace.re ∂μ ≤
      Fintype.card n * Real.exp (Real.bernsteinFactor R θ * ‖∑ k, ∫ ω, Y k ω ^ 2 ∂μ‖) := by
  set g := Real.bernsteinFactor R θ
  have hg0 : 0 ≤ g := Real.bernsteinFactor_nonneg R θ
  have hθYH : ∀ k, ∀ᵐ ω ∂μ, (θ • Y k ω).IsHermitian := fun k ↦ by
    filter_upwards [hY k] with ω h using h.smul (IsSelfAdjoint.all θ)
  have hθYR : ∀ k, ∀ᵐ ω ∂μ, θ • Y k ω ≤ (θ * R) • 1 := fun k ↦ by
    filter_upwards [hR k] with ω h
    rw [mul_smul]
    exact smul_le_smul_of_nonneg_left h hθ
  have hexp_int : ∀ k, Integrable (fun ω ↦ NormedSpace.exp (θ • Y k ω)) μ := fun k ↦
    integrable_exp_of_le_smul_one ((hYm k).const_smul θ).aestronglyMeasurable
      (hθYH k) (hθYR k)
  have hsub := integral_re_trace_exp_add_sum_le_of_integrable_exp (Y := fun k ω ↦ θ • Y k ω)
    (hind.comp (fun _ A ↦ θ • A) fun _ ↦ measurable_const_smul θ)
    (fun k ↦ (hYm k).const_smul θ) hθYH hexp_int Finset.univ isHermitian_zero
  simp only [zero_add, ← Finset.smul_sum] at hsub
  refine hsub.trans ?_
  set V := ∑ k, ∫ ω, Y k ω ^ 2 ∂μ with hV
  have hint : ∀ k, Integrable (Y k) μ := fun k ↦
    integrable_of_integrable_sq (hYm k).aestronglyMeasurable (hY k) (hSq k)
  have hsq_nonneg : ∀ k, 0 ≤ ∫ ω, Y k ω ^ 2 ∂μ := fun k ↦ by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hY k] with ω h using h.isSelfAdjoint.sq_nonneg
  have hlog : ∀ k, CFC.log (∫ ω, NormedSpace.exp (θ • Y k ω) ∂μ) ≤ g • ∫ ω, Y k ω ^ 2 ∂μ := by
    intro k
    have hupper : ∫ ω, NormedSpace.exp (θ • Y k ω) ∂μ ≤ 1 + g • ∫ ω, Y k ω ^ 2 ∂μ := by
      have hi1 : Integrable (fun ω ↦ (1 : Matrix n n ℂ) + θ • Y k ω) μ :=
        (integrable_const _).add ((hint k).smul θ)
      have hi2 : Integrable (fun ω ↦ g • Y k ω ^ 2) μ := (hSq k).smul g
      have hle := integral_mono_ae (g := fun ω ↦ 1 + θ • Y k ω + g • Y k ω ^ 2) (hexp_int k)
        (hi1.add hi2) (by
          filter_upwards [hY k, hR k] with ω h1 h2
          exact h1.exp_smul_le_one_add_add_bernsteinFactor_smul_sq hR0 hθ h2)
      refine hle.trans_eq ?_
      have hθY : Integrable (fun ω ↦ θ • Y k ω) μ := (hint k).smul θ
      rw [integral_add hi1 hi2, integral_add (integrable_const _) hθY,
        integral_smul, integral_smul, hmean k, integral_const]
      simp
    have hpd : (∫ ω, NormedSpace.exp (θ • Y k ω) ∂μ).PosDef :=
      posDef_integral_exp (hθYH k) (hexp_int k)
    have hC : (g • ∫ ω, Y k ω ^ 2 ∂μ).PosSemidef :=
      nonneg_iff_posSemidef.mp (smul_nonneg hg0 (hsq_nonneg k))
    exact hpd.log_le_of_le_one_add hC hupper
  have hsum : ∑ k, CFC.log (∫ ω, NormedSpace.exp (θ • Y k ω) ∂μ) ≤ g • V := by
    rw [hV, Finset.smul_sum]
    exact Finset.sum_le_sum fun k _ ↦ hlog k
  have hVH : (g • V).IsHermitian :=
    (nonneg_iff_posSemidef.mp
      (smul_nonneg hg0 (Finset.sum_nonneg fun k _ ↦ hsq_nonneg k))).isHermitian
  have hLH : (∑ k, CFC.log (∫ ω, NormedSpace.exp (θ • Y k ω) ∂μ)).IsHermitian :=
    isSelfAdjoint_sum _ fun k _ ↦ IsSelfAdjoint.log
  calc (NormedSpace.exp (∑ k, CFC.log (∫ ω, NormedSpace.exp (θ • Y k ω) ∂μ))).trace.re
      ≤ (NormedSpace.exp (g • V)).trace.re := hLH.re_trace_exp_le hVH hsum
    _ ≤ Fintype.card n * Real.exp ‖g • V‖ := hVH.re_trace_exp_le_card_mul_exp_norm
    _ = Fintype.card n * Real.exp (g * ‖V‖) := by rw [norm_smul_of_nonneg hg0]

/-- **The Hermitian matrix Bernstein inequality** (Tropp 2012, Theorems 1.4 and 6.1). Let
`Y_k` be independent random `d × d` matrices, almost surely Hermitian, centred, with integrable
squares and the one-sided upper bound `Y_k ≤ R 1` almost surely, and put
`σ² = ‖∑ₖ E Y_k²‖`. For `t ≥ 0`, the probability that `∑ₖ Y_k` has an eigenvalue at least `t`
is at most `d exp (-(t²/2) / (σ² + Rt/3))`. -/
theorem measureReal_exists_le_mem_spectrum_sum_le_of_le_smul_one [IsProbabilityMeasure μ]
    {ι : Type*} [Fintype ι] {Y : ι → Ω → Matrix n n ℂ} (hind : iIndepFun Y μ)
    (hYm : ∀ k, Measurable (Y k)) (hY : ∀ k, ∀ᵐ ω ∂μ, (Y k ω).IsHermitian)
    (hSq : ∀ k, Integrable (fun ω ↦ Y k ω ^ 2) μ) (hmean : ∀ k, ∫ ω, Y k ω ∂μ = 0)
    {R : ℝ} (hR : ∀ k, ∀ᵐ ω ∂μ, Y k ω ≤ R • 1) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∃ x ∈ spectrum ℝ (∑ k, Y k ω), t ≤ x} ≤
      Fintype.card n *
        Real.exp (-(t ^ 2 / 2 / (‖∑ k, ∫ ω, Y k ω ^ 2 ∂μ‖ + R * t / 3))) := by
  have hSH : ∀ᵐ ω ∂μ, (∑ k, Y k ω).IsHermitian := by
    filter_upwards [ae_all_iff.mpr hY] with ω hω using isSelfAdjoint_sum _ fun k _ ↦ hω k
  have hSR : ∀ᵐ ω ∂μ, ∑ k, Y k ω ≤ (Fintype.card ι * R) • 1 := by
    filter_upwards [ae_all_iff.mpr hR] with ω hω
    calc ∑ k, Y k ω ≤ ∑ _k : ι, R • (1 : Matrix n n ℂ) := Finset.sum_le_sum fun k _ ↦ hω k
      _ = (Fintype.card ι * R) • 1 := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rcases ht.eq_or_lt with rfl | ht0
  · rcases isEmpty_or_nonempty n with hn | hn
    · simp
    · refine measureReal_le_one.trans ?_
      simpa using (Nat.one_le_cast (α := ℝ)).mpr (Fintype.card_pos (α := n))
  rcases le_or_gt R 0 with hR0 | hR0
  · have hnull : μ {ω | ∃ x ∈ spectrum ℝ (∑ k, Y k ω), t ≤ x} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hSH, hSR] with ω h1 h2
      rintro ⟨x, hx, htx⟩
      have hspec : x ≤ Fintype.card ι * R := by
        rw [← Algebra.algebraMap_eq_smul_one] at h2
        exact (le_algebraMap_iff_spectrum_le (a := ∑ k, Y k ω) h1.isSelfAdjoint).mp h2 x hx
      have hnonpos : Fintype.card ι * R ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hR0
      linarith
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    positivity
  obtain ⟨θ, hθ, hθt⟩ := Real.exists_neg_mul_add_bernsteinFactor_mul_le hR0
    (norm_nonneg (∑ k, ∫ ω, Y k ω ^ 2 ∂μ)) ht
  have hθS : ∀ᵐ ω ∂μ, (θ • ∑ k, Y k ω).IsHermitian := by
    filter_upwards [hSH] with ω h using h.smul (IsSelfAdjoint.all θ)
  have hθSR : ∀ᵐ ω ∂μ, θ • ∑ k, Y k ω ≤ (θ * (Fintype.card ι * R)) • 1 := by
    filter_upwards [hSR] with ω h
    rw [mul_smul]
    exact smul_le_smul_of_nonneg_left h hθ
  refine measureReal_le_mul_exp_of_integral_le
    (f := fun ω ↦ (NormedSpace.exp (θ • ∑ k, Y k ω)).trace.re)
    (by filter_upwards [hθS] with ω h using h.re_trace_exp_nonneg)
    (integrable_re_trace_exp_of_le_smul_one
      (((Finset.measurable_sum _ fun k _ ↦ hYm k).const_smul θ).aestronglyMeasurable)
      hθS hθSR)
    ?_ (integral_re_trace_exp_smul_sum_le_of_le_smul_one hind hYm hY hSq hmean hR0 hR hθ) hθt
  filter_upwards [hSH] with ω h hω
  obtain ⟨x, hx, htx⟩ := hω
  rw [h.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact h.exp_mul_le_re_trace_exp_smul hθ htx

end Matrix
