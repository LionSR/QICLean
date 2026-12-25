/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Topology.HaarInvariantFunctional
public import QICLean.Analysis.Calculus.MatrixCoefficientDerivation
public import QICLean.Analysis.Norm.SchwingerDysonRate
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Bounded solutions of the Schwinger–Dyson equations on a compact group are Gibbs states

Let `G` be a compact group with normalized Haar measure `μ` and `ρ : G →* Matrix n n ℂ` a
continuous representation. On the algebra `A` of polynomial functions in the matrix coefficients
of `ρ` and their conjugates, let `S ∈ A` and let `ω : A → ℂ` be a linear functional with
`ω 1 = 1` that satisfies the Schwinger–Dyson equations

  `ω (D g + g D S) = 0` for every `g ∈ A`

for the derivatives `D` along a family of one-parameter subgroups generating `G`, and such that
`ω (f S^k)` grows at most exponentially in `k`: `‖ω (f S^k)‖ ≤ C f · R^k`. A bound
`‖ω a‖ ≤ ν a` by a nonnegative submultiplicative `ν` gives this
(`SchwingerDyson.norm_apply_mul_pow_le`). Then
`∫ e^S dμ ≠ 0` and `ω f = ∫ f e^S dμ / ∫ e^S dμ` (`SchwingerDyson.eq_gibbs`).

This is the one-link case of the convergence of the lattice bootstrap on a finite lattice
(arXiv:2404.16925, Sec. 2; `docs/conjectures/lattice_bootstrap.md`, elementary proof). The
weight `e^S` is the Boltzmann weight `e^{-S_phys}`. The proof:

* the weight `ω' f = ∑ₖ (-1)^k/k! ω (f S^k)` converges and vanishes on derivatives
  (`SchwingerDyson.weight_derivation`);
* restricted to the finite-dimensional, translation-stable polynomial functions of bounded
  degree, `ω'` is therefore invariant under translations along the one-parameter subgroups, hence
  under `G`, hence a multiple of the Haar integral
  (`HaarInvariant.eq_smul_integral_of_derivations`);
* `ω f = ∑ₖ ω' (f S^k)/k!` (`SchwingerDyson.eq_tsum_weight`), and the series of integrals sums
  to `∫ f e^S dμ`.

For `U(N)` and `SU(N)` the one-parameter subgroups `t ↦ e^{tX}` cover the group by
`Matrix.exists_skewHermitian_exp_eq` and `Matrix.exists_skewHermitian_trace_zero_exp_eq`.
-/

@[expose] public section

open MeasureTheory MatrixCoefficient

namespace SchwingerDyson

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {n : Type*} [Fintype n] [DecidableEq n] {ρ : G →* Matrix n n ℂ}

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_of_mem_degreeLE (hρ : Continuous ρ) {d : ℕ} {f : G → ℂ}
    (hf : f ∈ degreeLE ρ d) : Continuous f := by
  let C : Submodule ℂ (G → ℂ) :=
    { carrier := {f | Continuous f}
      add_mem' := fun ha hb ↦ Continuous.add ha hb
      zero_mem' := continuous_const
      smul_mem' := fun c _ ha ↦ continuous_const.mul ha }
  have hM : Submodule.span ℂ (generators ρ) ≤ C := by
    rw [Submodule.span_le]
    rintro b (rfl | ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · exact continuous_const
    · exact (continuous_apply j).comp ((continuous_apply i).comp hρ)
    · exact ((continuous_apply j).comp ((continuous_apply i).comp hρ)).star
  have : ∀ d, degreeLE ρ d ≤ C := by
    intro d
    induction d with
    | zero => exact Submodule.one_le.mpr continuous_const
    | succ d ih =>
      rw [degreeLE, pow_succ]
      exact Submodule.mul_le.mpr fun a ha b hb ↦ Continuous.mul (ih ha) (hM hb)
  exact this d hf

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
theorem translate_mem_degreeLE {d : ℕ} {f : G → ℂ} (hf : f ∈ degreeLE ρ d) (g : G) :
    (fun x ↦ f (x * g)) ∈ degreeLE ρ d := by
  let T : (G → ℂ) →ₗ[ℂ] (G → ℂ) :=
    { toFun f x := f (x * g)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hM : Submodule.span ℂ (generators ρ) ≤ (Submodule.span ℂ (generators ρ)).comap T := by
    rw [Submodule.span_le]
    rintro b (rfl | ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩) <;> rw [SetLike.mem_coe, Submodule.mem_comap]
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · have : T (fun x ↦ ρ x i j) = ∑ l, ρ g l j • fun x ↦ ρ x i l := by
        funext x; simp [T, Matrix.mul_apply, mul_comm]
      rw [this]
      exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Or.inr (Or.inl ⟨(i, l), rfl⟩)))
    · have : T (fun x ↦ star (ρ x i j)) = ∑ l, star (ρ g l j) • fun x ↦ star (ρ x i l) := by
        funext x; simp [T, Matrix.mul_apply, mul_comm]
      rw [this]
      exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Or.inr (Or.inr ⟨(i, l), rfl⟩)))
  have : ∀ d, degreeLE ρ d ≤ (degreeLE ρ d).comap T := by
    intro d
    induction d with
    | zero =>
      exact Submodule.one_le.mpr (Submodule.mem_comap.mpr (one_mem_degreeLE ρ 0))
    | succ d ih =>
      rw [degreeLE, pow_succ]
      refine Submodule.mul_le.mpr fun a ha b hb ↦ Submodule.mem_comap.mpr ?_
      exact Submodule.mul_mem_mul (Submodule.mem_comap.mp (ih ha))
        (Submodule.mem_comap.mp (hM hb))
  exact this d hf

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem isTranslationStable_degreeLE (hρ : Continuous ρ) (d : ℕ) :
    HaarInvariant.IsTranslationStable (degreeLE ρ d) where
  one_mem := one_mem_degreeLE ρ d
  continuous _ hf := continuous_of_mem_degreeLE hρ hf
  translate_mem _ hf g := translate_mem_degreeLE hf g

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
theorem map_zero_of_map_add {γ : ℝ → G} (hγ : ∀ s t, γ (s + t) = γ s * γ t) : γ 0 = 1 := by
  have := hγ 0 0; rw [add_zero] at this
  exact mul_eq_left.mp this.symm

variable {ι : Type*} (γ : ι → ℝ → G) (hγ : ∀ i s t, γ i (s + t) = γ i s * γ i t)
  (X : ι → Matrix n n ℂ)
  (hX : ∀ i a b t, HasDerivAt (fun s ↦ ρ (γ i s) a b) ((ρ (γ i t) * X i) a b) t)

/-- **Bounded solutions of the Schwinger–Dyson equations are Gibbs states** (one link;
arXiv:2404.16925, eqs. 2.4–2.6, with the boundedness of Sec. 2). Let `ω` be a linear functional
with `ω 1 = 1` on the polynomial functions in the matrix coefficients of a continuous
representation of a compact group, with `‖ω (f S^k)‖ ≤ C f · R^k`, and satisfying
`ω (D g + g D S) = 0` for the derivatives `D` along one-parameter subgroups `γ i` that generate
the group. Then `∫ e^S dμ ≠ 0` and `ω f = ∫ f e^S dμ / ∫ e^S dμ`. -/
theorem eq_gibbs (hρ : Continuous ρ) (hgen : Subgroup.closure (⋃ i, Set.range (γ i)) = ⊤)
    (S : polynomialFunctions ρ) (ω : polynomialFunctions ρ →ₗ[ℂ] ℂ) (hω1 : ω 1 = 1)
    (R : ℝ) (C : polynomialFunctions ρ → ℝ) (hR : 0 ≤ R)
    (hC : ∀ f k, ‖ω (f * S ^ k)‖ ≤ C f * R ^ k)
    (hSD : ∀ i g, ω (derivation (hX i) (map_zero_of_map_add (hγ i)) g +
      g * derivation (hX i) (map_zero_of_map_add (hγ i)) S) = 0) :
    ∫ x, Complex.exp ((S : G → ℂ) x) ∂μ ≠ 0 ∧ ∀ f : polynomialFunctions ρ,
      ω f = (∫ x, (f : G → ℂ) x * Complex.exp ((S : G → ℂ) x) ∂μ) /
        ∫ x, Complex.exp ((S : G → ℂ) x) ∂μ := by
  set ω' := weightLinear ω S R C hC
  -- `ω'` is a multiple of the Haar integral
  have hhaar : ∀ f : polynomialFunctions ρ, ω' f = ω' 1 * ∫ x, (f : G → ℂ) x ∂μ := by
    intro f
    obtain ⟨d, hd⟩ := f.property
    let ι' : degreeLE ρ d →ₗ[ℂ] polynomialFunctions ρ :=
      { toFun g := ⟨g, d, g.property⟩
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    have := HaarInvariant.eq_smul_integral_of_derivations μ (isTranslationStable_degreeLE hρ d)
      γ hγ hgen (fun i ↦ derivAlongLE (hX i) (map_zero_of_map_add (hγ i)) d)
      (fun i g x t ↦ hasDerivAt_derivAlong (hX i) (map_zero_of_map_add (hγ i)) g.property x t)
      (ω'.comp ι') (fun i g ↦ by
        have h := weight_derivation ω S R C hC
          (derivation (hX i) (map_zero_of_map_add (hγ i))) (hSD i) (ι' g)
        exact h) ⟨f, hd⟩
    exact this
  -- bounds of continuous functions on the compact group
  have hcont (f : polynomialFunctions ρ) : Continuous (f : G → ℂ) := by
    obtain ⟨d, hd⟩ := f.property; exact continuous_of_mem_degreeLE hρ hd
  have hbd (f : polynomialFunctions ρ) : ∃ C, ∀ x, ‖(f : G → ℂ) x‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hcont f).continuousOn
    exact ⟨C, fun x ↦ hC x (Set.mem_univ x)⟩
  have hint {h : G → ℂ} (hc : Continuous h) : Integrable h μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h)
  -- `ω f = ω' 1 · ∫ f e^S`
  have hmain : ∀ f : polynomialFunctions ρ,
      ω f = ω' 1 * ∫ x, (f : G → ℂ) x * Complex.exp ((S : G → ℂ) x) ∂μ := by
    intro f
    obtain ⟨Cf, hCf⟩ := hbd f
    obtain ⟨CS, hCS⟩ := hbd S
    set F : ℕ → G → ℂ := fun k x ↦ (1 / k.factorial : ℂ) * ((f : G → ℂ) x * (S : G → ℂ) x ^ k)
    have hFc (k : ℕ) : Continuous (F k) :=
      continuous_const.mul ((hcont f).mul ((hcont S).pow k))
    have hFbd (k : ℕ) (x : G) : ‖F k x‖ ≤ Cf * (CS ^ k / k.factorial) := by
      have h0 : 0 ≤ Cf := (norm_nonneg _).trans (hCf x)
      simp only [F, norm_mul, norm_div, norm_one, Complex.norm_natCast, norm_pow]
      calc 1 / (k.factorial : ℝ) * (‖(f : G → ℂ) x‖ * ‖(S : G → ℂ) x‖ ^ k)
          ≤ 1 / k.factorial * (Cf * CS ^ k) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hCf x)
              (pow_le_pow_left₀ (norm_nonneg _) (hCS x) k) (by positivity) h0) (by positivity)
        _ = Cf * (CS ^ k / k.factorial) := by ring
    have hsumint : Summable fun k ↦ ∫ x, ‖F k x‖ ∂μ := by
      refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun x ↦ norm_nonneg _)
        (fun k ↦ ?_) ((Real.summable_pow_div_factorial CS).mul_left Cf)
      calc ∫ x, ‖F k x‖ ∂μ ≤ ∫ _x, Cf * (CS ^ k / k.factorial) ∂μ :=
            integral_mono ((hFc k).norm.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)) (integrable_const _) (hFbd k)
        _ = Cf * (CS ^ k / k.factorial) := by simp
    have hpt (x : G) : ∑' k, F k x = (f : G → ℂ) x * Complex.exp ((S : G → ℂ) x) := by
      simp only [F]
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]
      congr 1; funext k; ring
    rw [eq_tsum_weight ω S R C hR hC f]
    calc ∑' k : ℕ, (1 / k.factorial : ℂ) * weight ω S (f * S ^ k)
        = ∑' k : ℕ, ω' 1 * ∫ x, F k x ∂μ := by
          congr 1; funext k
          rw [← weightLinear_apply ω S R C hC, hhaar, integral_const_mul]
          simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Pi.mul_apply, Pi.pow_apply]
          ring
      _ = ω' 1 * ∫ x, (f : G → ℂ) x * Complex.exp ((S : G → ℂ) x) ∂μ := by
          rw [tsum_mul_left, integral_tsum_of_summable_integral_norm
            (fun k ↦ hint (hFc k)) hsumint]
          simp_rw [hpt]
  have h1 := hmain 1
  rw [hω1] at h1
  simp only [OneMemClass.coe_one, Pi.one_apply, one_mul] at h1
  have hZ : ∫ x, Complex.exp ((S : G → ℂ) x) ∂μ ≠ 0 := by
    intro h; rw [h, mul_zero] at h1; exact one_ne_zero h1
  refine ⟨hZ, fun f ↦ ?_⟩
  rw [hmain f, eq_div_iff hZ, mul_comm (ω' 1), mul_assoc, ← h1, mul_one]

/-- **The gauge-averaged hierarchy.** Let `B` be a subalgebra of the polynomial functions that
contains `S` (for a lattice gauge field: the gauge-invariant functions), and `P` a conditional
expectation onto it: `P b = b` and `P (a b) = P(a) b` for `b ∈ B` (for a lattice gauge field: the
Haar average over gauge transformations). A linear functional `ω` on `B` alone, with `ω 1 = 1`,
`‖ω (f S^k)‖ ≤ C f · R^k` for `f ∈ B`, and the averaged Schwinger–Dyson equations
`ω (P (D g + g D S)) = 0` for every polynomial function `g`, is the Gibbs state on `B`. -/
theorem eq_gibbs_of_conditionalExpectation (hρ : Continuous ρ)
    (hgen : Subgroup.closure (⋃ i, Set.range (γ i)) = ⊤)
    (B : Subalgebra ℂ (polynomialFunctions ρ)) (P : polynomialFunctions ρ →ₗ[ℂ] B)
    (hP : ∀ b : B, P b = b) (hPmul : ∀ a (b : B), P (a * b) = P a * b)
    (S : polynomialFunctions ρ) (hS : S ∈ B) (ω : B →ₗ[ℂ] ℂ) (hω1 : ω 1 = 1)
    (R : ℝ) (C : B → ℝ) (hR : 0 ≤ R) (hC : ∀ f k, ‖ω (f * ⟨S, hS⟩ ^ k)‖ ≤ C f * R ^ k)
    (hSD : ∀ i g, ω (P (derivation (hX i) (map_zero_of_map_add (hγ i)) g +
      g * derivation (hX i) (map_zero_of_map_add (hγ i)) S)) = 0) :
    ∫ x, Complex.exp ((S : G → ℂ) x) ∂μ ≠ 0 ∧ ∀ f : B,
      ω f = (∫ x, ((f : polynomialFunctions ρ) : G → ℂ) x * Complex.exp ((S : G → ℂ) x) ∂μ) /
        ∫ x, Complex.exp ((S : G → ℂ) x) ∂μ := by
  have hPS (k : ℕ) (a : polynomialFunctions ρ) : P (a * S ^ k) = P a * ⟨S, hS⟩ ^ k := by
    have : S ^ k = ((⟨S, hS⟩ ^ k : B) : polynomialFunctions ρ) := by simp
    rw [this, hPmul]
  have h1 : (ω.comp P) 1 = 1 := by
    simp only [LinearMap.comp_apply]
    rw [show (1 : polynomialFunctions ρ) = ((1 : B) : polynomialFunctions ρ) from rfl, hP, hω1]
  obtain ⟨hZ, hgibbs⟩ := eq_gibbs μ γ hγ X hX hρ hgen S (ω.comp P) h1 R (fun a ↦ C (P a)) hR
    (fun f k ↦ by rw [LinearMap.comp_apply, hPS]; exact hC (P f) k) hSD
  refine ⟨hZ, fun f ↦ ?_⟩
  have := hgibbs f
  simpa [hP] using this

end SchwingerDyson
