/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.SchwingerDysonGibbs
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# From the levels of the bootstrap to the Gibbs state

Let `ω_n` be linear functionals on the polynomial functions of a continuous representation of a
compact group, with `ω_n 1 = 1`, satisfying the Schwinger–Dyson equations `ω_n (D g + g D S) = 0`
for `g` of degree at most `n`, and such that every monomial `m` in the matrix coefficients and
their conjugates has `|ω_n m| ≤ 1` for all large `n`. Then `ω_n f → ∫ f e^S / ∫ e^S` for every
polynomial function `f` (`SchwingerDyson.tendsto_gibbs`).

This is the convergence of the lattice bootstrap on a finite lattice
(arXiv:2404.16925, Sec. 2; `docs/conjectures/lattice_bootstrap.md`). The proof takes the limit
along an arbitrary ultrafilter: it exists by compactness, since the monomial bound bounds
`ω_n a` by the ℓ¹ norm of the coefficients of `a` in monomials; it is linear, satisfies every
Schwinger–Dyson equation and grows at most exponentially along powers of `S`; so it is the
Gibbs state by `SchwingerDyson.eq_gibbs`.

## Main results

* `MatrixCoefficient.monomials`: the products of matrix coefficients and their conjugates.
* `MatrixCoefficient.HasL1Rep`: a combination of monomials with ℓ¹ norm of the coefficients at
  most `r`; every polynomial function has one, and products multiply the bounds.
* `SchwingerDyson.tendsto_gibbs`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace MatrixCoefficient

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n ℂ)

open scoped Pointwise in
/-- The monomials: products of matrix coefficients of `ρ` and their complex conjugates. -/
def monomials : Submonoid (polynomialFunctions ρ) where
  carrier := {a | ∃ k, (a : G → ℂ) ∈ generators ρ ^ k}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro a b ⟨k, ha⟩ ⟨l, hb⟩
    exact ⟨k + l, by rw [pow_add]; exact Set.mul_mem_mul ha hb⟩

open scoped Pointwise in
theorem span_monomials : Submodule.span ℂ (monomials ρ : Set (polynomialFunctions ρ)) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun a ↦ ?_
  obtain ⟨d, hd⟩ := a.property
  set ι := (polynomialFunctions ρ).val.toLinearMap
  have hsub : generators ρ ^ d ⊆ ι '' (monomials ρ : Set (polynomialFunctions ρ)) := by
    intro f hf
    have hfd : f ∈ degreeLE ρ d := by
      rw [degreeLE, Submodule.span_pow]; exact Submodule.subset_span hf
    exact ⟨⟨f, d, hfd⟩, ⟨d, hf⟩, rfl⟩
  have : (a : G → ℂ) ∈ (Submodule.span ℂ (monomials ρ : Set (polynomialFunctions ρ))).map ι := by
    rw [Submodule.map_span]
    rw [degreeLE, Submodule.span_pow] at hd
    exact Submodule.span_mono hsub hd
  obtain ⟨b, hb, hba⟩ := this
  have : b = a := Subtype.ext hba
  rwa [← this]

variable {ρ}

/-- `a` is a combination of monomials whose coefficients have ℓ¹ norm at most `r`. -/
def HasL1Rep (a : polynomialFunctions ρ) (r : ℝ) : Prop :=
  ∃ (k : ℕ) (c : Fin k → ℂ) (m : Fin k → polynomialFunctions ρ), (∀ i, m i ∈ monomials ρ) ∧
    a = ∑ i, c i • m i ∧ ∑ i, ‖c i‖ ≤ r

theorem exists_hasL1Rep (a : polynomialFunctions ρ) : ∃ r, HasL1Rep a r := by
  have ha : a ∈ Submodule.span ℂ (monomials ρ : Set (polynomialFunctions ρ)) := by
    rw [span_monomials]; exact Submodule.mem_top
  obtain ⟨k, c, m, hm⟩ := Submodule.mem_span_set'.mp ha
  exact ⟨∑ i, ‖c i‖, k, c, fun i ↦ m i, fun i ↦ (m i).property, hm.symm, le_rfl⟩

theorem HasL1Rep.nonneg {a : polynomialFunctions ρ} {r : ℝ} (h : HasL1Rep a r) : 0 ≤ r := by
  obtain ⟨k, c, m, -, -, hr⟩ := h
  exact (Finset.sum_nonneg fun i _ ↦ norm_nonneg (c i)).trans hr

theorem hasL1Rep_one : HasL1Rep (1 : polynomialFunctions ρ) 1 :=
  ⟨1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ (monomials ρ).one_mem, by simp, by simp⟩

theorem HasL1Rep.mul {a b : polynomialFunctions ρ} {r s : ℝ} (ha : HasL1Rep a r)
    (hb : HasL1Rep b s) : HasL1Rep (a * b) (r * s) := by
  obtain ⟨k, c, m, hm, rfl, hr⟩ := ha
  obtain ⟨l, d, m', hm', rfl, hs⟩ := hb
  let e := finProdFinEquiv (m := k) (n := l)
  refine ⟨k * l, fun i ↦ c (e.symm i).1 * d (e.symm i).2,
    fun i ↦ m (e.symm i).1 * m' (e.symm i).2,
    fun i ↦ (monomials ρ).mul_mem (hm _) (hm' _), ?_, ?_⟩
  · rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
    symm
    refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
    rw [smul_mul_smul_comm]
  · calc ∑ i, ‖c (e.symm i).1 * d (e.symm i).2‖ = (∑ i, ‖c i‖) * ∑ j, ‖d j‖ := by
          rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
          exact Fintype.sum_equiv e.symm _ _ fun i ↦ norm_mul _ _
      _ ≤ r * s := mul_le_mul hr hs (Finset.sum_nonneg fun j _ ↦ norm_nonneg _)
          ((Finset.sum_nonneg fun i _ ↦ norm_nonneg _).trans hr)

theorem HasL1Rep.pow {a : polynomialFunctions ρ} {r : ℝ} (ha : HasL1Rep a r) (k : ℕ) :
    HasL1Rep (a ^ k) (r ^ k) := by
  induction k with
  | zero => simpa using hasL1Rep_one
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul ha

theorem HasL1Rep.norm_le {a : polynomialFunctions ρ} {r : ℝ} (ha : HasL1Rep a r)
    (φ : polynomialFunctions ρ →ₗ[ℂ] ℂ) (hφ : ∀ m ∈ monomials ρ, ‖φ m‖ ≤ 1) : ‖φ a‖ ≤ r := by
  obtain ⟨k, c, m, hm, rfl, hr⟩ := ha
  refine le_trans ?_ hr
  rw [map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [map_smul, smul_eq_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hφ _ (hm i))

theorem HasL1Rep.eventually_norm_le {ι : Type*} {l : Filter ι} {a : polynomialFunctions ρ}
    {r : ℝ} (ha : HasL1Rep a r) (φ : ι → polynomialFunctions ρ →ₗ[ℂ] ℂ)
    (hφ : ∀ m ∈ monomials ρ, ∀ᶠ j in l, ‖φ j m‖ ≤ 1) : ∀ᶠ j in l, ‖φ j a‖ ≤ r := by
  obtain ⟨k, c, m, hm, rfl, hr⟩ := ha
  filter_upwards [eventually_all.mpr fun i ↦ hφ _ (hm i)] with j hj
  refine le_trans ?_ hr
  rw [map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [map_smul, smul_eq_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hj i)

end MatrixCoefficient

namespace SchwingerDyson

open MatrixCoefficient

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {n : Type*} [Fintype n] [DecidableEq n] {ρ : G →* Matrix n n ℂ}
  {ι : Type*} (γ : ι → ℝ → G) (hγ : ∀ i s t, γ i (s + t) = γ i s * γ i t)
  (X : ι → Matrix n n ℂ)
  (hX : ∀ i a b t, HasDerivAt (fun s ↦ ρ (γ i s) a b) ((ρ (γ i t) * X i) a b) t)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
/-- Along an ultrafilter, functionals bounded on monomials have a linear limit. -/
theorem exists_ultrafilter_limit (ω : ℕ → polynomialFunctions ρ →ₗ[ℂ] ℂ)
    (hmon : ∀ m ∈ monomials ρ, ∀ᶠ k in atTop, ‖ω k m‖ ≤ 1) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ ω' : polynomialFunctions ρ →ₗ[ℂ] ℂ, ∀ a, Tendsto (fun k ↦ ω k a) U (𝓝 (ω' a)) := by
  have hlim (a : polynomialFunctions ρ) : ∃ z, Tendsto (fun k ↦ ω k a) U (𝓝 z) := by
    obtain ⟨r, hr⟩ := exists_hasL1Rep a
    have hev : ∀ᶠ k in (U : Filter ℕ), ω k a ∈ Metric.closedBall (0 : ℂ) r :=
      Filter.Eventually.mono (hU (hr.eventually_norm_le ω hmon)) fun k hk ↦ by simpa using hk
    obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : ℂ) r).ultrafilter_le_nhds
      (U.map fun k ↦ ω k a) (by
        rw [Ultrafilter.coe_map, le_principal_iff]
        exact hev)
    exact ⟨z, hz⟩
  choose L hL using hlim
  refine ⟨{ toFun := L, map_add' := fun a b ↦ ?_, map_smul' := fun c a ↦ ?_ }, hL⟩
  · refine tendsto_nhds_unique (hL (a + b)) ?_
    simpa only [map_add] using (hL a).add (hL b)
  · refine tendsto_nhds_unique (hL (c • a)) ?_
    simpa only [map_smul, smul_eq_mul, RingHom.id_apply] using (hL a).const_mul c

/-- **The levels of the bootstrap converge to the Gibbs state.** Let `ω_k` be linear functionals
with `ω_k 1 = 1` on the polynomial functions of a continuous representation of a compact group,
satisfying the Schwinger–Dyson equations `ω_k (D g + g D S) = 0` for `g` of degree at most `k`
and the derivatives `D` along one-parameter subgroups generating the group, and with
`|ω_k m| ≤ 1` for every monomial `m` and all large `k`. Then `∫ e^S dμ ≠ 0` and
`ω_k f → ∫ f e^S dμ / ∫ e^S dμ` for every polynomial function `f` (arXiv:2404.16925, Sec. 2,
for the full set of polynomial functions). -/
theorem tendsto_gibbs (hρ : Continuous ρ) (hgen : Subgroup.closure (⋃ i, Set.range (γ i)) = ⊤)
    (S : polynomialFunctions ρ) (ω : ℕ → polynomialFunctions ρ →ₗ[ℂ] ℂ) (hω1 : ∀ k, ω k 1 = 1)
    (hmon : ∀ m ∈ monomials ρ, ∀ᶠ k in atTop, ‖ω k m‖ ≤ 1)
    (hSD : ∀ k i (g : polynomialFunctions ρ), (g : G → ℂ) ∈ degreeLE ρ k →
      ω k (derivation (hX i) (map_zero_of_map_add (hγ i)) g +
        g * derivation (hX i) (map_zero_of_map_add (hγ i)) S) = 0) :
    ∫ x, Complex.exp ((S : G → ℂ) x) ∂μ ≠ 0 ∧ ∀ f : polynomialFunctions ρ,
      Tendsto (fun k ↦ ω k f) atTop (𝓝 ((∫ x, (f : G → ℂ) x * Complex.exp ((S : G → ℂ) x) ∂μ) /
        ∫ x, Complex.exp ((S : G → ℂ) x) ∂μ)) := by
  -- every ultrafilter limit is the Gibbs state
  have key : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
      ∫ x, Complex.exp ((S : G → ℂ) x) ∂μ ≠ 0 ∧ ∀ f : polynomialFunctions ρ,
      Tendsto (fun k ↦ ω k f) U (𝓝 ((∫ x, (f : G → ℂ) x * Complex.exp ((S : G → ℂ) x) ∂μ) /
        ∫ x, Complex.exp ((S : G → ℂ) x) ∂μ)) := by
    intro U hU
    obtain ⟨ω', hω'⟩ := exists_ultrafilter_limit ω hmon U hU
    have hev {P : ℕ → Prop} (h : ∀ᶠ k in atTop, P k) : ∀ᶠ k in (U : Filter ℕ), P k := hU h
    have h1 : ω' 1 = 1 :=
      tendsto_nhds_unique (hω' 1) (by simp only [hω1]; exact tendsto_const_nhds)
    have hmon' : ∀ m ∈ monomials ρ, ‖ω' m‖ ≤ 1 := fun m hm ↦
      le_of_tendsto (hω' m).norm (hev (hmon m hm))
    obtain ⟨R, hR⟩ := exists_hasL1Rep S
    choose C hC using fun f : polynomialFunctions ρ ↦ exists_hasL1Rep f
    have hgrowth : ∀ f k, ‖ω' (f * S ^ k)‖ ≤ C f * R ^ k := fun f k ↦
      ((hC f).mul (hR.pow k)).norm_le ω' hmon'
    have hSD' : ∀ i g, ω' (derivation (hX i) (map_zero_of_map_add (hγ i)) g +
        g * derivation (hX i) (map_zero_of_map_add (hγ i)) S) = 0 := by
      intro i (g : polynomialFunctions ρ)
      obtain ⟨d, hd⟩ := g.property
      refine tendsto_nhds_unique (hω' _) (tendsto_const_nhds.congr' ?_)
      filter_upwards [hev (eventually_ge_atTop d)] with k hk
      exact (hSD k i g (degreeLE_mono ρ hk hd)).symm
    obtain ⟨hZ, hgibbs⟩ := eq_gibbs μ γ hγ X hX hρ hgen S ω' h1 R C hR.nonneg hgrowth hSD'
    exact ⟨hZ, fun f ↦ hgibbs f ▸ hω' f⟩
  refine ⟨(key (Ultrafilter.of atTop) (Ultrafilter.of_le atTop)).1, fun f ↦ ?_⟩
  rw [tendsto_iff_ultrafilter]
  exact fun U hU ↦ (key U hU).2 f

end SchwingerDyson
