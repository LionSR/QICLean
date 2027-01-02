/-
Copyright (c) 2027 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.AlmostLocal.Spread
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import QICLean.Analysis.Real.StretchedExponential
import QICLean.ManyBody.Dynamics.DecayFunction.Factor
import QICLean.ManyBody.Dynamics.DecayFunction.Stretched
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Interactions as chains

An interaction with terms `Ψ k` on the regions `T k` is distributed over the sites: the observable
at the site `x` is `∑_{k : x ∈ T k} |T k|⁻¹ Ψ k`. For stretched-exponential decay these observables
are almost local, and the derivatives of a path of interactions give the derivatives of the chain.

## Main definitions

* `ManyBody.LatticeSystem.siteChain`

## Main results

* `ManyBody.LatticeSystem.chainSum_siteChain` — the chain sums to the Hamiltonian.
* `ManyBody.LatticeSystem.isSmoothChain_siteChain` — smoothness from the derivatives of the terms.
* `ManyBody.LatticeSystem.exists_hasDecayBound_of_zero` — an exponential bound without the power of
  the distance.

## References

* Bachmann, De Roeck and Fraas, arXiv:1705.02838, Assumption `A:Hamiltonians`.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody.LatticeSystem

universe uJ uV un uk

variable {J : Type uJ} {S : J → LatticeSystem.{uV, un}} {ι : J → Type uk} [∀ j, Fintype (ι j)]
  {T : (j : J) → ι j → Finset (S j).V}

/-- The observables `∑_{k : x ∈ T k} |T k|⁻¹ Ψ k` at the sites `x`, for a path of terms `Ψ`. -/
noncomputable def siteChain (T : (j : J) → ι j → Finset (S j).V)
    (Ψ : (j : J) → ℝ → ι j → (S j).Op) : Chain S Unit :=
  fun j _ s x ↦ ∑ k with x ∈ T j k, ((T j k).card : ℂ)⁻¹ • Ψ j s k

/-- The chain sums to the sum of the terms. -/
theorem chainSum_siteChain (hT : ∀ j k, (T j k).Nonempty) (Ψ : (j : J) → ℝ → ι j → (S j).Op) (j : J)
    (s : ℝ) : chainSum (siteChain T Ψ) j s = ∑ k, Ψ j s k := by
  simp only [chainSum, siteChain, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀, one_smul]
  exact_mod_cast (hT j k).card_ne_zero

theorem isHermitianChain_siteChain {Ψ : (j : J) → ℝ → ι j → (S j).Op}
    (h : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, (Ψ j s k).IsHermitian) :
    IsHermitianChain (siteChain T Ψ) := by
  intro j _ s hs x
  rw [siteChain, Matrix.IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [conjTranspose_smul, (h j s hs k).eq]
  simp

/-- **An interaction with stretched-exponential decay is a chain.** -/
theorem isLocalChain_siteChain {κ : ℝ} {D : ℕ} (hS : ∀ j, (S j).HasBallGrowth κ D)
    {Ψ : (j : J) → ℝ → ι j → (S j).Op} {β : (j : J) → ι j → ℝ} {c α b : ℝ} (hc : 0 < c)
    (hα : 0 < α) (hα1 : α ≤ 1) (hb : 0 ≤ b)
    (hmem : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, Ψ j s k ∈ (S j).region (T j k))
    (hcont : ∀ j k, ContinuousOn (fun s ↦ Ψ j s k) (Icc 0 1))
    (hβ : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, ‖Ψ j s k‖ ≤ β j k)
    (hdec : ∀ j, HasDecayBound (S j).graph (T j) (β j) (stretchedDecayFunction c α (D + 2)) b) :
    IsLocalChain S (fun _ ↦ 1) (siteChain T Ψ) := by
  refine ⟨fun q ↦ ?_, fun j x ↦ ?_⟩
  swap
  · refine continuousOn_finsetSum _ fun k _ ↦ ?_
    have h : ContinuousOn (fun r : Unit × ℝ ↦ Ψ j r.2 k) (univ ×ˢ Icc 0 1) :=
      (hcont j k).comp continuous_snd.continuousOn fun r hr ↦ hr.2
    exact h.fun_const_smul (((T j k).card : ℂ)⁻¹)
  obtain ⟨K, hK, hKl⟩ := Real.exists_pow_mul_exp_neg_rpow_le hc hα hα1 q
  refine ⟨b + 2 * b * (2 * |κ| * K), 0, by positivity, fun j _ s hs x ↦ ?_⟩
  have hβ0 (k) : 0 ≤ β j k := (norm_nonneg _).trans (hβ j s hs k)
  have hcoef (k) : ‖((T j k).card : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_natCast]
    exact Nat.cast_inv_le_one _
  rw [pow_zero, mul_one]
  have hrest : 0 ≤ 2 * b * (2 * |κ| * K) := by positivity
  refine ⟨sum_mem fun k _ ↦ SMulMemClass.smul_mem _
    (region_mono (Finset.subset_univ _) (hmem j s hs k)), ?_, fun l ↦ ?_⟩
  · refine (norm_sum_le _ _).trans (((Finset.sum_le_sum (g := β j) fun k _ ↦ ?_).trans ?_).trans
      (le_add_of_nonneg_right hrest))
    · rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hcoef k)).trans (hβ j s hs k)
    · have h := hdec j x x
      simp only [and_self] at h
      refine h.trans (mul_le_of_le_one_right hb
        (stretchedDecayFunction_le_one hc.le (by positivity) _))
  · set B := graphBall (S j).graph x l
    have hE : (S j).expect B (siteChain T Ψ j () s x) =
        ∑ k with x ∈ T j k, (S j).expect B (((T j k).card : ℂ)⁻¹ • Ψ j s k) :=
      map_sum (((S j).expect_isLinearMap B).mk' _) _ _
    have hterm (k) : ‖((T j k).card : ℂ)⁻¹ • Ψ j s k -
        (S j).expect B (((T j k).card : ℂ)⁻¹ • Ψ j s k)‖ ≤
          ∑ y ∈ Bᶜ, if y ∈ T j k then 2 * β j k else 0 := by
      by_cases hk : T j k ⊆ B
      · rw [IsLocalExpectation.eq_self (region := (S j).region) (E := (S j).expect) B _
          (SMulMemClass.smul_mem _ (region_mono hk (hmem j s hs k))), sub_self, norm_zero]
        exact Finset.sum_nonneg fun y _ ↦ by split_ifs <;> [linarith [hβ0 k]; rfl]
      · obtain ⟨y, hy, hyB⟩ := Finset.not_subset.mp hk
        refine le_trans ?_ (Finset.single_le_sum (f := fun y ↦ if y ∈ T j k then 2 * β j k else 0)
          (fun y _ ↦ by split_ifs <;> [linarith [hβ0 k]; rfl]) (Finset.mem_compl.mpr hyB))
        rw [ite_eq_left hy]
        have h1 := norm_sub_le (((T j k).card : ℂ)⁻¹ • Ψ j s k)
          ((S j).expect B (((T j k).card : ℂ)⁻¹ • Ψ j s k))
        have h2 := norm_expect_le B (((T j k).card : ℂ)⁻¹ • Ψ j s k)
        have h3 : ‖((T j k).card : ℂ)⁻¹ • Ψ j s k‖ ≤ β j k := by
          rw [norm_smul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hcoef k)).trans (hβ j s hs k)
        linarith
    rw [hE]
    rw [siteChain, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ k with x ∈ T j k, ∑ y ∈ Bᶜ, if y ∈ T j k then 2 * β j k else 0 :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hterm k)
      _ = ∑ y ∈ Bᶜ, 2 * ∑ k with x ∈ T j k ∧ y ∈ T j k, β j k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Finset.sum_filter, Finset.filter_filter, Finset.mul_sum]
      _ ≤ ∑ y ∈ Bᶜ, 2 * (b * stretchedDecayFunction c α (D + 2) ((S j).graph.edist x y)) := by
          gcongr with y _
          exact hdec j x y
      _ = 2 * b * ∑ y ∈ Bᶜ, stretchedDecayFunction c α (D + 2) ((S j).graph.edist x y) := by
          simp only [Finset.mul_sum, mul_assoc]
      _ ≤ 2 * b * (2 * |κ| * Real.exp (-(c * (l : ℝ) ^ α))) := by
          gcongr
          exact sum_stretchedDecayFunction_le_exp hc.le hα.le (hS j).card_sphere_le x fun y hy ↦
            (not_le.mp fun h ↦ Finset.mem_compl.mp hy (mem_graphBall.mpr h)).le
      _ ≤ 2 * b * (2 * |κ| * K) / ((l : ℝ) + 1) ^ q := by
          rw [le_div_iff₀ (by positivity)]
          have h1 := mul_le_mul_of_nonneg_left (hKl l) (show 0 ≤ 2 * b * (2 * |κ|) by positivity)
          linarith
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hb

/-- The derivative within `[0, 1]` of a path in a region lies in the region. -/
theorem mem_region_of_hasDerivWithinAt {T : LatticeSystem.{uV, un}} {X : Finset T.V}
    {f : ℝ → T.Op} {f' : T.Op} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hf : ∀ r ∈ Icc (0 : ℝ) 1, f r ∈ T.region X) (h : HasDerivWithinAt f f' (Icc 0 1) s) :
    f' ∈ T.region X := by
  have hclosed : IsClosed (T.region X : Set T.Op) :=
    Submodule.isClosed_of_finiteDimensional (Subalgebra.toSubmodule (T.region X).toSubalgebra)
  have hne : (nhdsWithin s (Icc (0 : ℝ) 1 \ {s})).NeBot :=
    accPt_principal_iff_nhdsWithin.mp (uniqueDiffOn_Icc one_pos s hs).accPt
  refine hclosed.mem_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.mp h) ?_
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  rw [slope_def_module, ← Complex.coe_smul]
  exact SMulMemClass.smul_mem _ (sub_mem (hf r hr.1) (hf s hs))

/-- **The derivatives of a path of interactions give a smooth chain.** The terms are `n` times
continuously differentiable and their derivatives of order at most `n` have a common
stretched-exponential decay bound. The chain of the derivatives of order `i` is smooth of order `r`
for `i + r ≤ n`, and vanishes at the times at which the derivatives of the orders `i, …, i + r`
do. -/
theorem isSmoothChain_siteChain {κ : ℝ} {D : ℕ} (hS : ∀ j, (S j).HasBallGrowth κ D)
    {Ψ : (j : J) → ℝ → ι j → (S j).Op} {β : (j : J) → ι j → ℝ} {c α b : ℝ} (hc : 0 < c)
    (hα : 0 < α) (hα1 : α ≤ 1) (hb : 0 ≤ b) {n : ℕ}
    (hmem : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, Ψ j s k ∈ (S j).region (T j k))
    (hcd : ∀ j k, ContDiffOn ℝ n (fun s ↦ Ψ j s k) (Icc 0 1))
    (hβ : ∀ i ≤ n, ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ k,
      ‖iteratedDerivWithin i (fun s ↦ Ψ j s k) (Icc 0 1) s‖ ≤ β j k)
    (hdec : ∀ j, HasDecayBound (S j).graph (T j) (β j) (stretchedDecayFunction c α (D + 2)) b)
    {Z : Set ℝ} (r i : ℕ) (hir : i + r ≤ n)
    (hZ : ∀ i', i ≤ i' → i' ≤ i + r → ∀ j, ∀ s ∈ Z, ∀ k,
      iteratedDerivWithin i' (fun s ↦ Ψ j s k) (Icc 0 1) s = 0) :
    IsSmoothChain S Z (fun _ ↦ 1) r
      (siteChain T fun j s k ↦ iteratedDerivWithin i (fun s ↦ Ψ j s k) (Icc 0 1) s) := by
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc one_pos
  have hder (i) (hi : i < n) (j k) {s} (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (iteratedDerivWithin i (fun s ↦ Ψ j s k) (Icc 0 1))
        (iteratedDerivWithin (i + 1) (fun s ↦ Ψ j s k) (Icc 0 1) s) (Icc 0 1) s := by
    rw [iteratedDerivWithin_succ]
    exact ((hcd j k).differentiableOn_iteratedDerivWithin (by exact_mod_cast hi) hu s
      hs).hasDerivWithinAt
  have hmem' (i) (hi : i ≤ n) (j) : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k,
      iteratedDerivWithin i (fun s ↦ Ψ j s k) (Icc 0 1) s ∈ (S j).region (T j k) := by
    induction i with
    | zero => simpa using hmem j
    | succ i ih =>
      exact fun s hs k ↦ mem_region_of_hasDerivWithinAt hs (fun r hr ↦ ih (by lia) r hr k)
        (hder i (by lia) j k hs)
  have h0 (i) (hi : i ≤ n) (hZ : ∀ j, ∀ s ∈ Z, ∀ k,
      iteratedDerivWithin i (fun s ↦ Ψ j s k) (Icc 0 1) s = 0) :
      IsSmoothChain S Z (fun _ ↦ 1) 0
        (siteChain T fun j s k ↦ iteratedDerivWithin i (fun s ↦ Ψ j s k) (Icc 0 1) s) :=
    ⟨isLocalChain_siteChain hS hc hα hα1 hb (hmem' i hi)
      (fun j k ↦ (hcd j k).continuousOn_iteratedDerivWithin (by exact_mod_cast hi) hu) (hβ i hi)
      hdec, fun j _ s hs x ↦ by simp [siteChain, hZ j s hs]⟩
  induction r generalizing i with
  | zero => exact h0 i (by lia) (hZ i le_rfl (by lia))
  | succ r ih =>
    refine ⟨h0 i (by lia) (hZ i le_rfl (by lia)), _, fun j _ x s hs ↦ ?_,
      ih (i + 1) (by lia) fun i' h1 h2 ↦ hZ i' (by lia) (by lia)⟩
    exact HasDerivWithinAt.fun_sum fun k _ ↦ (hder i (by lia) j k hs).fun_const_smul _

/-- A stretched-exponential decay bound gives, at half the rate, a bound with any power of the
distance. -/
theorem exists_hasDecayBound_of_zero {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (hα1 : α ≤ 1) (p : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι]
      {G : SimpleGraph V} {T : ι → Finset V} {β : ι → ℝ} {b : ℝ}, 0 ≤ b →
      HasDecayBound G T β (stretchedDecayFunction c α 0) b →
        HasDecayBound G T β (stretchedDecayFunction (c / 2) α p) (b * K) := by
  obtain ⟨K, hK, h⟩ := Real.exists_pow_mul_exp_neg_rpow_le (half_pos hc) hα hα1 p
  refine ⟨K, hK, fun {V _ _ ι _ G T β b} hb hβ x y ↦ (hβ x y).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hb
  generalize G.edist x y = d
  cases d with
  | top => simp
  | coe d =>
    rw [stretchedDecayFunction_natCast, stretchedDecayFunction_natCast, Real.rpow_zero, div_one,
      Real.rpow_natCast, mul_div_assoc', le_div_iff₀ (by positivity)]
    have h1 : Real.exp (-(c * (d : ℝ) ^ α)) =
        Real.exp (-(c / 2 * (d : ℝ) ^ α)) * Real.exp (-(c / 2 * (d : ℝ) ^ α)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_right (h d) (Real.exp_pos (-(c / 2 * (d : ℝ) ^ α))).le
    linarith

end ManyBody.LatticeSystem
