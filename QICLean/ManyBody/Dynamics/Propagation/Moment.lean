/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.Weight
public import QICLean.ManyBody.Dynamics.Propagation.Weighted
import QICLean.ManyBody.Dynamics.DecayPropagationLocalization
import Mathlib.Tactic.Ring

/-!
# Locality from a spatial moment

The cost at a site is the weighted sum of distances to the other
sites in the terms incident to it, including the site itself. No
convolution or uniform-in-time majorant of individual terms is needed.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {β : ι → ℝ → ℝ} {S D : Finset V} {p : ℝ → V → ℝ} {w : V → ℝ} {b : ℝ}
  {G : SimpleGraph V} {a : ι → ℝ} {W : ℕ → ℝ} {M b₁ : ℝ}

open Real

/-- A uniform moment of the incidence weights, tested up to every cap. -/
def HasSiteMoment (G : SimpleGraph V) (T : ι → Finset V) (a : ι → ℝ)
    (W : ℕ → ℝ) (M : ℝ) : Prop :=
  ∀ L x, siteSum T a (fun y ↦ W (capDistance L (G.edist x y))) x ≤ M

/-- Test a moment against a nonnegative potential with controlled
ratios at every pair of sites. -/
theorem HasSiteMoment.test_le (h : HasSiteMoment G T a W M)
    (ha : ∀ i, 0 ≤ a i) (hw : ∀ x, 0 ≤ w x) (L : ℕ)
    (he : ∀ x y, w y ≤ W (capDistance L (G.edist x y)) * w x) (x : V) :
    siteSum T a w x ≤ M * w x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h L x) (hw x))
  unfold siteSum
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_assoc, Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ he _ _) (ha i)

theorem HasSiteMoment.source_le (h : HasSiteMoment G T a W M)
    (ha : ∀ i, 0 ≤ a i) (hW : IsRadialWeight W) (S : Finset V) (l : ℕ) (x : V) :
    siteSum T a (sourceWeight G S W l) x ≤ M * sourceWeight G S W l x :=
  h.test_le ha (fun _ ↦ hW.source_pos.le) (l + 1) (fun _ _ ↦ hW.source_le) x

theorem HasSiteMoment.mono (h : HasSiteMoment G T a W M) (hw : ∀ r, 0 ≤ W r)
    {a' : ι → ℝ} (hle : ∀ i, a' i ≤ a i) : HasSiteMoment G T a' W M :=
  fun L x ↦ le_trans (Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (hle i) (Finset.sum_nonneg fun _ _ ↦ hw _)) (h L x)

theorem HasDecayBound.hasSiteMoment [Fintype V] {F : ℕ∞ → ℝ}
    (h : HasDecayBound G T a F b) (ha : ∀ i, 0 ≤ a i) (hb : 0 ≤ b)
    (hw : ∀ r, 0 ≤ W r)
    (hm : ∀ L x, ∑ y, F (G.edist x y) * W (capDistance L (G.edist x y)) ≤ M) :
    HasSiteMoment G T a W (b * M) := by
  intro L x
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm L x) hb)
  simpa only [siteSum, Finset.sum_filter, Finset.sum_singleton, Finset.disjoint_singleton_left,
    ite_not] using h.sum_mul_sum_le (s := fun y ↦ W (capDistance L (G.edist x y))) ha
      (fun _ ↦ hw _) {x}

variable [Fintype V] {X : V → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {Φ : ℝ → Interaction X T} {U : ℝ → Matrix (Config X) (Config X) ℂ}
  {A : Matrix (Config X) (Config X) ℂ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- Propagation with one moment, uniform over all target sizes. -/
theorem norm_propagator_sub_regionExpectation_le_of_moment
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    (hW : IsRadialWeight W) (hM : 0 ≤ M)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, HasSiteMoment G T (Φ t).multiWeight W M)
    (hU₀ : U 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t)
    (hA : A ∈ supportedOperators X S) (l : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(U t)ᴴ * A * U t - regionExpectation (graphNeighborhood G S l) ((U t)ᴴ * A * U t)‖ ≤
      2 * ‖A‖ * (exp (2 * M * t) - 1) * S.card / W (l + 1) := by
  refine (norm_sub_regionExpectation_le_of_siteSum (w := sourceWeight G S W l) hH hc hM
    (fun _ ↦ hW.source_pos.le)
    (fun _ hx ↦ (hW.source_of_outside (Finset.mem_compl.mp hx)).ge)
    (fun s hs x _ ↦ (h s hs).source_le (Φ s).multiWeight_nonneg hW S l x)
    hU₀ hU subset_graphNeighborhood hA ht).trans_eq ?_
  rw [Finset.sum_congr rfl fun x hx ↦ hW.source_of_mem hx, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Form linear in the strength for a bounded time interval. -/
theorem norm_propagator_sub_regionExpectation_le_of_moment_linear
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    (hb : 0 ≤ b) (hb₁ : b ≤ b₁) (hW : IsRadialWeight W) (hM : 0 < M)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, HasSiteMoment G T (Φ t).multiWeight W (b * M))
    (hU₀ : U 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t)
    (hA : A ∈ supportedOperators X S) (l : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(U t)ᴴ * A * U t - regionExpectation (graphNeighborhood G S l) ((U t)ᴴ * A * U t)‖ ≤
      b * ‖A‖ * S.card * (4 * M * exp (2 * b₁ * M) / W (l + 1)) := by
  have h₁ := (div_le_iff₀ hM).mp (exp_sub_one_div_le hb hb₁ hM ht)
  rw [mul_assoc 2 b M] at h₁
  refine (norm_propagator_sub_regionExpectation_le_of_moment hH hc hW
    (mul_nonneg hb hM.le) h hU₀ hU hA l ht).trans ?_
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (hW.pos _).le
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by positivity :
    0 ≤ 2 * ‖A‖)) (Nat.cast_nonneg _)).trans_eq (by ring)

end ManyBody
