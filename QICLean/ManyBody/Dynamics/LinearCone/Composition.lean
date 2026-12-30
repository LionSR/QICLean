/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.LinearCone.SiteBound
import QICLean.Analysis.Norm.Commutator
import QICLean.Analysis.Real.LinearCone.Absorption
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Composition of two short propagation estimates

The intermediary operators need bounds only against single-site
contractions. Order the sites by distance to the first input. Every
pair in the double sum spans at least the separation of the inputs.
-/

@[expose] public section

open Matrix Finset Real.LinearCone Filter
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {A B H : Matrix (Config X) (Config X) ℂ}

variable {G : SimpleGraph V} {F W : ℕ∞ → ℝ} {N a α m s : ℝ}

omit [DecidableEq V] in
private theorem ordered_sum_le {x y : V} {K : ℝ} (hK : 0 ≤ K)
    (hW : ∀ d, 0 ≤ W d) (hs : ∀ x, ∑ z, W (G.edist x z) ≤ N)
    (h : ∀ u v : ℕ∞, G.edist x y ≤ u + v → 4 * F u * F v ≤ K * W u * W v) :
    ∑ z, 2 * (2 * F (G.edist x z)) *
      ∑ w with G.edist x w ≤ G.edist x z, 2 * F (G.edist y w) ≤
      2 * K * N * N := by
  have hN : 0 ≤ N := (sum_nonneg fun z _ ↦ hW _).trans (hs x)
  calc
    _ ≤ ∑ z, ∑ w, 2 * K * W (G.edist x z) * W (G.edist y w) := by
      refine sum_le_sum fun z _ ↦ ?_
      rw [mul_sum]
      refine le_trans (sum_le_sum fun w hw ↦ ?_)
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun w _ _ ↦ mul_nonneg (mul_nonneg (by positivity) (hW _)) (hW _))
      have hxy : G.edist x y ≤ G.edist x z + G.edist y w := by
        rw [SimpleGraph.edist_comm (u := y) (v := w)]
        exact G.edist_triangle.trans (add_le_add_left (mem_filter.mp hw).2 _)
      linarith [h _ _ hxy]
    _ = 2 * K * (∑ z, W (G.edist x z)) * ∑ w, W (G.edist y w) := by
      simp_rw [← mul_sum, ← sum_mul]
      rw [← mul_sum]
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (hs x) (by positivity)) (hs y)
      (sum_nonneg fun _ _ ↦ hW _) (by positivity)

/-- A two-leg commutator estimate via summable weights. The first kernel
controls each input separately. The second is used only for summation. -/
theorem norm_commutator_le_of_site_bounds {x y : V}
    (ha : HasSiteCommutators A (fun z ↦ 2 * F (G.edist x z)))
    (hb : HasSiteCommutators B (fun z ↦ 2 * F (G.edist y z)))
    {c : ℝ} (hc : 0 ≤ c) (hN : 0 < N)
    (hW : ∀ d, 0 ≤ W d) (hs : ∀ x, ∑ z, W (G.edist x z) ≤ N)
    (h : ∀ u v : ℕ∞, G.edist x y ≤ u + v →
      F u * F v ≤ c * (1 / (4 * N * N)) * W u * W v) :
    ‖A * B - B * A‖ ≤ 2 * c := by
  refine (ha.norm_commutator_le hb (G.edist x)).trans ?_
  refine le_trans (ordered_sum_le (G := G) (x := x) (y := y) (F := F)
    (K := 4 * (c * (1 / (4 * N * N)))) (by positivity) hW hs ?_) (le_of_eq (by field_simp))
  intro u v huv
  linarith [h u v huv]

universe u w

/-- Inside the cone the norm bound suffices. Outside, the two residual
factors pay for the spatial sums. The conclusion applies to any pair of
maps whose commutator can be evaluated at their common midpoint. -/
theorem eventually_hasSiteBound_double (ha : 0 ≤ a) (hα : 0 < α) (hα' : α ≤ 1)
    (hm : 0 ≤ m) (hN : 0 < N) :
    ∀ᶠ s : ℝ in atTop, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (∀ x, ∑ z, stretchedDecayFunction 0 1 m (G.edist x z) ≤ N) →
      ∀ (X : V → Type w) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
        (Ψ Φ Θ : Matrix (Config X) (Config X) ℂ → Matrix (Config X) (Config X) ℂ),
      (∀ A, ‖Ψ A‖ ≤ ‖A‖) →
      (∀ A B, ‖Ψ A * B - B * Ψ A‖ = ‖Φ A * Θ B - Θ B * Φ A‖) →
      HasSiteBound G X Φ (coneWeight a α s) → HasSiteBound G X Θ (coneWeight a α s) →
      HasSiteBound G X Ψ (coneWeight a α (2 * s)) := by
  filter_upwards [eventually_weight_mul_le ha hα hα' hm
    (by positivity : 0 < 1 / (4 * N * N))] with s h
  intro V _ _ G hs X _ _ Ψ Φ Θ hψ he hΦ hΘ x y A hA B hB hA' hB'
  by_cases hin : ∃ r : ℕ, G.edist x y = r ∧ (r : ℝ) ≤ radius (2 * s)
  · obtain ⟨r, hr, hr'⟩ := hin
    rw [hr, coneWeight_natCast, weight, profile_of_le _ hα hr']
    exact (norm_commutator_le (Ψ A) B).trans
      (mul_le_mul (mul_le_of_le_one_right zero_le_two hB') ((hψ _).trans hA')
        (norm_nonneg _) zero_le_two)
  rw [he]
  refine norm_commutator_le_of_site_bounds (hΦ.site hA hA') (hΘ.site hB hB')
    (coneWeight_nonneg _ _ _ _) hN (stretchedDecayFunction_nonneg _ _ _) hs ?_
  intro u v huv
  cases u using ENat.recTopCoe with
  | top => simp
  | coe u =>
  cases v using ENat.recTopCoe with
  | top => simp
  | coe v =>
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top (ENat.natCast_ne_top (u + v)) (by simpa using huv) :
      G.edist x y ≠ ⊤)
  rw [← hr] at huv ⊢
  have hdist : (r : ℝ) ≤ u + v := by exact_mod_cast huv
  have hout : radius (2 * s) ≤ (r : ℝ) :=
    le_of_not_ge fun h' ↦ hin ⟨r, hr.symm, h'⟩
  simpa only [coneWeight_natCast, stretchedDecayFunction_natCast, zero_mul,
    neg_zero, Real.exp_zero] using h r u v (by positivity) (by positivity) hdist hout

end ManyBody
