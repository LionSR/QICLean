/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.ObservableError.ProductFormula
public import QICLean.ManyBody.Dynamics.PolynomialPropagation
import QICLean.ManyBody.Dynamics.ObservableError.UniformSweep
import Mathlib.Analysis.Real.Sqrt

/-!
# Polynomial-time, volume-independent observable errors

Suppose the balls around each measured site have volume at most `W j^d`
at radii `j K R`, with `K ≥ 2 e v b |t| + d + 2`. For any term ordering
and any positive number of steps the two errors are bounded by

* `5 (2 + W) ‖A‖ |S| v b² t² / m` for Lie,
* `4 (1 + √(3 + 5 W))² ‖A‖ |S| v² b³ |t|³ / m²` for Strang.

On a lattice of dimension `d` one can take `W = O((1 + |t|)^d)`.
Only the support of the observable enters. There is no restriction
on the number of interaction terms, layers or sites.
-/

@[expose] public section

open Matrix ProductFormula
open scoped Matrix.Norms.L2Operator

namespace ManyBody.LocalInteraction

open LocalTerm

variable {V κ n : Type*} [Fintype n] [DecidableEq n] [DecidableEq V] [Fintype κ]
  {𝓡 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} [IsLocalNet 𝓡] {T : κ → Finset V}
  (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T) (hHerm : ∀ j, (Φ.term j).IsHermitian)
  (R : ℕ) (hDiam : ∀ j, ∀ x ∈ T j, ∀ y ∈ T j, G.edist x y ≤ R)
  (v : ℕ) (hv : ∀ j, (T j).card ≤ v) {b : ℝ} (hb : 0 ≤ b)
  (hbudget : ∀ x, ∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ T j), ‖Φ.term j‖ ≤ b)
  (d : ℕ) {W : ℝ} {t : ℝ} {K : ℕ} (hK : propagationSteps d (2 * v * b * |t|) ≤ K)
  {S : Finset V} {A : Matrix n n ℂ} (hA : A ∈ 𝓡 S)
  (hg : ∀ x ∈ S, BallGrowthAt G x (K * R) d W)
  (hW : 0 ≤ W) {l : List κ} (hl : l.Perm Finset.univ.toList)

include hHerm hDiam hv hb hbudget hK hA hg

private theorem propagate (r : ℝ) (hr : |r| ≤ |t|) (M : Matrix n n ℂ) (w : ℝ) (hw : 0 ≤ w)
    (hM : CommBound 𝓡 M (fun Z ↦ w * Z.card)) :
    ‖M * heisenbergEvolution Φ.hamiltonian r A - heisenbergEvolution Φ.hamiltonian r A * M‖ ≤
      2 * ‖A‖ * w * S.card * (1 + 5 / 2 * W) :=
  hM.against_evolution_polynomial hw G Φ hHerm R hDiam v hv hb hbudget d
    ((propagationSteps_mono _ (mul_le_mul_of_nonneg_left hr (by positivity))).trans hK) hA hg

include hW hl

/-- **Lie formula, polynomial time dependence and linear support dependence.**
No truncation is made in the product itself. -/
theorem norm_lieEvolution_conj_sub_le_polynomial {m : ℕ} (hm : 0 < m) :
    ‖(lieEvolution Φ.term l t m)ᴴ * A * lieEvolution Φ.term l t m -
        heisenbergEvolution Φ.hamiltonian t A‖ ≤
      5 * (2 + W) * ‖A‖ * S.card * v * b ^ 2 * t ^ 2 / m := by
  obtain ⟨L, hH, hV, hB, ht, he⟩ := Φ.exists_lie_sweep hl hbudget hHerm v hv
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h := norm_pow_step_sub_le_growth hH hV hb hB hA (t / m) m
    (show 0 < 1 + 5 / 2 * W by positivity) (by
      rw [ht, abs_div, Nat.abs_cast, mul_div_cancel₀ _ hm']
      exact Φ.propagate G hHerm R hDiam v hv hb hbudget d hK hA hg)
  rw [ht, mul_div_cancel₀ _ hm', ← he, abs_div, Nat.abs_cast] at h
  refine h.trans_eq ?_
  rw [div_pow, sq_abs]
  field_simp
  ring

/-- **Strang formula, polynomial time dependence and linear support
dependence.** The error is `O(|t|³ (1+|t|)^d / m²)` at fixed geometry,
interaction budget and observable. -/
theorem norm_strangEvolution_conj_sub_le_polynomial {m : ℕ} (hm : 0 < m) :
    ‖(strangEvolution Φ.term l t m)ᴴ * A * strangEvolution Φ.term l t m -
        heisenbergEvolution Φ.hamiltonian t A‖ ≤
      4 * (1 + Real.sqrt (3 + 5 * W)) ^ 2 * ‖A‖ * S.card * (v : ℝ) ^ 2 *
        b ^ 3 * |t| ^ 3 / m ^ 2 := by
  obtain ⟨L, hH, hV, hB, hsymm, ht, he⟩ := Φ.exists_strang_sweep hl hbudget hHerm v hv
  have htime : 2 * (m * (t / m / 2)) = t := by field_simp
  have h := norm_pow_step_sub_le_symmetric_growth hH hV (by positivity : 0 ≤ 2 * b) hB hA
    (t / m / 2) m (show 0 < 1 + 5 / 2 * W by positivity) (by
      intro r hr
      rw [ht, heisenbergEvolution_smul]
      refine Φ.propagate G hHerm R hDiam v hv hb hbudget d hK hA hg _ ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine (mul_le_mul_of_nonneg_left hr zero_le_two).trans_eq ?_
      rw [← congrArg abs htime, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_mul (m : ℝ), Nat.abs_cast]) hsymm
  rw [ht, heisenbergEvolution_smul, htime, ← he,
    show 1 + 2 * (1 + 5 / 2 * W) = 3 + 5 * W by ring] at h
  refine h.trans_eq ?_
  rw [abs_div, abs_div, Nat.abs_cast, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  field_simp

end ManyBody.LocalInteraction
