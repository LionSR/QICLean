/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Motzkin.Words
public import QICLean.ManyBody.Sites.RegionState
public import QICLean.ManyBody.Sites.Lattice.Chain
import QICLean.ManyBody.Entropy.BlockedCutEntropy

/-!
# Half-chain entropy of the area-weighted Motzkin state

A vector on a chain of `2 n` sites whose coefficients are the area-weighted Motzkin amplitude of
the letters times an arbitrary function of further labels has half-chain entropy at least
`n log 2`. The function of the labels is arbitrary, so tensoring the Motzkin state with any state
of a spectator system cannot lower the entropy below this bound.

## Main results

* `Motzkin.mul_log_two_le_regionEntropy` — the entropy bound.

## References

* Z. Zhang, A. Ahmadain and I. Klich, arXiv:1606.07795, Theorem `linearEntropy`: the entropy of the
  first `n` sites is at least `n log s + const` for `s` colours and `t > 1`. Here `s = 2` and
  `t = 2`, the constant is zero, and the bound holds for the min-entropy.
-/

public section

open ManyBody

namespace Motzkin

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The first `n` letters of a configuration of the first half of the chain. -/
private def leftWord (n : ℕ)
    (a : RegionConfig (fun _ : Fin (n + n) ↦ Letter × E) (interval (n + n) 0 n)) :
    Fin n → Letter :=
  fun i ↦ (a ⟨Fin.castAdd n i, by simp⟩).1

/-- **Extensive entropy of the Motzkin factor.** On `2 n` sites with the basis `Letter × E`, a
unit vector whose coefficients are the area-weighted Motzkin amplitude of the letters times a
function `φ` of the labels has half-chain entropy at least `n log 2`, whatever `φ` is.
arXiv:1606.07795, Theorem `linearEntropy`, for two colours and `t = 2`, with a spectator system. -/
theorem mul_log_two_le_regionEntropy (n : ℕ)
    {Ψ : EuclideanSpace ℂ (Config fun _ : Fin (n + n) ↦ Letter × E)} (hΨ : ‖Ψ‖ = 1)
    (φ : (Fin (n + n) → E) → ℂ)
    (h : ∀ (w : Fin (n + n) → Letter) (e : Fin (n + n) → E),
      Ψ (fun v ↦ (w v, e v)) = amp [] (List.ofFn w) * φ e) :
    n * Real.log 2 ≤ regionEntropy Ψ (interval (n + n) 0 n) := by
  classical
  -- sums over configurations as sums over the two half words and the labels
  have hsum (F : (Fin (n + n) → Letter × E) → ℝ) :
      ∑ σ, F σ = ∑ e : Fin (n + n) → E, ∑ u : Fin n → Letter, ∑ v : Fin n → Letter,
        F fun i ↦ (Fin.append u v i, e i) := by
    rw [← (Equiv.arrowProdEquivProdArrow (Fin (n + n)) (fun _ ↦ Letter) (fun _ ↦ E)).symm.sum_comp,
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← (Fin.appendEquiv n n).sum_comp, Fintype.sum_prod_type]
    rfl
  have hval (e : Fin (n + n) → E) (u v : Fin n → Letter) :
      ‖Ψ (fun i ↦ (Fin.append u v i, e i))‖ ^ 2 =
        amp [] (List.ofFn u ++ List.ofFn v) ^ 2 * ‖φ e‖ ^ 2 := by
    rw [h, List.ofFn_fin_append, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hleft (e : Fin (n + n) → E) (u v : Fin n → Letter) :
      leftWord n (cutEquiv (fun _ : Fin (n + n) ↦ Letter × E) (interval (n + n) 0 n)
        fun i ↦ (Fin.append u v i, e i)).1 = u :=
    funext fun i ↦ Fin.append_left u v i
  have hnorm : totalMass n * ∑ e, ‖φ e‖ ^ 2 = 1 := by
    have h1 : ∑ σ, ‖Ψ σ‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hΨ, one_pow]
    rw [hsum] at h1
    simp only [hval, ← Finset.sum_mul] at h1
    rw [← h1, totalMass, Finset.mul_sum]
  have hφ : 0 ≤ ∑ e, ‖φ e‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have key := neg_log_le_regionEntropy_of_label hΨ (D := interval (n + n) 0 n)
    (fun a ↦ run [] (List.ofFn (leftWord n a))) (ε := (2 ^ n)⁻¹) ?_ ?_
  · rwa [Real.log_inv, neg_neg, Real.log_pow] at key
  · intro σ τ hσ hτ hout
    have hout' := cutEquiv_snd_eq_iff.mp hout
    have hw (σ : Fin (n + n) → Letter × E) (hσ : Ψ σ ≠ 0) :
        amp [] (List.ofFn (fun i ↦ (σ (Fin.castAdd n i)).1) ++
          List.ofFn fun i ↦ (σ (Fin.natAdd n i)).1) ≠ 0 := by
      have h1 := h (fun v ↦ (σ v).1) fun v ↦ (σ v).2
      rw [← List.ofFn_fin_append]
      have h2 : (Fin.append (fun i ↦ (σ (Fin.castAdd n i)).1) fun i ↦ (σ (Fin.natAdd n i)).1) =
          fun v ↦ (σ v).1 := Fin.append_castAdd_natAdd (f := fun v ↦ (σ v).1)
      rw [h2]
      intro h0
      rw [h0] at h1
      exact hσ (h1.trans (by simp))
    have h1 := hw σ hσ
    have h2 := hw τ hτ
    have h3 : (fun i ↦ (σ (Fin.natAdd n i)).1) = fun i ↦ (τ (Fin.natAdd n i)).1 :=
      funext fun i ↦ by rw [hout' (Fin.natAdd n i) (by simp)]
    rw [← h3] at h2
    exact run_eq_of_amp_append_ne_zero h1 h2
  · intro s
    rw [hsum]
    cases s with
    | none =>
      refine le_trans (le_of_eq (Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun u _ ↦
        Finset.sum_eq_zero fun v _ ↦ ?_)) (by positivity : (0 : ℝ) ≤ (2 ^ n)⁻¹)
      split_ifs with hs
      · have hu : run [] (List.ofFn u) = none := by rwa [hleft] at hs
        rw [hval, amp_append, hu]
        simp
      · rfl
    | some s =>
      have h1 : ∑ e : Fin (n + n) → E, ∑ u : Fin n → Letter, ∑ v : Fin n → Letter,
          (if run [] (List.ofFn (leftWord n (cutEquiv (fun _ : Fin (n + n) ↦ Letter × E)
            (interval (n + n) 0 n) fun i ↦ (Fin.append u v i, e i)).1)) = some s
          then ‖Ψ fun i ↦ (Fin.append u v i, e i)‖ ^ 2 else 0) =
          blockMass n s * ∑ e, ‖φ e‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [blockMass, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [hval, ite_mul, zero_mul, hleft]
      refine h1.trans_le ?_
      rw [← one_div, le_div_iff₀ (by positivity)]
      calc blockMass n s * (∑ e, ‖φ e‖ ^ 2) * 2 ^ n =
            2 ^ n * blockMass n s * ∑ e, ‖φ e‖ ^ 2 := by ring
        _ ≤ totalMass n * ∑ e, ‖φ e‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (two_pow_mul_blockMass_le n s) hφ
        _ = 1 := hnorm

end Motzkin
