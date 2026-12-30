/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.ResetSpectrum
import QICLean.Analysis.Order.WeylMonotonicity

/-!
# Only the bottom two eigenvalues matter

The reset strength is the geometric mean of the two smallest
eigenvalues with multiplicity. In particular a singular reset cannot
guarantee entanglement breaking at any positive identity weight.
-/

@[expose] public section

open Matrix ChoiRectangular
open scoped Matrix ComplexOrder MatrixOrder Kronecker

namespace Matrix

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "Joint" => Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ
local notation "Paired" => Fin d × Fin d → ℝ

/-- The two smallest values minimize all products of distinct indices. -/
theorem pair_product_iff_last_two {n : ℕ} (hn : 2 ≤ n) {f : Fin n → ℝ}
    (hf : Antitone f) (hf₀ : ∀ i, 0 ≤ f i) (r : ℝ) :
    (∀ i j, i ≠ j → r ≤ f i * f j) ↔
      r ≤ f ⟨n - 1, by omega⟩ * f ⟨n - 2, by omega⟩ := by
  let a : Fin n := ⟨n - 1, by omega⟩
  let b : Fin n := ⟨n - 2, by omega⟩
  refine ⟨fun h => h a b (by
    intro he
    have : n - 1 = n - 2 := congrArg Fin.val he
    omega), fun h i j hij => ?_⟩
  have he (u v : Fin n) (huv : v < u) : r ≤ f u * f v := by
    apply h.trans
    exact mul_le_mul (hf (show u ≤ a by change u.val ≤ n - 1; omega))
      (hf (show v ≤ b by change v.val ≤ n - 2; omega)) (hf₀ b) (hf₀ u)
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · rw [mul_comm]
    exact he j i hlt
  · exact he i j hlt

/-- Geometric mean of the two smallest eigenvalues, with multiplicity. -/
noncomputable def resetStrength {ρ : Mat} (hρ : ρ.PosSemidef) (hd : 2 ≤ d) : ℝ :=
  let n := Fintype.card (Fin d)
  have hn : 2 ≤ n := by simpa [n] using hd
  Real.sqrt (hρ.isHermitian.eigenvalues₀ ⟨n - 1, by omega⟩ *
    hρ.isHermitian.eigenvalues₀ ⟨n - 2, by omega⟩)

/-- The reset strength is nonnegative. -/
theorem resetStrength_nonneg {ρ : Mat} (hρ : ρ.PosSemidef) (hd : 2 ≤ d) :
    0 ≤ resetStrength hρ hd := Real.sqrt_nonneg _

/-- Sharp weighted reset threshold, including the boundary and zero weights. -/
theorem isEntanglementBreaking_resetLine_iff_strength {ρ : Mat} {p q : ℝ}
    (hρ : ρ.PosSemidef) (hd : 2 ≤ d) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    IsEntanglementBreaking (resetLine ρ p q) ↔ p ≤ q * resetStrength hρ hd := by
  have : NeZero d := ⟨by omega⟩
  have hn : 2 ≤ Fintype.card (Fin d) := by simpa using hd
  have hm : Antitone (fun i => q * hρ.isHermitian.eigenvalues₀ i) :=
    fun _ _ h => mul_le_mul_of_nonneg_left (hρ.isHermitian.eigenvalues₀_antitone h) hq
  rw [isEntanglementBreaking_resetLine_ordered_iff hρ hp hq,
    pair_product_iff_last_two hn hm (fun i => mul_nonneg hq (hρ.eigenvalues₀_nonneg i))]
  have hsq := sq_le_sq₀ hp (mul_nonneg hq (resetStrength_nonneg hρ hd))
  rw [← hsq, mul_pow]
  unfold resetStrength
  dsimp only
  rw [Real.sq_sqrt (mul_nonneg (hρ.eigenvalues₀_nonneg _) (hρ.eigenvalues₀_nonneg _)),
    sq q, mul_mul_mul_comm q _ q]

/-- The scale is attained, with no strict inequality. -/
theorem isEntanglementBreaking_resetStrength {ρ : Mat}
    (hρ : ρ.PosSemidef) (hd : 2 ≤ d) :
    IsEntanglementBreaking (resetLine ρ (resetStrength hρ hd) 1) :=
  (isEntanglementBreaking_resetLine_iff_strength hρ hd (resetStrength_nonneg hρ hd)
    zero_le_one).mpr (by rw [one_mul])

end Matrix
