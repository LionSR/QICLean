/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.WeightedSwap

/-!
# Exact separability threshold for diagonal resets

After transposing the output, a weighted identity plus reset is precisely
a weighted swap in the Choi picture. No irreducibility or full-rank
hypothesis is needed.
-/

@[expose] public section

open Matrix ChoiRectangular
open scoped Matrix ComplexOrder MatrixOrder Kronecker

namespace Matrix

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "Joint" => Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ
local notation "Paired" => Fin d × Fin d → ℝ

/-- The identity contribution and the replacement contribution with
independent real weights. Normalization is optional. -/
noncomputable def resetLine (ρ : Mat) (p q : ℝ) : Module.End ℂ Mat :=
  (p : ℂ) • LinearMap.id + (q : ℂ) • tracePrepareMap ρ

/-- Action on all inputs, including unnormalized ones. -/
theorem resetLine_apply (ρ : Mat) (p q : ℝ) (X : Mat) :
    resetLine ρ p q X = (p : ℂ) • X + (q : ℂ) • X.trace • ρ := by
  rw [resetLine, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.smul_apply, tracePrepareMap_apply]

/-- The Choi matrix after transposition has constant noise along rows. -/
theorem choiMatrix_transpose_resetLine_diagonal (a : Fin d → ℝ) (p q : ℝ) :
    choiMatrix ((transposeLinearMapComplex (Fin d)).comp
      (resetLine (diagonal fun i => (a i : ℂ)) p q)) =
      (d : ℂ)⁻¹ • weightedSwap (d := d) p (fun x => q * a x.1) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [choiMatrix_apply_single, LinearMap.comp_apply, resetLine_apply]
  have ht : (Matrix.single k l (1 : ℂ)).trace = if k = l then 1 else 0 := by
    by_cases h : k = l
    · simp [h]
    · simp [trace_single_eq_of_ne, h]
  rw [ht, Matrix.smul_apply, smul_eq_mul]
  congr 1
  change (_ + _ : Mat) j i = _
  simp only [weightedSwap, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, swapMatrix_apply,
    diagonal_apply, Matrix.single_apply, Prod.mk.injEq, Complex.ofReal_mul]
  have hs : (k = j ∧ l = i) ↔ (i = l ∧ k = j) :=
    ⟨fun h => ⟨h.2.symm, h.1⟩, fun h => ⟨h.2, h.1.symm⟩⟩
  simp only [hs]
  by_cases hij : i = j
  · subst j
    simp [ite_mul]
  · simp [hij, Ne.symm hij]

/-- The pairwise inequalities are necessary and sufficient. They
also cover a one-dimensional system, where there are no pairs. -/
theorem isEntanglementBreaking_resetLine_diagonal_iff [NeZero d]
    {a : Fin d → ℝ} {p q : ℝ} (ha : ∀ i, 0 ≤ a i) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    IsEntanglementBreaking (resetLine (diagonal fun i => (a i : ℂ)) p q) ↔
      ∀ i j, i ≠ j → p ^ 2 ≤ (q * a i) * (q * a j) := by
  rw [← isEntanglementBreaking_transpose_comp_iff,
    isEntanglementBreaking_iff_isSeparable_choiMatrix, choiMatrix_transpose_resetLine_diagonal,
    ← isSeparable_weightedSwap_rows_iff hp (fun i => mul_nonneg hq (ha i))]
  constructor
  · intro h
    have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
    simpa only [Complex.ofReal_natCast, smul_smul, mul_inv_cancel₀ hd,
      one_smul] using h.smul (c := (d : ℝ)) (by positivity)
  · intro h
    simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using
      h.smul (c := (d : ℝ)⁻¹) (by positivity)

end Matrix
