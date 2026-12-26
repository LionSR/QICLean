/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.TraceInequality.FalkBruch
public import QICLean.ManyBody.Entropy.GibbsMarkov.Defs
public import QICLean.ManyBody.ReflectionPositivity.GaussianDomination

/-!
# Correlation functions of quantum spin systems

The two-point functions `⟨Sⁱₓ Sⁱᵧ⟩` in the Gibbs state of a spin Hamiltonian, the Duhamel two-point
function of the third spin component, and their invariance under the symmetries of the couplings.

## Main definitions

* `ManyBody.spinCorrelation`, `ManyBody.duhamelCorrelation`.

## References

* J. E. Björnberg and D. Ueltschi, *Reflection positivity and infrared bounds for quantum spin
  systems*, arXiv:2204.12896, equation `def Duhamel corr`.
-/

@[expose] public section

open Matrix

namespace ManyBody

section General

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The correlation `⟨Sⁱₓ Sⁱᵧ⟩` in the Gibbs state at inverse temperature `β`. -/
noncomputable def spinCorrelation (n : ℕ) (β : ℝ) (J : Fin 3 → V → V → ℝ) (h : V → ℝ) (i : Fin 3)
    (x y : V) : ℝ :=
  (GlobalMarkov.gibbsState β (spinHamiltonian n J h) * (spinOp n i x * spinOp n i y)).trace.re

/-- The Duhamel two-point function `(S³ₓ, S³ᵧ)` (arXiv:2204.12896, equations `def Duhamel corr`
and `def Duh inner`). -/
noncomputable def duhamelCorrelation (n : ℕ) (β : ℝ) (J : Fin 3 → V → V → ℝ) (h : V → ℝ)
    (x y : V) : ℝ :=
  (partitionFunction n β J h)⁻¹ *
    (duhamelForm (β • spinHamiltonian n J h) (spinOp n 2 x) (spinOp n 2 y)).re

theorem partitionFunction_mul_spinCorrelation (n : ℕ) (β : ℝ) {J : Fin 3 → V → V → ℝ}
    (hJ : ∀ i x y, J i x y = J i y x) (h : V → ℝ) (i : Fin 3) (x y : V) :
    partitionFunction n β J h * spinCorrelation n β J h i x y =
      (spinOp n i x * spinOp n i y *
        NormedSpace.exp (-(β • spinHamiltonian n J h))).trace.re := by
  have hZ := (partitionFunction_pos n β hJ h).ne'
  rw [spinCorrelation, GlobalMarkov.gibbsState, Matrix.smul_mul, trace_smul, Complex.smul_re,
    smul_eq_mul, ← mul_assoc]
  change partitionFunction n β J h * (partitionFunction n β J h)⁻¹ * _ = _
  rw [mul_inv_cancel₀ hZ, one_mul, trace_mul_comm, neg_smul]

theorem partitionFunction_mul_duhamelCorrelation (n : ℕ) (β : ℝ) {J : Fin 3 → V → V → ℝ}
    (hJ : ∀ i x y, J i x y = J i y x) (h : V → ℝ) (x y : V) :
    partitionFunction n β J h * duhamelCorrelation n β J h x y =
      (duhamelForm (β • spinHamiltonian n J h) (spinOp n 2 x) (spinOp n 2 y)).re := by
  rw [duhamelCorrelation, mul_inv_cancel_left₀ (partitionFunction_pos n β hJ h).ne']

theorem spinCorrelation_comm (n : ℕ) (β : ℝ) (J : Fin 3 → V → V → ℝ) (h : V → ℝ) (i : Fin 3)
    (x y : V) : spinCorrelation n β J h i x y = spinCorrelation n β J h i y x := by
  by_cases hxy : x = y
  · rw [hxy]
  · rw [spinCorrelation, (commute_spinOp n i i hxy).eq, spinCorrelation]

/-- The relabelling of the configurations by a permutation of the sites. -/
private abbrev relabel (n : ℕ) (e : V ≃ V) : (V → Fin (n + 1)) ≃ (V → Fin (n + 1)) :=
  Equiv.arrowCongr e (Equiv.refl _)

private theorem spinOp_submatrix (n : ℕ) (e : V ≃ V) (i : Fin 3) (x : V) :
    (spinOp n i (e x)).submatrix (relabel n e) (relabel n e) = spinOp n i x :=
  onSite_submatrix_arrowCongr e x _

private theorem spinHamiltonian_submatrix (n : ℕ) {J : Fin 3 → V → V → ℝ} {h : V → ℝ} {e : V ≃ V}
    (hJ : ∀ i x y, J i (e x) (e y) = J i x y) (hh : ∀ x, h (e x) = h x) :
    (spinHamiltonian n J h).submatrix (relabel n e) (relabel n e) = spinHamiltonian n J h := by
  let φ := reindexAlgEquiv ℂ ℂ (relabel n e).symm
  have hs : ∀ i x, φ (spinOp n i (e x)) = spinOp n i x := spinOp_submatrix n e
  change φ (spinHamiltonian n J h) = _
  rw [spinHamiltonian_eq, map_sub, map_neg, map_sum]
  simp only [map_sum, map_smul, map_mul]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [hs, hs, hJ]
  · rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hs, hh]

/-- The correlations are invariant under the symmetries of the couplings and of the field. -/
theorem spinCorrelation_equiv (n : ℕ) (β : ℝ) {J : Fin 3 → V → V → ℝ} {h : V → ℝ} (e : V ≃ V)
    (hJ : ∀ i x y, J i (e x) (e y) = J i x y) (hh : ∀ x, h (e x) = h x) (i : Fin 3) (x y : V) :
    spinCorrelation n β J h i (e x) (e y) = spinCorrelation n β J h i x y := by
  have hH := spinHamiltonian_submatrix n hJ hh
  have hG : (GlobalMarkov.gibbsState β (spinHamiltonian n J h)).submatrix (relabel n e)
      (relabel n e) = GlobalMarkov.gibbsState β (spinHamiltonian n J h) := by
    have h1 : (NormedSpace.exp (-β • spinHamiltonian n J h)).submatrix (relabel n e)
        (relabel n e) = NormedSpace.exp (-β • spinHamiltonian n J h) := by
      rw [← exp_submatrix_equiv]
      change NormedSpace.exp (-β • (spinHamiltonian n J h).submatrix _ _) = _
      rw [hH]
    simp only [GlobalMarkov.gibbsState, submatrix_smul, Pi.smul_apply, h1]
  rw [spinCorrelation, ← trace_submatrix_equiv (relabel n e), ← submatrix_mul_equiv _ _ _
    (relabel n e), ← submatrix_mul_equiv _ _ _ (relabel n e), hG, spinOp_submatrix,
    spinOp_submatrix, spinCorrelation]

/-- The Duhamel correlations are invariant under the symmetries of the couplings and of the
field. -/
theorem duhamelCorrelation_equiv (n : ℕ) (β : ℝ) {J : Fin 3 → V → V → ℝ} {h : V → ℝ} (e : V ≃ V)
    (hJ : ∀ i x y, J i (e x) (e y) = J i x y) (hh : ∀ x, h (e x) = h x) (x y : V) :
    duhamelCorrelation n β J h (e x) (e y) = duhamelCorrelation n β J h x y := by
  rw [duhamelCorrelation, ← duhamelForm_submatrix_equiv (relabel n e), spinOp_submatrix,
    spinOp_submatrix]
  change _ * (duhamelForm (β • (spinHamiltonian n J h).submatrix _ _) _ _).re = _
  rw [spinHamiltonian_submatrix n hJ hh, duhamelCorrelation]

end General

section TorusModel

variable {d ℓ : ℕ} [NeZero ℓ]

/-- On the torus the correlations depend only on the difference of the sites. -/
theorem spinCorrelation_eq_zero_left (n : ℕ) (β : ℝ) (J : Fin 3 → Torus d ℓ → ℝ) (i : Fin 3)
    (x y : Torus d ℓ) : spinCorrelation n β (fun i x y ↦ J i (x - y)) 0 i x y =
      spinCorrelation n β (fun i x y ↦ J i (x - y)) 0 i 0 (x - y) := by
  have h := spinCorrelation_equiv n β (J := fun i x y ↦ J i (x - y)) (h := 0) (Equiv.addRight y)
    (fun i x y ↦ by simp) (fun _ ↦ rfl) i (x - y) 0
  rw [spinCorrelation_comm _ _ _ _ _ 0, ← h]
  simp

/-- On the torus the correlations are even functions of the difference of the sites. -/
theorem spinCorrelation_zero_neg (n : ℕ) (β : ℝ) (J : Fin 3 → Torus d ℓ → ℝ) (i : Fin 3)
    (x : Torus d ℓ) : spinCorrelation n β (fun i x y ↦ J i (x - y)) 0 i 0 (-x) =
      spinCorrelation n β (fun i x y ↦ J i (x - y)) 0 i 0 x := by
  rw [spinCorrelation_comm _ _ _ _ _ 0 x, spinCorrelation_comm _ _ _ _ _ 0 (-x),
    spinCorrelation_eq_zero_left _ _ _ _ x, spinCorrelation_comm _ _ _ _ _ (-x),
    spinCorrelation_eq_zero_left _ _ _ _ 0 (-x), sub_neg_eq_add, zero_add, sub_zero]

/-- On the torus the Duhamel correlations depend only on the difference of the sites. -/
theorem duhamelCorrelation_eq_zero_left (n : ℕ) (β : ℝ) (J : Fin 3 → Torus d ℓ → ℝ)
    (x y : Torus d ℓ) : duhamelCorrelation n β (fun i x y ↦ J i (x - y)) 0 x y =
      duhamelCorrelation n β (fun i x y ↦ J i (x - y)) 0 0 (y - x) := by
  have h := duhamelCorrelation_equiv n β (J := fun i x y ↦ J i (x - y)) (h := 0)
    (Equiv.addRight x) (fun i x y ↦ by simp) (fun _ ↦ rfl) 0 (y - x)
  rw [← h]
  simp

end TorusModel

end ManyBody
