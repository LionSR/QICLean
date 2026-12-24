/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Spin.SpinMatrix
public import QICLean.ManyBody.Dynamics.Interaction
public import QICLean.ManyBody.ReflectionPositivity.OnSite

/-!
# Quantum spin Hamiltonians

On a finite set `V` of sites with spin `S = n / 2` at every site, the Hamiltonian
`H = -∑ᵢ ∑_{x,y} Jⁱ(x,y) Sⁱₓ Sⁱᵧ - ∑ₓ hₓ S³ₓ`
with couplings `Jⁱ` for the three spin directions and a magnetic field `h` in the third one, as
the Hamiltonian of an interaction.

## Main definitions

* `ManyBody.spinOp`: the spin operator `Sⁱₓ`.
* `ManyBody.spinInteraction`, `ManyBody.spinHamiltonian`.

## References

* J. E. Björnberg and D. Ueltschi, *Reflection positivity and infrared bounds for quantum spin
  systems*, arXiv:2204.12896, equations `spin relations` and `def ham qu`.
-/

@[expose] public section

open Matrix

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The spin operator `Sⁱₓ` at the site `x`, for the spin `S = n / 2` and the direction
`i = 0, 1, 2`. -/
noncomputable def spinOp (n : ℕ) (i : Fin 3) (x : V) :
    Matrix (V → Fin (n + 1)) (V → Fin (n + 1)) ℂ :=
  onSite (X := fun _ ↦ Fin (n + 1)) x (spinMatrix n i)

theorem isHermitian_spinOp (n : ℕ) (i : Fin 3) (x : V) : (spinOp n i x).IsHermitian := by
  rw [IsHermitian, ← star_eq_conjTranspose, spinOp, ← map_star, star_eq_conjTranspose,
    (isHermitian_spinMatrix n i).eq]

/-- Spin operators at different sites commute. -/
theorem commute_spinOp (n : ℕ) (i j : Fin 3) {x y : V} (h : x ≠ y) :
    Commute (spinOp n i x) (spinOp n j y) :=
  commute_onSite h _ _

/-- The interaction with the terms `-∑ᵢ Jⁱ(x,y) Sⁱₓ Sⁱᵧ` for every ordered pair of sites and
`-hₓ S³ₓ` for every site. -/
noncomputable def spinInteraction (n : ℕ) (J : Fin 3 → V → V → ℝ) (h : V → ℝ) :
    Interaction (fun _ : V ↦ Fin (n + 1))
      (Sum.elim (fun p : V × V ↦ ({p.1, p.2} : Finset V)) fun x : V ↦ {x}) where
  term := Sum.elim (fun p ↦ -∑ i, (J i p.1 p.2 : ℂ) • (spinOp n i p.1 * spinOp n i p.2))
    fun x ↦ -((h x : ℂ) • spinOp n 2 x)
  mem
    | .inl p => neg_mem (sum_mem fun i _ ↦ SMulMemClass.smul_mem _ (mul_mem
        (supportedOperators_mono (by simp) (onSite_mem_supportedOperators p.1 _))
        (supportedOperators_mono (by simp) (onSite_mem_supportedOperators p.2 _))))
    | .inr x => neg_mem (SMulMemClass.smul_mem _ (onSite_mem_supportedOperators x _))

/-- The Hamiltonian `H = -∑ᵢ ∑_{x,y} Jⁱ(x,y) Sⁱₓ Sⁱᵧ - ∑ₓ hₓ S³ₓ` of spins `S = n / 2`
(arXiv:2204.12896, equation `def ham qu`, for couplings that need not be translation invariant
and a field that may depend on the site). -/
noncomputable def spinHamiltonian (n : ℕ) (J : Fin 3 → V → V → ℝ) (h : V → ℝ) :
    Matrix (V → Fin (n + 1)) (V → Fin (n + 1)) ℂ :=
  (spinInteraction n J h).hamiltonian

theorem spinHamiltonian_eq (n : ℕ) (J : Fin 3 → V → V → ℝ) (h : V → ℝ) :
    spinHamiltonian n J h =
      -∑ i, ∑ x, ∑ y, (J i x y : ℂ) • (spinOp n i x * spinOp n i y) -
        ∑ x, (h x : ℂ) • spinOp n 2 x := by
  rw [spinHamiltonian, LocalInteraction.hamiltonian, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [spinInteraction, Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib, sub_eq_add_neg]
  congr 2
  rw [Finset.sum_comm (s := Finset.univ (α := Fin 3))]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm

/-- With symmetric couplings the Hamiltonian is Hermitian. -/
theorem isHermitian_spinHamiltonian (n : ℕ) {J : Fin 3 → V → V → ℝ}
    (hJ : ∀ i x y, J i x y = J i y x) (h : V → ℝ) : (spinHamiltonian n J h).IsHermitian := by
  rw [spinHamiltonian_eq, IsHermitian]
  simp only [conjTranspose_sub, conjTranspose_neg, conjTranspose_sum, conjTranspose_smul,
    conjTranspose_mul, (isHermitian_spinOp n _ _).eq, Complex.star_def, Complex.conj_ofReal]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [hJ i x y]

end ManyBody
