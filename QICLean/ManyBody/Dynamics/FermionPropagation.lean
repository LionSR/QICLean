/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.HeisenbergEvolution
public import QICLean.ManyBody.Dynamics.LocalInteraction
public import QICLean.ManyBody.Sites.FermionExpectation
public import QICLean.ManyBody.Sites.GraphBall
import QICLean.ManyBody.Dynamics.GraphLocalization
import QICLean.ManyBody.Dynamics.GraphPropagation

/-!
# Lieb–Robinson bounds for lattice fermions

Fermionic modes `α` sit at the sites `site a` of a graph, any number at each site, and the terms of
the interaction are even operators of the modes at their supports. The even algebras are an
observable net whose field operators are all operators of the modes, and they have localizing
expectations. So the Lieb–Robinson bound and the localization of the dynamics, proved for nets,
hold for lattice fermions. The second operator in the commutator may be odd.

## Main results

* `ManyBody.norm_fermion_heisenberg_commutator_le_graphDistance` — the bound of Hastings and Koma.
* `ManyBody.norm_fermion_heisenberg_sub_expectation_graphNeighborhood_le` — localization onto the
  neighbourhood of the support.

## References

* Hastings and Koma, arXiv:math-ph/0507008, Appendix A, Theorem A.2.
* Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section `sec:setup`, for the setting.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Nat

namespace ManyBody

variable {α V κ : Type*} [Fintype α] [DecidableEq α] [LinearOrder α] [DecidableEq V] [Fintype κ]
  {T : κ → Finset V}

/-- **The Lieb–Robinson bound for lattice fermions.** The terms of the interaction are even. For an
even operator `A` of the modes of `S` and any operator `B` of the modes of `Y`, even or odd,
`‖[τ_t(A), B]‖ ≤ 2 |S| ‖A‖ ‖B‖ e^{-μ n} (e^{2s|t|} - 1)` when `S` and `Y` are disjoint and at graph
distance at least `n`. Hastings and Koma, arXiv:math-ph/0507008, Theorem A.2, for even interactions
of fermions on a finite graph. -/
theorem norm_fermion_heisenberg_commutator_le_graphDistance [Finite V] (site : α → V)
    (G : SimpleGraph V) (Φ : LocalInteraction (siteEvenAlgebra site) T)
    (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (diam : κ → ℕ) (hDiam : ∀ k, ∀ x ∈ T k, ∀ z ∈ T k, G.edist x z ≤ diam k)
    (μ : ℝ) (hμ : 0 ≤ μ) (s : ℝ)
    (hs : ∀ x, ∑ j with x ∈ T j, ((T j).card : ℝ) * ‖Φ.term j‖ * Real.exp (μ * diam j) ≤ s)
    {S Y : Finset V} {A B : Matrix (α → Fin 2) (α → Fin 2) ℂ} (hA : A ∈ siteEvenAlgebra site S)
    (hB : B ∈ siteFermionAlgebra site Y) (hSY : Disjoint S Y) (n : ℕ)
    (hn : ∀ x ∈ S, ∀ y ∈ Y, (n : ℕ∞) ≤ G.edist x y) (t : ℝ) :
    ‖heisenbergEvolution Φ.hamiltonian t A * B - B * heisenbergEvolution Φ.hamiltonian t A‖ ≤
      2 * S.card * ‖A‖ * ‖B‖ * Real.exp (-(μ * n)) * (Real.exp (2 * s * |t|) - 1) :=
  norm_heisenberg_commutator_le_graphDistance_of_disjoint G Φ hHerm diam hDiam μ hμ s hs S hA Y hB
    hSY n hn t

/-- **Localization of the dynamics of lattice fermions.** Under an even interaction of bounded range
on a graph with spheres of polynomial size, the evolution of an even operator of the modes of `S` is
close to its expectation onto the even algebra of the neighbourhood of radius `l` of `S`. -/
theorem norm_fermion_heisenberg_sub_expectation_graphNeighborhood_le [Fintype V] (site : α → V)
    (G : SimpleGraph V) (Φ : LocalInteraction (siteEvenAlgebra site) T)
    (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (R : ℕ) (hDiam : ∀ k, ∀ x ∈ T k, ∀ z ∈ T k, G.edist x z ≤ R)
    (vR : ℕ) (hCard : ∀ k, (T k).card ≤ vR) (b₀ : ℝ)
    (hBudget : ∀ x, ∑ j with x ∈ T j, ‖Φ.term j‖ ≤ b₀) (Kg : ℝ) (kg : ℕ)
    (hGrowth : ∀ x (d : ℕ),
      ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤ Kg * ((d : ℝ) + 1) ^ kg)
    (S : Finset V) {A : Matrix (α → Fin 2) (α → Fin 2) ℂ} (hA : A ∈ siteEvenAlgebra site S)
    (l : ℕ) (t : ℝ) :
    ‖heisenbergEvolution Φ.hamiltonian t A -
        fermionExpectation site (graphNeighborhood G S l)
          (heisenbergEvolution Φ.hamiltonian t A)‖ ≤
      (2 + 4 * |b₀| * Real.exp (2 * R)) * (S.card : ℝ) ^ 2 * ‖A‖ * Kg *
        (2 ^ kg * kg ! * Real.exp (1 / 2) / (1 - Real.exp (-(1 / 2)))) *
        Real.exp ((2 * vR * |b₀| * Real.exp (2 * R) + 1) * |t| - l / 2) :=
  norm_heisenberg_sub_regionExpectation_graphNeighborhood_le G Φ hHerm R hDiam vR hCard b₀ hBudget
    Kg kg hGrowth S hA l t

end ManyBody
