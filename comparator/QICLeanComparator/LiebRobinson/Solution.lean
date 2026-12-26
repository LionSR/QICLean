/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.GraphPropagation
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# The Lieb–Robinson bound: proof

A quantum system has a finite set `V` of sites, with a finite basis type `X v` at the site `v`, and
its operators are matrices indexed by the configurations `∀ v, X v`. The sites carry a graph `G`
with its path distance. The Hamiltonian is a finite sum of Hermitian terms `h k`, supported on
regions `T k` of `G`-diameter at most `diam k`. If `μ ≥ 0` and, at every site `x`,
`∑_{k : x ∈ T k} |T k| ‖h k‖ exp (μ * diam k) ≤ s`, then for observables `A` on `S` and `B` on `Y`,
with `S` and `Y` disjoint and at distance at least `n`,

`‖[exp (itH) A exp (-itH), B]‖ ≤ 2 |S| ‖A‖ ‖B‖ exp (-μ n) (exp (2 s |t|) - 1)`.

The bound does not depend on the number of sites or on the local dimensions.

Reference: Hastings and Koma, *Spectral gap and exponential decay of correlations*,
arXiv:math-ph/0507008, Appendix A, Theorem A.2, here for a finite graph; the original bound is due
to Lieb and Robinson, Commun. Math. Phys. 28 (1972), 251–257.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LiebRobinson

variable {V : Type*} {X : V → Type*}

/-- An operator is supported on the region `D` when it acts as the identity on the other sites: its
entry between two configurations vanishes if they differ outside `D`, and otherwise depends only
on their restrictions to `D`. -/
def IsSupportedOn (A : Matrix (∀ v, X v) (∀ v, X v) ℂ) (D : Finset V) : Prop :=
  (∀ σ τ, (∃ v ∉ D, σ v ≠ τ v) → A σ τ = 0) ∧
    ∀ σ τ σ' τ', (∀ v ∈ D, σ v = σ' v) → (∀ v ∈ D, τ v = τ' v) →
      (∀ v ∉ D, σ v = τ v) → (∀ v ∉ D, σ' v = τ' v) → A σ τ = A σ' τ'

/-- The observable `A` at time `t` in the Heisenberg picture, `exp (itH) A exp (-itH)`. -/
noncomputable def evolve {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (t : ℝ)
    (A : Matrix n n ℂ) : Matrix n n ℂ :=
  NormedSpace.exp ((t * Complex.I) • H) * A * NormedSpace.exp ((-t * Complex.I) • H)

/-- **The Lieb–Robinson bound** in the form of Hastings and Koma. The norm is the operator norm. -/
theorem norm_commutator_evolve_le [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] {κ : Type*} [Fintype κ] (G : SimpleGraph V) (T : κ → Finset V)
    (h : κ → Matrix (∀ v, X v) (∀ v, X v) ℂ) (hSupp : ∀ k, IsSupportedOn (h k) (T k))
    (hHerm : ∀ k, (h k).IsHermitian) (diam : κ → ℕ)
    (hDiam : ∀ k, ∀ x ∈ T k, ∀ y ∈ T k, G.edist x y ≤ diam k) (μ : ℝ) (hμ : 0 ≤ μ) (s : ℝ)
    (hs : ∀ x, ∑ k with x ∈ T k, (T k).card * ‖h k‖ * Real.exp (μ * diam k) ≤ s)
    (S Y : Finset V) (hSY : Disjoint S Y) (n : ℕ)
    (hn : ∀ x ∈ S, ∀ y ∈ Y, (n : ℕ∞) ≤ G.edist x y)
    (A B : Matrix (∀ v, X v) (∀ v, X v) ℂ) (hA : IsSupportedOn A S) (hB : IsSupportedOn B Y)
    (t : ℝ) :
    ‖evolve (∑ k, h k) t A * B - B * evolve (∑ k, h k) t A‖ ≤
      2 * S.card * ‖A‖ * ‖B‖ * Real.exp (-(μ * n)) * (Real.exp (2 * s * |t|) - 1) := by
  let Φ : ManyBody.Interaction X T := ⟨h, hSupp⟩
  have hev : evolve (∑ k, h k) t A = ManyBody.heisenbergEvolution Φ.hamiltonian t A := by
    rw [ManyBody.heisenbergEvolution_def, evolve, ManyBody.LocalInteraction.hamiltonian,
      ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, Complex.ofReal_neg]
  rw [hev]
  exact ManyBody.norm_heisenberg_commutator_le_graphDistance_of_disjoint G Φ hHerm diam hDiam μ hμ
    s hs S hA Y hB hSY n hn t

end LiebRobinson
