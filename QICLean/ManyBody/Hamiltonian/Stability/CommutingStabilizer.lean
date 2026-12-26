/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Kronecker.PauliString
public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import QICLean.ManyBody.Hamiltonian.Stability.Defs
import QICLean.ManyBody.Hamiltonian.Stability.Commuting
import QICLean.ManyBody.Hamiltonian.Stability.CommutingPauli

/-!
# Stability of stabilizer Hamiltonians

Let `H₀ = ∑ᵢ (1 - Sᵢ) / 2` with commuting Pauli strings `Sᵢ` of bounded diameter, up to phases, and
suppose that the ground space is not zero. Two conditions on the stabilizer group make the spectrum
of `H₀` stable under small quasi-local perturbations:

* **macroscopic distance**: a Pauli string on a ball of radius at most `M` that commutes with all
  generators is, up to a phase, a product of generators;
* **local generation**: a product of generators that is supported on a ball of radius `r ≤ M` is, up
  to a phase, a product of generators supported on the ball of radius `r + w`.

## Main results

* `ManyBody.Interaction.exists_compression_of_stabilizer` — the two conditions imply local
  topological quantum order with error zero.
* `ManyBody.exists_band_stability_of_stabilizer` — stability of the spectrum.

## References

* Bravyi, Hastings and Michalakis, arXiv:1001.0344, Section `subs:stabilizer`, Theorem `thm:main`.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody

namespace Interaction

variable {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι] {T : ι → Finset V}
  {Φ : Interaction (fun _ : V ↦ ZMod 2) T}

/-- **Compressions for a stabilizer code of macroscopic distance.** Let the terms of `Φ` be
projections `(1 - cᵢ X^{xᵢ} Z^{zᵢ}) / 2` whose Pauli strings live on sets of diameter at most `R`.
Suppose that every Pauli string on a ball of radius at most `M` that commutes with all generators is
a product of generators, and that a product of generators on a ball of radius `r ≤ M` is a product
of generators in the ball of radius `r + w`, up to phases. Then the compression of every operator on
a ball of radius `r ≤ M` to the ground space of the ball of radius `r + l`, `l ≥ R + w`, is a
multiple of the identity. Bravyi, Hastings and Michalakis, arXiv:1001.0344, Section
`subs:stabilizer`. -/
theorem exists_compression_of_stabilizer {x z : ι → V → ZMod 2} {c : ι → ℂ}
    (hterm : ∀ i, Φ.term i = (1 / 2 : ℂ) • (1 - c i • pauliString (x i) (z i)))
    (hΦ : ∀ i, IsStarProjection (Φ.term i)) (hT : ∀ i, ∀ v ∉ T i, x i v = 0 ∧ z i v = 0)
    {G : SimpleGraph V} {R w M : ℕ} (hR : ∀ i, ∀ v ∈ T i, ∀ v' ∈ T i, G.edist v v' ≤ R)
    (hdist : ∀ (u : V) (r : ℕ), r ≤ M → ∀ a b : V → ZMod 2,
      (∀ v ∉ graphBall G u r, a v = 0) → (∀ v ∉ graphBall G u r, b v = 0) →
      (∀ i, a ⬝ᵥ z i + b ⬝ᵥ x i = 0) →
      (a, b) ∈ Submodule.span (ZMod 2) (Set.range fun i ↦ (x i, z i)))
    (hgen : ∀ (u : V) (r : ℕ), r ≤ M → ∀ a b : V → ZMod 2,
      (∀ v ∉ graphBall G u r, a v = 0) → (∀ v ∉ graphBall G u r, b v = 0) →
      (a, b) ∈ Submodule.span (ZMod 2) (Set.range fun i ↦ (x i, z i)) →
      (a, b) ∈ Submodule.span (ZMod 2)
        ((fun i ↦ (x i, z i)) '' {i | T i ⊆ graphBall G u (r + w)}))
    (u : V) {r l : ℕ} (hr : r ≤ M) (hl : R + w ≤ l)
    {O : Matrix (V → ZMod 2) (V → ZMod 2) ℂ}
    (hO : O ∈ supportedOperators (fun _ : V ↦ ZMod 2) (graphBall G u r)) :
    ∃ y : ℂ, Φ.regionGroundProjection (graphBall G u (r + l)) * O *
      Φ.regionGroundProjection (graphBall G u (r + l)) =
        y • Φ.regionGroundProjection (graphBall G u (r + l)) := by
  refine exists_compression_eq_smul_of_pauli hterm hΦ (fun a b ha hb hab ↦ ?_) hO
  have hsub : {i | T i ⊆ graphBall G u (r + w)} ⊆ {i | T i ⊆ graphBall G u (r + l)} :=
    fun i (hi : T i ⊆ _) ↦ hi.trans (graphBall_mono G u (by omega))
  refine Submodule.span_mono (Set.image_mono hsub)
    (hgen u r hr a b ha hb (hdist u r hr a b ha hb ?_))
  intro i
  by_cases hi : T i ⊆ graphBall G u (r + l)
  · exact hab i hi
  -- a generator that leaves the larger ball does not meet the smaller one
  have hdis (v : V) (hv : v ∈ graphBall G u r) : v ∉ T i := fun hvT ↦ hi fun y hy ↦ by
    rw [mem_graphBall] at *
    calc G.edist u y ≤ G.edist u v + G.edist v y := G.edist_triangle
      _ ≤ r + R := add_le_add hv (hR i v hvT y hy)
      _ ≤ ((r + l : ℕ) : ℕ∞) := by exact_mod_cast (by omega : r + R ≤ r + l)
  have h0 (d e : V → ZMod 2) (hd : ∀ v ∉ graphBall G u r, d v = 0)
      (he : ∀ v ∉ T i, e v = 0) : d ⬝ᵥ e = 0 := Finset.sum_eq_zero fun v _ ↦ by
    by_cases hv : v ∈ graphBall G u r
    · rw [he v (hdis v hv), mul_zero]
    · rw [hd v hv, zero_mul]
  rw [h0 a _ ha fun v hv ↦ (hT i v hv).2, h0 b _ hb fun v hv ↦ (hT i v hv).1, add_zero]

end Interaction

universe uV uk

/-- **Stability of stabilizer Hamiltonians.** Let `H₀` be the sum of projections
`(1 - cᵢ X^{xᵢ} Z^{zᵢ}) / 2` with commuting Pauli strings of bounded diameter and a common fixed
vector. Suppose that every Pauli string on a ball of radius at most `M` that commutes with all
generators is a product of generators, and that a product of generators on a ball of radius `r ≤ M`
is a product of generators in the ball of radius `r + w`, up to phases. Under every perturbation on
balls with terms of norm at most `J f r`, `J ≤ J₀`, the `i`-th eigenvalue of `H₀` becomes `e + λᵢ`,
up to an error `J c₁ λᵢ + ε M`, where `ε` decays faster than every power, as `f` does, and
`ε M ≤ C e^{-c M^β}` if `f` decays like a stretched exponential with an exponent `α > β`. The states
that come from the ground space are separated by `1 / 2` from the rest of the spectrum. Bravyi,
Hastings and Michalakis, arXiv:1001.0344, Theorem `thm:main` with Section `subs:stabilizer`. The
source works on a lattice, with cubes in place of the balls of a graph of polynomial growth,
exponential decay, `α = 1`, and the exponent `β = 3 / 8`. -/
theorem exists_band_stability_of_stabilizer (R vR w : ℕ) (b₀ Kg : ℝ) (kg : ℕ) {f : ℕ → ℝ}
    (hf : HasRapidDecay f) (hf0 : ∀ r, 0 ≤ f r) {α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hα1 : α ≤ 1) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∃ ε : ℕ → ℝ, HasRapidDecay ε ∧
      (HasStretchedRate f α → HasStretchedRate ε β) ∧ ∃ M₀ : ℕ,
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction (fun _ : V ↦ ZMod 2) T),
        IsUniformlyLocal G Φ R vR b₀ Kg kg → Φ.zeroSpace ≠ ⊥ →
        ∀ (x z : ι → V → ZMod 2) (c : ι → ℂ),
        (∀ i, Φ.term i = (1 / 2 : ℂ) • (1 - c i • pauliString (x i) (z i))) →
        (∀ i, IsStarProjection (Φ.term i)) → (∀ i, ∀ v ∉ T i, x i v = 0 ∧ z i v = 0) →
        (∀ i j, x i ⬝ᵥ z j + z i ⬝ᵥ x j = 0) →
        ∀ M ≥ M₀, (Fintype.card V : ℝ) ≤ Kg * ((M : ℝ) + 1) ^ kg →
        (∀ (u : V) (r : ℕ), r ≤ M → ∀ a b : V → ZMod 2,
          (∀ v ∉ graphBall G u r, a v = 0) → (∀ v ∉ graphBall G u r, b v = 0) →
          (∀ i, a ⬝ᵥ z i + b ⬝ᵥ x i = 0) →
          (a, b) ∈ Submodule.span (ZMod 2) (Set.range fun i ↦ (x i, z i))) →
        (∀ (u : V) (r : ℕ), r ≤ M → ∀ a b : V → ZMod 2,
          (∀ v ∉ graphBall G u r, a v = 0) → (∀ v ∉ graphBall G u r, b v = 0) →
          (a, b) ∈ Submodule.span (ZMod 2) (Set.range fun i ↦ (x i, z i)) →
          (a, b) ∈ Submodule.span (ZMod 2)
            ((fun i ↦ (x i, z i)) '' {i | T i ⊆ graphBall G u (r + w)})) →
        ∀ (N : ℕ) (Ψ : Interaction (fun _ : V ↦ ZMod 2)
          (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))) (J : ℝ),
        0 ≤ J → J ≤ J₀ → (∀ k, (Ψ.term k).IsHermitian) → (∀ k, ‖Ψ.term k‖ ≤ J * f k.2) →
        ∃ (P : Matrix (V → ZMod 2) (V → ZMod 2) ℂ) (e : ℝ), IsStarProjection P ∧
          Commute (Φ.hamiltonian + Ψ.hamiltonian) P ∧
          P.trace = (Φ.regionGroundProjection Finset.univ).trace ∧
          ‖(Φ.hamiltonian + Ψ.hamiltonian - (e : ℂ) • 1) * P‖ ≤ ε M ∧
          ((e + 1 / 2 : ℝ) : ℂ) • (1 - P) ≤ (Φ.hamiltonian + Ψ.hamiltonian) * (1 - P) ∧
          ∀ (h₀ : Φ.hamiltonian.IsHermitian) (h : (Φ.hamiltonian + Ψ.hamiltonian).IsHermitian) i,
            |h.eigenvalues₀ i - (e + h₀.eigenvalues₀ i)| ≤
              J * c₁ * h₀.eigenvalues₀ i + ε M := by
  obtain ⟨J₀, hJ₀, c₁, hc₁, ε, hε, hεr, M₀, h⟩ := exists_band_stability_of_commute.{uV, 0, uk} R vR
    (R + w) b₀ Kg kg hf hf0 hβ hβα hα1
  refine ⟨J₀, hJ₀, c₁, hc₁, ε, hε, hεr, M₀, ?_⟩
  intro V _ _ ι _ T G Φ hloc hne x z c hterm hΦ hT hcomm M hM hcard hdist hgen
  refine h G Φ hloc (fun i ↦ nonneg_iff_posSemidef.mp (hΦ i).nonneg)
    (fun i ↦ (hΦ i).isIdempotentElem.eq.ge) (fun i j ↦ ?_) hne M hM hcard
    fun u r l hr hl _ O hO ↦ Interaction.exists_compression_of_stabilizer hterm hΦ hT hloc.edist_le
      hdist hgen u hr hl hO
  rw [hterm, hterm]
  have h1 : Commute (1 - c i • pauliString (x i) (z i)) (1 - c j • pauliString (x j) (z j)) :=
    (Commute.one_left _).sub_left ((Commute.one_right _).sub_right
      (((commute_pauliString (hcomm i j)).smul_left _).smul_right _))
  exact (h1.smul_left _).smul_right _

end ManyBody
