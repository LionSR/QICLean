/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Hamiltonian.Stability.Defs
public import QICLean.ManyBody.Sites.RegionExpectation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import QICLean.ManyBody.Hamiltonian.FrustrationFree
import QICLean.ManyBody.Hamiltonian.Stability.RegionProjection
import QICLean.Spectral.Projection.KernelProjection

/-!
# The two conditions on topological order of Bravyi, Hastings and Michalakis

For a Hamiltonian of commuting positive semidefinite terms Bravyi, Hastings and Michalakis ask for
two properties of the projection `P` onto its ground space.

* **TQO-1**: every operator `O` on a ball satisfies `P O P = z P` for some scalar `z`.
* **TQO-2**: the reduced matrices on a ball of `P` and of the ground projection `P_B` of a
  slightly larger ball `B` have the same kernel.

Together they imply that every operator on a ball, compressed to the ground space of a slightly
larger ball, is a multiple of the ground projection of that ball. This is local topological quantum
order in the sense of Michalakis and Zwolak, with error zero.

## Main definitions

* `ManyBody.Interaction.HasTQO1`, `ManyBody.Interaction.HasTQO2`.

## Main results

* `ManyBody.Interaction.regionGroundProjection_mul_mul_univ` — `P_B O P = P O P` if every term that
  meets the support of `O` is supported in `B`.
* `ManyBody.Interaction.exists_compression_of_tqo` — the consequence of the two conditions.

## References

* Bravyi, Hastings and Michalakis, arXiv:1001.0344, Section `subs:tqo` and Corollary `corol:tqo3`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody.Interaction

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {T : ι → Finset V}

/-- **Condition TQO-1 up to the scale `M`.** Every operator `O` on a ball of radius `r ≤ M`
satisfies `P O P = z P` for some scalar `z`, where `P` is the projection onto the ground space.
Bravyi, Hastings and Michalakis, arXiv:1001.0344, Section `subs:tqo`, with the balls of a graph in
place of squares. -/
def HasTQO1 (Φ : Interaction X T) (G : SimpleGraph V) (M : ℕ) : Prop :=
  ∀ (u : V) (r : ℕ), r ≤ M → ∀ O ∈ supportedOperators X (graphBall G u r),
    ∃ z : ℂ, Φ.regionGroundProjection Finset.univ * O * Φ.regionGroundProjection Finset.univ =
      z • Φ.regionGroundProjection Finset.univ

/-- **Condition TQO-2 up to the scale `M`.** For every ball `A` of radius `r ≤ M` the reduced
matrices on `A` of the global ground projection and of the ground projection of the ball of radius
`r + w` with the same centre have the same kernel. The reduced matrices are represented by their
normalized extensions `ρ_A ⊗ 1 / Tr 1`, whose kernels coincide exactly when those of `ρ_A` do.
Bravyi, Hastings and Michalakis, arXiv:1001.0344, Section `subs:tqo`, where the larger square is
that of the nearest neighbours, `w = 1`. -/
def HasTQO2 (Φ : Interaction X T) (G : SimpleGraph V) (w M : ℕ) : Prop :=
  ∀ (u : V) (r : ℕ), r ≤ M →
    LinearMap.ker (regionExpectation (graphBall G u r)
        (Φ.regionGroundProjection Finset.univ)).mulVecLin =
      LinearMap.ker (regionExpectation (graphBall G u r)
        (Φ.regionGroundProjection (graphBall G u (r + w)))).mulVecLin

variable {Φ : Interaction X T}

/-- If the terms commute, they commute with the ground projections of all regions. -/
theorem commute_term_regionGroundProjection (hc : ∀ i j, Commute (Φ.term i) (Φ.term j)) (i : ι)
    (B : Finset V) : Commute (Φ.term i) (Φ.regionGroundProjection B) := by
  have h : Commute (Φ.partialHamiltonian {i | T i ⊆ B}) (Φ.term i) :=
    Finset.sum_induction _ (fun M ↦ Commute M (Φ.term i)) (fun _ _ ↦ Commute.add_left)
      (Commute.zero_left _) fun j _ ↦ hc j i
  exact (Commute.cfc_real h _).symm

/-- Let the terms commute and let every term that meets the region `A` be supported in the region
`B`. Then `P_B O P = P O P` for every operator `O` on `A`, where `P` is the projection onto the
ground space: the terms outside `A` commute with `O`, so `P_B` already projects `O P v` onto the
ground space. -/
theorem regionGroundProjection_mul_mul_univ (hΦ : ∀ i, (Φ.term i).PosSemidef)
    (hc : ∀ i j, Commute (Φ.term i) (Φ.term j)) {A B : Finset V}
    (hAB : ∀ i, T i ⊆ B ∨ Disjoint (T i) A) {O : Matrix (Config X) (Config X) ℂ}
    (hO : O ∈ supportedOperators X A) :
    Φ.regionGroundProjection B * O * Φ.regionGroundProjection Finset.univ =
      Φ.regionGroundProjection Finset.univ * O * Φ.regionGroundProjection Finset.univ := by
  have h0 (C : Finset V) (i : ι) (hi : T i ⊆ C) : Φ.term i * Φ.regionGroundProjection C = 0 := by
    refine Matrix.ext_of_mulVec_single fun j ↦ ?_
    rw [← mulVec_mulVec, zero_mulVec]
    refine (regionGroundProjection_mulVec_eq_self_iff hΦ).mp ?_ i hi
    rw [mulVec_mulVec, (Φ.isStarProjection_regionGroundProjection C).isIdempotentElem.eq]
  have hfix (M : Matrix (Config X) (Config X) ℂ) (hM : ∀ i, Φ.term i * M = 0) :
      Φ.regionGroundProjection Finset.univ * M = M := by
    rw [regionGroundProjection_univ, kernelProjection_mul_eq_self_iff
      (Interaction.posSemidef_hamiltonian hΦ).isHermitian, LocalInteraction.hamiltonian,
      Finset.sum_mul]
    exact Finset.sum_eq_zero fun i _ ↦ hM i
  have h1 := hfix (Φ.regionGroundProjection B * O * Φ.regionGroundProjection Finset.univ)
    fun i ↦ by
      obtain hi | hi := hAB i
      · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h0 B i hi, Matrix.zero_mul, Matrix.zero_mul]
      · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (commute_term_regionGroundProjection hc i B).eq,
          Matrix.mul_assoc _ (Φ.term i),
          (commute_of_mem_supportedOperators_of_disjoint (Φ.mem i) hO hi).eq, Matrix.mul_assoc,
          Matrix.mul_assoc, h0 _ i (Finset.subset_univ _), Matrix.mul_zero, Matrix.mul_zero]
  rw [← h1, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    regionGroundProjection_mul_of_superset hΦ (Finset.subset_univ B)]

omit [Fintype ι] in
/-- If the kernel of the reduced matrix of `P` on `A` is contained in that of `Q`, every operator on
`A` that annihilates `P` annihilates `Q`. Bravyi, Hastings and Michalakis, arXiv:1001.0344,
Corollary `corol:tqo3`. -/
theorem mul_eq_zero_of_ker_regionExpectation_le {A : Finset V}
    {P Q O : Matrix (Config X) (Config X) ℂ} (hP : P.IsHermitian) (hQ : IsStarProjection Q)
    (h : LinearMap.ker (regionExpectation A P).mulVecLin ≤
      LinearMap.ker (regionExpectation A Q).mulVecLin)
    (hO : O ∈ supportedOperators X A) (hOP : O * P = 0) : O * Q = 0 := by
  have hO' : Oᴴ ∈ supportedOperators X A := star_mem hO
  have h1 : regionExpectation A P * Oᴴ = 0 := by
    have h2 := regionExpectation_mul_mul (A := P) (one_mem (supportedOperators X A)) hO'
    rw [Matrix.one_mul, Matrix.one_mul, show P * Oᴴ = 0 by
      rw [← hP.eq, ← conjTranspose_mul, hOP, conjTranspose_zero], regionExpectation_zero] at h2
    exact h2.symm
  have h2 : regionExpectation A Q * Oᴴ = 0 := by
    refine Matrix.ext_of_mulVec_single fun j ↦ ?_
    rw [← mulVec_mulVec, zero_mulVec]
    refine h (?_ : regionExpectation A P *ᵥ _ = 0)
    rw [mulVec_mulVec, h1, zero_mulVec]
  have h3 : (O * Q * (O * Q)ᴴ).trace = 0 := by
    rw [conjTranspose_mul, show Qᴴ = Q from hQ.isSelfAdjoint.star_eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc Q, hQ.isIdempotentElem.eq, ← Matrix.mul_assoc,
      ← trace_regionExpectation (D := A), regionExpectation_mul_mul hO hO', Matrix.mul_assoc, h2,
      Matrix.mul_zero, trace_zero]
  exact trace_mul_conjTranspose_self_eq_zero_iff.mp h3

/-- **TQO-1 and TQO-2 imply that compressions to local ground spaces are scalar.** Let the terms be
commuting and positive semidefinite, with supports of diameter at most `R`. If TQO-1 holds up to the
scale `M` and TQO-2 up to the scale `M + R` with the width `w`, then for every operator `O` on a
ball of radius `r ≤ M` and every `l ≥ R + w`, `P_B O P_B` is a multiple of the ground projection
`P_B` of the ball `B` of radius `r + l`. -/
theorem exists_compression_of_tqo (hΦ : ∀ i, (Φ.term i).PosSemidef)
    (hc : ∀ i j, Commute (Φ.term i) (Φ.term j)) {G : SimpleGraph V} {R w M : ℕ}
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ R) (h1 : Φ.HasTQO1 G M)
    (h2 : Φ.HasTQO2 G w (M + R)) (u : V) {r l : ℕ} (hr : r ≤ M) (hl : R + w ≤ l)
    {O : Matrix (Config X) (Config X) ℂ} (hO : O ∈ supportedOperators X (graphBall G u r)) :
    ∃ z : ℂ, Φ.regionGroundProjection (graphBall G u (r + l)) * O *
      Φ.regionGroundProjection (graphBall G u (r + l)) =
        z • Φ.regionGroundProjection (graphBall G u (r + l)) := by
  obtain ⟨z, hz⟩ := h1 u r hr O hO
  set B := graphBall G u (r + R) with hB
  set C := graphBall G u (r + l) with hC
  have hBC : graphBall G u (r + R + w) ⊆ C := graphBall_mono G u (by omega)
  have hAB (i : ι) : T i ⊆ B ∨ Disjoint (T i) (graphBall G u r) := by
    rw [or_iff_not_imp_right, Finset.not_disjoint_iff]
    rintro ⟨x, hxT, hx⟩ y hy
    rw [hB, mem_graphBall] at *
    calc G.edist u y ≤ G.edist u x + G.edist x y := G.edist_triangle
      _ ≤ r + R := add_le_add hx (hR i x hxT y hy)
      _ = ((r + R : ℕ) : ℕ∞) := by push_cast; rfl
  -- the operator `P_B O P_B - z P_B` on `B` annihilates the ground space
  have h3 : (Φ.regionGroundProjection B * O * Φ.regionGroundProjection B -
      z • Φ.regionGroundProjection B) * Φ.regionGroundProjection Finset.univ = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc _ (Φ.regionGroundProjection B), Matrix.smul_mul,
      regionGroundProjection_mul_of_subset hΦ (Finset.subset_univ B),
      regionGroundProjection_mul_mul_univ hΦ hc hAB hO, hz, sub_self]
  have hPB := Φ.regionGroundProjection_mem_supportedOperators B
  have hOB : O ∈ supportedOperators X B :=
    supportedOperators_mono (graphBall_mono G u (Nat.le_add_right r R)) hO
  have h4 := mul_eq_zero_of_ker_regionExpectation_le
    (Φ.isStarProjection_regionGroundProjection _).isSelfAdjoint.star_eq
    (Φ.isStarProjection_regionGroundProjection _) (h2 u (r + R) (by omega)).le
    (sub_mem (mul_mem (mul_mem hPB hOB) hPB) (Subalgebra.smul_mem _ hPB z)) h3
  have hBC' : B ⊆ C := (graphBall_mono G u (Nat.le_add_right _ w)).trans hBC
  refine ⟨z, ?_⟩
  have h5 := congrArg (fun K ↦ Φ.regionGroundProjection C * (K * Φ.regionGroundProjection C)) h4
  beta_reduce at h5
  rw [Matrix.mul_assoc _ (Φ.regionGroundProjection _), regionGroundProjection_mul_of_subset hΦ hBC,
    Matrix.zero_mul, Matrix.mul_zero, Matrix.sub_mul,
    Matrix.mul_assoc _ (Φ.regionGroundProjection B),
    regionGroundProjection_mul_of_subset hΦ hBC', Matrix.smul_mul,
    regionGroundProjection_mul_of_subset hΦ hBC', Matrix.mul_sub, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, regionGroundProjection_mul_of_superset hΦ hBC', Matrix.mul_smul,
    (Φ.isStarProjection_regionGroundProjection C).isIdempotentElem.eq] at h5
  exact sub_eq_zero.mp h5

end ManyBody.Interaction
