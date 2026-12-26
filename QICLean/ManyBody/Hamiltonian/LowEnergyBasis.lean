/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.LowEnergy.Basis.SpectralSplit
public import QICLean.Spectral.LowEnergy.Basis.Recursive
public import QICLean.ManyBody.Hamiltonian.LowEnergyCommutatorSum
import QICLean.ManyBody.Dynamics.GraphGrowth

/-!
# A ground-space basis with summable off-diagonal parts

Hastings, arXiv:cond-mat/0508554v3, `proj3new.tex`, eq. `oibu` and lines 1678–1708, chooses a
basis of the ground space in which the compressions of the filtered terms have summable
off-diagonal parts. The recursive basis of `Spectral/LowEnergy/Basis/Recursive`, applied to the
ground-space compressions with the decay kernel of the low-energy commutators, bounds the sum
uniformly in the system size.

* `groundSpaceCompression`: the compression of a matrix to the ground space, as
  `subspaceCompression`.
* `norm_groundSpaceCompression_commutator_le_graphDecayKernel`: eq. `blecm` for the
  ground-space compressions of two terms, in the form of the graph decay kernel.
* `exists_groundSpaceBasis_sum_norm_offDiagonalPartFamily_le_of_commutator_le`: the basis for
  operators whose compressions satisfy such a commutator bound.
* `exists_groundSpaceBasis_sum_norm_offDiagonalPartFamily_le_uniform`: the basis for the filtered
  terms of a gapped Hamiltonian.

Moved from TNLean (`e113e005`): the Hamiltonian parts of
`TNLean/Lattice/LowEnergyBasisConstruction.lean` and `LowEnergyBasisUniformGeneral.lean`.
Changes as in `LowEnergyCommutator`.
-/

@[expose] public section

noncomputable section

open LowEnergyBasis
open scoped InnerProductSpace

namespace ManyBody


noncomputable local instance {ν : Type*} [Fintype ν] [DecidableEq ν]
    (H : Matrix ν ν ℂ) (E₀ : ℝ) :
    InnerProductSpace ℂ (groundSpace H E₀) :=
  (groundSpace H E₀).innerProductSpace

section GroundSpace

open GaussianFilter Matrix
open scoped Matrix.Norms.L2Operator

variable {ν : Type*} [Fintype ν] [DecidableEq ν]

local instance (H : Matrix ν ν ℂ) (E₀ : ℝ) : CompleteSpace (groundSpace H E₀) :=
  FiniteDimensional.completeSpace ℂ (groundSpace H E₀)

/-- The compression `P W P` of `W` to the ground eigenspace, acting on that eigenspace.
Hastings, arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 1678–1708. -/
noncomputable abbrev groundSpaceCompression (H : Matrix ν ν ℂ) (E₀ : ℝ) (W : Matrix ν ν ℂ) :
    groundSpace H E₀ →L[ℂ] groundSpace H E₀ :=
  subspaceCompression (groundSpace H E₀) (toEuclideanCLM (n := ν) (𝕜 := ℂ) W)

@[simp]
theorem coe_groundSpaceCompression_apply (H : Matrix ν ν ℂ) (E₀ : ℝ) (W : Matrix ν ν ℂ)
    (x : groundSpace H E₀) :
    (groundSpaceCompression H E₀ W x : EuclideanSpace ℂ ν) = groundCompression H E₀ W x := by
  simp [coe_subspaceCompression_apply, groundCompression, mul_apply_eq_comp,
    (groundSpace H E₀).starProjection_eq_self_iff.mpr x.property]

end GroundSpace

section Graph

open GaussianFilter Matrix
open scoped Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {κ : Type*} [Fintype κ]

/-- Eq. `blecm` for the ground-space compressions `B_i = P h_i P` of two terms, written with
the graph decay kernel of rate `γ = commutatorRate R vR b₀ ΔE`:
`‖[B_i, B_j]‖ ≤ C ‖h_i‖ ‖h_j‖ k_γ(a_i, a_j)` with
`C = commutatorConst R vR b₀ |K_g| k_g · exp (γ (2R + 1))`.
Hastings, arXiv:cond-mat/0508554v3, `proj3new.tex`, eq. `blecm` and lines 1689–1708. -/
theorem norm_groundSpaceCompression_commutator_le_graphDecayKernel
    (G : SimpleGraph V) {T : κ → Finset V} (a : κ → V) (ha : ∀ k, a k ∈ T k)
    (Φ : Interaction X T) (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (R : ℕ) (hDiam : ∀ k, ∀ x ∈ T k, ∀ z ∈ T k, G.edist x z ≤ R)
    (vR : ℕ) (hCard : ∀ k, (T k).card ≤ vR) (b₀ : ℝ)
    (hBudget : ∀ x, ∑ j ∈ Finset.univ.filter (fun j => x ∈ T j), ‖Φ.term j‖ ≤ b₀)
    (Kg : ℝ) (kg : ℕ) (hGrowth : ∀ x (r : ℕ),
      ((Finset.univ.filter fun y => G.edist x y = r).card : ℝ) ≤ Kg * ((r : ℝ) + 1) ^ kg)
    {ΔE : ℝ} (hΔE : 0 < ΔE) {E₀ : ℝ} (hgap : IsGapped Φ.hamiltonian E₀ ΔE) (i j : κ) :
    ‖groundSpaceCompression Φ.hamiltonian E₀ (Φ.term i) *
        groundSpaceCompression Φ.hamiltonian E₀ (Φ.term j) -
      groundSpaceCompression Φ.hamiltonian E₀ (Φ.term j) *
        groundSpaceCompression Φ.hamiltonian E₀ (Φ.term i)‖ ≤
      commutatorConst R vR b₀ |Kg| kg *
          Real.exp (commutatorRate R vR b₀ ΔE * (2 * R + 1)) * ‖Φ.term i‖ * ‖Φ.term j‖ *
        graphDecayKernel G (commutatorRate R vR b₀ ΔE) (a i) (a j) :=
  (norm_subspaceCompression_commutator _ _ _).le.trans
    (norm_groundCompression_commutator_le_exp_edist G a ha Φ hHerm R hDiam vR hCard b₀ hBudget
      |Kg| kg (fun x r => (hGrowth x r).trans
        (mul_le_mul_of_nonneg_right (le_abs_self Kg) (by positivity))) hΔE hgap j i)

/-- **The basis construction from a decaying commutator bound.** Let `M_i` be Hermitian with
`‖M_i‖ ≤ ‖h_i‖`, where the weights `‖h_i‖` obey the support budget `b₀`, and let the ground-space
compressions `B_i = P M_i P` satisfy `‖[B_i, B_j]‖ ≤ C ‖h_i‖ ‖h_j‖ k(a_i, a_j)` for the graph
decay kernel `k` of rate `γ > 0`. Then some orthonormal basis of the ground space bounds the summed
off-diagonal parts of the `P M_i P` by `(n - 1)² c_n(C) |b₀| |K_g| S_{γ/2^(n-1),k}`. This is the
common part of the plain and the truncated basis estimates.
Hastings, arXiv:cond-mat/0508554v3, eq. `oibu` and lines 1698–1708. -/
theorem exists_groundSpaceBasis_sum_norm_offDiagonalPartFamily_le_of_commutator_le
    (G : SimpleGraph V) {T : κ → Finset V} (a : κ → V) (ha : ∀ k, a k ∈ T k)
    (h M : κ → Matrix (Config X) (Config X) ℂ) (hMherm : ∀ k, (M k).IsHermitian)
    (hMnorm : ∀ k, ‖M k‖ ≤ ‖h k‖) (b₀ : ℝ)
    (hBudget : ∀ x, ∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ T j), ‖h j‖ ≤ b₀)
    (Kg : ℝ) (kg : ℕ) (hGrowth : ∀ x (r : ℕ),
      ((Finset.univ.filter fun y ↦ G.edist x y = r).card : ℝ) ≤ Kg * ((r : ℝ) + 1) ^ kg)
    (H : Matrix (Config X) (Config X) ℂ) (E₀ : ℝ) {γ C : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C)
    (hcomm : ∀ i j, ‖groundSpaceCompression H E₀ (M i) * groundSpaceCompression H E₀ (M j) -
        groundSpaceCompression H E₀ (M j) * groundSpaceCompression H E₀ (M i)‖ ≤
      C * ‖h i‖ * ‖h j‖ * graphDecayKernel G γ (a i) (a j))
    [NeZero (Module.finrank ℂ (groundSpace H E₀))] :
    let n := Module.finrank ℂ (groundSpace H E₀)
    ∃ b : OrthonormalBasis (Fin n) ℂ (groundSpace H E₀),
      ∑ i, ‖offDiagonalPartFamily (fun c ↦ (b c : EuclideanSpace ℂ (Config X)))
        (groundCompression H E₀ (M i))‖ ≤
        ((n - 1 : ℕ) : ℝ) ^ 2 * recursiveBasisCoeff n C *
          (|b₀| * (|Kg| * Real.shellSumConst (γ / 2 ^ (n - 1)) kg)) := by
  classical
  let K := groundSpace H E₀
  let n := Module.finrank ℂ K
  have hGrow : ∀ x (r : ℕ),
      ((Finset.univ.filter fun y ↦ G.edist x y = r).card : ℝ) ≤ |Kg| * ((r : ℝ) + 1) ^ kg :=
    fun x r ↦ (hGrowth x r).trans
      (mul_le_mul_of_nonneg_right (le_abs_self Kg) (by positivity))
  let k := fun i j ↦ graphDecayKernel G γ (a i) (a j)
  have hk0 : ∀ i j, 0 ≤ k i j := fun i j ↦ graphDecayKernel_nonneg G γ (a i) (a j)
  obtain ⟨b, s, hs, hb⟩ := exists_orthonormalBasis_uniform_weighted_kernel
    (fun i ↦ groundSpaceCompression H E₀ (M i))
    (fun i ↦ isSelfAdjoint_subspaceCompression _ _
      ((hMherm i).isSelfAdjoint.map toEuclideanCLM)) (fun i ↦ ‖h i‖)
    (fun i ↦ norm_nonneg _) (fun i ↦ (norm_subspaceCompression_le _ _).trans (hMnorm i))
    k hk0
    (fun i j ↦ graphDecayKernel_le_one G hγ.le (a i) (a j))
    (fun i j ↦ graphDecayKernel_symm G γ (a i) (a j))
    (fun i j l ↦ graphDecayKernel_mul_le G hγ.le (a i) (a j) (a l)) hC hcomm
  refine ⟨b, ?_⟩
  have hv : Orthonormal ℂ (fun c ↦ (b c : EuclideanSpace ℂ (Config X))) :=
    b.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  have hterm (i : κ) :
      ‖offDiagonalPartFamily (fun c ↦ (b c : EuclideanSpace ℂ (Config X)))
        (groundCompression H E₀ (M i))‖ ≤
      (n - 1 : ℕ) *
        (recursiveBasisCoeff n C * ‖h i‖ * listKernelSum (sqrtKernel k (n - 1)) s i) :=
    norm_offDiagonalPartFamily_le hv _
      (mul_nonneg (mul_nonneg (recursiveBasisCoeff_nonneg n C) (norm_nonneg _))
        (listKernelSum_nonneg (sqrtKernel_nonneg hk0 (n - 1)) s i))
      (fun c e hce ↦ by
        have h := hb i c e hce
        rwa [Submodule.coe_inner, coe_groundSpaceCompression_apply] at h)
  have hβ : 0 < γ / 2 ^ (n - 1) := div_pos hγ (pow_pos (by norm_num) (n - 1))
  have hBudget' : ∀ x, ∑ i ∈ Finset.univ.filter (fun i ↦ a i = x), ‖h i‖ ≤ |b₀| :=
    fun x ↦ (sum_weight_anchor_le_of_support_budget T a ha
      (fun i ↦ ‖h i‖) (fun i ↦ norm_nonneg _) b₀ hBudget x).trans (le_abs_self b₀)
  have hkpow (i j : κ) : sqrtKernel k (n - 1) i j =
      graphDecayKernel G (γ / 2 ^ (n - 1)) (a i) (a j) := by
    rw [show k = (fun i j ↦ graphDecayKernel G γ (a i) (a j)) from rfl,
      sqrtKernel_comp, sqrtKernel_graphDecayKernel]
  have hrow : ∑ i, ‖h i‖ * listKernelSum (sqrtKernel k (n - 1)) s i ≤
      (s.length : ℝ) * (|b₀| * (|Kg| * Real.shellSumConst (γ / 2 ^ (n - 1)) kg)) := by
    rw [show sqrtKernel k (n - 1) = (fun i j ↦ graphDecayKernel G (γ / 2 ^ (n - 1)) (a i) (a j))
      from funext fun i ↦ funext fun j ↦ hkpow i j]
    exact sum_weight_list_graphDecayKernel_le G a
      (fun i ↦ ‖h i‖) (fun i ↦ norm_nonneg _) |b₀| hBudget' |Kg| kg hGrow hβ s
  have hlen : (s.length : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast hs
  have hrow0 : 0 ≤ |b₀| * (|Kg| * Real.shellSumConst (γ / 2 ^ (n - 1)) kg) :=
    mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (Real.shellSumConst_nonneg hβ kg))
  calc
    _ ≤ ∑ i, (n - 1 : ℕ) *
        (recursiveBasisCoeff n C * ‖h i‖ * listKernelSum (sqrtKernel k (n - 1)) s i) :=
      Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (n - 1 : ℕ) * recursiveBasisCoeff n C *
        ∑ i, ‖h i‖ * listKernelSum (sqrtKernel k (n - 1)) s i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ (n - 1 : ℕ) * recursiveBasisCoeff n C *
        ((n - 1 : ℕ) * (|b₀| * (|Kg| * Real.shellSumConst (γ / 2 ^ (n - 1)) kg))) :=
      mul_le_mul_of_nonneg_left (hrow.trans (mul_le_mul_of_nonneg_right hlen hrow0))
        (mul_nonneg (Nat.cast_nonneg _) (recursiveBasisCoeff_nonneg n C))
    _ = _ := by ring

/-- A basis of an arbitrary nonzero finite-dimensional ground space has a
summed off-diagonal bound independent of the number of sites. Its constant depends
only on the ground-space dimension, the local norm budget, interaction geometry and gap.
Hastings, arXiv:cond-mat/0508554v3, eq. `oibu` and lines 1698–1708, with the retained
cross terms and weakened rate recorded in `docs/paper-gaps/hastings05_two_dim_ground_basis.tex`. -/
theorem exists_groundSpaceBasis_sum_norm_offDiagonalPartFamily_le_uniform
    (G : SimpleGraph V) {T : κ → Finset V} (a : κ → V) (ha : ∀ k, a k ∈ T k)
    (Φ : Interaction X T) (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (R : ℕ) (hDiam : ∀ k, ∀ x ∈ T k, ∀ z ∈ T k, G.edist x z ≤ R)
    (vR : ℕ) (hCard : ∀ k, (T k).card ≤ vR) (b₀ : ℝ)
    (hBudget : ∀ x, ∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ T j), ‖Φ.term j‖ ≤ b₀)
    (Kg : ℝ) (kg : ℕ) (hGrowth : ∀ x (r : ℕ),
      ((Finset.univ.filter fun y ↦ G.edist x y = r).card : ℝ) ≤ Kg * ((r : ℝ) + 1) ^ kg)
    {q ΔE : ℝ} (hq : 0 ≤ q) (hΔE : 0 < ΔE) {E₀ : ℝ}
    (hgap : IsGapped Φ.hamiltonian E₀ ΔE) :
    let n := Module.finrank ℂ (groundSpace Φ.hamiltonian E₀)
    haveI : NeZero n := ⟨fun h0 ↦ hgap.1 (Submodule.finrank_eq_zero.mp h0)⟩
    let γ := commutatorRate R vR b₀ ΔE
    let C := commutatorConst R vR b₀ |Kg| kg * Real.exp (γ * (2 * R + 1))
    ∃ b : OrthonormalBasis (Fin n) ℂ (groundSpace Φ.hamiltonian E₀),
      ∑ i, ‖offDiagonalPartFamily (fun c ↦ (b c : EuclideanSpace ℂ (Config X)))
        (groundCompression Φ.hamiltonian E₀ (gaussianFilteredTerm q ΔE Φ.hamiltonian (Φ.term i)))‖ ≤
        ((n - 1 : ℕ) : ℝ) ^ 2 * recursiveBasisCoeff n C *
          (|b₀| * (|Kg| * Real.shellSumConst (γ / 2 ^ (n - 1)) kg)) := by
  have hH : Φ.hamiltonian.IsHermitian := Interaction.isHermitian_hamiltonian hHerm
  have : NeZero (Module.finrank ℂ (groundSpace Φ.hamiltonian E₀)) :=
    ⟨fun h0 ↦ hgap.1 (Submodule.finrank_eq_zero.mp h0)⟩
  classical
  let γ := commutatorRate R vR b₀ ΔE
  have hγ : 0 < γ := commutatorRate_pos hΔE R vR b₀
  let C := commutatorConst R vR b₀ |Kg| kg * Real.exp (γ * (2 * R + 1))
  have hC : 0 ≤ C := mul_nonneg
    (le_trans (by norm_num) (six_le_commutatorConst R vR b₀ (abs_nonneg Kg) kg))
    (Real.exp_pos _).le
  simp only [groundCompression_gaussianFilteredTerm hq hH]
  exact exists_groundSpaceBasis_sum_norm_offDiagonalPartFamily_le_of_commutator_le G a ha Φ.term
    Φ.term hHerm (fun _ ↦ le_rfl) b₀ hBudget Kg kg hGrowth _ E₀ hγ hC
    (norm_groundSpaceCompression_commutator_le_graphDecayKernel G a ha Φ hHerm R hDiam vR hCard
      b₀ hBudget Kg kg hGrowth hΔE hgap)

end Graph

end ManyBody
