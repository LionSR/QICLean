/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Subspace.ViableSubspaceCoordinates
public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import QICLean.ManyBody.Hamiltonian.ProductBasisPenalty
public import QICLean.ManyBody.Sites.RegionState
import QICLean.ManyBody.Sites.Product.ProductVector
import QICLean.ManyBody.Hamiltonian.KernelGap
import QICLean.ManyBody.Hamiltonian.KroneckerSum

/-!
# Bell-pair counterexample to arbitrary-subset bootstrapping on a chain

Arad, Landau, Vazirani and Vidick, *Rigorous RG algorithms and area laws for low energy
eigenstates in 1D* (arXiv:1602.08828v2, `local_alg_arxiv_v2.tex`, Proposition
`prop:albootstrap-dg`, lines 1062–1075), assert a length-independent dimension bound for a
`0.015`-viable subspace on an arbitrary subset `J` of a nearest-neighbour chain.

This module formalizes Section 2 of `docs/paper-gaps/alvv16_bootstrap_constants.tex`
(`eq:bootstrap_disconnected_bell_hamiltonian`, `eq:bootstrap_disconnected_bell_overlap`).
On the `2m`-qubit chain, `ManyBody.bellDimerInteraction` puts `I - |Φ⁺⟩⟨Φ⁺|` on each pair
`{2j, 2j + 1}` and `0` on each odd bond. Conjugating by the product Bell unitary sends this
Hamiltonian to `ManyBody.productBasisPenalty 0`, giving the unique ground state
`|ψ_m⟩ = |Φ⁺⟩^{⊗ m}` at energy `0` (`r = 1`, frustration free) with exact spectral gap `1`
for `m ≥ 1`. On the even sites `J_m = {0, 2, …, 2m - 2}`, the marginal is `2⁻ᵐ I`, every
`W ⊆ ℋ_{J_m}` has `‖(P_W ⊗ I) |ψ_m⟩‖² = dim W / 2^m`, and `δ`-viability holds iff
`(1 - δ) 2^m ≤ dim W`. At `δ = 3 / 200` (`0.015`), `(197 / 200) 2^m ≤ dim W`, refuting any
length-independent dimension bound for arbitrary subsets.
-/

@[expose] public section

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace TensorProduct

namespace ManyBody

/-! ### Single Bell pair and Bell-basis unitary -/

section BellPair

/-- The two-qubit Bell state `|Φ⁺⟩ = (|00⟩ + |11⟩) / √2`.
Source: `docs/paper-gaps/alvv16_bootstrap_constants.tex`, Section 2,
`eq:bootstrap_disconnected_bell_hamiltonian`. -/
noncomputable def bellPair : EuclideanSpace ℂ (Fin 2 → Fin 2) :=
  WithLp.toLp 2 fun σ ↦ if σ 0 = σ 1 then (Real.sqrt 2 : ℂ)⁻¹ else 0

/-- The two-qubit Bell-pair penalty `I - |Φ⁺⟩⟨Φ⁺|`.
Source: `docs/paper-gaps/alvv16_bootstrap_constants.tex`, Section 2,
`eq:bootstrap_disconnected_bell_hamiltonian`. -/
noncomputable def bellPairPenalty : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  1 - vecMulVec (WithLp.ofLp bellPair) (star (WithLp.ofLp bellPair))

private def bellIntMatrix : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℤ :=
  fun σ τ ↦ if σ 0 + σ 1 = τ 1 then (if σ 0 = 1 ∧ τ 0 = 1 then -1 else 1) else 0

private theorem bellIntMatrix_mul_transpose :
    bellIntMatrix * bellIntMatrixᵀ = (2 : ℤ) • 1 := by decide

private noncomputable def bellUnitary : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  (Real.sqrt 2 : ℂ)⁻¹ • bellIntMatrix.map Int.cast

private theorem bellUnitary_mul_conjTranspose : bellUnitary * bellUnitaryᴴ = 1 := by
  have hmul : bellIntMatrix.map (Int.cast : ℤ → ℂ) *
      (bellIntMatrix.map (Int.cast : ℤ → ℂ))ᴴ = (2 : ℂ) • 1 := by
    ext σ τ
    simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, star_intCast] using
      congrArg (fun M : Matrix _ _ ℤ ↦ (M σ τ : ℂ)) bellIntMatrix_mul_transpose
  rw [bellUnitary, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmul,
    smul_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Complex.ofReal_ofNat, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

private theorem bellUnitary_mem_unitaryGroup : bellUnitary ∈ unitaryGroup (Fin 2 → Fin 2) ℂ :=
  mem_unitaryGroup_iff.mpr bellUnitary_mul_conjTranspose

private theorem bellUnitary_mulVec_single_zero :
    bellUnitary *ᵥ (Pi.single (0 : Fin 2 → Fin 2) (1 : ℂ) : (Fin 2 → Fin 2) → ℂ) =
      WithLp.ofLp bellPair := by
  funext σ; rw [mulVec_single, op_smul_eq_smul, one_smul]
  change bellUnitary σ 0 = bellPair σ
  have hsum : ∀ a b : Fin 2, a + b = 0 ↔ a = b := by decide
  simp [bellUnitary, bellIntMatrix, bellPair, hsum]

private theorem bellUnitary_conj_siteBasisPenalty :
    bellUnitary * siteBasisPenalty (0 : Fin 2 → Fin 2) * bellUnitaryᴴ = bellPairPenalty := by
  let e0 : (Fin 2 → Fin 2) → ℂ := Pi.single (0 : Fin 2 → Fin 2) (1 : ℂ)
  have hpen : siteBasisPenalty (0 : Fin 2 → Fin 2) = 1 - vecMulVec e0 (star e0) := by
    ext σ τ; by_cases hστ : σ = τ
    · subst hστ; by_cases h0 : σ = 0 <;> simp [e0, siteBasisPenalty, vecMulVec_apply, h0]
    · have hzero : e0 σ * star (e0 τ) = 0 := by
        by_cases h0 : σ = 0
        · subst h0; simp [e0, Pi.single_eq_of_ne (Ne.symm hστ)]
        · simp [e0, Pi.single_eq_of_ne h0]
      rw [siteBasisPenalty, diagonal_apply_ne _ hστ, Matrix.sub_apply, one_apply_ne hστ,
        vecMulVec_apply, Pi.star_apply, hzero, sub_zero]
  have hrow : star e0 ᵥ* bellUnitaryᴴ = star (WithLp.ofLp bellPair) := by
    simpa only [star_mulVec, conjTranspose_conjTranspose] using
      congrArg star bellUnitary_mulVec_single_zero
  rw [hpen, mul_sub, sub_mul, Matrix.mul_one, bellUnitary_mul_conjTranspose, mul_vecMulVec,
    vecMulVec_mul, bellUnitary_mulVec_single_zero, hrow, bellPairPenalty]

private theorem norm_toEuclideanLin_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (v : EuclideanSpace ℂ ι) :
    ‖toEuclideanLin U v‖ = ‖v‖ := by
  have hsq : ‖toEuclideanLin U v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm _ (star (WithLp.ofLp (toEuclideanLin U v))),
      dotProduct_comm _ (star (WithLp.ofLp v)), toLpLin_apply, star_mulVec, ← dotProduct_mulVec,
      mulVec_mulVec, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hU, one_mulVec]
  nlinarith [norm_nonneg (toEuclideanLin U v), norm_nonneg v]

/-- The Bell state `|Φ⁺⟩` is a unit vector. -/
theorem norm_bellPair : ‖bellPair‖ = 1 := by
  have h := norm_toEuclideanLin_unitary bellUnitary_mem_unitaryGroup
    (EuclideanSpace.single (0 : Fin 2 → Fin 2) (1 : ℂ))
  have heq : toEuclideanLin bellUnitary (EuclideanSpace.single (0 : Fin 2 → Fin 2) (1 : ℂ)) =
      bellPair := WithLp.ofLp_injective 2 bellUnitary_mulVec_single_zero
  simpa [heq] using h

/-- The Bell-pair penalty `I - |Φ⁺⟩⟨Φ⁺|` is positive semidefinite. -/
theorem bellPairPenalty_posSemidef : bellPairPenalty.PosSemidef := by
  rw [← bellUnitary_conj_siteBasisPenalty]
  exact (siteBasisPenalty_posSemidef (0 : Fin 2 → Fin 2)).mul_mul_conjTranspose_same bellUnitary

/-- The Bell-pair penalty `I - |Φ⁺⟩⟨Φ⁺|` is at most the identity. -/
theorem bellPairPenalty_le_one : bellPairPenalty ≤ 1 := by
  rw [← bellUnitary_conj_siteBasisPenalty, ← bellUnitary_mul_conjTranspose, Matrix.le_iff,
    show bellUnitary * bellUnitaryᴴ -
      bellUnitary * siteBasisPenalty (0 : Fin 2 → Fin 2) * bellUnitaryᴴ =
      bellUnitary * (1 - siteBasisPenalty (0 : Fin 2 → Fin 2)) * bellUnitaryᴴ by
        rw [mul_sub, sub_mul, Matrix.mul_one]]
  exact (Matrix.le_iff.mp (siteBasisPenalty_le_one
    (0 : Fin 2 → Fin 2))).mul_mul_conjTranspose_same bellUnitary

/-- The Bell-pair penalty annihilates `|Φ⁺⟩`. -/
theorem bellPairPenalty_mulVec_bellPair : bellPairPenalty *ᵥ WithLp.ofLp bellPair = 0 := by
  let e0 : (Fin 2 → Fin 2) → ℂ := Pi.single (0 : Fin 2 → Fin 2) (1 : ℂ)
  rw [← bellUnitary_conj_siteBasisPenalty, ← bellUnitary_mulVec_single_zero, mulVec_mulVec,
    Matrix.mul_assoc, Matrix.mul_assoc, ← star_eq_conjTranspose,
    mem_unitaryGroup_iff'.mp bellUnitary_mem_unitaryGroup, Matrix.mul_one, ← mulVec_mulVec,
    show siteBasisPenalty (0 : Fin 2 → Fin 2) *ᵥ e0 = 0 by
      funext σ; by_cases hσ : σ = 0 <;> simp [e0, siteBasisPenalty, mulVec_diagonal, hσ],
    mulVec_zero]

end BellPair

/-! ### The `2m`-qubit Bell-dimer Hamiltonian and its exact gap -/

section DimerHamiltonian

/-- The pair of neighbouring sites `2j, 2j + 1` of the chain of `2m` sites. -/
def pairWindow (m : ℕ) (j : Fin m) : Fin 2 ↪ Fin (2 * m) :=
  chainWindow (2 * j.val) (by have := j.isLt; omega)

/-- **The nearest-neighbour Bell-dimer bond interaction** on `2m` qubits: each even bond
`{2j, 2j + 1}` carries `I - |Φ⁺⟩⟨Φ⁺|` and each odd bond carries `0`.
Source: `docs/paper-gaps/alvv16_bootstrap_constants.tex`, Section 2,
`eq:bootstrap_disconnected_bell_hamiltonian`. -/
noncomputable def bellDimerInteraction (m : ℕ) : BondInteraction (2 * m) 2 where
  term i := if i.val % 2 = 0 then
      placeAlong (X := fun _ : Fin (2 * m) ↦ Fin 2)
        (chainWindow (k := 2) i.val (by have := i.isLt; omega)) bellPairPenalty
    else 0
  mem i := by
    by_cases hi : i.val % 2 = 0
    · rw [ite_eq_left hi, ← map_chainWindow i.val (by have := i.isLt; omega)]
      exact placeAlong_mem_supportedOperators _ _
    · rw [ite_eq_right hi]; exact zero_mem _

/-- Every bond term of the Bell-dimer interaction is positive semidefinite. -/
theorem bellDimerInteraction_term_posSemidef (m : ℕ) (i : Fin (2 * m - 1)) :
    ((bellDimerInteraction m).term i).PosSemidef := by
  dsimp only [bellDimerInteraction]; split_ifs
  · exact posSemidef_placeAlong _ bellPairPenalty_posSemidef
  · exact PosSemidef.zero

/-- Every bond term of the Bell-dimer interaction is at most the identity. -/
theorem bellDimerInteraction_term_le_one (m : ℕ) (i : Fin (2 * m - 1)) :
    (bellDimerInteraction m).term i ≤ 1 := by
  dsimp only [bellDimerInteraction]; split_ifs
  · rw [← placeAlong_one (X := fun _ : Fin (2 * m) ↦ Fin 2)
      (chainWindow (k := 2) i.val (by have := i.isLt; omega))]
    exact placeAlong_le_placeAlong _ bellPairPenalty_le_one
  · exact zero_le_one

/-- The Bell-dimer Hamiltonian is the sum of the `m` disjoint dimer penalties on `{2j, 2j + 1}`.
Source: `docs/paper-gaps/alvv16_bootstrap_constants.tex`, Section 2,
`eq:bootstrap_disconnected_bell_hamiltonian`. -/
theorem hamiltonian_bellDimerInteraction (m : ℕ) :
    (bellDimerInteraction m).hamiltonian =
      ∑ j : Fin m, placeAlong (X := fun _ : Fin (2 * m) ↦ Fin 2)
        (chainWindow (k := 2) (2 * j.val) (by have := j.isLt; omega)) bellPairPenalty := by
  rw [Interaction.hamiltonian, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin (2 * m - 1) ↦ i.val % 2 = 0)]
  have hodd : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m - 1) ↦ ¬i.val % 2 = 0),
      (bellDimerInteraction m).term i) = 0 := Finset.sum_eq_zero fun i hi ↦ by
    simp only [bellDimerInteraction, ite_eq_right (Finset.mem_filter.mp hi).2]
  rw [hodd, add_zero]
  refine Finset.sum_bij' (fun i _ ↦ ⟨i.val / 2, by have := i.isLt; omega⟩)
    (fun j _ ↦ ⟨2 * j.val, by have := j.isLt; omega⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only; omega⟩)
    (fun i hi ↦ Fin.ext (by have := (Finset.mem_filter.mp hi).2; simp only; omega))
    (fun j _ ↦ Fin.ext (by simp only; omega)) fun i hi ↦ ?_
  simp only [bellDimerInteraction, ite_eq_left (Finset.mem_filter.mp hi).2]
  refine congrArg (fun e ↦ placeAlong (X := fun _ : Fin (2 * m) ↦ Fin 2) e bellPairPenalty) ?_
  ext u; simp only [val_chainWindow]; have := (Finset.mem_filter.mp hi).2; omega

/-- **The `m`-fold Bell-pair state** `|ψ_m⟩ = |Φ⁺⟩^{⊗ m}` on the `2m`-qubit chain.
Source: `docs/paper-gaps/alvv16_bootstrap_constants.tex`, Section 2. -/
noncomputable def bellDimerState (m : ℕ) : EuclideanSpace ℂ (Fin (2 * m) → Fin 2) :=
  WithLp.toLp 2 fun σ ↦ ∏ j : Fin m, bellPair (σ ∘ pairWindow m j)

private def pairConfigEquiv (m : ℕ) :
    (Fin (2 * m) → Fin 2) ≃ (Fin m → (Fin 2 → Fin 2)) where
  toFun σ j := σ ∘ pairWindow m j
  invFun f v := f ⟨v.val / 2, by have := v.isLt; omega⟩ ⟨v.val % 2, by omega⟩
  left_inv σ := funext fun v ↦ congrArg σ (Fin.ext (by
    change 2 * (v.val / 2) + v.val % 2 = v.val; omega))
  right_inv f := funext fun j ↦ funext fun k ↦ by
    have := k.isLt; have := j.isLt
    change f ⟨(2 * j.val + k.val) / 2, _⟩ ⟨(2 * j.val + k.val) % 2, _⟩ = f j k
    congr 1 <;> exact Fin.ext (by simp only; omega)

private noncomputable def bellProductUnitary (m : ℕ) :
    Matrix (Fin m → Fin 2 → Fin 2) (Fin m → Fin 2 → Fin 2) ℂ :=
  piKronecker fun _ : Fin m ↦ bellUnitary

private theorem bellProductUnitary_mem_unitaryGroup (m : ℕ) :
    bellProductUnitary m ∈ unitaryGroup (Fin m → Fin 2 → Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, bellProductUnitary, conjTranspose_piKronecker,
    piKronecker_mul]
  simp only [bellUnitary_mul_conjTranspose, piKronecker_one]

private theorem reindex_hamiltonian_bellDimerInteraction (m : ℕ) :
    reindex (pairConfigEquiv m) (pairConfigEquiv m) (bellDimerInteraction m).hamiltonian =
      bellProductUnitary m *
        productBasisPenalty (X := fun _ : Fin m ↦ Fin 2 → Fin 2) 0 *
        (bellProductUnitary m)ᴴ := by
  rw [hamiltonian_bellDimerInteraction, productBasisPenalty, Finset.mul_sum, Finset.sum_mul,
    ← Matrix.coe_reindexLinearEquiv ℂ ℂ (pairConfigEquiv m) (pairConfigEquiv m), map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconj : bellProductUnitary m *
      placeAt (X := fun _ : Fin m ↦ Fin 2 → Fin 2) j (siteBasisPenalty 0) *
      (bellProductUnitary m)ᴴ =
      placeAt (X := fun _ : Fin m ↦ Fin 2 → Fin 2) j bellPairPenalty := by
    rw [placeAt_eq_piKronecker, placeAt_eq_piKronecker, bellProductUnitary,
      conjTranspose_piKronecker, piKronecker_mul, piKronecker_mul]
    congr 1; funext r; by_cases hr : r = j
    · subst hr; simp [bellUnitary_conj_siteBasisPenalty]
    · simp [hr, bellUnitary_mul_conjTranspose]
  simp only [Pi.zero_apply]; rw [hconj, Matrix.coe_reindexLinearEquiv]
  ext f g; rw [reindex_apply, submatrix_apply, placeAlong_apply, placeAt_apply]
  have hcond :
      (∀ v : Fin (2 * m),
          (∀ u : Fin 2, chainWindow (k := 2) (2 * j.val) (by have := j.isLt; omega) u ≠ v) →
          (pairConfigEquiv m).symm f v = (pairConfigEquiv m).symm g v) ↔
        (∀ r : Fin m, r ≠ j → f r = g r) := by
    refine ⟨fun h r hr ↦ funext fun u ↦ ?_, fun h v hv ↦ congrFun (h _ fun heq ↦ ?_) _⟩
    · have hv := h (pairWindow m r u) fun v hv ↦ by
        have hval := congrArg Fin.val hv
        simp only [pairWindow, val_chainWindow] at hval; exact hr (Fin.ext (by omega))
      simpa only [pairConfigEquiv, Equiv.coe_fn_symm_mk] using
        (congrFun (congrFun ((pairConfigEquiv m).apply_symm_apply f) r) u).symm.trans
          (hv.trans (congrFun (congrFun ((pairConfigEquiv m).apply_symm_apply g) r) u))
    · have hjv : v.val / 2 = j.val := congrArg Fin.val heq
      exact hv ⟨v.val % 2, by omega⟩ (Fin.ext (by simp only [val_chainWindow]; omega))
  have harg (h : Fin m → Fin 2 → Fin 2) :
      (fun u : Fin 2 ↦ (pairConfigEquiv m).symm h
        (chainWindow (k := 2) (2 * j.val) (by have := j.isLt; omega) u)) = h j :=
    funext fun u ↦ congrFun (congrFun ((pairConfigEquiv m).apply_symm_apply h) j) u
  by_cases h : ∀ r : Fin m, r ≠ j → f r = g r
  · rw [ite_eq_left (hcond.mpr h), ite_eq_left h, harg f, harg g]
  · rw [ite_eq_right (mt hcond.mp h), ite_eq_right h]

private theorem toEuclideanLin_bellProductUnitary_single (m : ℕ) :
    toEuclideanLin (bellProductUnitary m)
      (EuclideanSpace.single (0 : Fin m → Fin 2 → Fin 2) (1 : ℂ)) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (pairConfigEquiv m) (bellDimerState m) := by
  apply WithLp.ofLp_injective 2
  rw [toLpLin_apply, bellProductUnitary, show WithLp.ofLp
      (EuclideanSpace.single (0 : Fin m → Fin 2 → Fin 2) (1 : ℂ)) =
      Pi.single (0 : Fin m → Fin 2 → Fin 2) (1 : ℂ) from rfl,
    ← QuantumCircuit.productVector_single (X := fun _ : Fin m ↦ Fin 2 → Fin 2) 0,
    QuantumCircuit.piKronecker_mulVec_productVector]
  funext f
  simp only [QuantumCircuit.productVector, LinearIsometryEquiv.piLpCongrLeft_apply, bellDimerState]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  change (bellUnitary *ᵥ (Pi.single (0 : Fin 2 → Fin 2) (1 : ℂ) : (Fin 2 → Fin 2) → ℂ))
    (f j) = _
  rw [bellUnitary_mulVec_single_zero]
  exact congrArg (WithLp.ofLp bellPair)
    (funext fun u ↦ (congrFun (congrFun ((pairConfigEquiv m).apply_symm_apply f) j) u).symm)

/-- The `m`-fold Bell-pair state `|ψ_m⟩` is a unit vector. -/
theorem norm_bellDimerState (m : ℕ) : ‖bellDimerState m‖ = 1 := by
  have h := norm_toEuclideanLin_unitary (bellProductUnitary_mem_unitaryGroup m)
    (EuclideanSpace.single (0 : Fin m → Fin 2 → Fin 2) (1 : ℂ))
  rw [toEuclideanLin_bellProductUnitary_single, LinearIsometryEquiv.norm_map] at h
  simpa using h

/-- The Bell-dimer Hamiltonian is gapped at energy `0` with gap `1`.
Source: `docs/paper-gaps/alvv16_bootstrap_constants.tex`, Section 2. -/
theorem isGapped_bellDimerInteraction (m : ℕ) :
    IsGapped (bellDimerInteraction m).hamiltonian 0 1 := by
  rw [← isGapped_reindex_iff (pairConfigEquiv m), reindex_hamiltonian_bellDimerInteraction,
    isGapped_unitary_conj_iff (bellProductUnitary_mem_unitaryGroup m)]
  exact isGapped_productBasisPenalty (X := fun _ : Fin m ↦ Fin 2 → Fin 2) 0

/-- The ground space of the Bell-dimer Hamiltonian at energy `0` is `ℂ · |ψ_m⟩`.
Source: `docs/paper-gaps/alvv16_bootstrap_constants.tex`, Section 2. -/
theorem groundSpace_bellDimerInteraction (m : ℕ) :
    groundSpace (bellDimerInteraction m).hamiltonian 0 = Submodule.span ℂ {bellDimerState m} := by
  have hre : groundSpace (reindex (pairConfigEquiv m) (pairConfigEquiv m)
      (bellDimerInteraction m).hamiltonian) 0 = Submodule.span ℂ
        {LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (pairConfigEquiv m) (bellDimerState m)} := by
    rw [reindex_hamiltonian_bellDimerInteraction,
      groundSpace_unitary_conj_eq_span (bellProductUnitary_mem_unitaryGroup m)
        (groundSpace_productBasisPenalty (X := fun _ : Fin m ↦ Fin 2 → Fin 2) 0),
      show WithLp.toLp 2 (Pi.single (0 : Fin m → Fin 2 → Fin 2) (1 : ℂ)) =
        EuclideanSpace.single (0 : Fin m → Fin 2 → Fin 2) (1 : ℂ) from rfl,
      toEuclideanLin_bellProductUnitary_single]
  have hsymm : LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (pairConfigEquiv m).symm
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (pairConfigEquiv m) (bellDimerState m)) =
      bellDimerState m := by
    rw [← LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.symm_apply_apply]
  simpa only [reindex_apply, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id,
    hsymm] using groundSpace_reindex_eq_span (pairConfigEquiv m).symm hre

/-- The Bell-dimer Hamiltonian annihilates `|ψ_m⟩`. -/
theorem hamiltonian_bellDimerInteraction_mulVec_bellDimerState (m : ℕ) :
    (bellDimerInteraction m).hamiltonian *ᵥ WithLp.ofLp (bellDimerState m) = 0 := by
  simpa only [Complex.ofReal_zero, zero_smul] using
    mulVec_eq_of_groundSpace_eq_span (groundSpace_bellDimerInteraction m)

/-- The ground space of the Bell-dimer Hamiltonian has dimension `r = 1`. -/
theorem finrank_groundSpace_bellDimerInteraction (m : ℕ) :
    Module.finrank ℂ (groundSpace (bellDimerInteraction m).hamiltonian 0) = 1 := by
  rw [groundSpace_bellDimerInteraction m]
  exact finrank_span_singleton fun h0 ↦ by simpa [h0] using norm_bellDimerState m

/-- The Bell-dimer interaction is frustration free. -/
theorem isFrustrationFree_bellDimerInteraction (m : ℕ) :
    (bellDimerInteraction m).IsFrustrationFree := by
  refine Interaction.isFrustrationFree_of_zeroSpace_ne_bot
    (bellDimerInteraction_term_posSemidef m) ?_
  rw [Interaction.zeroSpace_eq_groundSpace (bellDimerInteraction_term_posSemidef m)]
  exact (isGapped_bellDimerInteraction m).1

/-- Every vector orthogonal to `|ψ_m⟩` has Bell-dimer energy at least `‖φ‖²`. -/
theorem norm_sq_le_re_inner_bellDimerInteraction (m : ℕ)
    {φ : EuclideanSpace ℂ (Fin (2 * m) → Fin 2)} (hφ : ⟪bellDimerState m, φ⟫_ℂ = 0) :
    ‖φ‖ ^ 2 ≤ (⟪φ, toEuclideanLin (bellDimerInteraction m).hamiltonian φ⟫_ℂ).re := by
  have hH := (Interaction.posSemidef_hamiltonian
    (bellDimerInteraction_term_posSemidef m)).isHermitian
  have hmem : φ ∈ (LinearMap.ker (toEuclideanLin (bellDimerInteraction m).hamiltonian))ᗮ := by
    rwa [← groundSpace_zero, groundSpace_bellDimerInteraction,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
  simpa only [one_mul] using (isGapped_bellDimerInteraction m).mul_norm_sq_le_re_inner hH hmem

/-- **Exactness of the spectral gap.** For `m ≥ 1`, `1` is an eigenvalue of the Bell-dimer
Hamiltonian, so no spectral gap strictly greater than `1` holds. -/
theorem gap_le_one_of_isGapped_bellDimerInteraction {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (hgap : IsGapped (bellDimerInteraction m).hamiltonian 0 Δ) : Δ ≤ 1 := by
  rw [← isGapped_reindex_iff (pairConfigEquiv m), reindex_hamiltonian_bellDimerInteraction,
    isGapped_unitary_conj_iff (bellProductUnitary_mem_unitaryGroup m),
    productBasisPenalty_eq_diagonal] at hgap
  let j₀ : Fin m := ⟨0, hm⟩
  have h1 : Module.End.HasEigenvalue
      (toEuclideanLin (diagonal fun y : Fin m → Fin 2 → Fin 2 ↦
        ∑ s, if y s = (0 : Fin m → Fin 2 → Fin 2) s then (0 : ℂ) else 1)) 1 := by
    rw [hasEigenvalue_toEuclideanLin_diagonal_iff]
    refine ⟨Function.update 0 j₀ (fun _ ↦ 1), ?_⟩
    rw [Finset.sum_eq_single j₀ (fun r _ hr ↦ by simp [hr])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hne : (fun _ : Fin 2 ↦ (1 : Fin 2)) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    simp [hne]
  rcases hgap.2 1 h1 with h10 | hle
  · norm_num at h10
  · simpa only [zero_add] using Complex.real_le_real.mp (by simpa using hle)

end DimerHamiltonian

/-! ### Even-site marginal, exact overlap, and viability refutation -/

section EvenSitesViability

/-- The disconnected subset `J_m = {0, 2, …, 2m - 2}` of even sites of the `2m`-qubit chain.
Source: `docs/paper-gaps/alvv16_bootstrap_constants.tex`, Section 2. -/
def evenSites (m : ℕ) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun i ↦ i.val % 2 = 0

/-- There are `m` even sites in `Fin (2 * m)`. -/
theorem card_evenSites (m : ℕ) : (evenSites m).card = m := by
  simpa using Finset.card_bij' (s := evenSites m) (t := (Finset.univ : Finset (Fin m)))
    (fun i _ ↦ ⟨i.val / 2, by have := i.isLt; omega⟩)
    (fun j _ ↦ ⟨2 * j.val, by have := j.isLt; omega⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only; omega⟩)
    (fun i hi ↦ Fin.ext (by have := (Finset.mem_filter.mp hi).2; simp only; omega))
    (fun j _ ↦ Fin.ext (by simp only; omega))

private def evenToOddSite (m : ℕ) :
    {v : Fin (2 * m) // v ∈ evenSites m} ≃ {v : Fin (2 * m) // v ∉ evenSites m} where
  toFun v := ⟨⟨v.val.val + 1, by
      have := (Finset.mem_filter.mp v.property).2; have := v.val.isLt; omega⟩, by
    simp only [evenSites, Finset.mem_filter, Finset.mem_univ, true_and]
    have := (Finset.mem_filter.mp v.property).2; omega⟩
  invFun v := ⟨⟨v.val.val - 1, by have := v.val.isLt; omega⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have : v.val.val % 2 ≠ 0 := by simpa [evenSites] using v.property
      simp only; omega⟩⟩
  left_inv _ := Subtype.ext (Fin.ext (by simp))
  right_inv v := Subtype.ext (Fin.ext (by
    have : v.val.val % 2 ≠ 0 := by simpa [evenSites] using v.property
    simp only; omega))

private def evenOddConfigEquiv (m : ℕ) :
    RegionConfig (fun _ : Fin (2 * m) ↦ Fin 2) (evenSites m) ≃
      ComplConfig (fun _ : Fin (2 * m) ↦ Fin 2) (evenSites m) where
  toFun a v := a ((evenToOddSite m).symm v)
  invFun b u := b (evenToOddSite m u)
  left_inv a := funext fun u ↦ congrArg a ((evenToOddSite m).symm_apply_apply u)
  right_inv b := funext fun v ↦ congrArg b ((evenToOddSite m).apply_symm_apply v)

/-- The tensor bipartition `ℋ_{2m} ≃ ℋ_{J_m} ⊗ ℋ_{J_mᶜ}` across the even sites. -/
noncomputable def evenSitesTensorEquiv (m : ℕ) :
    EuclideanSpace ℂ (Fin (2 * m) → Fin 2) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (RegionConfig (fun _ : Fin (2 * m) ↦ Fin 2) (evenSites m)) ⊗[ℂ]
        EuclideanSpace ℂ (ComplConfig (fun _ : Fin (2 * m) ↦ Fin 2) (evenSites m)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (cutEquiv (fun _ : Fin (2 * m) ↦ Fin 2) (evenSites m))).trans
      (Submodule.euclideanTensorEquiv _ _)

private theorem bellDimerState_cutEquiv_symm (m : ℕ)
    (a : RegionConfig (fun _ : Fin (2 * m) ↦ Fin 2) (evenSites m))
    (b : ComplConfig (fun _ : Fin (2 * m) ↦ Fin 2) (evenSites m)) :
    bellDimerState m ((cutEquiv (fun _ : Fin (2 * m) ↦ Fin 2) (evenSites m)).symm (a, b)) =
      if b = evenOddConfigEquiv m a then ((Real.sqrt 2 : ℂ)⁻¹) ^ m else 0 := by
  let σ := (cutEquiv (fun _ : Fin (2 * m) ↦ Fin 2) (evenSites m)).symm (a, b)
  have hmem (j : Fin m) : pairWindow m j 0 ∈ evenSites m :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [pairWindow]⟩
  have hnot (j : Fin m) : pairWindow m j 1 ∉ evenSites m := by
    simp only [evenSites, Finset.mem_filter, Finset.mem_univ, true_and, pairWindow,
      val_chainWindow, Fin.val_one]; omega
  change (∏ j : Fin m, bellPair (σ ∘ pairWindow m j)) = _
  by_cases hba : b = evenOddConfigEquiv m a
  · rw [ite_eq_left hba]
    have hterm (j : Fin m) : bellPair (σ ∘ pairWindow m j) = (Real.sqrt 2 : ℂ)⁻¹ := by
      have heq : σ (pairWindow m j 0) = σ (pairWindow m j 1) := by
        dsimp only [σ]
        rw [cutEquiv_symm_apply_mem a b (hmem j), cutEquiv_symm_apply_not_mem a b (hnot j), hba]
        exact congrArg a (Subtype.ext (Fin.ext (by simp [pairWindow, evenToOddSite])))
      simp only [bellPair, WithLp.ofLp_toLp, Function.comp_apply, ite_eq_left heq]
    simp [hterm]
  · rw [ite_eq_right hba]
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hba
    have hvmod : v.val.val % 2 ≠ 0 := by simpa [evenSites] using v.property
    let j : Fin m := ⟨v.val.val / 2, by have := v.val.isLt; omega⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    have hneq : σ (pairWindow m j 0) ≠ σ (pairWindow m j 1) := by
      dsimp only [σ]
      rw [cutEquiv_symm_apply_mem a b (hmem j), cutEquiv_symm_apply_not_mem a b (hnot j)]
      intro heq
      have h1 : (⟨pairWindow m j 1, hnot j⟩ : {w // w ∉ evenSites m}) = v :=
        Subtype.ext (Fin.ext (by simp only [j, pairWindow, val_chainWindow, Fin.val_one]; omega))
      have h2 : (⟨pairWindow m j 0, hmem j⟩ : {w // w ∈ evenSites m}) =
          (evenToOddSite m).symm v :=
        Subtype.ext (Fin.ext (by change 2 * (v.val.val / 2) + 0 = v.val.val - 1; omega))
      exact hv <| (congrArg b h1.symm).trans (heq.symm.trans (congrArg a h2))
    simp only [bellPair, WithLp.ofLp_toLp, Function.comp_apply, ite_eq_right hneq]

/-- **Maximally mixed marginal on the even sites.** The reduced density matrix of `|ψ_m⟩` on
`J_m = {0, 2, …, 2m - 2}` is `ρ_{J_m} = 2⁻ᵐ I`.
Source: `docs/paper-gaps/alvv16_bootstrap_constants.tex`, Section 2. -/
theorem regionState_bellDimerState_evenSites (m : ℕ) :
    regionState (X := fun _ : Fin (2 * m) ↦ Fin 2) (bellDimerState m) (evenSites m) =
      ((2 : ℂ) ^ m)⁻¹ • 1 := by
  ext a a'
  rw [regionState_eq_partialTraceRight_cutVector, partialTraceRight_apply]
  simp only [vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    bellDimerState_cutEquiv_symm]
  rw [Finset.sum_eq_single (evenOddConfigEquiv m a) (fun _ _ hb ↦ by simp [hb])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  by_cases ha : a = a'
  · subst ha
    simp only [↓reduceIte, mul_one, star_pow, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [← mul_pow, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_ofNat, inv_pow]
  · simp [ha, (evenOddConfigEquiv m).injective.ne ha]

private theorem evenSitesTensorEquiv_bellDimerState (m : ℕ) :
    evenSitesTensorEquiv m (bellDimerState m) =
      (((Real.sqrt 2 : ℂ)⁻¹) ^ m) •
        ∑ a : RegionConfig (fun _ : Fin (2 * m) ↦ Fin 2) (evenSites m),
          (EuclideanSpace.single a (1 : ℂ)) ⊗ₜ[ℂ]
            (EuclideanSpace.single (evenOddConfigEquiv m a) (1 : ℂ)) := by
  rw [evenSitesTensorEquiv, LinearIsometryEquiv.trans_apply]
  apply (Submodule.euclideanTensorEquiv
    (RegionConfig (fun _ : Fin (2 * m) ↦ Fin 2) (evenSites m))
    (ComplConfig (fun _ : Fin (2 * m) ↦ Fin 2) (evenSites m))).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  ext ⟨a₀, b₀⟩
  rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
    bellDimerState_cutEquiv_symm, map_smul, map_sum, PiLp.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply]
  have hterm (a : RegionConfig (fun _ : Fin (2 * m) ↦ Fin 2) (evenSites m)) :
      (Submodule.euclideanTensorEquiv _ _).symm
          ((EuclideanSpace.single a (1 : ℂ)) ⊗ₜ[ℂ]
            (EuclideanSpace.single (evenOddConfigEquiv m a) (1 : ℂ))) (a₀, b₀) =
        if a₀ = a ∧ b₀ = evenOddConfigEquiv m a then 1 else 0 := by
    rw [Submodule.euclideanTensorEquiv_symm_tmul]
    simp only [PiLp.single_apply]; split_ifs <;> simp_all
  simp_rw [hterm]
  rw [Finset.sum_eq_single a₀ (fun _ _ ha ↦ by simp [Ne.symm ha])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  by_cases h : b₀ = evenOddConfigEquiv m a₀ <;> simp [h]

private theorem sum_norm_sq_starProjection_single {α : Type*} [Fintype α] [DecidableEq α]
    (W : Submodule ℂ (EuclideanSpace ℂ α)) :
    ∑ a : α, ‖W.starProjection (EuclideanSpace.single a (1 : ℂ))‖ ^ 2 =
      (Module.finrank ℂ W : ℝ) := by
  let b := stdOrthonormalBasis ℂ W
  have hparseval (a : α) : ‖W.starProjection (EuclideanSpace.single a (1 : ℂ))‖ ^ 2 =
      ∑ k : Fin (Module.finrank ℂ W),
        ‖⟪(b k : EuclideanSpace ℂ α), EuclideanSpace.single a (1 : ℂ)⟫_ℂ‖ ^ 2 := by
    set x : W := ⟨W.starProjection (EuclideanSpace.single a (1 : ℂ)),
      W.starProjection_apply_mem _⟩
    rw [show ‖W.starProjection (EuclideanSpace.single a (1 : ℂ))‖ = ‖x‖ from rfl,
      ← b.sum_sq_norm_inner_right x]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ‖⟪(b k : EuclideanSpace ℂ α),
      W.starProjection (EuclideanSpace.single a (1 : ℂ))⟫_ℂ‖ ^ 2 = _
    rw [← W.inner_starProjection_left_eq_right, W.starProjection_eq_self_iff.mpr (b k).property]
  simp_rw [hparseval]; rw [Finset.sum_comm]
  have hunit (k : Fin (Module.finrank ℂ W)) : ∑ a : α,
      ‖⟪(b k : EuclideanSpace ℂ α), EuclideanSpace.single a (1 : ℂ)⟫_ℂ‖ ^ 2 = 1 := by
    have hc (a : α) :
        ‖⟪(b k : EuclideanSpace ℂ α), EuclideanSpace.single a (1 : ℂ)⟫_ℂ‖ =
          ‖(b k : EuclideanSpace ℂ α) a‖ := by
      rw [EuclideanSpace.inner_single_right, one_mul]; exact Complex.norm_conj _
    simp_rw [hc, ← EuclideanSpace.norm_sq_eq]; rw [Submodule.norm_coe, b.orthonormal.1 k, one_pow]
  simp [hunit]

/-- **Exact projection overlap on the disconnected even-site subset.** For every subspace
`W ⊆ ℋ_{J_m}`, `‖(P_W ⊗ I) |ψ_m⟩‖² = dim W / 2^m`.
Source: `docs/paper-gaps/alvv16_bootstrap_constants.tex`, Section 2,
`eq:bootstrap_disconnected_bell_overlap`. -/
theorem norm_sq_starProjection_tensorProd_bellDimerState (m : ℕ)
    (W : Submodule ℂ (EuclideanSpace ℂ (RegionConfig (fun _ : Fin (2 * m) ↦ Fin 2)
      (evenSites m)))) :
    ‖(W.tensorProd (⊤ : Submodule ℂ (EuclideanSpace ℂ
        (ComplConfig (fun _ : Fin (2 * m) ↦ Fin 2) (evenSites m))))).starProjection
        (evenSitesTensorEquiv m (bellDimerState m))‖ ^ 2 =
      (Module.finrank ℂ W : ℝ) / (2 ^ m : ℝ) := by
  rw [Submodule.starProjection_tensorProd, evenSitesTensorEquiv_bellDimerState, map_smul, map_sum,
    norm_smul, mul_pow]
  have hcoeff : ‖(((Real.sqrt 2 : ℂ)⁻¹) ^ m)‖ ^ 2 = (2 ^ m : ℝ)⁻¹ := by
    rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 2), ← pow_mul, mul_comm, pow_mul, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), inv_pow]
  simp_rw [Submodule.starProjection_top', TensorProduct.mapL_tmul, one_apply_eq_self]
  have hsum :
      ‖∑ a : RegionConfig (fun _ : Fin (2 * m) ↦ Fin 2) (evenSites m),
          (W.starProjection (EuclideanSpace.single a (1 : ℂ))) ⊗ₜ[ℂ]
            (EuclideanSpace.single (evenOddConfigEquiv m a) (1 : ℂ))‖ ^ 2 =
        ∑ a : RegionConfig (fun _ : Fin (2 * m) ↦ Fin 2) (evenSites m),
          ‖W.starProjection (EuclideanSpace.single a (1 : ℂ))‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
    simp_rw [inner_sum, TensorProduct.inner_tmul, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp only [EuclideanSpace.inner_single_right, PiLp.single_eq_same, map_one, mul_one,
        ← norm_sq_eq_re_inner (𝕜 := ℂ)]
    · intro a' _ ha'
      have hne := (evenOddConfigEquiv m).injective.ne ha'
      simp only [EuclideanSpace.inner_single_right, PiLp.single_apply, ite_eq_right hne,
        map_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [hcoeff, hsum, sum_norm_sq_starProjection_single, div_eq_inv_mul]

/-- **Exact viability criterion on the even sites.** A subspace `W ⊆ ℋ_{J_m}` is `δ`-viable for
the ground space of the Bell-dimer Hamiltonian if and only if `(1 - δ) 2^m ≤ dim W`.
Source: `docs/paper-gaps/alvv16_bootstrap_constants.tex`, Section 2,
`eq:bootstrap_disconnected_bell_overlap`. -/
theorem isViable_bellDimerInteraction_evenSites_iff (m : ℕ) (δ : ℝ)
    (W : Submodule ℂ (EuclideanSpace ℂ (RegionConfig (fun _ : Fin (2 * m) ↦ Fin 2)
      (evenSites m)))) :
    Submodule.IsViable δ W
      ((groundSpace (bellDimerInteraction m).hamiltonian 0).map
        (evenSitesTensorEquiv m).toLinearEquiv.toLinearMap) ↔
      (1 - δ) * (2 ^ m : ℝ) ≤ (Module.finrank ℂ W : ℝ) := by
  have h2pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  rw [groundSpace_bellDimerInteraction m, Submodule.map_span, Set.image_singleton,
    Submodule.IsViable, Submodule.isCloseTo_iff]
  have hcoe : (evenSitesTensorEquiv m).toLinearEquiv.toLinearMap (bellDimerState m) =
      evenSitesTensorEquiv m (bellDimerState m) := rfl
  rw [hcoe]
  have hψ : ‖evenSitesTensorEquiv m (bellDimerState m)‖ = 1 := by
    simpa only [LinearIsometryEquiv.norm_map] using norm_bellDimerState m
  have hover := norm_sq_starProjection_tensorProd_bellDimerState m W
  constructor
  · intro h
    have h1 := h _ (Submodule.mem_span_singleton_self _)
    rwa [hψ, one_pow, mul_one, hover, le_div_iff₀ h2pos] at h1
  · intro hdim t ht
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ht
    rw [map_smul, norm_smul, norm_smul, mul_pow, mul_pow, hψ, one_pow, mul_one, hover,
      mul_comm (1 - δ)]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ h2pos).mpr hdim) (sq_nonneg ‖c‖)

/-- **Coordinate form of the viability criterion.** Expresses the exact even-site viability
threshold directly for the coordinate extension `Submodule.prodExt`. -/
theorem isCloseTo_prodExt_bellDimerInteraction_evenSites_iff (m : ℕ) (δ : ℝ)
    (W : Submodule ℂ (EuclideanSpace ℂ (RegionConfig (fun _ : Fin (2 * m) ↦ Fin 2)
      (evenSites m)))) :
    Submodule.IsCloseTo δ
      (Submodule.prodExt W (ComplConfig (fun _ : Fin (2 * m) ↦ Fin 2) (evenSites m)))
      ((groundSpace (bellDimerInteraction m).hamiltonian 0).map
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
          (cutEquiv (fun _ : Fin (2 * m) ↦ Fin 2) (evenSites m))).toLinearEquiv.toLinearMap) ↔
      (1 - δ) * (2 ^ m : ℝ) ≤ (Module.finrank ℂ W : ℝ) := by
  rw [Submodule.isCloseTo_prodExt_iff_isViable, ← Submodule.map_comp]
  exact isViable_bellDimerInteraction_evenSites_iff m δ W

/-- **The `0.015`-viability dimension lower bound.** Every `(3 / 200)`-viable subspace on the
even sites of the `2m`-qubit Bell-dimer chain has dimension at least `(197 / 200) * 2^m`.
Source: `docs/paper-gaps/alvv16_bootstrap_constants.tex`, Section 2. -/
theorem finrank_ge_of_isViable_bellDimerInteraction_evenSites (m : ℕ)
    (W : Submodule ℂ (EuclideanSpace ℂ (RegionConfig (fun _ : Fin (2 * m) ↦ Fin 2)
      (evenSites m))))
    (hW : Submodule.IsViable (3 / 200) W
      ((groundSpace (bellDimerInteraction m).hamiltonian 0).map
        (evenSitesTensorEquiv m).toLinearEquiv.toLinearMap)) :
    (197 / 200 : ℝ) * (2 ^ m : ℝ) ≤ (Module.finrank ℂ W : ℝ) := by
  have h := (isViable_bellDimerInteraction_evenSites_iff m (3 / 200) W).mp hW
  norm_num at h ⊢; exact h

/-- For any real bound `B` and viability error `δ < 1`, there exists `m ≥ 1` such that every
`δ`-viable subspace on the disconnected even-site subset `J_m` of the `2m`-qubit Bell-dimer chain
has dimension strictly greater than `B`. -/
theorem exists_bellDimer_viability_dim_gt (B : ℝ) {δ : ℝ} (hδ : δ < 1) :
    ∃ m : ℕ, 1 ≤ m ∧
      ∀ W : Submodule ℂ (EuclideanSpace ℂ (RegionConfig (fun _ : Fin (2 * m) ↦ Fin 2)
        (evenSites m))),
        Submodule.IsViable δ W
          ((groundSpace (bellDimerInteraction m).hamiltonian 0).map
            (evenSitesTensorEquiv m).toLinearEquiv.toLinearMap) →
        B < (Module.finrank ℂ W : ℝ) := by
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ
  obtain ⟨m, hm⟩ := exists_nat_gt (max (B / (1 - δ)) 1)
  refine ⟨m, by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hm).le, fun W hW ↦ ?_⟩
  have hdim := (isViable_bellDimerInteraction_evenSites_iff m δ W).mp hW
  have hmB : B / (1 - δ) < (2 ^ m : ℝ) :=
    (lt_of_le_of_lt (le_max_left _ _) hm).trans (by exact_mod_cast Nat.lt_two_pow_self (n := m))
  have hmul : B < (1 - δ) * (2 ^ m : ℝ) := by
    simpa only [mul_div_cancel₀ _ hpos.ne'] using mul_lt_mul_of_pos_left hmB hpos
  linarith

/-- **Refutation of a length-independent bootstrapping bound for arbitrary subsets.** There is no
constant `B : ℝ` bounding the minimal dimension of a `0.015`-viable subspace on every subset `J`
across all nearest-neighbour positive-contraction frustration-free qubit chains with unique
ground state (`r = 1`) at energy `0` and exact spectral gap `1`. This refutes the unrestricted
subset statement of Arad, Landau, Vazirani and Vidick, arXiv:1602.08828v2, Proposition
`prop:albootstrap-dg` (lines 1062–1075), and establishes
`docs/paper-gaps/alvv16_bootstrap_constants.tex`, Section 2. -/
theorem not_exists_uniform_bootstrap_dim_bound_arbitrary_subset :
    ¬ ∃ B : ℝ, ∀ (L : ℕ), 0 < L →
      ∀ (Φ : BondInteraction L 2),
        (∀ i, 0 ≤ Φ.term i) →
        (∀ i, Φ.term i ≤ 1) →
        Φ.IsFrustrationFree →
        IsGapped Φ.hamiltonian 0 1 →
        (∀ Δ, IsGapped Φ.hamiltonian 0 Δ → Δ ≤ 1) →
        Module.finrank ℂ (groundSpace Φ.hamiltonian 0) = 1 →
        ∀ (J : Finset (Fin L)),
          ∃ W : Submodule ℂ (EuclideanSpace ℂ (RegionConfig (fun _ : Fin L ↦ Fin 2) J)),
            Submodule.IsViable (3 / 200) W
              ((groundSpace Φ.hamiltonian 0).map
                ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
                  (cutEquiv (fun _ : Fin L ↦ Fin 2) J)).trans
                    (Submodule.euclideanTensorEquiv _ _)).toLinearEquiv.toLinearMap) ∧
            (Module.finrank ℂ W : ℝ) ≤ B := by
  rintro ⟨B, hB⟩
  obtain ⟨m, hm, hgt⟩ := exists_bellDimer_viability_dim_gt B (δ := 3 / 200) (by norm_num)
  obtain ⟨W, hWviable, hWle⟩ := hB (2 * m) (by omega) (bellDimerInteraction m)
    (fun i ↦ (bellDimerInteraction_term_posSemidef m i).nonneg)
    (bellDimerInteraction_term_le_one m)
    (isFrustrationFree_bellDimerInteraction m)
    (isGapped_bellDimerInteraction m)
    (fun Δ hΔ ↦ gap_le_one_of_isGapped_bellDimerInteraction hm hΔ)
    (finrank_groundSpace_bellDimerInteraction m)
    (evenSites m)
  exact not_lt_of_ge hWle (hgt W hWviable)

end EvenSitesViability

end ManyBody
