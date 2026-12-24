/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Kronecker.TensorMap
public import QICLean.Entropy.VonNeumann.Entropy
import QICLean.Channel.KrausMap.LocalizedKrausCPTP
import QICLean.Channel.Dilation.Stinespring
import QICLean.Entropy.StrongSubadditivity.Basic
import QICLean.Entropy.StrongSubadditivity.StrongSubadditivityPosDef
import QICLean.Entropy.MutualInformation.ProductMarginals
import QICLean.Entropy.Relative.TensorAdditivity
import QICLean.Channel.PartialTrace.MarginalSupportAbsorption

/-!
# Data processing for bipartite mutual information

This file proves that applying a finite-dimensional trace-preserving completely
positive map to one factor of a bipartite density matrix cannot increase its
mutual information.  Since `I(A:B)_ρ = D(ρ ‖ ρ_A ⊗ ρ_B)` and a local channel maps the
product of the marginals of `ρ` to the product of the marginals of its output, this is
data processing for the relative entropy.

## Main results

* `IsChannel.mutualInformation_tensorMapId_le`: mutual-information data
  processing for a local rectangular channel on the first tensor factor.
* `IsChannel.mutualInformation_idTensorMap_le`: mutual-information data
  processing for a local rectangular channel on the second tensor factor.
* `IsChannel.mutualInformation_tensorMapBoth_le`: mutual-information data
  processing for independent local rectangular channels on both factors.
* `Entropy.mutualInformation_ssa_trivial_B_nonneg`, `Entropy.mutualInformation_monotone_tripartite`:
  mutual information from strong subadditivity.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Theorem 2.2 and
  Chapter 8][Wolf2012QChannels]
* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Appendix C, lines 1338--1340
-/

@[expose] public section

section MutualInformationMonotone

/-!
## Mutual information from strong subadditivity

The quantum mutual information of a bipartite density matrix is
`I(A:B) = S(ρ_A) + S(ρ_B) − S(ρ_AB)`. This module records two
consequences of strong subadditivity for it, used for matrix product
density operators and renormalization fixed points:

* the **nonnegativity** of the mutual information in the trivial-middle
  tripartite form, a corollary of subadditivity;
* a **monotonicity** inequality under enlargement of a subsystem
  (`mutualInformation_monotone_tripartite`), which is the SSA-level
  inequality underlying the MPDO `I_L ≤ I_{L+1}` monotonicity
  (arXiv:1606.00608 Prop C.1).

The namespaced mutual information, the nonnegativity of the entropy over
arbitrary finite index sets and the elementary area-law bound
`I(A:B) ≤ log d_A + log d_B` need no strong subadditivity and are
stated with the definition of the mutual information.

### Main declarations

* `Entropy.mutualInformation_ssa_trivial_B_nonneg` — the nonnegativity
  of the tripartite mutual information in the trivial-middle form,
  derived from `subadditivity_ssa_trivial_B` with no extra reduced-trace
  hypothesis.
* `Entropy.mutualInformation_monotone_tripartite` — mutual information
  is monotone under enlargement of a subsystem, in the tripartite form
  `I(A:B) ≤ I(A:BC)` directly used by the MPDO area-law argument.

### References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 8][Wolf2012QChannels]
* arXiv:1606.00608 §4.4 (Prop 4.5) and Appendix C (Prop C.1)
* Blueprint `thm:mutual_information_nonneg` and
  `thm:mutual_information_monotone_tripartite`
-/

open scoped Matrix ComplexOrder
open Matrix Finset Real

namespace Entropy

/-! ## Nonnegativity via subadditivity (trivial-middle form)

When a bipartite state on `A ⊗ C` is embedded in a trivial-middle
tripartite state on `A ⊗ 1 ⊗ C`, subadditivity (Theorem
`subadditivity_ssa_trivial_B`) immediately gives nonnegativity of the
tripartite mutual information `I(A:C) = S(ρ_A) + S(ρ_C) − S(ρ_AC)`.

We state this corollary in the same tripartite form used by
`subadditivity_ssa_trivial_B` to avoid any reshuffling of indices; it
is the version directly consumed by MPDO RFP applications. -/

section Nonnegativity

variable {dA dC : ℕ}

/-- Mutual information is nonneg in the tripartite trivial-middle
form: `S(ρ_AB) + S(ρ_BC) − S(ρ_ABC) ≥ 0`. Direct corollary of
`subadditivity_ssa_trivial_B`.

Source: blueprint `thm:mutual_information_nonneg`. -/
theorem mutualInformation_ssa_trivial_B_nonneg
    (ρ_ABC : Matrix (Fin dA × Fin 1 × Fin dC)
      (Fin dA × Fin 1 × Fin dC) ℂ)
    (hρ_dm : ρ_ABC.PosSemidef ∧ ρ_ABC.trace = 1) :
    0 ≤ vonNeumannEntropy (traceC_ABC ρ_ABC)
          (traceC_ABC_isHermitian hρ_dm.1.isHermitian)
        + vonNeumannEntropy (traceA_ABC ρ_ABC)
            (traceA_ABC_isHermitian hρ_dm.1.isHermitian)
        - vonNeumannEntropy ρ_ABC hρ_dm.1.isHermitian := by
  have h := subadditivity_ssa_trivial_B ρ_ABC hρ_dm
  linarith

end Nonnegativity

/-! ## Monotonicity under enlargement of a subsystem

The MPDO mutual-information monotonicity `I_L ≤ I_{L+1}`
(arXiv:1606.00608 Prop C.1) decomposes into two steps: an SSA-level
monotonicity `I(A:B) ≤ I(A:BC)` on a tripartite state, and a
translation-invariance step identifying contiguous-block entropies.
The SSA-level step is the entropy-theoretic content formalised here;
the translation-invariance step belongs to the downstream MPDO module. -/

section Monotonicity

variable {dA dB dC : ℕ}

/-- The bipartite `B` reduced state matches the tripartite `B` reduced
state: for any `ρ_ABC` on `A ⊗ B ⊗ C`,
`tr_A (tr_C ρ_ABC) = tr_{AC} ρ_ABC` as matrices on `Fin dB`. -/
private theorem traceLeft_traceC_ABC_eq_traceAC_ABC
    (ρ_ABC : Matrix (Fin dA × Fin dB × Fin dC)
      (Fin dA × Fin dB × Fin dC) ℂ) :
    Matrix.partialTraceLeft (traceC_ABC (dA := dA) (dB := dB) (dC := dC) ρ_ABC)
      = traceAC_ABC ρ_ABC := by
  ext b₁ b₂
  simp only [Matrix.partialTraceLeft_apply, traceC_ABC, traceAC_ABC]

/-- **Mutual information is monotone under enlargement of a subsystem**
(tripartite form). For a tripartite density matrix `ρ_ABC` on
`A ⊗ B ⊗ C`:

`I(A:B)` evaluated on the reduced state `ρ_AB = tr_C(ρ_ABC)` is bounded
above by `I(A:BC)` evaluated on the full state `ρ_ABC` viewed bipartitely
as `A ⊗ (B ⊗ C)`:

  `I(A:B) = S(ρ_A) + S(ρ_B) − S(ρ_AB)
         ≤ S(ρ_A) + S(ρ_BC) − S(ρ_ABC) = I(A:BC)`.

After cancelling `S(ρ_A)` on both sides, the inequality reduces to
strong subadditivity
`S(ρ_ABC) + S(ρ_B) ≤ S(ρ_AB) + S(ρ_BC)` (Lieb–Ruskai 1973).

The right-hand side uses the tripartite partial traces:
`ρ_BC = tr_A(ρ_ABC)` (`traceA_ABC`). The left-hand side uses the bipartite
mutual information of the reduced `ρ_AB = tr_C(ρ_ABC)` (`traceC_ABC`).

This is the SSA-level monotonicity consumed by the MPDO area-law
argument (arXiv:1606.00608 Prop C.1); translation invariance lifts it
to the `I_L ≤ I_{L+1}` statement on contiguous-block mutual information. -/
theorem mutualInformation_monotone_tripartite
    (ρ_ABC : Matrix (Fin dA × Fin dB × Fin dC)
      (Fin dA × Fin dB × Fin dC) ℂ)
    (hρ_dm : ρ_ABC.PosSemidef ∧ ρ_ABC.trace = 1) :
    _root_.mutualInformation (traceC_ABC ρ_ABC)
        (traceC_ABC_isHermitian hρ_dm.1.isHermitian)
      ≤ vonNeumannEntropy
            (Matrix.partialTraceRight (traceC_ABC ρ_ABC))
            (Matrix.partialTraceRight_isHermitian
              (traceC_ABC_isHermitian hρ_dm.1.isHermitian))
        + vonNeumannEntropy (traceA_ABC ρ_ABC)
            (traceA_ABC_isHermitian hρ_dm.1.isHermitian)
        - vonNeumannEntropy ρ_ABC hρ_dm.1.isHermitian := by
  have h_SSA :
      vonNeumannEntropy ρ_ABC hρ_dm.1.isHermitian
        + vonNeumannEntropy (traceAC_ABC ρ_ABC)
            (traceAC_ABC_isHermitian hρ_dm.1.isHermitian)
      ≤ vonNeumannEntropy (traceC_ABC ρ_ABC)
            (traceC_ABC_isHermitian hρ_dm.1.isHermitian)
        + vonNeumannEntropy (traceA_ABC ρ_ABC)
            (traceA_ABC_isHermitian hρ_dm.1.isHermitian) :=
    strong_subadditivity_general ρ_ABC hρ_dm
  have h_rhoB_eq :=
    traceLeft_traceC_ABC_eq_traceAC_ABC (dA := dA) (dB := dB) (dC := dC) ρ_ABC
  have h_rhoB_entropy :
      vonNeumannEntropy
          (Matrix.partialTraceLeft (traceC_ABC ρ_ABC))
          (Matrix.partialTraceLeft_isHermitian
            (traceC_ABC_isHermitian hρ_dm.1.isHermitian))
        = vonNeumannEntropy (traceAC_ABC ρ_ABC)
            (traceAC_ABC_isHermitian hρ_dm.1.isHermitian) := by
    cases h_rhoB_eq
    rfl
  change vonNeumannEntropy
          (Matrix.partialTraceRight (traceC_ABC ρ_ABC))
          (Matrix.partialTraceRight_isHermitian
            (traceC_ABC_isHermitian hρ_dm.1.isHermitian))
        + vonNeumannEntropy
            (Matrix.partialTraceLeft (traceC_ABC ρ_ABC))
            (Matrix.partialTraceLeft_isHermitian
              (traceC_ABC_isHermitian hρ_dm.1.isHermitian))
        - vonNeumannEntropy (traceC_ABC ρ_ABC)
            (traceC_ABC_isHermitian hρ_dm.1.isHermitian)
      ≤ vonNeumannEntropy
            (Matrix.partialTraceRight (traceC_ABC ρ_ABC))
            (Matrix.partialTraceRight_isHermitian
              (traceC_ABC_isHermitian hρ_dm.1.isHermitian))
        + vonNeumannEntropy (traceA_ABC ρ_ABC)
            (traceA_ABC_isHermitian hρ_dm.1.isHermitian)
        - vonNeumannEntropy ρ_ABC hρ_dm.1.isHermitian
  rw [h_rhoB_entropy]
  linarith

end Monotonicity


end Entropy

end MutualInformationMonotone

section MutualInformationDataProcessing

open scoped Matrix BigOperators ComplexOrder Kronecker
open Matrix Finset

/-- A channel that maps the product of the marginals of `ρ` to the product of the marginals of
its output does not increase the mutual information, because
`I(A:B)_ρ = D(ρ ‖ ρ_A ⊗ ρ_B)`. -/
private theorem IsChannel.mutualInformation_le_of_product_marginals
    {dA dB dA' dB' : ℕ}
    {Φ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ →ₗ[ℂ]
      Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ} (hΦ : IsChannel Φ)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hprod : Φ (Matrix.partialTraceRight ρ ⊗ₖ Matrix.partialTraceLeft ρ) =
      Matrix.partialTraceRight (Φ ρ) ⊗ₖ Matrix.partialTraceLeft (Φ ρ)) :
    _root_.mutualInformation (Φ ρ) (hΦ.map_posSemidef hρ).isHermitian ≤
      _root_.mutualInformation ρ hρ.isHermitian := by
  have : Nonempty (Fin dA × Fin dB) := by
    by_contra h
    have := not_nonempty_iff.mp h
    simp [Matrix.trace] at htr
  have h := Matrix.quantumRelativeEntropy_map_le_of_ker_le hΦ hρ
    (hρ.partialTraceRight.kronecker hρ.partialTraceLeft) hρ.productMarginals_kernel_le
  rwa [hprod, quantumRelativeEntropy_product_marginals (hΦ.map_posSemidef hρ),
    quantumRelativeEntropy_product_marginals hρ] at h

/-- Applying a map to the first factor applies it to the first marginal. -/
private theorem partialTraceRight_tensorMapId
    {dIn dOut dR : ℕ}
    (S : Matrix (Fin dIn) (Fin dIn) ℂ →ₗ[ℂ] Matrix (Fin dOut) (Fin dOut) ℂ)
    (ρ : Matrix (Fin dIn × Fin dR) (Fin dIn × Fin dR) ℂ) :
    Matrix.partialTraceRight (Matrix.tensorMapId S ρ) = S (Matrix.partialTraceRight ρ) := by
  have h : Matrix.partialTraceRight ρ = ∑ r, Matrix.bipartiteSlice ρ r r := by
    ext i j
    simp [Matrix.partialTraceRight_apply, Matrix.sum_apply]
  ext i j
  simp [h, Matrix.partialTraceRight_apply, Matrix.sum_apply]

/-- A trace-preserving map on the first factor leaves the second marginal
unchanged. -/
private theorem partialTraceLeft_tensorMapId
    {dIn dOut dR : ℕ}
    {S : Matrix (Fin dIn) (Fin dIn) ℂ →ₗ[ℂ]
      Matrix (Fin dOut) (Fin dOut) ℂ} (hS : IsChannel S)
    (ρ : Matrix (Fin dIn × Fin dR) (Fin dIn × Fin dR) ℂ) :
    Matrix.partialTraceLeft (Matrix.tensorMapId S ρ) = Matrix.partialTraceLeft ρ := by
  ext x y
  have htrace := hS.tp (Matrix.bipartiteSlice ρ x y)
  simpa only [Matrix.partialTraceLeft_apply, Matrix.tensorMapId_apply, Matrix.trace,
    Matrix.diag, Matrix.bipartiteSlice_apply] using htrace

/-- A completely positive map on the first factor preserves positive
semidefiniteness of a bipartite matrix. -/
theorem IsChannel.tensorMapId_posSemidef
    {dIn dOut dR : ℕ}
    {S : Matrix (Fin dIn) (Fin dIn) ℂ →ₗ[ℂ]
      Matrix (Fin dOut) (Fin dOut) ℂ} (hS : IsChannel S)
    {ρ : Matrix (Fin dIn × Fin dR) (Fin dIn × Fin dR) ℂ}
    (hρ : ρ.PosSemidef) : (Matrix.tensorMapId S ρ).PosSemidef :=
  (Matrix.tensorMapIdLM_isChannel hS).map_posSemidef hρ

/-- **Data processing for bipartite mutual information.**  Applying a
rectangular trace-preserving completely positive map to the first factor of a
bipartite density matrix cannot increase its mutual information.

This is the local-channel inequality used in arXiv:1606.00608, Appendix C,
lines 1338--1340. -/
theorem IsChannel.mutualInformation_tensorMapId_le
    {dIn dOut dR : ℕ}
    {S : Matrix (Fin dIn) (Fin dIn) ℂ →ₗ[ℂ]
      Matrix (Fin dOut) (Fin dOut) ℂ} (hS : IsChannel S)
    (ρ : Matrix (Fin dIn × Fin dR) (Fin dIn × Fin dR) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    _root_.mutualInformation (Matrix.tensorMapId S ρ)
        (hS.tensorMapId_posSemidef hρ).isHermitian ≤
      _root_.mutualInformation ρ hρ.isHermitian :=
  (Matrix.tensorMapIdLM_isChannel hS).mutualInformation_le_of_product_marginals hρ htr (by
    simp only [Matrix.tensorMapIdLM_apply, partialTraceRight_tensorMapId,
      partialTraceLeft_tensorMapId hS]
    exact Matrix.tensorMapId_kronecker S _ _)

namespace Matrix

/-- Apply one linear map to each factor of a bipartite matrix. -/
noncomputable def tensorMapBoth
    {dA dA' dB dB' : ℕ}
    (S : Matrix (Fin dA) (Fin dA) ℂ →ₗ[ℂ]
      Matrix (Fin dA') (Fin dA') ℂ)
    (T : Matrix (Fin dB) (Fin dB) ℂ →ₗ[ℂ]
      Matrix (Fin dB') (Fin dB') ℂ)
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    Matrix (Fin dA' × Fin dB') (Fin dA' × Fin dB') ℂ :=
  idTensorMap T (tensorMapId S ρ)

end Matrix

/-- A completely positive map on the second factor preserves positive
semidefiniteness of a bipartite matrix. -/
theorem IsChannel.idTensorMap_posSemidef
    {dL dIn dOut : ℕ}
    {S : Matrix (Fin dIn) (Fin dIn) ℂ →ₗ[ℂ]
      Matrix (Fin dOut) (Fin dOut) ℂ} (hS : IsChannel S)
    {ρ : Matrix (Fin dL × Fin dIn) (Fin dL × Fin dIn) ℂ}
    (hρ : ρ.PosSemidef) : (Matrix.idTensorMap S ρ).PosSemidef :=
  (Matrix.idTensorMapLM_isChannel hS).map_posSemidef hρ

/-- Applying completely positive maps to both factors preserves positive
semidefiniteness. -/
theorem IsChannel.tensorMapBoth_posSemidef
    {dA dA' dB dB' : ℕ}
    {S : Matrix (Fin dA) (Fin dA) ℂ →ₗ[ℂ]
      Matrix (Fin dA') (Fin dA') ℂ}
    {T : Matrix (Fin dB) (Fin dB) ℂ →ₗ[ℂ]
      Matrix (Fin dB') (Fin dB') ℂ}
    (hS : IsChannel S) (hT : IsChannel T)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : ρ.PosSemidef) : (Matrix.tensorMapBoth S T ρ).PosSemidef :=
  hT.idTensorMap_posSemidef (hS.tensorMapId_posSemidef hρ)

/-- Data processing for a rectangular trace-preserving completely positive
map acting on the second factor of a bipartite density matrix. -/
theorem IsChannel.mutualInformation_idTensorMap_le
    {dL dIn dOut : ℕ}
    {S : Matrix (Fin dIn) (Fin dIn) ℂ →ₗ[ℂ]
      Matrix (Fin dOut) (Fin dOut) ℂ} (hS : IsChannel S)
    (ρ : Matrix (Fin dL × Fin dIn) (Fin dL × Fin dIn) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    _root_.mutualInformation (Matrix.idTensorMap S ρ)
        (hS.idTensorMap_posSemidef hρ).isHermitian ≤
      _root_.mutualInformation ρ hρ.isHermitian :=
  (Matrix.idTensorMapLM_isChannel hS).mutualInformation_le_of_product_marginals hρ htr (by
    have hR : Matrix.partialTraceRight (Matrix.idTensorMap S ρ) = Matrix.partialTraceRight ρ :=
      partialTraceLeft_tensorMapId hS (ρ.submatrix Prod.swap Prod.swap)
    have hL : Matrix.partialTraceLeft (Matrix.idTensorMap S ρ) = S (Matrix.partialTraceLeft ρ) :=
      partialTraceRight_tensorMapId S (ρ.submatrix Prod.swap Prod.swap)
    change Matrix.idTensorMap S _ = Matrix.partialTraceRight (Matrix.idTensorMap S ρ) ⊗ₖ
      Matrix.partialTraceLeft (Matrix.idTensorMap S ρ)
    rw [hR, hL]
    exact Matrix.idTensorMap_kronecker S _ _)

/-- Data processing for independent rectangular trace-preserving completely
positive maps acting on the two factors of a bipartite density matrix.  This
is the two-channel form used in arXiv:1606.00608, Appendix C, lines
1338--1340. -/
theorem IsChannel.mutualInformation_tensorMapBoth_le
    {dA dA' dB dB' : ℕ}
    {S : Matrix (Fin dA) (Fin dA) ℂ →ₗ[ℂ]
      Matrix (Fin dA') (Fin dA') ℂ}
    {T : Matrix (Fin dB) (Fin dB) ℂ →ₗ[ℂ]
      Matrix (Fin dB') (Fin dB') ℂ}
    (hS : IsChannel S) (hT : IsChannel T)
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    _root_.mutualInformation (Matrix.tensorMapBoth S T ρ)
        (hS.tensorMapBoth_posSemidef hT hρ).isHermitian ≤
      _root_.mutualInformation ρ hρ.isHermitian := by
  have hσ : (Matrix.tensorMapId S ρ).PosSemidef :=
    hS.tensorMapId_posSemidef hρ
  have hσtr : (Matrix.tensorMapId S ρ).trace = 1 := by
    calc
      (Matrix.tensorMapId S ρ).trace = ρ.trace :=
        (Matrix.tensorMapIdLM_isChannel hS).tp ρ
      _ = 1 := htr
  calc
    _root_.mutualInformation (Matrix.tensorMapBoth S T ρ)
        (hS.tensorMapBoth_posSemidef hT hρ).isHermitian =
        _root_.mutualInformation
          (Matrix.idTensorMap T (Matrix.tensorMapId S ρ))
          (hT.idTensorMap_posSemidef hσ).isHermitian := rfl
    _ ≤ _root_.mutualInformation (Matrix.tensorMapId S ρ)
          hσ.isHermitian :=
      hT.mutualInformation_idTensorMap_le
        (Matrix.tensorMapId S ρ) hσ hσtr
    _ ≤ _root_.mutualInformation ρ hρ.isHermitian :=
      hS.mutualInformation_tensorMapId_le ρ hρ htr

end MutualInformationDataProcessing
