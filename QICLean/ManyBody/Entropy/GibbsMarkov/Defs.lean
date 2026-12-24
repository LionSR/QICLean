/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.RegionMatrix
public import QICLean.ManyBody.Sites.Placement.Basic
public import QICLean.ManyBody.Sites.Lattice.IntegerBox
public import QICLean.ManyBody.Dynamics.Interaction
public import QICLean.ManyBody.Dynamics.InteractionOperations
public import QICLean.Entropy.VonNeumann.Entropy
import QICLean.Entropy.Relative.LiebTraceExponential
import QICLean.Entropy.StrongSubadditivity.Basic
import QICLean.Analysis.TraceInequality.TraceMulBound
import QICLean.Entropy.Conditional.ConditionalEntropy
import QICLean.Entropy.Relative.KleinInequality
import QICLean.Entropy.VonNeumann.EntropyDecomposition

/-!
# Gibbs states, free energy, and Markov entropy decomposition

Definitions and variational identities for the global Markov property of quantum Gibbs states via
the Markov entropy decomposition (MED): Gibbs states (`gibbsState`), Helmholtz free energy
(`freeEnergy`, `optimalFreeEnergy`), conditional mutual information (`mixedCMI`), consistent
marginals and MED free energy (`IsConsistentMarginals`, `medFreeEnergy`, `optimalMedFreeEnergy`),
the Gibbs variational principle, MED reduction, and product-state decoupling bounds.
-/

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace ManyBody.GlobalMarkov

/-! ### Core definitions -/

/-- A partition of a finite site set `V` into three pairwise disjoint regions `A, B, C`. -/
structure IsTripartition {V : Type*} [Fintype V] [DecidableEq V] (A B C : Finset V) : Prop where
  disjoint_AB : Disjoint A B
  disjoint_AC : Disjoint A C
  disjoint_BC : Disjoint B C
  union_eq_univ : A ∪ B ∪ C = Finset.univ

/-- A local Hamiltonian `H = ∑_Z h_Z` on a finite box with self-adjoint terms of diameter
at most `r_H` and on-site interaction strength `sup_x ∑_{Z ∋ x} ‖h_Z‖ ≤ J` (operator norm). -/
structure IsLocalHamiltonian {D : ℕ} {a b : Fin D → ℤ}
    {X : integerBox a b → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
    {ι : Type*} [Fintype ι] {S : ι → Finset (integerBox a b)}
    (r_H : ℕ) (J : ℝ) (Φ : Interaction X S) : Prop where
  hermitian : ∀ i, (Φ.term i).IsHermitian
  diam_le : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r_H
  budget_le : ∀ x, ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ S i), ‖Φ.term i‖ ≤ J

/-- A quantum state (density matrix): positive semidefinite with unit trace. -/
def IsDensityMatrix {α : Type*} [Fintype α] (ρ : Matrix α α ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The quantum Gibbs state `σ = e^{-β H} / Tr(e^{-β H})` at inverse temperature `β`.
For Hermitian `H`, `e^{-β H}` is positive definite so its trace is real and positive. -/
noncomputable def gibbsState {α : Type*} [Fintype α] [DecidableEq α]
    (β : ℝ) (H : Matrix α α ℂ) : Matrix α α ℂ :=
  let E := NormedSpace.exp (-(β : ℝ) • H)
  E.trace.re⁻¹ • E

/-- The Gibbs state of a Hermitian Hamiltonian is Hermitian. -/
theorem gibbsState_isHermitian {α : Type*} [Fintype α] [DecidableEq α]
    (β : ℝ) {H : Matrix α α ℂ} (hH : H.IsHermitian) :
    (gibbsState β H).IsHermitian := by
  have hneg : (-(β : ℝ) • H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hH.eq]
  have hexp : (NormedSpace.exp (-(β : ℝ) • H)).IsHermitian := hneg.posDef_exp.isHermitian
  rw [gibbsState, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hexp.eq]

/-- Regional von Neumann entropy `S(ρ|_R) = -Tr(ρ|_R log ρ|_R)` (natural logarithm). -/
noncomputable def regionEntropyOf {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (ρ : Matrix (Config X) (Config X) ℂ) (hρ : ρ.IsHermitian) (R : Finset V) : ℝ :=
  vonNeumannEntropy (regionMatrix ρ R)
    (Matrix.partialTraceRight_isHermitian (hρ.submatrix (cutEquiv X R).symm))

/-- Conditional mutual information `I(A : C | B)_ρ = S(ρ|_{AB}) + S(ρ|_{BC}) - S(ρ|_B) - S(ρ)`. -/
noncomputable def mixedCMI {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (ρ : Matrix (Config X) (Config X) ℂ) (hρ : ρ.IsHermitian) (A B C : Finset V) : ℝ :=
  regionEntropyOf ρ hρ (A ∪ B) + regionEntropyOf ρ hρ (B ∪ C) -
    regionEntropyOf ρ hρ B - vonNeumannEntropy ρ hρ

/-- Free energy `F(ρ) = β Tr(ρ H) - S(ρ)` of a Hermitian matrix `ρ`. -/
noncomputable def freeEnergy {α : Type*} [Fintype α] [DecidableEq α]
    (β : ℝ) (H ρ : Matrix α α ℂ) (hρ : ρ.IsHermitian) : ℝ :=
  β * (ρ * H).trace.re - vonNeumannEntropy ρ hρ

/-- Optimal free energy `F⋆ = inf_{ρ ∈ St} F(ρ)`. -/
noncomputable def optimalFreeEnergy {α : Type*} [Fintype α] [DecidableEq α]
    (β : ℝ) (H : Matrix α α ℂ) : ℝ :=
  sInf {x : ℝ | ∃ (ρ : Matrix α α ℂ) (hρ : IsDensityMatrix ρ),
    x = freeEnergy β H ρ hρ.1.isHermitian}

/-- Marginal `ω_{AB}|_B = Tr_A(ω_{AB})` of an operator on `A ∪ B`. -/
noncomputable def restrictRight {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] {A B : Finset V} (hAB : Disjoint A B)
    (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ) :
    Matrix (RegionConfig X B) (RegionConfig X B) ℂ :=
  Matrix.partialTraceLeft
    (ω_AB.submatrix (regionUnionEquiv (β := X) hAB).symm (regionUnionEquiv (β := X) hAB).symm)

/-- Marginal `ω_{BC}|_B = Tr_C(ω_{BC})` of an operator on `B ∪ C`. -/
noncomputable def restrictLeft {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] {B C : Finset V} (hBC : Disjoint B C)
    (ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ) :
    Matrix (RegionConfig X B) (RegionConfig X B) ℂ :=
  Matrix.partialTraceRight
    (ω_BC.submatrix (regionUnionEquiv (β := X) hBC).symm (regionUnionEquiv (β := X) hBC).symm)

/-- Expectation `ω(O) = Tr_R(ω · O_R)` of an operator `O = O_R ⊗ 1_{Rᶜ}` in a regional state
`ω` on `R`, computed via the product extension `ω ⊗ (1_{Rᶜ} / dim H_{Rᶜ})`. -/
noncomputable def regionExpect {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (R : Finset V) (ω : Matrix (RegionConfig X R) (RegionConfig X R) ℂ)
    (O : Matrix (Config X) (Config X) ℂ) : ℝ :=
  ((Fintype.card (ComplConfig X R) : ℂ)⁻¹ * (place R ω * O).trace).re

/-- Consistency of density matrices `ω_{AB} ∈ St_{AB}` and `ω_{BC} ∈ St_{BC}`:
their marginals on `B` agree (`ω_{AB}|_B = ω_{BC}|_B`). -/
def IsConsistentMarginals {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)]
    {A B C : Finset V} (hAB : Disjoint A B) (hBC : Disjoint B C)
    (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ)
    (ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ) : Prop :=
  IsDensityMatrix ω_AB ∧ IsDensityMatrix ω_BC ∧ restrictRight hAB ω_AB = restrictLeft hBC ω_BC

/-- Markov entropy decomposition (MED) free energy
`F_{A:C|B}(ω_{AB}, ω_{BC}) = β (ω_{AB}(H_L) + ω_{BC}(H_R)) - (S(ω_{AB}) + S(ω_{BC}) - S(ω_B))`. -/
noncomputable def medFreeEnergy {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {A B C : Finset V} (β : ℝ) (H_L H_R : Matrix (Config X) (Config X) ℂ)
    (hAB : Disjoint A B)
    (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ)
    (ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ)
    (hω_AB : ω_AB.IsHermitian) (hω_BC : ω_BC.IsHermitian) : ℝ :=
  β * (regionExpect (A ∪ B) ω_AB H_L + regionExpect (B ∪ C) ω_BC H_R) -
    (vonNeumannEntropy ω_AB hω_AB + vonNeumannEntropy ω_BC hω_BC -
      vonNeumannEntropy (restrictRight hAB ω_AB)
        (Matrix.partialTraceLeft_isHermitian (hω_AB.submatrix _)))

/-- Optimal MED free energy `F⋆_{A:C|B}` minimized over all consistent pairs `(ω_{AB}, ω_{BC})`. -/
noncomputable def optimalMedFreeEnergy {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {A B C : Finset V} (β : ℝ) (H_L H_R : Matrix (Config X) (Config X) ℂ)
    (hAB : Disjoint A B) (hBC : Disjoint B C) : ℝ :=
  sInf {x : ℝ | ∃ (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ)
    (ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ)
    (hcons : IsConsistentMarginals hAB hBC ω_AB ω_BC),
    x = medFreeEnergy β H_L H_R hAB ω_AB ω_BC hcons.1.1.isHermitian hcons.2.1.1.isHermitian}

/-! ### Gibbs state and free energy variational principle -/

section Gibbs

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem exp_neg_smul_posDef (β : ℝ) {H : Matrix α α ℂ} (hH : H.IsHermitian) :
    (NormedSpace.exp (-(β : ℝ) • H)).PosDef := (hH.smul (IsSelfAdjoint.all (-β))).posDef_exp

/-- The Gibbs state of a Hermitian Hamiltonian on a nonempty space is positive definite. -/
theorem gibbsState_posDef [Nonempty α] (β : ℝ) {H : Matrix α α ℂ} (hH : H.IsHermitian) :
    (gibbsState β H).PosDef :=
  (exp_neg_smul_posDef β hH).smul
    (inv_pos.mpr (Complex.pos_iff.mp (exp_neg_smul_posDef β hH).trace_pos).1)

/-- The Gibbs state of a Hermitian Hamiltonian on a nonempty space is positive semidefinite. -/
theorem gibbsState_posSemidef [Nonempty α] (β : ℝ) {H : Matrix α α ℂ} (hH : H.IsHermitian) :
    (gibbsState β H).PosSemidef := (gibbsState_posDef β hH).posSemidef

/-- The Gibbs state of a Hermitian Hamiltonian on a nonempty space has unit trace. -/
theorem gibbsState_trace [Nonempty α] (β : ℝ) {H : Matrix α α ℂ} (hH : H.IsHermitian) :
    (gibbsState β H).trace = 1 := by
  set E := NormedSpace.exp (-(β : ℝ) • H)
  have htr := Complex.pos_iff.mp (exp_neg_smul_posDef β hH).trace_pos
  have hE_eq : E.trace = (E.trace.re : ℂ) := Complex.ext rfl htr.2.symm
  dsimp only [gibbsState]
  rw [Matrix.trace_smul, Complex.real_smul]
  calc ((E.trace.re⁻¹ : ℝ) : ℂ) * E.trace = ((E.trace.re⁻¹ : ℝ) : ℂ) * (E.trace.re : ℂ) := by
        congr 1
    _ = 1 := by rw [← Complex.ofReal_mul, inv_mul_cancel₀ htr.1.ne', Complex.ofReal_one]

/-- Relative entropy of a density matrix `ρ` to the Gibbs state is `F(ρ) + log Tr(e^{-β H})`. -/
theorem quantumRelativeEntropy_gibbsState_eq_freeEnergy_add_log [Nonempty α]
    (β : ℝ) {H ρ : Matrix α α ℂ} (hH : H.IsHermitian) (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    quantumRelativeEntropy ρ (gibbsState β H) =
      freeEnergy β H ρ hρ.isHermitian + Real.log (NormedSpace.exp (-(β : ℝ) • H)).trace.re := by
  have hE := exp_neg_smul_posDef β hH
  dsimp only [gibbsState]
  rw [quantumRelativeEntropy_smul_right ρ hE
      (inv_pos.mpr (Complex.pos_iff.mp hE.trace_pos).1),
    hρ1, Complex.one_re, mul_one, Real.log_inv, sub_neg_eq_add,
    quantumRelativeEntropy_eq_neg_entropy_sub_trace_mul_log hρ.isHermitian,
    CFC.log_exp _ (hH.smul (IsSelfAdjoint.all (-β))).isSelfAdjoint,
    Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, freeEnergy]
  ring

/-- The free energy of the Gibbs state is `-log Tr(e^{-β H})`. -/
theorem freeEnergy_gibbsState_eq_neg_log [Nonempty α] (β : ℝ) {H : Matrix α α ℂ}
    (hH : H.IsHermitian) :
    freeEnergy β H (gibbsState β H) (gibbsState_isHermitian β hH) =
      -Real.log (NormedSpace.exp (-(β : ℝ) • H)).trace.re := by
  have h := quantumRelativeEntropy_gibbsState_eq_freeEnergy_add_log β hH
    (gibbsState_posSemidef β hH) (gibbsState_trace β hH)
  rw [quantumRelativeEntropy_self] at h; linarith

private theorem neg_log_le_freeEnergy [Nonempty α] (β : ℝ) {H ρ : Matrix α α ℂ}
    (hH : H.IsHermitian) (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    -Real.log (NormedSpace.exp (-(β : ℝ) • H)).trace.re ≤ freeEnergy β H ρ hρ.isHermitian := by
  have hD := quantumRelativeEntropy_gibbsState_eq_freeEnergy_add_log β hH hρ hρ1
  have hnn := quantumRelativeEntropy_nonneg hρ hρ1 (gibbsState_posSemidef β hH)
    (gibbsState_trace β hH) ((Matrix.isUnit_iff_isUnit_det _).mp (gibbsState_posDef β hH).isUnit)
  linarith

/-- The optimal free energy equals `-log Tr(e^{-β H})`, attained at the Gibbs state. -/
theorem optimalFreeEnergy_eq_neg_log_trace_exp [Nonempty α] (β : ℝ) {H : Matrix α α ℂ}
    (hH : H.IsHermitian) :
    optimalFreeEnergy β H = -Real.log (NormedSpace.exp (-(β : ℝ) • H)).trace.re := by
  refine le_antisymm (csInf_le ⟨_, fun _ ⟨_, hρ, hx⟩ ↦ hx ▸ neg_log_le_freeEnergy β hH hρ.1 hρ.2⟩
      ⟨gibbsState β H, ⟨gibbsState_posSemidef β hH, gibbsState_trace β hH⟩,
        (freeEnergy_gibbsState_eq_neg_log β hH).symm⟩)
    (le_csInf ⟨_, gibbsState β H, ⟨gibbsState_posSemidef β hH, gibbsState_trace β hH⟩, rfl⟩
      fun _ ⟨_, hρ, hx⟩ ↦ hx ▸ neg_log_le_freeEnergy β hH hρ.1 hρ.2)

/-- Every density matrix has free energy at least the optimal free energy. -/
theorem optimalFreeEnergy_le_freeEnergy [Nonempty α] (β : ℝ) {H ρ : Matrix α α ℂ}
    (hH : H.IsHermitian) (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    optimalFreeEnergy β H ≤ freeEnergy β H ρ hρ.isHermitian :=
  optimalFreeEnergy_eq_neg_log_trace_exp β hH ▸ neg_log_le_freeEnergy β hH hρ hρ1

/-- Relative entropy with respect to the Gibbs state is the excess free energy `F(ρ) - F⋆`. -/
theorem quantumRelativeEntropy_gibbsState_eq_freeEnergy_sub_optimal [Nonempty α]
    (β : ℝ) {H ρ : Matrix α α ℂ} (hH : H.IsHermitian) (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    quantumRelativeEntropy ρ (gibbsState β H) =
      freeEnergy β H ρ hρ.isHermitian - optimalFreeEnergy β H := by
  rw [quantumRelativeEntropy_gibbsState_eq_freeEnergy_add_log β hH hρ hρ1,
    optimalFreeEnergy_eq_neg_log_trace_exp β hH]; ring

end Gibbs

/-! ### Regional traces, placements, and MED free energy -/

section RegionalMED

variable {V : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

/-- The regional reduction of `place R ω` onto `R` scales `ω` by the complement dimension. -/
theorem regionMatrix_place (R : Finset V) (ω : Matrix (RegionConfig X R) (RegionConfig X R) ℂ) :
    regionMatrix (place R ω) R = (Fintype.card (ComplConfig X R) : ℂ) • ω := by
  ext a b; simp [regionMatrix_apply, place_apply_cutEquiv_symm]

/-- The full trace `Tr(ρ · place R K)` equals the regional trace `Tr(ρ_R · K)`. -/
theorem trace_mul_place (ρ : Matrix (Config X) (Config X) ℂ) (R : Finset V)
    (K : Matrix (RegionConfig X R) (RegionConfig X R) ℂ) :
    (ρ * place R K).trace = (regionMatrix ρ R * K).trace := by
  rw [← Matrix.trace_submatrix_equiv (cutEquiv X R).symm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply, Matrix.mul_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; arg 2; ext c; rw [← (cutEquiv X R).symm.sum_comp, Fintype.sum_prod_type]
  simp only [place, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ by simp [Finset.sum_mul]

/-- The normalized trace of `place R ω * place R K` recovers `Tr(ω K)`. -/
theorem trace_place_mul_place [∀ v, Nonempty (X v)] (R : Finset V)
    (ω K : Matrix (RegionConfig X R) (RegionConfig X R) ℂ) :
    (Fintype.card (ComplConfig X R) : ℂ)⁻¹ * (place R ω * place R K).trace = (ω * K).trace := by
  rw [← place_mul, trace_place, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- For `M` supported on `R`, the normalized trace against `place R (regionMatrix ρ R)` recovers
the global expectation `Tr(ρ M)`. -/
theorem trace_place_mul_of_mem_supportedOperators [∀ v, Nonempty (X v)]
    (ρ : Matrix (Config X) (Config X) ℂ) (R : Finset V)
    {M : Matrix (Config X) (Config X) ℂ} (hM : M ∈ supportedOperators X R) :
    (Fintype.card (ComplConfig X R) : ℂ)⁻¹ * (place R (regionMatrix ρ R) * M).trace =
      (ρ * M).trace := by
  obtain ⟨K, rfl⟩ := exists_eq_place_of_mem_supportedOperators hM
  rw [trace_place_mul_place, trace_mul_place]

omit [∀ v, DecidableEq (X v)] in
/-- The regional marginals `ρ_{AB}` and `ρ_{BC}` of any global density matrix are consistent. -/
theorem regionMatrix_isConsistentMarginals {A B C : Finset V}
    (hAB : Disjoint A B) (hBC : Disjoint B C)
    {ρ : Matrix (Config X) (Config X) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    IsConsistentMarginals hAB hBC (regionMatrix ρ (A ∪ B)) (regionMatrix ρ (B ∪ C)) :=
  ⟨⟨regionMatrix_posSemidef X hρ (A ∪ B), by rw [trace_regionMatrix, hρ1]⟩,
    ⟨regionMatrix_posSemidef X hρ (B ∪ C), by rw [trace_regionMatrix, hρ1]⟩, by
      unfold restrictRight restrictLeft
      rw [partialTraceLeft_regionMatrix_union X ρ A B hAB,
        partialTraceRight_regionMatrix_union X ρ B C hBC]⟩

/-- For a split Hamiltonian `H = H_L + H_R` with `H_L ∈ Alg_{AB}` and `H_R ∈ Alg_{BC}`,
`I(A : C | B)_ρ - D(ρ ‖ σ) = F⋆ - F_{A:C|B}(ρ_{AB}, ρ_{BC})`. -/
theorem medFreeEnergy_regionMatrix_eq [∀ v, Nonempty (X v)] {A B C : Finset V}
    (hAB : Disjoint A B) (β : ℝ) {H_L H_R : Matrix (Config X) (Config X) ℂ}
    (hH : (H_L + H_R).IsHermitian)
    (hHL : H_L ∈ supportedOperators X (A ∪ B)) (hHR : H_R ∈ supportedOperators X (B ∪ C))
    {ρ : Matrix (Config X) (Config X) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    mixedCMI ρ hρ.isHermitian A B C - quantumRelativeEntropy ρ (gibbsState β (H_L + H_R)) =
      optimalFreeEnergy β (H_L + H_R) -
        medFreeEnergy β H_L H_R hAB (regionMatrix ρ (A ∪ B)) (regionMatrix ρ (B ∪ C))
          (regionMatrix_posSemidef X hρ (A ∪ B)).isHermitian
          (regionMatrix_posSemidef X hρ (B ∪ C)).isHermitian := by
  rw [quantumRelativeEntropy_gibbsState_eq_freeEnergy_sub_optimal β hH hρ hρ1]
  unfold mixedCMI regionEntropyOf freeEnergy medFreeEnergy regionExpect restrictRight
  rw [trace_place_mul_of_mem_supportedOperators ρ (A ∪ B) hHL,
    trace_place_mul_of_mem_supportedOperators ρ (B ∪ C) hHR,
    Matrix.mul_add, Matrix.trace_add, Complex.add_re,
    vonNeumannEntropy_congr (partialTraceLeft_regionMatrix_union X ρ A B hAB) _
      (Matrix.partialTraceRight_isHermitian (hρ.isHermitian.submatrix (cutEquiv X B).symm))]
  ring

private theorem abs_re_inv_card_mul_trace_place_mul_le [∀ v, Nonempty (X v)] (R : Finset V)
    {ω : Matrix (RegionConfig X R) (RegionConfig X R) ℂ} (hω : ω.PosSemidef) (hω1 : ω.trace = 1)
    (M : Matrix (Config X) (Config X) ℂ) :
    |((Fintype.card (ComplConfig X R) : ℂ)⁻¹ * (place R ω * M).trace).re| ≤ ‖M‖ := by
  have hc : (0 : ℝ) < Fintype.card (ComplConfig X R) := Nat.cast_pos.mpr Fintype.card_pos
  have hle : ‖(place R ω * M).trace‖ ≤ (Fintype.card (ComplConfig X R) : ℝ) * ‖M‖ := by
    have h := (posSemidef_place hω).norm_trace_mul_le M
    rwa [trace_place, hω1, mul_one, Complex.natCast_re] at h
  calc |((Fintype.card (ComplConfig X R) : ℂ)⁻¹ * (place R ω * M).trace).re|
      ≤ (Fintype.card (ComplConfig X R) : ℝ)⁻¹ * ‖(place R ω * M).trace‖ := by
        simpa [norm_mul, norm_inv] using Complex.abs_re_le_norm
          ((Fintype.card (ComplConfig X R) : ℂ)⁻¹ * (place R ω * M).trace)
    _ ≤ ‖M‖ := by
        have := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at this

/-- The set of MED free energies over consistent marginals is bounded below. -/
theorem medFreeEnergy_bddBelow [∀ v, Nonempty (X v)] {A B C : Finset V}
    (β : ℝ) (H_L H_R : Matrix (Config X) (Config X) ℂ) (hAB : Disjoint A B) (hBC : Disjoint B C) :
    BddBelow {x : ℝ | ∃ (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ)
      (ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ)
      (hcons : IsConsistentMarginals hAB hBC ω_AB ω_BC),
      x = medFreeEnergy β H_L H_R hAB ω_AB ω_BC hcons.1.1.isHermitian hcons.2.1.1.isHermitian} := by
  refine ⟨-(|β| * (‖H_L‖ + ‖H_R‖)) - Real.log (Fintype.card (RegionConfig X (A ∪ B))) -
      Real.log (Fintype.card (RegionConfig X (B ∪ C))), ?_⟩
  rintro x ⟨ω_AB, ω_BC, hcons, rfl⟩
  unfold medFreeEnergy regionExpect restrictRight
  have h1 := (abs_le.mp (abs_mul β _ ▸ mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (abs_re_inv_card_mul_trace_place_mul_le (A ∪ B) hcons.1.1 hcons.1.2 H_L)
      (abs_re_inv_card_mul_trace_place_mul_le (B ∪ C) hcons.2.1.1 hcons.2.1.2 H_R)))
    (abs_nonneg β))).1
  have hSAB := Entropy.vonNeumannEntropy_le_log_card hcons.1.1 hcons.1.2
  have hSBC := Entropy.vonNeumannEntropy_le_log_card hcons.2.1.1 hcons.2.1.2
  have hSB := vonNeumannEntropy_nonneg_of_posSemidef_trace_one
    ((hcons.1.1.submatrix (regionUnionEquiv (β := X) hAB).symm).partialTraceLeft)
    (by rw [Matrix.trace_partialTraceLeft, Matrix.trace_submatrix_equiv, hcons.1.2])
  linarith

private theorem maximallyMixed_posSemidef {n : Type*} [Fintype n] [DecidableEq n] :
    ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (inv_nonneg.mpr (Nat.cast_nonneg _))

private theorem maximallyMixed_trace {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)).trace = 1 := by
  rw [Matrix.trace_smul, Matrix.trace_one, Complex.real_smul, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    Complex.ofReal_one]

/-- The optimal MED free energy is at most the MED free energy of any consistent pair. -/
theorem optimalMedFreeEnergy_le [∀ v, Nonempty (X v)] {A B C : Finset V}
    (β : ℝ) (H_L H_R : Matrix (Config X) (Config X) ℂ)
    {hAB : Disjoint A B} {hBC : Disjoint B C}
    {ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ}
    {ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ}
    (hcons : IsConsistentMarginals hAB hBC ω_AB ω_BC) :
    optimalMedFreeEnergy β H_L H_R hAB hBC ≤
      medFreeEnergy β H_L H_R hAB ω_AB ω_BC hcons.1.1.isHermitian hcons.2.1.1.isHermitian :=
  csInf_le (medFreeEnergy_bddBelow β H_L H_R hAB hBC) ⟨ω_AB, ω_BC, hcons, rfl⟩

/-- Upper bounding `F⋆ - F⋆_{A:C|B}` is equivalent to bounding `F⋆ - F_{A:C|B}(ω_AB, ω_BC)`
uniformly over all consistent marginal pairs. -/
theorem optimalFreeEnergy_sub_optimalMedFreeEnergy_le_iff [∀ v, Nonempty (X v)] {A B C : Finset V}
    (β : ℝ) (H_L H_R : Matrix (Config X) (Config X) ℂ)
    (hAB : Disjoint A B) (hBC : Disjoint B C) (Bnd : ℝ) :
    optimalFreeEnergy β (H_L + H_R) - optimalMedFreeEnergy β H_L H_R hAB hBC ≤ Bnd ↔
      ∀ (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ)
        (ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ)
        (hcons : IsConsistentMarginals hAB hBC ω_AB ω_BC),
        optimalFreeEnergy β (H_L + H_R) -
          medFreeEnergy β H_L H_R hAB ω_AB ω_BC hcons.1.1.isHermitian hcons.2.1.1.isHermitian ≤
          Bnd := by
  refine ⟨fun h _ _ hcons ↦ by linarith [optimalMedFreeEnergy_le β H_L H_R hcons], fun h ↦ ?_⟩
  let ρ₀ : Matrix (Config X) (Config X) ℂ := (Fintype.card (Config X) : ℝ)⁻¹ • 1
  have hcons₀ := regionMatrix_isConsistentMarginals (X := X) hAB hBC
    (maximallyMixed_posSemidef (n := Config X)) (maximallyMixed_trace (n := Config X))
  have hle : optimalFreeEnergy β (H_L + H_R) - Bnd ≤ optimalMedFreeEnergy β H_L H_R hAB hBC :=
    le_csInf ⟨_, regionMatrix ρ₀ (A ∪ B), regionMatrix ρ₀ (B ∪ C), hcons₀, rfl⟩
      fun _ ⟨ω_AB, ω_BC, hcons, hx⟩ ↦ by linarith [h ω_AB ω_BC hcons]
  linarith

/-- For any density matrix `ρ`, `I(A : C | B)_ρ - D(ρ ‖ σ) ≤ F⋆ - F⋆_{A:C|B}`. -/
theorem mixedCMI_sub_relativeEntropy_le_med_gap [∀ v, Nonempty (X v)] {A B C : Finset V}
    (hAB : Disjoint A B) (hBC : Disjoint B C) (β : ℝ)
    {H_L H_R : Matrix (Config X) (Config X) ℂ} (hH : (H_L + H_R).IsHermitian)
    (hHL : H_L ∈ supportedOperators X (A ∪ B)) (hHR : H_R ∈ supportedOperators X (B ∪ C))
    {ρ : Matrix (Config X) (Config X) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    mixedCMI ρ hρ.isHermitian A B C - quantumRelativeEntropy ρ (gibbsState β (H_L + H_R)) ≤
      optimalFreeEnergy β (H_L + H_R) - optimalMedFreeEnergy β H_L H_R hAB hBC := by
  rw [medFreeEnergy_regionMatrix_eq hAB β hH hHL hHR hρ hρ1]
  exact sub_le_sub_left
    (optimalMedFreeEnergy_le β H_L H_R (regionMatrix_isConsistentMarginals hAB hBC hρ hρ1)) _

/-! ### Product-state decoupling bounds and exactness at `β = 0` or `H = 0` -/

private def complConfigEquivRegionConfig {A R : Finset V}
    (hdisj : Disjoint A R) (hunion : A ∪ R = Finset.univ) : ComplConfig X A ≃ RegionConfig X R where
  toFun x v := x ⟨v.val, fun hvA ↦ Finset.disjoint_left.mp hdisj hvA v.property⟩
  invFun y v :=
    y ⟨v.val, (Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ v.val)).resolve_left v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def bipartitionEquiv {A R : Finset V}
    (hdisj : Disjoint A R) (hunion : A ∪ R = Finset.univ) :
    Config X ≃ RegionConfig X A × RegionConfig X R :=
  (cutEquiv X A).trans (Equiv.prodCongr (Equiv.refl _) (complConfigEquivRegionConfig hdisj hunion))

private theorem place_mul_place_eq_submatrix_kronecker {A R : Finset V}
    (hdisj : Disjoint A R) (hunion : A ∪ R = Finset.univ)
    (σ_A : Matrix (RegionConfig X A) (RegionConfig X A) ℂ)
    (σ_R : Matrix (RegionConfig X R) (RegionConfig X R) ℂ) :
    place A σ_A * place R σ_R =
      (σ_A ⊗ₖ σ_R).submatrix (bipartitionEquiv hdisj hunion) (bipartitionEquiv hdisj hunion) := by
  ext s t
  rw [mul_apply_of_mem_supportedOperators_of_disjoint
    (place_mem_supportedOperators σ_A) (place_mem_supportedOperators σ_R) hdisj,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, place_apply, place_apply,
    ite_eq_left (fun v hv ↦ by simp [hv]),
    ite_eq_left (fun v hvR ↦ by
      simp [(Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ v)).resolve_right hvR])]
  congr 1
  · congr 1; funext v; simp [v.property, bipartitionEquiv, Equiv.piEquivPiSubtypeProd]
  · congr 1; funext v
    have hvA : (v : V) ∉ A := fun hvA ↦ Finset.disjoint_left.mp hdisj hvA v.property
    simp [hvA, bipartitionEquiv, complConfigEquivRegionConfig, Equiv.piEquivPiSubtypeProd]

/-- The product of positive semidefinite matrices on two complementary regions is positive
semidefinite. -/
theorem posSemidef_place_mul_place {A R : Finset V}
    (hdisj : Disjoint A R) (hunion : A ∪ R = Finset.univ)
    {σ_A : Matrix (RegionConfig X A) (RegionConfig X A) ℂ}
    {σ_R : Matrix (RegionConfig X R) (RegionConfig X R) ℂ}
    (hσA : σ_A.PosSemidef) (hσR : σ_R.PosSemidef) : (place A σ_A * place R σ_R).PosSemidef :=
  place_mul_place_eq_submatrix_kronecker hdisj hunion σ_A σ_R ▸ (hσA.kronecker hσR).submatrix _

/-- The trace of a product of matrices on two complementary regions is the product of the traces. -/
theorem trace_place_mul_place_of_compl {A R : Finset V}
    (hdisj : Disjoint A R) (hunion : A ∪ R = Finset.univ)
    (σ_A : Matrix (RegionConfig X A) (RegionConfig X A) ℂ)
    (σ_R : Matrix (RegionConfig X R) (RegionConfig X R) ℂ) :
    (place A σ_A * place R σ_R).trace = σ_A.trace * σ_R.trace := by
  rw [place_mul_place_eq_submatrix_kronecker hdisj hunion, Matrix.trace_submatrix_equiv,
    Matrix.trace_kronecker]

/-- The entropy of a product of states on two complementary regions is the sum of the entropies. -/
theorem vonNeumannEntropy_place_mul_place {A R : Finset V}
    (hdisj : Disjoint A R) (hunion : A ∪ R = Finset.univ)
    {σ_A : Matrix (RegionConfig X A) (RegionConfig X A) ℂ}
    {σ_R : Matrix (RegionConfig X R) (RegionConfig X R) ℂ}
    (hσA : σ_A.PosSemidef) (hσR : σ_R.PosSemidef) (hσA1 : σ_A.trace = 1) (hσR1 : σ_R.trace = 1) :
    vonNeumannEntropy (place A σ_A * place R σ_R)
        (posSemidef_place_mul_place hdisj hunion hσA hσR).isHermitian =
      vonNeumannEntropy σ_A hσA.isHermitian + vonNeumannEntropy σ_R hσR.isHermitian := by
  rw [vonNeumannEntropy_congr (place_mul_place_eq_submatrix_kronecker hdisj hunion σ_A σ_R) _
      ((hσA.kronecker hσR).isHermitian.submatrix _),
    vonNeumannEntropy_submatrix_equiv _ _ (hσA.kronecker hσR).isHermitian,
    vonNeumannEntropy_kronecker hσA hσR hσA1 hσR1]

/-- The first marginal of a product of states on two complementary regions. -/
theorem regionMatrix_place_mul_place_left {A R : Finset V}
    (hdisj : Disjoint A R) (hunion : A ∪ R = Finset.univ)
    (σ_A : Matrix (RegionConfig X A) (RegionConfig X A) ℂ)
    {σ_R : Matrix (RegionConfig X R) (RegionConfig X R) ℂ} (hσR1 : σ_R.trace = 1) :
    regionMatrix (place A σ_A * place R σ_R) A = σ_A := by
  ext a b; rw [regionMatrix_apply, place_mul_place_eq_submatrix_kronecker hdisj hunion]
  simp only [Matrix.submatrix_apply, bipartitionEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply, Matrix.kroneckerMap_apply,
    ← Finset.mul_sum]
  have hsum : ∑ c : ComplConfig X A, σ_R (complConfigEquivRegionConfig hdisj hunion c)
      (complConfigEquivRegionConfig hdisj hunion c) = σ_R.trace :=
    (complConfigEquivRegionConfig hdisj hunion).sum_comp (fun r ↦ σ_R r r)
  rw [hsum, hσR1, mul_one]

/-- The second marginal of a product of states on two complementary regions. -/
theorem regionMatrix_place_mul_place_right {A R : Finset V}
    (hdisj : Disjoint A R) (hunion : A ∪ R = Finset.univ)
    {σ_A : Matrix (RegionConfig X A) (RegionConfig X A) ℂ} (hσA1 : σ_A.trace = 1)
    (σ_R : Matrix (RegionConfig X R) (RegionConfig X R) ℂ) :
    regionMatrix (place A σ_A * place R σ_R) R = σ_R := by
  rw [commute_of_mem_supportedOperators_of_disjoint
    (place_mem_supportedOperators σ_A) (place_mem_supportedOperators σ_R) hdisj]
  exact regionMatrix_place_mul_place_left hdisj.symm (by rw [Finset.union_comm, hunion]) σ_R hσA1

omit [Fintype V] [DecidableEq V] in
private theorem subset_or_disjoint_of_not_crossing {A R : Finset V}
    (hnc : ¬ ((∃ x ∈ R, x ∈ A) ∧ (∃ y ∈ R, y ∉ A))) : R ⊆ A ∨ ∀ x ∈ R, x ∉ A := by
  classical
  by_cases hsub : R ⊆ A
  · exact Or.inl hsub
  · exact Or.inr fun x hx hxA ↦ hnc ⟨⟨x, hx, hxA⟩, by by_contra h; push Not at h; exact hsub h⟩

/-- The expectation of an observable in a state is at most its operator norm. -/
theorem abs_re_trace_mul_le_norm {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (M : Matrix n n ℂ) :
    |(ρ * M).trace.re| ≤ ‖M‖ := by
  have h := hρ.norm_trace_mul_le M
  rw [hρ1, Complex.one_re, one_mul] at h; exact (Complex.abs_re_le_norm _).trans h

omit [Fintype V] in
private theorem sum_le_crossing_of_eq_zero {ι : Type*} [Fintype ι] {S : ι → Finset V}
    (A : Finset V) (f g : ι → ℝ)
    (hzero : ∀ i, ¬ ((∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)) → f i = 0)
    (hle : ∀ i, f i ≤ g i) :
    ∑ i : ι, f i ≤ ∑ i ∈ Finset.univ.filter
      (fun i ↦ (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)), g i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i ↦ (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)),
    Finset.sum_eq_zero fun i hi ↦ hzero i (Finset.mem_filter.mp hi).2, add_zero]
  exact Finset.sum_le_sum fun i _ ↦ hle i

private theorem trace_place_union_mul_place_left [∀ v, Nonempty (X v)] {A B : Finset V}
    (hAB : Disjoint A B) (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ)
    (K : Matrix (RegionConfig X A) (RegionConfig X A) ℂ) :
    (Fintype.card (ComplConfig X (A ∪ B)) : ℂ)⁻¹ * (place (A ∪ B) ω_AB * place A K).trace =
      (Matrix.partialTraceRight (ω_AB.submatrix (regionUnionEquiv (β := X) hAB).symm
        (regionUnionEquiv (β := X) hAB).symm) * K).trace := by
  have hreg : regionMatrix (place (A ∪ B) ω_AB) A = (Fintype.card (ComplConfig X (A ∪ B)) : ℂ) •
      Matrix.partialTraceRight (ω_AB.submatrix (regionUnionEquiv (β := X) hAB).symm
        (regionUnionEquiv (β := X) hAB).symm) := by
    rw [← partialTraceRight_regionMatrix_union X _ A B hAB, regionMatrix_place]
    ext a a'; simp [Matrix.partialTraceRight_apply, Finset.mul_sum]
  rw [trace_mul_place, hreg, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

private theorem trace_place_union_mul_place_right [∀ v, Nonempty (X v)] {A B : Finset V}
    (hAB : Disjoint A B) (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ)
    (K : Matrix (RegionConfig X B) (RegionConfig X B) ℂ) :
    (Fintype.card (ComplConfig X (A ∪ B)) : ℂ)⁻¹ * (place (A ∪ B) ω_AB * place B K).trace =
      (Matrix.partialTraceLeft (ω_AB.submatrix (regionUnionEquiv (β := X) hAB).symm
        (regionUnionEquiv (β := X) hAB).symm) * K).trace := by
  have hreg : regionMatrix (place (A ∪ B) ω_AB) B = (Fintype.card (ComplConfig X (A ∪ B)) : ℂ) •
      Matrix.partialTraceLeft (ω_AB.submatrix (regionUnionEquiv (β := X) hAB).symm
        (regionUnionEquiv (β := X) hAB).symm) := by
    rw [← partialTraceLeft_regionMatrix_union X _ A B hAB, regionMatrix_place]
    ext b b'; simp [Matrix.partialTraceLeft_apply, Finset.mul_sum]
  rw [trace_mul_place, hreg, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- **Product-state decoupling bound for MED free energy.**
For any tripartition `A, B, C`, interaction `Φ`, split `H_L = ∑_{S_i ⊆ A ∪ B} h_i`,
`H_R = H - H_L`, inverse temperature `β ≥ 0`, and consistent marginal pair `(ω_{AB}, ω_{BC})`,
the MED free-energy gap is bounded by twice `β` times the sum of norms of terms crossing `∂A`. -/
theorem optimalFreeEnergy_sub_medFreeEnergy_le_crossing [∀ v, Nonempty (X v)]
    {A B C : Finset V} (hpart : IsTripartition A B C)
    {ι : Type*} [Fintype ι] {S : ι → Finset V}
    (Φ : Interaction X S) (hH : Φ.hamiltonian.IsHermitian)
    {H_L H_R : Matrix (Config X) (Config X) ℂ}
    (hHL : H_L = Φ.partialHamiltonian (Finset.univ.filter fun i ↦ S i ⊆ A ∪ B))
    (hHR : H_R = Φ.hamiltonian - H_L) {β : ℝ} (hβ : 0 ≤ β)
    {ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ}
    {ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ}
    (hcons : IsConsistentMarginals hpart.disjoint_AB hpart.disjoint_BC ω_AB ω_BC) :
    optimalFreeEnergy β Φ.hamiltonian -
      medFreeEnergy β H_L H_R hpart.disjoint_AB ω_AB ω_BC
        hcons.1.1.isHermitian hcons.2.1.1.isHermitian ≤
      2 * β * ∑ i ∈ Finset.univ.filter
        (fun i ↦ (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)), ‖Φ.term i‖ := by
  have hdisj : Disjoint A (B ∪ C) :=
    Finset.disjoint_union_right.mpr ⟨hpart.disjoint_AB, hpart.disjoint_AC⟩
  have hunion : A ∪ (B ∪ C) = Finset.univ := by rw [← Finset.union_assoc, hpart.union_eq_univ]
  set ω_AB' := ω_AB.submatrix (regionUnionEquiv (β := X) hpart.disjoint_AB).symm
    (regionUnionEquiv (β := X) hpart.disjoint_AB).symm
  set σ_A := Matrix.partialTraceRight ω_AB'
  have hσA_tr : σ_A.trace = 1 := by
    rw [Matrix.trace_partialTraceRight, Matrix.trace_submatrix_equiv, hcons.1.2]
  set τ := place A σ_A * place (B ∪ C) ω_BC
  have hτ_psd : τ.PosSemidef :=
    posSemidef_place_mul_place hdisj hunion (hcons.1.1.submatrix _).partialTraceRight hcons.2.1.1
  have hτ_tr : τ.trace = 1 := by
    rw [trace_place_mul_place_of_compl hdisj hunion, hσA_tr, hcons.2.1.2, mul_one]
  have hF_le := optimalFreeEnergy_le_freeEnergy β hH hτ_psd hτ_tr
  have hSτ := vonNeumannEntropy_place_mul_place hdisj hunion
    (hcons.1.1.submatrix _).partialTraceRight hcons.2.1.1 hσA_tr hcons.2.1.2
  have hsub := Entropy.subadditivity ω_AB' (hcons.1.1.submatrix _)
    (by rw [Matrix.trace_submatrix_equiv, hcons.1.2])
  rw [vonNeumannEntropy_submatrix_equiv _ _ hcons.1.1.isHermitian] at hsub
  let eTerm : ι → ℝ := fun i ↦ if S i ⊆ A ∪ B then
    ((Fintype.card (ComplConfig X (A ∪ B)) : ℂ)⁻¹ * (place (A ∪ B) ω_AB * Φ.term i).trace).re
    else ((Fintype.card (ComplConfig X (B ∪ C)) : ℂ)⁻¹ * (place (B ∪ C) ω_BC * Φ.term i).trace).re
  have hE_med :
      ((Fintype.card (ComplConfig X (A ∪ B)) : ℂ)⁻¹ * (place (A ∪ B) ω_AB * H_L).trace).re +
        ((Fintype.card (ComplConfig X (B ∪ C)) : ℂ)⁻¹ * (place (B ∪ C) ω_BC * H_R).trace).re =
        ∑ i : ι, eTerm i := by
    have hHR_eq : H_R = Φ.partialHamiltonian (Finset.univ.filter fun i ↦ ¬ S i ⊆ A ∪ B) := by
      rw [hHR, hHL, ← Φ.partialHamiltonian_filter_add_filter_not (fun i ↦ S i ⊆ A ∪ B)]; abel
    rw [hHL, hHR_eq, Interaction.partialHamiltonian, Interaction.partialHamiltonian,
      Matrix.mul_sum, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum, Finset.mul_sum,
      Finset.mul_sum, Complex.re_sum, Complex.re_sum,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ S i ⊆ A ∪ B) eTerm]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i hi ↦ by simp [eTerm, (Finset.mem_filter.mp hi).2])
      (Finset.sum_congr rfl fun i hi ↦ by simp [eTerm, (Finset.mem_filter.mp hi).2])
  have hdiff_le : (τ * Φ.hamiltonian).trace.re - (∑ i : ι, eTerm i) ≤
      ∑ i ∈ Finset.univ.filter (fun i ↦ (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)),
        2 * ‖Φ.term i‖ := by
    rw [Interaction.hamiltonian, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum,
      ← Finset.sum_sub_distrib]
    refine sum_le_crossing_of_eq_zero (S := S) A _ _ (fun i hnc ↦ sub_eq_zero.mpr ?_) fun i ↦ ?_
    · rcases subset_or_disjoint_of_not_crossing hnc with hsubA | hdisjA
      · obtain ⟨K, hMK⟩ := exists_eq_place_of_mem_supportedOperators
          (supportedOperators_mono hsubA (Φ.mem i))
        simp only [eTerm, ite_eq_left (hsubA.trans Finset.subset_union_left)]
        rw [hMK, trace_place_union_mul_place_left hpart.disjoint_AB ω_AB K, trace_mul_place,
          regionMatrix_place_mul_place_left hdisj hunion σ_A hcons.2.1.2]
      · by_cases hAB_sub : S i ⊆ A ∪ B
        · obtain ⟨K, hMK⟩ := exists_eq_place_of_mem_supportedOperators (supportedOperators_mono
            (fun x hx ↦ (Finset.mem_union.mp (hAB_sub hx)).resolve_left (hdisjA x hx)) (Φ.mem i))
          simp only [eTerm, ite_eq_left hAB_sub]
          have hregτB : regionMatrix τ B = Matrix.partialTraceLeft ω_AB' := by
            rw [← partialTraceRight_regionMatrix_union X τ B C hpart.disjoint_BC,
              regionMatrix_place_mul_place_right hdisj hunion hσA_tr ω_BC]
            exact hcons.2.2.symm
          rw [hMK, trace_place_union_mul_place_right hpart.disjoint_AB ω_AB K, trace_mul_place,
            hregτB]
        · obtain ⟨K, hMK⟩ := exists_eq_place_of_mem_supportedOperators (supportedOperators_mono
            (fun x hx ↦ (Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ x)).resolve_left
              (hdisjA x hx)) (Φ.mem i))
          simp only [eTerm, ite_eq_right hAB_sub]
          rw [hMK, trace_mul_place,
            regionMatrix_place_mul_place_right hdisj hunion hσA_tr ω_BC, trace_place_mul_place]
    · have h1 := (abs_le.mp (abs_re_trace_mul_le_norm hτ_psd hτ_tr (Φ.term i))).2
      have h2 : -‖Φ.term i‖ ≤ eTerm i := by
        dsimp only [eTerm]; split_ifs
        · exact (abs_le.mp
            (abs_re_inv_card_mul_trace_place_mul_le (A ∪ B) hcons.1.1 hcons.1.2 _)).1
        · exact (abs_le.mp
            (abs_re_inv_card_mul_trace_place_mul_le (B ∪ C) hcons.2.1.1 hcons.2.1.2 _)).1
      linarith
  have hmul := mul_le_mul_of_nonneg_left (hE_med ▸ hdiff_le) hβ
  rw [← Finset.mul_sum] at hmul; unfold freeEnergy at hF_le
  unfold medFreeEnergy regionExpect restrictRight
  linarith

/-- **Wolf-type area-law decoupling bound for conditional mutual information.**
For any tripartition `A, B, C`, interaction `Φ`, inverse temperature `β ≥ 0`, and density
matrix `ρ`, `I(A : C | B)_ρ ≤ D(ρ ‖ σ) + 2 β ∑_{i crossing ∂A} ‖h_i‖`. -/
theorem mixedCMI_le_relativeEntropy_add_crossing [∀ v, Nonempty (X v)]
    {A B C : Finset V} (hpart : IsTripartition A B C)
    {ι : Type*} [Fintype ι] {S : ι → Finset V}
    (Φ : Interaction X S) (hH : Φ.hamiltonian.IsHermitian) {β : ℝ} (hβ : 0 ≤ β)
    {ρ : Matrix (Config X) (Config X) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    mixedCMI ρ hρ.isHermitian A B C ≤
      quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian) +
        2 * β * ∑ i ∈ Finset.univ.filter
          (fun i ↦ (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)), ‖Φ.term i‖ := by
  have hdisj : Disjoint A (B ∪ C) :=
    Finset.disjoint_union_right.mpr ⟨hpart.disjoint_AB, hpart.disjoint_AC⟩
  have hunion : A ∪ (B ∪ C) = Finset.univ := by rw [← Finset.union_assoc, hpart.union_eq_univ]
  have hρA_tr : (regionMatrix ρ A).trace = 1 := by rw [trace_regionMatrix, hρ1]
  have hρBC_tr : (regionMatrix ρ (B ∪ C)).trace = 1 := by rw [trace_regionMatrix, hρ1]
  set τ := place A (regionMatrix ρ A) * place (B ∪ C) (regionMatrix ρ (B ∪ C))
  have hτ_psd : τ.PosSemidef := posSemidef_place_mul_place hdisj hunion
    (regionMatrix_posSemidef X hρ A) (regionMatrix_posSemidef X hρ (B ∪ C))
  have hτ_tr : τ.trace = 1 := by
    rw [trace_place_mul_place_of_compl hdisj hunion, hρA_tr, hρBC_tr, mul_one]
  have hD := quantumRelativeEntropy_gibbsState_eq_freeEnergy_sub_optimal β hH hρ hρ1
  have hF_le := optimalFreeEnergy_le_freeEnergy β hH hτ_psd hτ_tr
  have hSτ := vonNeumannEntropy_place_mul_place hdisj hunion
    (regionMatrix_posSemidef X hρ A) (regionMatrix_posSemidef X hρ (B ∪ C)) hρA_tr hρBC_tr
  have hsub := Entropy.subadditivity
    ((regionMatrix ρ (A ∪ B)).submatrix (regionUnionEquiv (β := X) hpart.disjoint_AB).symm
      (regionUnionEquiv (β := X) hpart.disjoint_AB).symm)
    ((regionMatrix_posSemidef X hρ (A ∪ B)).submatrix _)
    (by rw [Matrix.trace_submatrix_equiv, trace_regionMatrix, hρ1])
  rw [vonNeumannEntropy_submatrix_equiv _ _ (regionMatrix_posSemidef X hρ (A ∪ B)).isHermitian,
    vonNeumannEntropy_congr (partialTraceRight_regionMatrix_union X ρ A B hpart.disjoint_AB) _
      (regionMatrix_posSemidef X hρ A).isHermitian,
    vonNeumannEntropy_congr (partialTraceLeft_regionMatrix_union X ρ A B hpart.disjoint_AB) _
      (Matrix.partialTraceRight_isHermitian (hρ.isHermitian.submatrix (cutEquiv X B).symm))] at hsub
  have hdiff_le : (τ * Φ.hamiltonian).trace.re - (ρ * Φ.hamiltonian).trace.re ≤
      ∑ i ∈ Finset.univ.filter (fun i ↦ (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)),
        2 * ‖Φ.term i‖ := by
    rw [Interaction.hamiltonian, Matrix.mul_sum, Matrix.mul_sum, Matrix.trace_sum,
      Matrix.trace_sum, Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    refine sum_le_crossing_of_eq_zero (S := S) A _ _ (fun i hnc ↦ sub_eq_zero.mpr ?_) fun i ↦
      by linarith [(abs_le.mp (abs_re_trace_mul_le_norm hτ_psd hτ_tr (Φ.term i))).2,
        (abs_le.mp (abs_re_trace_mul_le_norm hρ hρ1 (Φ.term i))).1]
    rcases subset_or_disjoint_of_not_crossing hnc with hsubA | hdisjA
    · obtain ⟨K, hMK⟩ := exists_eq_place_of_mem_supportedOperators
        (supportedOperators_mono hsubA (Φ.mem i))
      rw [hMK, trace_mul_place, trace_mul_place,
        regionMatrix_place_mul_place_left hdisj hunion (regionMatrix ρ A) hρBC_tr]
    · obtain ⟨K, hMK⟩ := exists_eq_place_of_mem_supportedOperators (supportedOperators_mono
        (fun x hx ↦ (Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ x)).resolve_left
          (hdisjA x hx)) (Φ.mem i))
      rw [hMK, trace_mul_place, trace_mul_place,
        regionMatrix_place_mul_place_right hdisj hunion hρA_tr (regionMatrix ρ (B ∪ C))]
  have hmul := mul_le_mul_of_nonneg_left hdiff_le hβ
  rw [← Finset.mul_sum] at hmul; unfold mixedCMI regionEntropyOf
  unfold freeEnergy at hD hF_le; linarith

private theorem vonNeumannEntropy_regionMatrix_maximallyMixed [∀ v, Nonempty (X v)] (R : Finset V) :
    vonNeumannEntropy
        (regionMatrix ((Fintype.card (Config X) : ℝ)⁻¹ • (1 : Matrix (Config X) (Config X) ℂ)) R)
        (regionMatrix_posSemidef X (maximallyMixed_posSemidef (n := Config X)) R).isHermitian =
      Real.log (Fintype.card (RegionConfig X R)) := by
  have hreg : regionMatrix
      ((Fintype.card (Config X) : ℝ)⁻¹ • (1 : Matrix (Config X) (Config X) ℂ)) R =
      Matrix.diagonal fun _ : RegionConfig X R ↦
        (((Fintype.card (RegionConfig X R) : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [show (Fintype.card (Config X) : ℝ)⁻¹ • (1 : Matrix (Config X) (Config X) ℂ) =
        place R (((Fintype.card (Config X) : ℂ)⁻¹ : ℂ) •
          (1 : Matrix (RegionConfig X R) (RegionConfig X R) ℂ)) by
          rw [place_smul, place_one]; ext s t; simp [Complex.real_smul],
      regionMatrix_place, smul_smul,
      (Fintype.card_congr (cutEquiv X R)).trans (Fintype.card_prod _ _), Nat.cast_mul, mul_inv,
      ← mul_assoc, mul_comm (Fintype.card (ComplConfig X R) : ℂ), mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_one]
    ext a b; by_cases h : a = b <;> simp [h]
  rw [vonNeumannEntropy_congr hreg _ (hreg ▸
      (regionMatrix_posSemidef X (maximallyMixed_posSemidef (n := Config X)) R).isHermitian),
    Matrix.vonNeumannEntropy_diagonal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Real.negMulLog, Real.log_inv]
  have hne : (Fintype.card (RegionConfig X R) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- **Exactness of the MED free energy at `β = 0` or `H = 0`.**
When `β = 0` or every interaction term vanishes, `F⋆ - F⋆_{A:C|B} = 0`. -/
theorem optimalFreeEnergy_sub_optimalMedFreeEnergy_eq_zero_of_beta_mul_zero [∀ v, Nonempty (X v)]
    {A B C : Finset V} (hpart : IsTripartition A B C)
    {ι : Type*} [Fintype ι] {S : ι → Finset V}
    (Φ : Interaction X S) (hH : Φ.hamiltonian.IsHermitian)
    {H_L H_R : Matrix (Config X) (Config X) ℂ}
    (hHL : H_L = Φ.partialHamiltonian (Finset.univ.filter fun i ↦ S i ⊆ A ∪ B))
    (hHR : H_R = Φ.hamiltonian - H_L) (β : ℝ) (hzero : β = 0 ∨ ∀ i, Φ.term i = 0) :
    optimalFreeEnergy β Φ.hamiltonian -
      optimalMedFreeEnergy β H_L H_R hpart.disjoint_AB hpart.disjoint_BC = 0 := by
  have hsum : H_L + H_R = Φ.hamiltonian := by rw [hHR]; abel
  suffices h0 : optimalFreeEnergy 0 Φ.hamiltonian -
      optimalMedFreeEnergy 0 H_L H_R hpart.disjoint_AB hpart.disjoint_BC = 0 by
    rcases hzero with rfl | hΦ
    · exact h0
    · have hH0 : Φ.hamiltonian = 0 := Finset.sum_eq_zero fun i _ ↦ hΦ i
      have hL0 : H_L = 0 := by
        rw [hHL, Interaction.partialHamiltonian]; exact Finset.sum_eq_zero fun i _ ↦ hΦ i
      have hR0 : H_R = 0 := by rw [hHR, hH0, hL0, sub_self]
      rw [show optimalFreeEnergy β Φ.hamiltonian = optimalFreeEnergy 0 Φ.hamiltonian by
            simp [optimalFreeEnergy, freeEnergy, hH0],
        show optimalMedFreeEnergy β H_L H_R hpart.disjoint_AB hpart.disjoint_BC =
            optimalMedFreeEnergy 0 H_L H_R hpart.disjoint_AB hpart.disjoint_BC by
            simp [optimalMedFreeEnergy, medFreeEnergy, regionExpect, hL0, hR0], h0]
  apply le_antisymm
  · rw [← hsum, optimalFreeEnergy_sub_optimalMedFreeEnergy_le_iff, hsum]
    intro _ _ hcons; simpa only [mul_zero, zero_mul] using
      optimalFreeEnergy_sub_medFreeEnergy_le_crossing hpart Φ hH hHL hHR le_rfl hcons
  · let ρ₀ : Matrix (Config X) (Config X) ℂ := (Fintype.card (Config X) : ℝ)⁻¹ • 1
    have hcons₀ := regionMatrix_isConsistentMarginals (X := X) hpart.disjoint_AB hpart.disjoint_BC
      (maximallyMixed_posSemidef (n := Config X)) (maximallyMixed_trace (n := Config X))
    have hmed_le := optimalMedFreeEnergy_le 0 H_L H_R hcons₀
    have hF_eq : optimalFreeEnergy 0 Φ.hamiltonian = -Real.log (Fintype.card (Config X)) := by
      rw [optimalFreeEnergy_eq_neg_log_trace_exp 0 hH, neg_zero, zero_smul, NormedSpace.exp_zero,
        Matrix.trace_one, Complex.natCast_re]
    have hmed_eq : medFreeEnergy 0 H_L H_R hpart.disjoint_AB (regionMatrix ρ₀ (A ∪ B))
        (regionMatrix ρ₀ (B ∪ C)) hcons₀.1.1.isHermitian hcons₀.2.1.1.isHermitian =
        -Real.log (Fintype.card (Config X)) := by
      unfold medFreeEnergy regionExpect restrictRight
      have hnz : ∀ R : Finset V, (Fintype.card (RegionConfig X R) : ℝ) ≠ 0 :=
        fun _ ↦ Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [zero_mul, zero_sub,
        vonNeumannEntropy_congr (partialTraceLeft_regionMatrix_union X ρ₀ A B hpart.disjoint_AB) _
          (regionMatrix_posSemidef X (maximallyMixed_posSemidef (n := Config X)) B).isHermitian,
        vonNeumannEntropy_regionMatrix_maximallyMixed (A ∪ B),
        vonNeumannEntropy_regionMatrix_maximallyMixed (B ∪ C),
        vonNeumannEntropy_regionMatrix_maximallyMixed B,
        (Fintype.card_congr (regionUnionEquiv (β := X) hpart.disjoint_AB)).trans
          (Fintype.card_prod _ _),
        (Fintype.card_congr (bipartitionEquiv (X := X)
          (Finset.disjoint_union_right.mpr ⟨hpart.disjoint_AB, hpart.disjoint_AC⟩)
          (by rw [← Finset.union_assoc, hpart.union_eq_univ]))).trans (Fintype.card_prod _ _),
        Nat.cast_mul, Nat.cast_mul, Real.log_mul (hnz A) (hnz B),
        Real.log_mul (hnz A) (hnz (B ∪ C))]; ring
    linarith

end RegionalMED

end ManyBody.GlobalMarkov
