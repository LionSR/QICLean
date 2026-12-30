/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.EntanglementBreaking
public import QICLean.Channel.Entanglement.FiniteCopyDistillability
public import QICLean.Channel.Entanglement.SchmidtNumber

/-!
# Conjectures on entanglement and positive maps

Statements of conjectures from the literature, as propositions. Nothing in this
module asserts any of them: a conjecture `C : Prop` is settled by a proof of `C` or
of `¬ C` elsewhere in the library, and no declaration may take one as a hypothesis
without saying so in its name.

Each statement cites the passage it is taken from and the identifications between
the source's definitions and the library's. The status of each conjecture, with
the date it was last checked, is recorded in the closing subsection of the
blueprint section on conjectures on positive partial transposes.

## Statements

* `QuantumInfo.PPTSquaredConjecture`, `QuantumInfo.PPTSquaredCompositionConjecture`:
  the composition of two completely positive and completely copositive maps is
  entanglement breaking (Christandl; arXiv:1807.01266, Conjectures 1.1 and 4.1).
* `QuantumInfo.PPTSchmidtNumberConjecture`: the Choi matrix of a completely positive
  and completely copositive map on `M_d` has Schmidt number at most `d - 1`
  (arXiv:1807.01266, Conjecture 2.1).
* `QuantumInfo.NPTBoundEntanglementConjecture`: some state with a partial transpose
  that is not positive semidefinite is undistillable (arXiv:quant-ph/9910026,
  Section II).
* `QuantumInfo.WernerQutritUndistillabilityConjecture`: the two-qutrit states with
  partial transpose proportional to `Q - β P` are undistillable for `β ≤ 1/2`
  (arXiv:quant-ph/9910022, Section VI).

## Relations between the statements

* `QuantumInfo.pptSquaredConjecture_of_pptSquaredCompositionConjecture`
* `QuantumInfo.nptBoundEntanglementConjecture_of_wernerQutritUndistillabilityConjecture`

## References

* M. Christandl, A. Müller-Hermes, M. M. Wolf, *When do composed maps become
  entanglement breaking?*, Ann. Henri Poincaré 20 (2019), arXiv:1807.01266.
* D. P. DiVincenzo, P. W. Shor, J. A. Smolin, B. M. Terhal, A. V. Thapliyal,
  *Evidence for bound entangled states with negative partial transpose*,
  Phys. Rev. A 61, 062312 (2000), arXiv:quant-ph/9910026.
* W. Dür, J. I. Cirac, M. Lewenstein, D. Bruß, *Distillability and partial
  transposition in bipartite systems*, Phys. Rev. A 61, 062313 (2000),
  arXiv:quant-ph/9910022.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QuantumInfo

/-! ## Compositions of completely positive and completely copositive maps -/

/-- **The PPT squared conjecture** (M. Christandl, 2012; arXiv:1807.01266,
Conjecture 1.1, "Version 1"): for any linear map `T : M_d → M_d` that is completely
positive and completely copositive, the square `T ∘ T` is entanglement breaking.

Identifications with the definitions of arXiv:1807.01266, Section 1:

* the source calls `T` completely positive when every ampliation `id_n ⊗ T` is
  positive; `IsCPMap` asks for a Kraus representation, which is equivalent by Choi's
  theorem;
* the source calls `T` completely copositive when `ϑ ∘ T` is completely positive,
  with `ϑ` the transposition; `IsCompletelyCopositiveMap` asks that `T ∘ ϑ` be
  completely positive, which is equivalent because `ϑ ∘ S ∘ ϑ` is completely positive
  exactly when `S` is;
* the source calls `T : M_{d₁} → M_{d₂}` entanglement breaking when
  `(id_{d₂} ⊗ T)(X)` is separable for every positive `X`;
  `Matrix.IsEntanglementBreaking` asks the same for a reference system of every
  dimension and with the map on the first factor, and both are equivalent to
  separability of the Choi matrix
  (`Matrix.isEntanglementBreaking_iff_isSeparable_choiMatrix`).

No trace condition appears in the source statement, and none is imposed here. -/
def PPTSquaredConjecture : Prop :=
  ∀ (d : ℕ) (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ),
    IsCPMap T → IsCompletelyCopositiveMap T → Matrix.IsEntanglementBreaking (T ∘ₗ T)

/-- **The PPT squared conjecture for two maps** (arXiv:1807.01266, Conjecture 4.1,
"Version 2"): for linear maps `T₁ : M_{d₁} → M_{d₂}` and `T₂ : M_{d₂} → M_{d₃}`
that are both completely positive and completely copositive, the composition
`T₂ ∘ T₁` is entanglement breaking.

The equivalence proved in Section 4.1 is formalized in `PPTChannelSquare`
with a dimension-sensitive trace-preserving realization of the converse.
Both versions are refuted in `PPTSquaredRefutation`.
The definitions are identified as at `PPTSquaredConjecture`. -/
def PPTSquaredCompositionConjecture : Prop :=
  ∀ (d₁ d₂ d₃ : ℕ)
    (T₁ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ)
    (T₂ : Matrix (Fin d₂) (Fin d₂) ℂ →ₗ[ℂ] Matrix (Fin d₃) (Fin d₃) ℂ),
    IsCPMap T₁ → IsCompletelyCopositiveMap T₁ →
      IsCPMap T₂ → IsCompletelyCopositiveMap T₂ →
        Matrix.IsEntanglementBreaking (T₂ ∘ₗ T₁)

/-- The two-map form of the PPT squared conjecture contains the one-map form: take
`T₁ = T₂ = T`. This is the direction of the equivalence in arXiv:1807.01266,
Section 4.1, that keeps the dimension. -/
theorem pptSquaredConjecture_of_pptSquaredCompositionConjecture
    (h : PPTSquaredCompositionConjecture) : PPTSquaredConjecture :=
  fun d T hcp hccp => h d d d T T hcp hccp hcp hccp

/-- **Schmidt number of completely positive and completely copositive maps**
(arXiv:1807.01266, Conjecture 2.1, attributed there to Sanpera, Bruß and
Lewenstein): if `T : M_d → M_d` is completely positive and completely copositive,
then its Choi matrix has Schmidt number at most `d - 1`.

Under the Choi–Jamiołkowski correspondence this says that a state on `ℂ^d ⊗ ℂ^d`
with positive partial transpose has Schmidt number at most `d - 1`. The Choi
matrix of the source is `(id ⊗ T)(|Ω⟩⟨Ω|)`; `ChoiRectangular.choiMatrix` puts the
output factor first, which does not change the Schmidt number. The identifications
of complete positivity and complete copositivity are those listed at
`PPTSquaredConjecture`.

**Local fix (dimension one):** the source does not restrict `d`, and its Schmidt
number takes values in `{1, …, d}`, so for `d = 1` the bound `d - 1 = 0` holds for no
map. The statement is read for `2 ≤ d`; see
`docs/paper-gaps/cmw19_schmidt_number_conjecture_dimension_one.tex`. -/
def PPTSchmidtNumberConjecture : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ,
    IsCPMap T → IsCompletelyCopositiveMap T →
      Matrix.HasSchmidtNumberLE (d - 1) (ChoiRectangular.choiMatrix T)

/-! ## Undistillable states whose partial transpose is not positive -/

/-- **Existence of bound entanglement with a non-positive partial transpose**
(DiVincenzo, Shor, Smolin, Terhal, Thapliyal, arXiv:quant-ph/9910026, Section II:
"we conjecture, as Horodecki et al. have previously, that some of these NPT states
are undistillable"; Dür, Cirac, Lewenstein, Bruß, arXiv:quant-ph/9910022): there is
a positive semidefinite bipartite matrix whose partial transpose is not positive
semidefinite and which is `N`-copy undistillable for every `N`.

Undistillability is the finite-copy criterion `IsFiniteCopyUndistillable` of
arXiv:quant-ph/9910022, Section II; the library proves it equivalent to the absence
of a distillation protocol by local operations and classical communication, in the
theorem `isOperationallyDistillable_isBipartiteFiniteRoundLOCC_iff_isFiniteCopyDistillable`
of the namespace `QuantumCircuit`.
The statement is not normalized to trace one: both conditions are invariant under
multiplication by a positive scalar, and a matrix satisfying them is nonzero. -/
def NPTBoundEntanglementConjecture : Prop :=
  ∃ (d d' : ℕ) (ρ : Matrix (Fin d × Fin d') (Fin d × Fin d') ℂ),
    ρ.PosSemidef ∧ ¬ Matrix.IsPPT ρ ∧ IsFiniteCopyUndistillable ρ

/-- **Undistillability of two-qutrit Werner states** (Dür, Cirac, Lewenstein, Bruß,
arXiv:quant-ph/9910022, Section VI: "we conjecture that for `d = 3` the states
`ρ_α` are non-distillable for `β ≤ 1/2`, while they have NPPT for `β > 0`").

The source parametrizes the family by its partial transpose,
`ρ^{T_A} = (Q - β P) / (8 - β)`, where `P` is the projection onto the maximally
entangled vector of `ℂ^3 ⊗ ℂ^3`, `Q = 1 - P`, and `0 ≤ β ≤ 2` (Section III). Since
the partial transpose of `P` is a third of the swap operator `F`, this is
`ρ = (1 - ((1 + β) / 3) F) / (8 - β)`. The positive factor `1 / (8 - β)` does not
affect undistillability and is omitted. -/
def WernerQutritUndistillabilityConjecture : Prop :=
  ∀ β : ℝ, 0 ≤ β → β ≤ 1 / 2 →
    IsFiniteCopyUndistillable
      ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) -
        (((1 + β) / 3 : ℝ) : ℂ) • Matrix.swapMatrix 3)

/-- The conjecture on two-qutrit Werner states contains the existence of undistillable
states whose partial transpose is not positive: the member `β = 1/2` of the family is
positive semidefinite, and its partial transpose has expectation `-3/2` in the
vector `∑ᵢ |ii⟩`. This is the clause "they have NPPT for `β > 0`" of
arXiv:quant-ph/9910022, Section VI, at `β = 1/2`. -/
theorem nptBoundEntanglementConjecture_of_wernerQutritUndistillabilityConjecture
    (h : WernerQutritUndistillabilityConjecture) : NPTBoundEntanglementConjecture := by
  have hhalf : (0 : ℂ) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.zero_le_real.mpr (by norm_num)
  refine ⟨3, 3, _, ?_, ?_, h (1 / 2) (by norm_num) le_rfl⟩
  · have h1 := (Matrix.PosSemidef.one (n := Fin 3 × Fin 3) (R := ℂ)).smul hhalf
    have h2 := (Matrix.one_sub_swapMatrix_posSemidef 3).smul hhalf
    convert h1.add h2 using 1
    push_cast
    module
  · intro hppt
    have hq := (Complex.le_def.mp
      (hppt.dotProduct_mulVec_nonneg (fun p => if p.1 = p.2 then 1 else 0))).1
    norm_num [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      Matrix.partialTransposeLeft_apply, Matrix.swapMatrix_apply] at hq

end QuantumInfo
