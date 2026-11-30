/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import QICLean.Algebra.Cohomology.LSymbol

/-!
# Finite-group generalized cocycles

This file formalizes the label-dependent coboundaries from arXiv:2502.20257,
lines 5914--5922, and proves that two successive coboundaries are trivial. It
also proves the finite-group power-trivialization lemma `lemma:G_cocycle`,
lines 5931--5948. For generalized 2-cocycles `Ωˣ_{g,h}` attached to an action
of a finite group `G` on a set `X` of labels, it constructs the regular-action
matrices

`Xˣ_g |k⟩ = Ω^{k⁻¹ • x}_{g,k} |gk⟩`

and uses their determinants to prove that `Ω ^ |G|` is a generalized
coboundary. No transitivity or finiteness assumption is imposed on `X`.

**Local fix (two-cochain coboundary index):** The source prints the ill-typed
factor `fˣ_{gh,x}` where the final group index must be `k`. The generalized
cocycle equation below uses the corrected factor `fˣ_{gh,k}`. See
`docs/paper-gaps/fbc25_two_cochain_coboundary_index_typo.tex`.

**Local fix (determinant numerator):** The determinant display in the source
repeats `det Xˣ_g`. Taking determinants of the preceding operator identity
gives `det X^{h • x}_g det Xˣ_h`. See
`docs/paper-gaps/fbc25_generalized_cocycle_determinant_typo.tex`.

Moved from TNLean, `TNLean/Algebra/GeneralizedCocycle.lean` at commit `49b78ed821`
(Apache-2.0).

## Main definitions

* `ActionTensorGauge.coboundary`: the generalized coboundary `dχ`.
* `LSymbol.coboundary`: the corrected two-index generalized coboundary `df`.
* `GeneralizedThreeCochain.coboundary`: the generalized coboundary of a
  label-dependent scalar three-cochain.
* `LSymbol.IsGeneralizedCocycle`: the equation `dΩ = 1`.
* `LSymbol.regularMatrix`: the regular-action matrix `Xˣ_g`.
* `LSymbol.determinantCochain`: the cochain `χˣ_g = det Xˣ_g`.
* `GeneralizedCohomology.mulOppositeAction`: scoped `MulDistribMulAction` of `Gᵐᵒᵖ`
  on `X → M` induced by a left action of `G` on `X`.
* `GeneralizedCohomology.toMulOppositeCochain`,
  `GeneralizedCohomology.gaugeToMulOppositeCochain`: argument-reversing reindexings
  of label-dependent 2- and 1-cochains to `Gᵐᵒᵖ`.
* `GeneralizedCohomology.H2Class`: the class of a generalized 2-cocycle in Mathlib's
  `groupCohomology.H2 (Rep.ofMulDistribMulAction Gᵐᵒᵖ (X → Units ℂ))`.

## Main results

* `ActionTensorGauge.isGeneralizedCocycle_coboundary`: `dχ` is a generalized
  2-cocycle.
* `GeneralizedThreeCochain.coboundary_coboundary`: `d(df) = 1`.
* `LSymbol.regularMatrix_mul`: `X^{h • x}_g Xˣ_h = Ωˣ_{g,h} Xˣ_{gh}`.
* `LSymbol.pow_card_eq_coboundary`: `Ω ^ |G| = dχ`.
* `GeneralizedCohomology.isGeneralizedCocycle_iff_isMulCocycle₂`,
  `GeneralizedCohomology.exists_coboundary_iff_isMulCoboundary₂`: identification of
  `LSymbol.IsGeneralizedCocycle` and `ActionTensorGauge.coboundary` with Mathlib's
  `groupCohomology.IsMulCocycle₂` / `IsMulCoboundary₂` on `Gᵐᵒᵖ` acting on `X → ℂˣ`.
* `GeneralizedCohomology.H2Class_eq_iff_exists_coboundary_div`,
  `GeneralizedCohomology.card_nsmul_H2Class_eq_zero`: classes in
  `groupCohomology.H2 (Rep.ofMulDistribMulAction Gᵐᵒᵖ (X → ℂˣ))`.
-/

variable {G : Type} {X : Type*} [Group G] [MulAction G X]

/-- Label-dependent scalar three-cochains `fˣ_{g,h,k}` for an action of `G` on `X`. -/
abbrev GeneralizedThreeCochain (G : Type) (X : Type*) := X → G → G → G → Units ℂ

/-- Label-dependent scalar four-cochains `fˣ_{g,h,k,l}` for an action of `G` on `X`. -/
abbrev GeneralizedFourCochain (G : Type) (X : Type*) := X → G → G → G → G → Units ℂ

namespace ActionTensorGauge

/-- The generalized coboundary of a label-dependent scalar one-cochain:

`(dχ)ˣ_{g,h} = χ^{h • x}_g χˣ_h / χˣ_{gh}`.

This is arXiv:2502.20257, lines 5914--5917. -/
def coboundary (χ : ActionTensorGauge G X) : LSymbol G X :=
  fun x g h => (χ g (h • x) * χ h x) / χ (g * h) x

end ActionTensorGauge

namespace LSymbol

/-- The generalized coboundary of a label-dependent scalar two-cochain:

`(df)ˣ_{g,h,k} = fˣ_{g,hk} fˣ_{h,k} / (f^{k • x}_{g,h} fˣ_{gh,k})`.

This is the locally corrected formula from arXiv:2502.20257, lines 5918--5921.
The source prints the label `x` in the final group-index position; see
`docs/paper-gaps/fbc25_two_cochain_coboundary_index_typo.tex`. -/
def coboundary (f : LSymbol G X) : GeneralizedThreeCochain G X :=
  fun x g h k => (f x g (h * k) * f x h k) / (f (k • x) g h * f x (g * h) k)

/-- A generalized scalar 2-cocycle is an L-symbol compatible with the constant
scalar 3-cochain one. Equivalently,

`Ωˣ_{g,hk} Ωˣ_{h,k} = Ω^{k • x}_{g,h} Ωˣ_{gh,k}`.

This is the equation `dΩ = 1` in arXiv:2502.20257, `lemma:G_cocycle`. -/
def IsGeneralizedCocycle (Ω : LSymbol G X) : Prop :=
  IsCompatible Ω (fun _ _ _ => 1)

end LSymbol

namespace ActionTensorGauge

/-- The generalized coboundary of a label-dependent scalar one-cochain is a
generalized scalar two-cocycle.

This is the one-index instance of `d(df) = 1` in arXiv:2502.20257, line 5922. -/
theorem isGeneralizedCocycle_coboundary (χ : ActionTensorGauge G X) :
    LSymbol.IsGeneralizedCocycle (coboundary χ) := by
  intro x g h k
  simp only [coboundary, mul_smul, one_mul, mul_assoc]
  apply Units.ext
  push_cast
  field_simp

end ActionTensorGauge

namespace GeneralizedThreeCochain

/-- The generalized coboundary of a label-dependent scalar three-cochain:

`(dω)ˣ_{g,h,k,l} = ω^{l • x}_{g,h,k} ωˣ_{g,hk,l} ωˣ_{h,k,l} /
  (ωˣ_{gh,k,l} ωˣ_{g,h,kl})`.

This spells out the three-to-four-cochain instance needed to state the identity
`d(df) = 1` in arXiv:2502.20257, line 5922. -/
def coboundary (ω : GeneralizedThreeCochain G X) : GeneralizedFourCochain G X :=
  fun x g h k l =>
    (ω (l • x) g h k * ω x g (h * k) l * ω x h k l) /
      (ω x (g * h) k l * ω x g h (k * l))

/-- Two successive label-dependent scalar coboundaries are trivial:
`d(df) = 1`.

This is arXiv:2502.20257, line 5922, using the corrected two-index coboundary
recorded in `docs/paper-gaps/fbc25_two_cochain_coboundary_index_typo.tex`. -/
theorem coboundary_coboundary (f : LSymbol G X) :
    coboundary (LSymbol.coboundary f) = 1 := by
  funext x g h k l
  simp only [coboundary, LSymbol.coboundary, Pi.one_apply, mul_smul, mul_assoc]
  apply Units.ext
  push_cast
  field_simp

end GeneralizedThreeCochain

namespace LSymbol

/-- The regular-action matrix from arXiv:2502.20257, `lemma:G_cocycle`:

`Xˣ_g |k⟩ = Ω^{k⁻¹ • x}_{g,k} |gk⟩`.

Rows and columns are indexed by `G`; thus the entry in row `i` and column `k`
is nonzero exactly when `i = gk`. -/
noncomputable def regularMatrix (Ω : LSymbol G X) (g : G) (x : X) : Matrix G G ℂ := by
  classical
  exact fun i k => if i = g * k then (Ω (k⁻¹ • x) g k : ℂ) else 0

/-- The nonzero entry of a generalized-cocycle regular-action matrix. -/
theorem regularMatrix_apply_of_eq (Ω : LSymbol G X) (g i k : G) (x : X)
    (hi : i = g * k) :
    regularMatrix Ω g x i k = (Ω (k⁻¹ • x) g k : ℂ) := by
  classical
  simp [regularMatrix, hi]

/-- Every other entry of a generalized-cocycle regular-action matrix vanishes. -/
theorem regularMatrix_apply_of_ne (Ω : LSymbol G X) (g i k : G) (x : X)
    (hi : i ≠ g * k) : regularMatrix Ω g x i k = 0 := by
  classical
  simp [regularMatrix, hi]

/-- The permutation factor in the regular-action matrix. The inverse is forced
by Mathlib's row-to-column convention for permutation matrices. -/
noncomputable def regularPermutationMatrix (g : G) : Matrix G G ℂ := by
  classical
  exact Equiv.Perm.permMatrix ℂ (Equiv.mulLeft g⁻¹)

/-- The diagonal coefficient factor in the regular-action matrix. -/
noncomputable def regularDiagonal (Ω : LSymbol G X) (g : G) (x : X) : Matrix G G ℂ := by
  classical
  exact Matrix.diagonal (fun k => (Ω (k⁻¹ • x) g k : ℂ))

/-- The regular-action matrix is a permutation matrix times its diagonal
coefficient matrix. -/
theorem regularMatrix_eq_permutation_mul_diagonal [Fintype G]
    (Ω : LSymbol G X) (g : G) (x : X) :
    regularMatrix Ω g x = regularPermutationMatrix g * regularDiagonal Ω g x := by
  classical
  ext i k
  by_cases hi : i = g * k
  · subst i
    simp [regularMatrix, regularPermutationMatrix, regularDiagonal, Matrix.mul_apply]
  · have hi' : g⁻¹ * i ≠ k := by
      intro hik
      apply hi
      calc
        i = g * (g⁻¹ * i) := by simp
        _ = g * k := by rw [hik]
    simp [regularMatrix, regularPermutationMatrix, regularDiagonal, Matrix.mul_apply, hi, hi']

/-- The generalized cocycle equation gives the projective multiplication law
for the regular-action matrices:

`X^{h • x}_g Xˣ_h = Ωˣ_{g,h} Xˣ_{gh}`.

This is arXiv:2502.20257, `lemma:G_cocycle`, lines 5941--5943. -/
theorem regularMatrix_mul [Fintype G] {Ω : LSymbol G X}
    (hΩ : IsGeneralizedCocycle Ω) (x : X) (g h : G) :
    regularMatrix Ω g (h • x) * regularMatrix Ω h x =
      (Ω x g h : ℂ) • regularMatrix Ω (g * h) x := by
  classical
  ext i k
  rw [Matrix.mul_apply, Fintype.sum_eq_single (h * k)]
  · rw [regularMatrix_apply_of_eq Ω h (h * k) k x rfl]
    change regularMatrix Ω g (h • x) i (h * k) * (Ω (k⁻¹ • x) h k : ℂ) =
      (Ω x g h : ℂ) * regularMatrix Ω (g * h) x i k
    by_cases hi : i = g * (h * k)
    · rw [regularMatrix_apply_of_eq Ω g i (h * k) (h • x) hi,
        regularMatrix_apply_of_eq Ω (g * h) i k x (by simpa only [mul_assoc] using hi)]
      have hcocycle := congrArg Units.val (hΩ (k⁻¹ • x) g h k)
      push_cast at hcocycle
      simpa [mul_inv_rev, mul_smul] using hcocycle
    · rw [regularMatrix_apply_of_ne Ω g i (h * k) (h • x) hi,
        regularMatrix_apply_of_ne Ω (g * h) i k x (by simpa only [mul_assoc] using hi)]
      simp
  · intro j hj
    rw [regularMatrix_apply_of_ne Ω h j k x hj]
    simp

/-- The determinant of a regular-action matrix, defined without exposing a
choice of decidable equality on `G`. -/
noncomputable def regularDeterminant [Fintype G] (Ω : LSymbol G X) (g : G) (x : X) : ℂ := by
  classical
  exact (regularMatrix Ω g x).det

/-- Every regular-action matrix has nonzero determinant. The proof uses the
permutation-times-diagonal factorization from the source construction. -/
theorem regularDeterminant_ne_zero [Fintype G] (Ω : LSymbol G X) (g : G) (x : X) :
    regularDeterminant Ω g x ≠ 0 := by
  classical
  change (regularMatrix Ω g x).det ≠ 0
  rw [regularMatrix_eq_permutation_mul_diagonal, Matrix.det_mul]
  simp only [regularPermutationMatrix, regularDiagonal, Matrix.det_permutation,
    Matrix.det_diagonal]
  apply mul_ne_zero
  · exact_mod_cast Units.ne_zero (Equiv.Perm.sign (Equiv.mulLeft g⁻¹))
  · exact Finset.prod_ne_zero_iff.mpr fun k _ => Units.ne_zero (Ω (k⁻¹ • x) g k)

/-- The label-dependent determinant cochain from arXiv:2502.20257,
`lemma:G_cocycle`: `χˣ_g = det Xˣ_g`. -/
noncomputable def determinantCochain [Fintype G] (Ω : LSymbol G X) :
    ActionTensorGauge G X :=
  fun g x => Units.mk0 (regularDeterminant Ω g x) (regularDeterminant_ne_zero Ω g x)

/-- Apply form of finite-group power trivialization:

`(Ωˣ_{g,h})^|G| = (dχ)ˣ_{g,h}` for `χˣ_g = det Xˣ_g`.

This is arXiv:2502.20257, `lemma:G_cocycle`. The determinant numerator is the
locally corrected `det X^{h • x}_g det Xˣ_h`. -/
theorem pow_card_eq_coboundary_apply [Fintype G] {Ω : LSymbol G X}
    (hΩ : IsGeneralizedCocycle Ω) (x : X) (g h : G) :
    Ω x g h ^ Fintype.card G =
      ActionTensorGauge.coboundary (determinantCochain Ω) x g h := by
  classical
  apply Units.ext
  change (Ω x g h : ℂ) ^ Fintype.card G =
    (regularDeterminant Ω g (h • x) * regularDeterminant Ω h x) /
      regularDeterminant Ω (g * h) x
  have hdet := congrArg Matrix.det (regularMatrix_mul hΩ x g h)
  rw [Matrix.det_mul, Matrix.det_smul] at hdet
  change regularDeterminant Ω g (h • x) * regularDeterminant Ω h x =
    (Ω x g h : ℂ) ^ Fintype.card G * regularDeterminant Ω (g * h) x at hdet
  apply (eq_div_iff (regularDeterminant_ne_zero Ω (g * h) x)).2
  exact hdet.symm

/-- For a finite group, the `|G|`-th power of every generalized scalar
2-cocycle is the generalized coboundary of its determinant cochain.

This is arXiv:2502.20257, `lemma:G_cocycle`. -/
theorem pow_card_eq_coboundary [Fintype G] {Ω : LSymbol G X}
    (hΩ : IsGeneralizedCocycle Ω) :
    Ω ^ Fintype.card G = ActionTensorGauge.coboundary (determinantCochain Ω) := by
  funext x g h
  exact pow_card_eq_coboundary_apply hΩ x g h

end LSymbol

/-! ### Identification with Mathlib's group cohomology on `Gᵐᵒᵖ`

The generalized cocycle equation
`Ωˣ_{g,hk} Ωˣ_{h,k} = Ω^{k • x}_{g,h} Ωˣ_{gh,k}` and coboundary
`(dχ)ˣ_{g,h} = χ^{h • x}_g χˣ_h / χˣ_{gh}` are Mathlib's multiplicative
2-cocycle and 2-coboundary equations for the opposite group `Gᵐᵒᵖ` acting on
the commutative coefficient group `X → Units ℂ` by `(op g • f) x = f (g • x)`. -/

namespace GeneralizedCohomology

set_option warn.classDefReducibility false in
/-- The left action of the opposite group `Gᵐᵒᵖ` on `X → M` induced by a left action of `G` on `X`,
for any commutative coefficient group `M`: `(op g • f) x = f (g • x)`. It is scoped so it does not
compete with other actions on functions into `M`. -/
@[scoped instance] def mulOppositeAction {G : Type*} {X : Type*} {M : Type*}
    [Group G] [MulAction G X] [CommGroup M] :
    MulDistribMulAction Gᵐᵒᵖ (X → M) where
  smul a f x := f (MulOpposite.unop a • x)
  one_smul f := funext fun x => by
    change f ((1 : G) • x) = f x
    rw [one_smul]
  mul_smul a b f := funext fun x => by
    change f ((MulOpposite.unop b * MulOpposite.unop a) • x) =
      f (MulOpposite.unop b • (MulOpposite.unop a • x))
    rw [mul_smul]
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

/-- Reindex a label-dependent two-cochain `Ω : LSymbol G X` as a two-cochain on `Gᵐᵒᵖ` with
coefficients in `X → Units ℂ`, reversing the two group arguments:
`toMulOppositeCochain Ω (op h, op g) x = Ω x g h`. -/
def toMulOppositeCochain (Ω : LSymbol G X) : Gᵐᵒᵖ × Gᵐᵒᵖ → (X → Units ℂ) :=
  fun p x => Ω x (MulOpposite.unop p.2) (MulOpposite.unop p.1)

/-- Reindex a label-dependent one-cochain `χ : ActionTensorGauge G X` as a one-cochain on `Gᵐᵒᵖ`
with coefficients in `X → Units ℂ`. -/
def gaugeToMulOppositeCochain (χ : ActionTensorGauge G X) : Gᵐᵒᵖ → (X → Units ℂ) :=
  fun a x => χ (MulOpposite.unop a) x

omit [Group G] [MulAction G X] in
@[simp]
theorem toMulOppositeCochain_apply (Ω : LSymbol G X) (a b : Gᵐᵒᵖ) (x : X) :
    toMulOppositeCochain Ω (a, b) x = Ω x (MulOpposite.unop b) (MulOpposite.unop a) :=
  rfl

omit [Group G] [MulAction G X] in
@[simp]
theorem toMulOppositeCochain_one :
    toMulOppositeCochain (1 : LSymbol G X) = 1 :=
  rfl

omit [Group G] [MulAction G X] in
@[simp]
theorem toMulOppositeCochain_mul (Ω₁ Ω₂ : LSymbol G X) :
    toMulOppositeCochain (Ω₁ * Ω₂) =
      toMulOppositeCochain Ω₁ * toMulOppositeCochain Ω₂ :=
  rfl

omit [Group G] [MulAction G X] in
@[simp]
theorem toMulOppositeCochain_div (Ω₁ Ω₂ : LSymbol G X) :
    toMulOppositeCochain (Ω₁ / Ω₂) =
      toMulOppositeCochain Ω₁ / toMulOppositeCochain Ω₂ :=
  rfl

omit [Group G] [MulAction G X] in
@[simp]
theorem toMulOppositeCochain_pow (Ω : LSymbol G X) (n : ℕ) :
    toMulOppositeCochain (Ω ^ n) = toMulOppositeCochain Ω ^ n :=
  rfl

/-- `LSymbol.IsGeneralizedCocycle` is equivalent to Mathlib's `groupCohomology.IsMulCocycle₂`
for the opposite-group action of `Gᵐᵒᵖ` on `X → Units ℂ`. -/
theorem isGeneralizedCocycle_iff_isMulCocycle₂ (Ω : LSymbol G X) :
    LSymbol.IsGeneralizedCocycle Ω ↔
      groupCohomology.IsMulCocycle₂ (toMulOppositeCochain Ω) := by
  constructor
  · intro hΩ a b c
    funext x
    change Ω x (MulOpposite.unop c) (MulOpposite.unop b * MulOpposite.unop a) *
        Ω x (MulOpposite.unop b) (MulOpposite.unop a) =
      Ω (MulOpposite.unop a • x) (MulOpposite.unop c) (MulOpposite.unop b) *
        Ω x (MulOpposite.unop c * MulOpposite.unop b) (MulOpposite.unop a)
    simpa only [one_mul] using
      hΩ x (MulOpposite.unop c) (MulOpposite.unop b) (MulOpposite.unop a)
  · intro hΩ x g h k
    have hEq := congrFun (hΩ (MulOpposite.op k) (MulOpposite.op h) (MulOpposite.op g)) x
    change Ω x g (h * k) * Ω x h k = Ω (k • x) g h * Ω x (g * h) k at hEq
    simpa only [one_mul] using hEq

/-- Being a generalized coboundary `Ω = ActionTensorGauge.coboundary χ` is equivalent to
Mathlib's `groupCohomology.IsMulCoboundary₂` on `Gᵐᵒᵖ` with coefficients in `X → Units ℂ`. -/
theorem exists_coboundary_iff_isMulCoboundary₂ (Ω : LSymbol G X) :
    (∃ χ : ActionTensorGauge G X, Ω = ActionTensorGauge.coboundary χ) ↔
      groupCohomology.IsMulCoboundary₂ (toMulOppositeCochain Ω) := by
  constructor
  · rintro ⟨χ, rfl⟩
    refine ⟨gaugeToMulOppositeCochain χ, fun a b => funext fun x => ?_⟩
    change χ (MulOpposite.unop b) (MulOpposite.unop a • x) /
        χ (MulOpposite.unop b * MulOpposite.unop a) x * χ (MulOpposite.unop a) x =
      (χ (MulOpposite.unop b) (MulOpposite.unop a • x) * χ (MulOpposite.unop a) x) /
        χ (MulOpposite.unop b * MulOpposite.unop a) x
    rw [div_mul_eq_mul_div]
  · rintro ⟨φ, hφ⟩
    refine ⟨fun g x => φ (MulOpposite.op g) x, funext fun x => funext fun g => funext fun h => ?_⟩
    have hEq := congrFun (hφ (MulOpposite.op h) (MulOpposite.op g)) x
    change φ (MulOpposite.op g) (h • x) / φ (MulOpposite.op (g * h)) x *
        φ (MulOpposite.op h) x = Ω x g h at hEq
    rw [div_mul_eq_mul_div] at hEq
    exact hEq.symm

/-- Every generalized coboundary defines a Mathlib multiplicative 2-coboundary on `Gᵐᵒᵖ`. -/
theorem isMulCoboundary₂_coboundary (χ : ActionTensorGauge G X) :
    groupCohomology.IsMulCoboundary₂ (toMulOppositeCochain (ActionTensorGauge.coboundary χ)) :=
  (exists_coboundary_iff_isMulCoboundary₂ _).mp ⟨χ, rfl⟩

/-! Mathlib's `Rep.ofMulDistribMulAction` and low-degree cohomology comparison theorems place the
acting group `Gᵐᵒᵖ` and the coefficient module `X → Units ℂ` in the same universe (`Type`), so the
`H2` theorems below fix `X : Type` (matching `G : Type` at the top of the file). -/

section H2

variable {X : Type} [MulAction G X]

/-- The class of a generalized 2-cocycle in Mathlib's degree-two group cohomology
`H²(Gᵐᵒᵖ, X → Units ℂ)`. -/
noncomputable def H2Class {Ω : LSymbol G X} (hΩ : LSymbol.IsGeneralizedCocycle Ω) :
    groupCohomology.H2 (Rep.ofMulDistribMulAction Gᵐᵒᵖ (X → Units ℂ)) :=
  groupCohomology.H2π (Rep.ofMulDistribMulAction Gᵐᵒᵖ (X → Units ℂ))
    (groupCohomology.cocyclesOfIsMulCocycle₂
      ((isGeneralizedCocycle_iff_isMulCocycle₂ Ω).mp hΩ))

/-- Two generalized 2-cocycles have the same class in `H²(Gᵐᵒᵖ, X → Units ℂ)` if and only if
their ratio is a generalized coboundary. -/
theorem H2Class_eq_iff_exists_coboundary_div {Ω₁ Ω₂ : LSymbol G X}
    (h₁ : LSymbol.IsGeneralizedCocycle Ω₁) (h₂ : LSymbol.IsGeneralizedCocycle Ω₂) :
    H2Class h₁ = H2Class h₂ ↔
      ∃ χ : ActionTensorGauge G X, Ω₁ / Ω₂ = ActionTensorGauge.coboundary χ := by
  rw [H2Class, H2Class, groupCohomology.H2π_eq_iff, exists_coboundary_iff_isMulCoboundary₂,
    toMulOppositeCochain_div]
  constructor
  · intro h
    exact groupCohomology.isMulCoboundary₂_of_mem_coboundaries₂
      (G := Gᵐᵒᵖ) (M := X → Units ℂ) _ h
  · intro h
    exact (groupCohomology.coboundariesOfIsMulCoboundary₂ h).property

/-- A generalized 2-cocycle has zero class in `H²(Gᵐᵒᵖ, X → Units ℂ)` if and only if it is a
generalized coboundary. -/
theorem H2Class_eq_zero_iff_exists_coboundary {Ω : LSymbol G X}
    (hΩ : LSymbol.IsGeneralizedCocycle Ω) :
    H2Class hΩ = 0 ↔ ∃ χ : ActionTensorGauge G X, Ω = ActionTensorGauge.coboundary χ := by
  rw [H2Class, groupCohomology.H2π_eq_zero_iff, exists_coboundary_iff_isMulCoboundary₂]
  constructor
  · intro h
    exact groupCohomology.isMulCoboundary₂_of_mem_coboundaries₂
      (G := Gᵐᵒᵖ) (M := X → Units ℂ) _ h
  · intro h
    exact (groupCohomology.coboundariesOfIsMulCoboundary₂ h).property

/-- In `H²(Gᵐᵒᵖ, X → Units ℂ)`, the `|G|`-multiple of the class of every generalized 2-cocycle
for a finite group vanishes (`LSymbol.pow_card_eq_coboundary`). -/
theorem card_nsmul_H2Class_eq_zero [Fintype G] {Ω : LSymbol G X}
    (hΩ : LSymbol.IsGeneralizedCocycle Ω) :
    Fintype.card G • H2Class hΩ = 0 := by
  have hpow : LSymbol.IsGeneralizedCocycle (Ω ^ Fintype.card G) := by
    rw [LSymbol.pow_card_eq_coboundary hΩ]
    exact ActionTensorGauge.isGeneralizedCocycle_coboundary _
  have hcocycles :
      Fintype.card G •
          groupCohomology.cocyclesOfIsMulCocycle₂
            ((isGeneralizedCocycle_iff_isMulCocycle₂ Ω).mp hΩ) =
        groupCohomology.cocyclesOfIsMulCocycle₂
          ((isGeneralizedCocycle_iff_isMulCocycle₂ (Ω ^ Fintype.card G)).mp hpow) := by
    ext a b
    change Additive.ofMul (toMulOppositeCochain Ω (a, b) ^ Fintype.card G) =
      Additive.ofMul (toMulOppositeCochain (Ω ^ Fintype.card G) (a, b))
    rw [toMulOppositeCochain_pow]
    rfl
  have hsmul : Fintype.card G • H2Class hΩ = H2Class hpow := by
    rw [H2Class, H2Class, ← map_nsmul, hcocycles]
  rw [hsmul, H2Class_eq_zero_iff_exists_coboundary hpow]
  exact ⟨LSymbol.determinantCochain Ω, LSymbol.pow_card_eq_coboundary hΩ⟩

end H2

end GeneralizedCohomology

