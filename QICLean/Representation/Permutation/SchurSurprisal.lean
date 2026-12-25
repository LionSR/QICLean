/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Projection.PosSemidefSupport
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import QICLean.Spectral.Projection.ShiftedDensityTruncation
public import QICLean.Analysis.FunctionalCalculus.OrthogonalResolution
public import QICLean.Representation.Permutation.IsotypicDimension
import QICLean.Representation.Permutation.CommutantDimension
import QICLean.Analysis.FunctionalCalculus.OrthogonalResolutionCfc
import QICLean.Analysis.FunctionalCalculus.TraceCFC

/-!
# The label observable bounds the surprisal of permutation-invariant states

This file proves part 5 of Lemma 6.1 (`lem:schur`) of the area-law paper
(*A two-dimensional area law from a global spectral gap*, `05-replicas.tex`,
lines 124–130, with proof at lines 223–235). Let `ρ` be **any** permutation-invariant
density matrix on `Q^{⊗k}`, not necessarily a tensor power, and let `L_ρ = -log ρ` on
its support. Then the label observable `F_Q = ∑_λ (log d_λ) π^λ` commutes with `ρ`,
`0 ≤ F_Q ≤ L_ρ` on the support of `ρ`, and for `0 ≤ b ≤ 1`
`Tr ρ exp(b (L_ρ - F_Q)) ≤ (k+1)^{q²}`, where `q = dim Q`.

The polynomial is explicit and does not depend on `ρ`. The general statements hold for
every permutation representation of a finite group, with the polynomial replaced by the
total multiplicity `∑_λ m_λ`.

## Method

The spectral projections `E_u` of `ρ` commute with the label projectors `π^λ`, so the
products `E_u π^λ` form an orthogonal resolution of the identity. Every operator in the
statement is a function of this resolution, and the trace is the weighted sum
`∑_{u,λ} w(u,λ) tr(E_u π^λ)`. The range of `E_u π^λ` is an invariant subspace of the
`λ`-isotypic component, so when nonzero its dimension is at least `d_λ`; with `tr ρ = 1`
this gives `u d_λ ≤ 1`, the eigenvalue repetition of the paper.

Here `log 0 = 0`, so `-CFC.log ρ` is `-log ρ` on the support of `ρ` and zero on its
kernel, which is the paper's `L_ρ`.

## Main declarations

* `PermutationRepresentation.mul_dim_le_one_of_ne_zero` — the eigenvalue repetition.
* `PermutationRepresentation.posSemidef_labelEntropy` — `0 ≤ F`.
* `PermutationRepresentation.supportProj_mul_labelEntropy_mul_supportProj_le` —
  `F ≤ L_ρ` on the support of `ρ`.
* `PermutationRepresentation.re_trace_mul_exp_le_sum_multiplicity` — the moment bound.
* `TensorPower.re_trace_mul_exp_le` — **Lemma 6.1(5)** on `(ℂ^q)^{⊗k}`.
* `PermutationRepresentation.labelCutoff_eq_spectralProjectionGE`: the closed spectral cutoff of the
  Schur-label observable.
* `PermutationRepresentation.labelCutoff`,
  `PermutationRepresentation.re_trace_mul_one_sub_labelCutoff_le`: supported spectral tails of Schur
  labels.
-/

@[expose] public section

section SchurSurprisal

open MonoidAlgebra Matrix Module
open scoped ComplexOrder MatrixOrder

namespace PermutationRepresentation

variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [DecidableEq X]
  (φ : G →* Equiv.Perm X)

/-- The label projectors form an orthogonal resolution of the identity. -/
theorem isOrthogonalResolution_labelProj :
    IsOrthogonalResolution fun l : IrrepLabel G => labelProj φ l where
  mul_eq := labelProj_mul_labelProj φ
  sum_eq := sum_labelProj φ

theorem labelObservable_eq_hom (f : IrrepLabel G → ℝ) :
    labelObservable φ f = (isOrthogonalResolution_labelProj φ).hom fun l => (f l : ℂ) := by
  rw [IsOrthogonalResolution.hom_apply, labelObservable]

omit [Fintype G] in
/-- **Three commuting label resolutions.** If the label projections of three permutation
representations on the same space commute pairwise, the products `π^α π^β π^γ` form an
orthogonal resolution of the identity by Hermitian projections, and a function of one of the three
labels is the corresponding function of that representation's label projections. -/
theorem exists_labelResolution_three {G₁ G₂ G₃ : Type*} [Group G₁] [Fintype G₁] [Group G₂]
    [Fintype G₂] [Group G₃] [Fintype G₃] {φ₁ : G₁ →* Equiv.Perm X} {φ₂ : G₂ →* Equiv.Perm X}
    {φ₃ : G₃ →* Equiv.Perm X}
    (h₁₂ : ∀ a b, Commute (labelProj φ₁ a) (labelProj φ₂ b))
    (h₁₃ : ∀ a c, Commute (labelProj φ₁ a) (labelProj φ₃ c))
    (h₂₃ : ∀ b c, Commute (labelProj φ₂ b) (labelProj φ₃ c)) :
    ∃ R : IsOrthogonalResolution fun p : (IrrepLabel G₁ × IrrepLabel G₂) × IrrepLabel G₃ =>
        labelProj φ₁ p.1.1 * labelProj φ₂ p.1.2 * labelProj φ₃ p.2,
      (∀ p : (IrrepLabel G₁ × IrrepLabel G₂) × IrrepLabel G₃,
        (labelProj φ₁ p.1.1 * labelProj φ₂ p.1.2 * labelProj φ₃ p.2).IsHermitian) ∧
      (∀ f, R.hom (fun p => f p.1.1) = (isOrthogonalResolution_labelProj φ₁).hom f) ∧
      (∀ f, R.hom (fun p => f p.1.2) = (isOrthogonalResolution_labelProj φ₂).hom f) ∧
      (∀ f, R.hom (fun p => f p.2) = (isOrthogonalResolution_labelProj φ₃).hom f) := by
  let h₁ := isOrthogonalResolution_labelProj φ₁
  let h₂ := isOrthogonalResolution_labelProj φ₂
  let h₃ := isOrthogonalResolution_labelProj φ₃
  let h₁₂' := h₁.prod h₂ h₁₂
  let R := h₁₂'.prod h₃ fun p c => (h₁₃ p.1 c).mul_left (h₂₃ p.2 c)
  refine ⟨R, fun p => ?_, fun f => ?_, fun f => ?_, h₁₂'.prod_hom_snd h₃ R⟩
  · exact (((isHermitian_labelProj φ₁ _).commute_iff (isHermitian_labelProj φ₂ _)).mp
      (h₁₂ _ _)).commute_iff (isHermitian_labelProj φ₃ _) |>.mp ((h₁₃ _ _).mul_left (h₂₃ _ _))
  · exact (h₁₂'.prod_hom_fst h₃ R _).trans (h₁.prod_hom_fst h₂ h₁₂' f)
  · exact (h₁₂'.prod_hom_fst h₃ R _).trans (h₁.prod_hom_snd h₂ h₁₂' f)

variable {φ} in
theorem labelObservable_mul_inv {f : IrrepLabel G → ℝ} (hf : ∀ l, f l ≠ 0) :
    labelObservable φ f * labelObservable φ (fun l => (f l)⁻¹) = 1 := by
  rw [labelObservable_eq_hom, labelObservable_eq_hom, ← map_mul,
    ← map_one (isOrthogonalResolution_labelProj φ).hom]
  congr 1
  ext l
  simp [hf l]

/-- The inverse of a label observable with nonzero values is the label observable of the
reciprocal. -/
theorem labelObservable_inv {f : IrrepLabel G → ℝ} (hf : ∀ l, f l ≠ 0) :
    (labelObservable φ f)⁻¹ = labelObservable φ fun l => (f l)⁻¹ :=
  Matrix.inv_eq_right_inv (labelObservable_mul_inv hf)

theorem labelObservable_mul_inv_self {f : IrrepLabel G → ℝ} (hf : ∀ l, f l ≠ 0) :
    labelObservable φ f * (labelObservable φ f)⁻¹ = 1 := by
  rw [labelObservable_inv φ hf, labelObservable_mul_inv hf]

theorem labelObservable_inv_mul_self {f : IrrepLabel G → ℝ} (hf : ∀ l, f l ≠ 0) :
    (labelObservable φ f)⁻¹ * labelObservable φ f = 1 :=
  mul_eq_one_comm.mp (labelObservable_mul_inv_self φ hf)

/-- `0 ≤ F`: the label observable is positive semidefinite (`05-replicas.tex`,
line 127). -/
theorem posSemidef_labelEntropy : (labelEntropy φ).PosSemidef := by
  rw [labelEntropy, labelObservable_eq_hom]
  exact (isOrthogonalResolution_labelProj φ).posSemidef_hom (isHermitian_labelProj φ)
    fun l => Real.log_nonneg (by exact_mod_cast l.dim_pos)

/-- The scalar estimate behind the moment bound: for `0 < t ≤ 1` and `b ≤ 1`,
`t · exp(-b log t) ≤ 1`. -/
theorem _root_.Real.mul_exp_neg_mul_log_le_one {t b : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hb1 : b ≤ 1) :
    t * Real.exp (-(b * Real.log t)) ≤ 1 := by
  rw [← Real.exp_log ht, Real.log_exp, ← Real.exp_add]
  apply Real.exp_le_one_iff.mpr
  have := Real.log_nonpos ht.le ht1
  nlinarith

variable {φ} {ρ : Matrix X X ℂ} (hρ : ρ.PosSemidef) (hinv : ∀ g, Commute (permOp φ g) ρ)
include hρ hinv

omit hρ in
/-- The label observable commutes with every permutation-invariant matrix
(`05-replicas.tex`, line 126). -/
theorem commute_labelEntropy : Commute (labelEntropy φ) ρ :=
  commute_labelObservable_of_forall_commute φ hinv _

theorem commute_spectralProj_labelProj (u : ℝ) (l : IrrepLabel G) :
    Commute (hρ.isHermitian.spectralProj u) (labelProj φ l) :=
  hρ.isHermitian.commute_spectralProj (commute_labelProj_of_forall_commute φ hinv l).symm u

/-- The joint resolution `E_u π^λ` of a permutation-invariant positive semidefinite
matrix and the label projectors. -/
theorem isOrthogonalResolution_joint :
    IsOrthogonalResolution fun p : hρ.isHermitian.eigenvalueSet × IrrepLabel G =>
      hρ.isHermitian.spectralProj p.1 * labelProj φ p.2 :=
  hρ.isHermitian.isOrthogonalResolution_spectralProj.prod (isOrthogonalResolution_labelProj φ)
    fun u l => commute_spectralProj_labelProj hρ hinv u l

/-- The joint projections are Hermitian. -/
theorem isHermitian_joint (p : hρ.isHermitian.eigenvalueSet × IrrepLabel G) :
    (hρ.isHermitian.spectralProj p.1 * labelProj φ p.2).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, (isHermitian_labelProj φ p.2).eq,
    (hρ.isHermitian.isHermitian_spectralProj p.1).eq]
  exact (commute_spectralProj_labelProj hρ hinv p.1 p.2).eq.symm

/-- Functions of the eigenvalue factor of the joint resolution. -/
theorem joint_hom_fst (f : ℝ → ℝ) :
    (isOrthogonalResolution_joint hρ hinv).hom (fun p => (f p.1 : ℂ)) = hρ.isHermitian.cfc f :=
  (hρ.isHermitian.isOrthogonalResolution_spectralProj.prod_hom_fst
    (isOrthogonalResolution_labelProj φ) (isOrthogonalResolution_joint hρ hinv)
    fun u => (f u : ℂ)).trans (hρ.isHermitian.cfc_eq_hom f).symm

/-- `ρ` is the eigenvalue function of the joint resolution. -/
theorem eq_joint_hom :
    ρ = (isOrthogonalResolution_joint hρ hinv).hom fun p => ((p.1 : ℝ) : ℂ) :=
  hρ.isHermitian.eq_hom.trans
    (hρ.isHermitian.isOrthogonalResolution_spectralProj.prod_hom_fst
      (isOrthogonalResolution_labelProj φ) (isOrthogonalResolution_joint hρ hinv)
      fun u => ((u : ℝ) : ℂ)).symm

/-- Functions of the label factor of the joint resolution. -/
theorem joint_hom_snd (f : IrrepLabel G → ℝ) :
    (isOrthogonalResolution_joint hρ hinv).hom (fun p => (f p.2 : ℂ)) = labelObservable φ f :=
  (hρ.isHermitian.isOrthogonalResolution_spectralProj.prod_hom_snd
    (isOrthogonalResolution_labelProj φ) (isOrthogonalResolution_joint hρ hinv)
    fun l => (f l : ℂ)).trans (labelObservable_eq_hom φ f).symm

/-- The trace of a joint projection is the dimension of its range. -/
theorem trace_joint (p : hρ.isHermitian.eigenvalueSet × IrrepLabel G) :
    (hρ.isHermitian.spectralProj p.1 * labelProj φ p.2).trace =
      finrank ℂ (LinearMap.range (toLin' (hρ.isHermitian.spectralProj p.1 * labelProj φ p.2))) :=
  trace_eq_finrank_range_of_mul_self ((isOrthogonalResolution_joint hρ hinv).mul_self p)

/-- A nonzero joint projection has rank at least `d_λ`: its range is an invariant
subspace of the `λ`-isotypic component. -/
theorem dim_le_finrank_joint (p : hρ.isHermitian.eigenvalueSet × IrrepLabel G)
    (hp : hρ.isHermitian.spectralProj p.1 * labelProj φ p.2 ≠ 0) :
    p.2.dim ≤ finrank ℂ
      (LinearMap.range (toLin' (hρ.isHermitian.spectralProj p.1 * labelProj φ p.2))) := by
  set P := hρ.isHermitian.spectralProj p.1 * labelProj φ p.2
  have hPg : ∀ g, Commute (permOp φ g) P := fun g =>
    (((hρ.isHermitian.commute_spectralProj (hinv g).symm p.1).symm).mul_right
      (commute_labelProj_permOp φ p.2 g).symm)
  refine dim_le_finrank_of_invariant φ p.2 (fun g w hw => ?_) (fun w hw => ?_) ?_
  · obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hw
    refine LinearMap.mem_range.mpr ⟨permOp φ g *ᵥ v, ?_⟩
    change P *ᵥ (permOp φ g *ᵥ v) = permOp φ g *ᵥ (P *ᵥ v)
    simp only [mulVec_mulVec, (hPg g).eq]
  · obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hw
    change labelProj φ p.2 *ᵥ (P *ᵥ v) = P *ᵥ v
    simp only [mulVec_mulVec, P]
    rw [← mul_assoc, ← (commute_spectralProj_labelProj hρ hinv p.1 p.2).eq, mul_assoc,
      labelProj_mul_self, (commute_spectralProj_labelProj hρ hinv p.1 p.2).eq]
  · rw [Ne, LinearMap.range_eq_bot, ← map_zero toLin', toLin'.injective.eq_iff]
    exact hp

omit [Fintype G] hinv in
theorem eigenvalue_nonneg (u : hρ.isHermitian.eigenvalueSet) : 0 ≤ (u : ℝ) := by
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp u.property
  rw [← hi]
  exact hρ.eigenvalues_nonneg i

omit hinv in
/-- The trace weight `u · rank(E_u π^λ)` of a joint projection. -/
noncomputable def jointWeight (p : hρ.isHermitian.eigenvalueSet × IrrepLabel G) : ℝ :=
  (p.1 : ℝ) * finrank ℂ
    (LinearMap.range (toLin' (hρ.isHermitian.spectralProj p.1 * labelProj φ p.2)))

omit hinv in
theorem jointWeight_nonneg (p : hρ.isHermitian.eigenvalueSet × IrrepLabel G) :
    0 ≤ jointWeight (φ := φ) hρ p :=
  mul_nonneg (eigenvalue_nonneg hρ p.1) (Nat.cast_nonneg _)

/-- `Re tr(ρ f(E, π)) = ∑_p u_p rank(E_u π^λ) f(p)` on the joint resolution. -/
theorem re_trace_mul_joint_hom (f : hρ.isHermitian.eigenvalueSet × IrrepLabel G → ℝ) :
    (ρ * (isOrthogonalResolution_joint hρ hinv).hom (fun p => (f p : ℂ))).trace.re =
      ∑ p, jointWeight (φ := φ) hρ p * f p := by
  let R := isOrthogonalResolution_joint hρ hinv
  have heq : ρ * R.hom (fun p => (f p : ℂ)) =
      R.hom ((fun p => ((p.1 : ℝ) : ℂ)) * (fun p => (f p : ℂ))) :=
    (congrArg (· * R.hom (fun p => (f p : ℂ))) (eq_joint_hom hρ hinv)).trans
      (map_mul R.hom _ _).symm
  rw [heq, R.trace_hom]
  simp_rw [trace_joint hρ hinv]
  simp only [Pi.mul_apply, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.natCast_re, Complex.ofReal_im, Complex.natCast_im, mul_zero, sub_zero]
  exact Finset.sum_congr rfl fun p _ => by unfold jointWeight; ring

/-- The trace weights of a density matrix sum to one. -/
theorem sum_jointWeight (htr : ρ.trace = 1) : ∑ p, jointWeight (φ := φ) hρ p = 1 := by
  have h := re_trace_mul_joint_hom hρ hinv (fun _ => 1)
  have hfun : (fun _ : hρ.isHermitian.eigenvalueSet × IrrepLabel G => ((1 : ℝ) : ℂ)) = 1 := rfl
  rw [hfun, map_one, Matrix.mul_one, htr, Complex.one_re] at h
  simpa only [mul_one] using h.symm

/-- **Eigenvalue repetition** (`05-replicas.tex`, lines 223–226). If `tr ρ = 1` and the
eigenvalue `u` of `ρ` occurs in the `λ`-isotypic component, then `u d_λ ≤ 1`. -/
theorem mul_dim_le_one_of_ne_zero (htr : ρ.trace = 1)
    (p : hρ.isHermitian.eigenvalueSet × IrrepLabel G)
    (hp : hρ.isHermitian.spectralProj p.1 * labelProj φ p.2 ≠ 0) :
    (p.1 : ℝ) * p.2.dim ≤ 1 := by
  set R := isOrthogonalResolution_joint hρ hinv
  set n : hρ.isHermitian.eigenvalueSet × IrrepLabel G → ℕ := fun p => finrank ℂ
    (LinearMap.range (toLin' (hρ.isHermitian.spectralProj p.1 * labelProj φ p.2)))
  have htrace : ∑ q, (q.1 : ℝ) * n q = 1 := sum_jointWeight hρ hinv htr
  have hle : (p.1 : ℝ) * n p ≤ 1 := by
    rw [← htrace]
    exact Finset.single_le_sum (f := fun q => (q.1 : ℝ) * n q)
      (fun q _ => mul_nonneg (eigenvalue_nonneg hρ q.1) (Nat.cast_nonneg _))
      (Finset.mem_univ p)
  calc (p.1 : ℝ) * p.2.dim ≤ (p.1 : ℝ) * n p :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast dim_le_finrank_joint hρ hinv p hp)
          (eigenvalue_nonneg hρ p.1)
    _ ≤ 1 := hle

/-- The support projection of `ρ` through the joint resolution. -/
theorem supportProj_eq_joint_hom :
    hρ.supportProj = (isOrthogonalResolution_joint hρ hinv).hom
      (fun p => ((if (p.1 : ℝ) ≠ 0 then 1 else 0 : ℝ) : ℂ)) := by
  rw [joint_hom_fst hρ hinv (fun x => if x ≠ 0 then 1 else 0), Matrix.IsHermitian.cfc_form,
    PosSemidef.supportProj,
    IsHermitian.supportProj]
  congr 3
  funext i
  split_ifs <;> simp

open scoped Matrix.Norms.L2Operator in
/-- The operator `L_ρ = -log ρ` (zero on the kernel) through the joint resolution. -/
theorem neg_log_eq_joint_hom :
    -CFC.log ρ = (isOrthogonalResolution_joint hρ hinv).hom
      (fun p => ((-Real.log (p.1 : ℝ) : ℝ) : ℂ)) := by
  rw [CFC.log, Matrix.IsHermitian.cfc_eq hρ.isHermitian, ← joint_hom_fst hρ hinv, ← map_neg]
  congr 1
  funext p
  push_cast
  rfl

theorem labelEntropy_eq_joint_hom :
    labelEntropy φ = (isOrthogonalResolution_joint hρ hinv).hom
      (fun p => ((Real.log p.2.dim : ℝ) : ℂ)) :=
  (joint_hom_snd hρ hinv _).symm

open scoped Matrix.Norms.L2Operator in
/-- **`F ≤ L_ρ` on the support of `ρ`** (`05-replicas.tex`, lines 126–127 and 223–226):
for a permutation-invariant density matrix `ρ`, the compression of the label observable
to the support of `ρ` is at most `-log ρ`. -/
theorem supportProj_mul_labelEntropy_mul_supportProj_le (htr : ρ.trace = 1) :
    hρ.supportProj * labelEntropy φ * hρ.supportProj ≤ -CFC.log ρ := by
  set R := isOrthogonalResolution_joint hρ hinv
  rw [Matrix.le_iff, supportProj_eq_joint_hom hρ hinv, labelEntropy_eq_joint_hom hρ hinv,
    neg_log_eq_joint_hom hρ hinv, ← map_mul, ← map_mul, ← map_sub]
  have hfun : ((fun p : hρ.isHermitian.eigenvalueSet × IrrepLabel G =>
        ((-Real.log (p.1 : ℝ) : ℝ) : ℂ)) -
      (fun p => ((if (p.1 : ℝ) ≠ 0 then 1 else 0 : ℝ) : ℂ)) *
        (fun p => ((Real.log p.2.dim : ℝ) : ℂ)) *
        (fun p => ((if (p.1 : ℝ) ≠ 0 then 1 else 0 : ℝ) : ℂ))) =
      fun p => (((-Real.log (p.1 : ℝ)) -
        (if (p.1 : ℝ) ≠ 0 then Real.log p.2.dim else 0) : ℝ) : ℂ) := by
    funext p
    simp only [Pi.sub_apply, Pi.mul_apply]
    split_ifs <;> push_cast <;> ring
  rw [hfun]
  refine R.posSemidef_hom_of_ne_zero (isHermitian_joint hρ hinv) fun p hp => ?_
  by_cases hu : (p.1 : ℝ) = 0
  · simp [hu]
  · simp only [ne_eq, hu, not_false_eq_true, ite_true]
    have hpos : 0 < (p.1 : ℝ) := lt_of_le_of_ne (eigenvalue_nonneg hρ p.1) (Ne.symm hu)
    have hd : (0 : ℝ) < p.2.dim := by exact_mod_cast p.2.dim_pos
    have h1 := mul_dim_le_one_of_ne_zero hρ hinv htr p hp
    have h2 : Real.log ((p.1 : ℝ) * p.2.dim) ≤ 0 :=
      Real.log_nonpos (mul_nonneg hpos.le hd.le) h1
    rw [Real.log_mul hpos.ne' hd.ne'] at h2
    linarith

open scoped Matrix.Norms.L2Operator in
/-- **Surprisal moment bound, general form** (`05-replicas.tex`, lines 128–130 and
227–235). For a permutation-invariant density matrix `ρ` and `b ≤ 1` (the paper
states `0 ≤ b ≤ 1`; the lower bound is not needed), `Tr ρ exp(b (L_ρ - F)) ≤ ∑_λ m_λ`. -/
theorem re_trace_mul_exp_le_sum_multiplicity (htr : ρ.trace = 1) {b : ℝ}
    (hb1 : b ≤ 1) :
    (ρ * NormedSpace.exp ((b : ℂ) • (-CFC.log ρ - labelEntropy φ))).trace.re ≤
      ∑ l, multiplicity φ l := by
  set R := isOrthogonalResolution_joint hρ hinv
  set n : hρ.isHermitian.eigenvalueSet × IrrepLabel G → ℕ := fun p => finrank ℂ
    (LinearMap.range (toLin' (hρ.isHermitian.spectralProj p.1 * labelProj φ p.2)))
  set w : hρ.isHermitian.eigenvalueSet × IrrepLabel G → ℝ := fun p =>
    (p.1 : ℝ) * Real.exp (b * (-Real.log (p.1 : ℝ) - Real.log p.2.dim))
  have hρR : ρ = R.hom fun q => ((q.1 : ℝ) : ℂ) := eq_joint_hom hρ hinv
  have hop : ρ * NormedSpace.exp ((b : ℂ) • (-CFC.log ρ - labelEntropy φ)) =
      R.hom fun p => ((w p : ℝ) : ℂ) := by
    rw [neg_log_eq_joint_hom hρ hinv, labelEntropy_eq_joint_hom hρ hinv, ← map_sub,
      ← map_smul, R.exp_hom]
    refine (congrArg (· * _) hρR).trans ?_
    rw [← map_mul]
    congr 1
    funext p
    simp only [w, Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    push_cast
    rfl
  -- The trace is `∑ w n`.
  have htr' : (ρ * NormedSpace.exp ((b : ℂ) • (-CFC.log ρ - labelEntropy φ))).trace.re =
      ∑ p, w p * n p := by
    rw [hop, R.trace_hom]
    simp_rw [trace_joint hρ hinv]
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.natCast_re,
      Complex.ofReal_im, Complex.natCast_im, mul_zero, sub_zero]
    rfl
  -- Each term is at most `n / d`.
  have hterm : ∀ p, w p * n p ≤ (n p : ℝ) / p.2.dim := by
    intro p
    have hd : (0 : ℝ) < p.2.dim := by exact_mod_cast p.2.dim_pos
    by_cases hn : n p = 0
    · simp [hn]
    have hp : hρ.isHermitian.spectralProj p.1 * labelProj φ p.2 ≠ 0 := by
      intro h0
      apply hn
      change finrank ℂ (LinearMap.range (toLin' (hρ.isHermitian.spectralProj p.1 *
        labelProj φ p.2))) = 0
      rw [h0, map_zero, LinearMap.range_zero, finrank_bot]
    rw [le_div_iff₀ hd, mul_right_comm]
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) (one_mul _)
    by_cases hu : (p.1 : ℝ) = 0
    · simp [w, hu]
    have hpos : 0 < (p.1 : ℝ) := lt_of_le_of_ne (eigenvalue_nonneg hρ p.1) (Ne.symm hu)
    have h1 := mul_dim_le_one_of_ne_zero hρ hinv htr p hp
    have := Real.mul_exp_neg_mul_log_le_one (mul_pos hpos hd) h1 hb1
    rw [Real.log_mul hpos.ne' hd.ne'] at this
    calc w p * p.2.dim = (p.1 : ℝ) * p.2.dim *
          Real.exp (-(b * (Real.log (p.1 : ℝ) + Real.log p.2.dim))) := by
          simp only [w]; ring_nf
      _ ≤ 1 := this
  -- `∑_u n(u, λ) = d_λ m_λ`.
  have hsum : ∀ l : IrrepLabel G, ∑ u, n (u, l) = l.dim * multiplicity φ l := by
    intro l
    have h := trace_labelProj φ l
    rw [← one_mul (labelProj φ l), ← hρ.isHermitian.isOrthogonalResolution_spectralProj.sum_eq,
      Finset.sum_mul, trace_sum] at h
    simp_rw [trace_joint hρ hinv (_, l)] at h
    exact_mod_cast h
  rw [htr']
  calc ∑ p, w p * n p ≤ ∑ p, (n p : ℝ) / p.2.dim := Finset.sum_le_sum fun p _ => hterm p
    _ = ∑ l, ((∑ u, n (u, l) : ℕ) : ℝ) / l.dim := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        push_cast
        simp_rw [Finset.sum_div]
    _ = ∑ l, (multiplicity φ l : ℝ) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        have hd : (l.dim : ℝ) ≠ 0 := by exact_mod_cast l.dim_pos.ne'
        rw [hsum l]
        push_cast
        field_simp
    _ = ((∑ l, multiplicity φ l : ℕ) : ℝ) := by push_cast; rfl

end PermutationRepresentation

namespace TensorPower

open PermutationRepresentation

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {k : ℕ} {ρ : Matrix (Fin k → Ω) (Fin k → Ω) ℂ}

open scoped Matrix.Norms.L2Operator in
/-- **Lemma 6.1(5)** (`05-replicas.tex`, lines 124–130, proof lines 223–235). Let `ρ` be
any permutation-invariant density matrix on `Q^{⊗k}` with `q = dim Q`, and let
`L_ρ = -log ρ` on its support. Then `F_Q` commutes with `ρ`, `0 ≤ F_Q`, `F_Q ≤ L_ρ` on the
support of `ρ`, and for `0 ≤ b ≤ 1` (indeed for every `b ≤ 1`),
`Tr ρ exp(b (L_ρ - F_Q)) ≤ (k+1)^{q²}`. The bound is uniform over all such `ρ`. -/
theorem schurSurprisal (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hinv : ∀ σ, Commute (permOp (copyPerm Ω k) σ) ρ) :
    Commute (labelEntropy (copyPerm Ω k)) ρ ∧ (labelEntropy (copyPerm Ω k)).PosSemidef ∧
      hρ.supportProj * labelEntropy (copyPerm Ω k) * hρ.supportProj ≤ -CFC.log ρ ∧
      ∀ b : ℝ, b ≤ 1 →
        (ρ * NormedSpace.exp ((b : ℂ) • (-CFC.log ρ - labelEntropy (copyPerm Ω k)))).trace.re ≤
          ((k + 1) ^ (Fintype.card Ω ^ 2) : ℕ) :=
  ⟨commute_labelEntropy hinv, posSemidef_labelEntropy _,
    supportProj_mul_labelEntropy_mul_supportProj_le hρ hinv htr,
    fun _ hb1 => (re_trace_mul_exp_le_sum_multiplicity hρ hinv htr hb1).trans
      (by exact_mod_cast sum_multiplicity_le Ω k)⟩

end TensorPower

end SchurSurprisal

section SchurLabelTails

/-! # Supported spectral tails of Schur labels

OpenAI area-law manuscript, `07-comparators.tex`, lines 332–343. The lower
spectral cutoff is the sum of the actual Schur-label projections. Comparison
with surprisal uses the support of the density matrix and permits a kernel.
-/

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace PermutationRepresentation

variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [DecidableEq X]

/-- The spectral projection onto Schur labels with logarithmic dimension at
most `a`. OpenAI area-law manuscript, `07-comparators.tex`, lines 332–343. -/
def labelCutoff (φ : G →* Equiv.Perm X) (a : ℝ) : Matrix X X ℂ :=
  labelObservable φ fun l ↦ if Real.log l.dim ≤ a then 1 else 0

/-- Supported Schur-label tails are bounded by the actual surprisal tails.
OpenAI area-law manuscript, `07-comparators.tex`, lines 339–343, using
Lemma 6.1(5). Zero eigenvalues contribute no mass. -/
theorem re_trace_mul_one_sub_labelCutoff_le (φ : G →* Equiv.Perm X)
    {ρ : Matrix X X ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hinv : ∀ g, Commute (permOp φ g) ρ) (a : ℝ) :
    (ρ * (1 - labelCutoff φ a)).trace.re ≤
      (ρ * hρ.isHermitian.cfc (fun u ↦ if a < -Real.log u then 1 else 0)).trace.re := by
  let R := isOrthogonalResolution_joint hρ hinv
  have hρR : ρ = R.hom fun q => ((q.1 : ℝ) : ℂ) := eq_joint_hom hρ hinv
  have horder : (R.hom (fun p ↦ (((p.1 : ℝ) *
      ((if a < -Real.log p.1 then 1 else 0) -
        (1 - if Real.log p.2.dim ≤ a then 1 else 0)) : ℝ) : ℂ))).PosSemidef := by
    refine R.posSemidef_hom_of_ne_zero (isHermitian_joint hρ hinv) fun p hp ↦ ?_
    by_cases hu : (p.1 : ℝ) = 0
    · simp [hu]
    · have hu' : 0 < (p.1 : ℝ) :=
        lt_of_le_of_ne (eigenvalue_nonneg hρ p.1) (Ne.symm hu)
      have hlog := Real.log_le_log
        (mul_pos hu' (by exact_mod_cast p.2.dim_pos))
        (mul_dim_le_one_of_ne_zero hρ hinv htr p hp)
      rw [Real.log_mul hu (by exact_mod_cast p.2.dim_pos.ne'), Real.log_one] at hlog
      split_ifs <;> linarith
  have heq : (fun p : hρ.isHermitian.eigenvalueSet × IrrepLabel G ↦
      (((p.1 : ℝ) * ((if a < -Real.log p.1 then 1 else 0) -
        (1 - if Real.log p.2.dim ≤ a then 1 else 0)) : ℝ) : ℂ)) =
      (fun p ↦ ((p.1 : ℝ) : ℂ)) *
        ((fun p ↦ ((if a < -Real.log p.1 then 1 else 0 : ℝ) : ℂ)) -
          (1 - fun p ↦ ((if Real.log p.2.dim ≤ a then 1 else 0 : ℝ) : ℂ))) := by
    funext p
    push_cast
    rfl
  rw [heq, map_mul, map_sub, map_sub, map_one] at horder
  rw [← hρR, joint_hom_fst hρ hinv (fun u ↦ if a < -Real.log u then 1 else 0),
    joint_hom_snd hρ hinv (fun l ↦ if Real.log l.dim ≤ a then 1 else 0)] at horder
  simpa only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg, labelCutoff]
    using (Complex.nonneg_iff.mp horder.trace_nonneg).1

end PermutationRepresentation

end

end SchurLabelTails

section SchurLabelCutoff

/-! # The closed spectral cutoff of the Schur-label observable

The finite sum of selected label projections is exactly the closed spectral
cutoff used in the rough upper comparison.

### References

* OpenAI area-law manuscript, `07-comparators.tex`, lines 332–354.
-/

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace PermutationRepresentation

variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [DecidableEq X]

/-- The finite label sum is the closed lower spectral cutoff, including labels
exactly at the threshold. OpenAI area-law manuscript, `07-comparators.tex`,
lines 332–354. -/
theorem labelCutoff_eq_spectralProjectionGE (φ : G →* Equiv.Perm X) (a : ℝ) :
    labelCutoff φ a = Matrix.spectralProjectionGE (-labelEntropy φ) (-a) := by
  classical
  let R := isOrthogonalResolution_labelProj φ
  have hneg : -labelEntropy φ = R.hom (fun l ↦ ((-Real.log l.dim : ℝ) : ℂ)) := by
    simp only [Matrix.IsOrthogonalResolution.hom_apply, labelEntropy,
      labelObservable, Finset.sum_neg_distrib, neg_smul, Complex.ofReal_neg]
  rw [Matrix.spectralProjectionGE, hneg,
    Matrix.IsOrthogonalResolution.cfc_hom R (isHermitian_labelProj φ)]
  simp only [neg_le_neg_iff, labelCutoff, labelObservable,
    Matrix.IsOrthogonalResolution.hom_apply]

end PermutationRepresentation

end

end SchurLabelCutoff
