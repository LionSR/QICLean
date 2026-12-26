/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Representation.SpecialUnitary.Matching
import QICLean.Algebra.Kronecker.PiKroneckerProducts
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The first fundamental theorem for the special unitary group

A matrix from `(ℂ^Ω)^{⊗J}` to `(ℂ^Ω)^{⊗I}`, `|J| ≤ |I|`, that intertwines `U^{⊗J}` and `U^{⊗I}` for
every `U ∈ SU(Ω)` is zero unless `|I| = |J| + k |Ω|` for some `k`, and then it is a combination of
the junctions: `k` determinant tensors `ε` attached to `k |Ω|` of the factors of `I`, and the
remaining factors of `I` matched with those of `J` (`Matrix.exists_mem_span_junction`). The case
`|I| ≤ |J|` is the transposed statement. This is the first fundamental theorem of invariant theory
for `SU(Ω)`, with contractions and determinants as generators.

## Proof

The central element `e^{2πi/|Ω|}` acts by `|I|`-th and `|J|`-th powers on the two sides, so a
nonzero intertwiner has `|I| ≡ |J|` modulo `|Ω|`. The determinant tensor is invariant,
`U^{⊗Ω} ε = det U ε = ε`, so the product of the intertwiner with `k` rows `ε` intertwines the same
number of factors on both sides, and is a combination of matchings by `Matrix.mem_span_matching`.
Contracting with `k` columns `ε` gives back `(|Ω|!)^k` times the intertwiner.

Adapted from LGTLean, `LGTLean/Rep/SpecialUnitaryInvariants.lean` at commit `6286afc`, ported
from Lean v4.36 to v4.37; `sum_prod_mul_detTensor'` is renamed `sum_detTensor_mul_prod` and the
helper `sum_prod_curry` is private.

## Main definitions

* `Matrix.detTensor` — the determinant tensor of `(ℂ^Ω)^{⊗Ω}`.
* `Matrix.detTensors` — the product of `k` determinant tensors.
* `Matrix.junction` — the matrix of a junction `σ : I ≃ J ⊕ (Fin k × Ω)`.

## Main results

* `Matrix.sum_prod_mul_detTensor` — the determinant tensor transforms by the determinant.
* `Matrix.card_modEq_of_intertwiner` — a nonzero intertwiner has `|I| ≡ |J|` modulo `|Ω|`.
* `Matrix.exists_mem_span_junction`, `Matrix.exists_transpose_mem_span_junction` — the first
  fundamental theorem for `SU(Ω)`.
-/

@[expose] public section

open Matrix

noncomputable section

namespace Matrix

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- **The determinant tensor** `ε(e)` of `(ℂ^Ω)^{⊗Ω}`: the sign of `e : Ω → Ω` if `e` is a
permutation, and `0` otherwise. -/
def detTensor (e : Ω → Ω) : ℂ :=
  ((1 : Matrix Ω Ω ℂ).submatrix e id).det

/-- On a permutation, the determinant tensor is its sign. -/
theorem detTensor_perm (σ : Equiv.Perm Ω) : detTensor (σ : Ω → Ω) = (Equiv.Perm.sign σ : ℤ) := by
  rw [detTensor, det_permute, det_one, mul_one]

/-- A sum weighted by the determinant tensor is an alternating sum over the permutations. -/
theorem sum_detTensor_smul {M : Type*} [AddCommGroup M] [Module ℂ M] (f : (Ω → Ω) → M) :
    ∑ e, detTensor e • f e =
      ∑ σ : Equiv.Perm Ω, ((Equiv.Perm.sign σ : ℤ) : ℂ) • f σ := by
  classical
  have h : ∀ e : Ω → Ω, e ∉ Finset.univ.image (fun σ : Equiv.Perm Ω ↦ (σ : Ω → Ω)) →
      detTensor e = 0 := by
    intro e he
    have hinj : ¬ Function.Injective e := fun hinj ↦ he (Finset.mem_image.mpr
      ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.mp hinj), Finset.mem_univ _, rfl⟩)
    simp only [Function.Injective, not_forall] at hinj
    obtain ⟨a, b, hab, hne⟩ := hinj
    exact det_zero_of_row_eq hne (by
      funext j
      change (1 : Matrix Ω Ω ℂ) (e a) j = (1 : Matrix Ω Ω ℂ) (e b) j
      rw [hab])
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.image fun σ : Equiv.Perm Ω ↦ (σ : Ω → Ω))) fun e _ he ↦ by rw [h e he, zero_smul],
    Finset.sum_image fun σ _ τ _ hστ ↦ DFunLike.coe_injective hστ]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [detTensor_perm]

/-- **The determinant tensor transforms by the determinant.** -/
theorem sum_prod_mul_detTensor (U : Matrix Ω Ω ℂ) (e : Ω → Ω) :
    ∑ e' : Ω → Ω, (∏ i, U (e i) (e' i)) * detTensor e' = U.det * detTensor e := by
  have h := sum_detTensor_smul fun e' : Ω → Ω ↦ ∏ i, U (e i) (e' i)
  simp only [smul_eq_mul] at h
  simp only [mul_comm (∏ i, U (e i) _)]
  rw [h]
  have h1 : (U.submatrix e id).det = U.det * detTensor e := by
    have : U.submatrix e id = (1 : Matrix Ω Ω ℂ).submatrix e id * U := by
      ext i j
      simp [Matrix.mul_apply, Matrix.one_apply]
    rw [this, det_mul, mul_comm, detTensor]
  rw [← h1, ← det_transpose, det_apply']
  rfl

/-- The determinant tensor transforms by the determinant, contracted on the other side. -/
theorem sum_detTensor_mul_prod (U : Matrix Ω Ω ℂ) (e : Ω → Ω) :
    ∑ e' : Ω → Ω, detTensor e' * ∏ i, U (e' i) (e i) = U.det * detTensor e := by
  rw [← det_transpose, ← sum_prod_mul_detTensor]
  exact Finset.sum_congr rfl fun e' _ ↦ mul_comm _ _

/-- The squared norm of the determinant tensor is `|Ω|!`. -/
theorem sum_detTensor_mul_self :
    ∑ e : Ω → Ω, detTensor e * detTensor e = (Fintype.card Ω).factorial := by
  have h := sum_detTensor_smul fun e : Ω → Ω ↦ detTensor e
  simp only [smul_eq_mul] at h
  rw [h]
  have : ∀ σ : Equiv.Perm Ω,
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * detTensor (σ : Ω → Ω) = 1 := fun σ ↦ by
    rw [detTensor_perm, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  simp [this, Fintype.card_perm]

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The product of `k` determinant tensors. -/
def detTensors {k : ℕ} (e : Fin k × Ω → Ω) : ℂ :=
  ∏ j, detTensor fun c ↦ e (j, c)

/-- A sum over arrays `Fin k × Ω → Ω` of a product over the rows is the product of the sums. -/
private theorem sum_prod_curry {k : ℕ} {R : Type*} [CommSemiring R] (f : Fin k → (Ω → Ω) → R) :
    ∑ e : Fin k × Ω → Ω, ∏ j, f j (fun c ↦ e (j, c)) = ∏ j, ∑ e, f j e := by
  rw [Fintype.prod_sum, ← (Equiv.curry (Fin k) Ω Ω).sum_comp]
  rfl

/-- **The junction** `σ : I ≃ J ⊔ (k × Ω)`: the factors of `I` matched with those of `J` and with
the factors of `k` determinant tensors. -/
def junction {k : ℕ} (σ : I ≃ J ⊕ (Fin k × Ω)) : Matrix (I → Ω) (J → Ω) ℂ :=
  Matrix.of fun x y ↦ ∑ e : Fin k × Ω → Ω, detTensors e *
    if ∀ i, x i = Sum.elim y e (σ i) then 1 else 0

/-- An intertwiner of the tensor powers of `SU(Ω)` between different numbers of factors vanishes
unless the numbers agree modulo `|Ω|`. -/
theorem card_modEq_of_intertwiner [Nonempty Ω] {X : Matrix (I → Ω) (J → Ω) ℂ} (h0 : X ≠ 0)
    (hX : ∀ U ∈ specialUnitaryGroup Ω ℂ,
      piKronecker (fun _ : I ↦ U) * X = X * piKronecker fun _ : J ↦ U) :
    Fintype.card I ≡ Fintype.card J [MOD Fintype.card Ω] := by
  have hN : Fintype.card Ω ≠ 0 := Fintype.card_ne_zero
  have hζ := Complex.isPrimitiveRoot_exp _ hN
  set ζ := Complex.exp (2 * Real.pi * Complex.I / Fintype.card Ω)
  have hU : ζ • (1 : Matrix Ω Ω ℂ) ∈ specialUnitaryGroup Ω ℂ := by
    refine mem_specialUnitaryGroup_iff.mpr ⟨?_, by rw [det_smul, det_one, mul_one, hζ.pow_eq_one]⟩
    rw [mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, one_mul,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ.norm'_eq_one hN]
    simp
  have h := hX _ hU
  simp only [piKronecker_smul_one, Finset.prod_const, Finset.card_univ, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h
  have h' : ζ ^ Fintype.card I = ζ ^ Fintype.card J := smul_left_injective ℂ h0 h
  have hmod : ∀ a : ℕ, ζ ^ a = ζ ^ (a % Fintype.card Ω) := fun a ↦ by
    conv_lhs => rw [← Nat.div_add_mod a (Fintype.card Ω), pow_add, pow_mul, hζ.pow_eq_one,
      one_pow, one_mul]
  rw [hmod, hmod (Fintype.card J)] at h'
  exact hζ.pow_inj (Nat.mod_lt _ Fintype.card_pos) (Nat.mod_lt _ Fintype.card_pos) h'

/-- **The first fundamental theorem for `SU(Ω)`**: a nonzero matrix from `(ℂ^Ω)^{⊗J}` to
`(ℂ^Ω)^{⊗I}`, `|J| ≤ |I|`, that intertwines the tensor powers of every special unitary matrix has
`|I| = |J| + k |Ω|` and is a combination of junctions of `k` determinant tensors. -/
theorem exists_mem_span_junction (hle : Fintype.card J ≤ Fintype.card I)
    {X : Matrix (I → Ω) (J → Ω) ℂ}
    (hX : ∀ U ∈ specialUnitaryGroup Ω ℂ,
      piKronecker (fun _ : I ↦ U) * X = X * piKronecker fun _ : J ↦ U) :
    ∃ k : ℕ, X ∈ Submodule.span ℂ (Set.range (junction (I := I) (J := J) (Ω := Ω) (k := k))) := by
  classical
  by_cases h0 : X = 0
  · exact ⟨0, h0 ▸ zero_mem _⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Fintype.card I = Fintype.card J + k * Fintype.card Ω := by
    rcases isEmpty_or_nonempty Ω with h | h
    · have hI : IsEmpty I := by
        by_contra hI
        rw [not_isEmpty_iff] at hI
        exact h0 (Matrix.ext fun x _ ↦ (h.false (x hI.some)).elim)
      exact ⟨0, by have := Fintype.card_eq_zero (α := I); omega⟩
    · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp (card_modEq_of_intertwiner h0 hX).symm
      exact ⟨k, by rw [mul_comm, ← hk]; omega⟩
  refine ⟨k, ?_⟩
  -- the product with `k` rows `ε`
  let S : Matrix (I → Ω) (J ⊕ (Fin k × Ω) → Ω) ℂ :=
    Matrix.of fun x y ↦ X x (y ∘ Sum.inl) * detTensors (y ∘ Sum.inr)
  have hsum : ∀ f : (J ⊕ (Fin k × Ω) → Ω) → ℂ,
      ∑ y, f y = ∑ y : J → Ω, ∑ e : Fin k × Ω → Ω, f (Sum.elim y e) := fun f ↦ by
    rw [← (Equiv.sumArrowEquivProdArrow J (Fin k × Ω) Ω).symm.sum_comp, Fintype.sum_prod_type]
    rfl
  have hS : ∀ U ∈ specialUnitaryGroup Ω ℂ,
      piKronecker (fun _ : I ↦ U) * S = S * piKronecker fun _ : J ⊕ (Fin k × Ω) ↦ U := by
    intro U hU
    have hdet : ∀ e : Fin k × Ω → Ω,
        ∑ e', detTensors e' * ∏ p, U (e' p) (e p) = detTensors e := fun e ↦ by
      simp only [detTensors, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
      rw [sum_prod_curry fun j e' ↦ detTensor e' * ∏ c, U (e' c) (e (j, c))]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [sum_detTensor_mul_prod U fun c ↦ e (j, c), (mem_specialUnitaryGroup_iff.mp hU).2,
        one_mul]
    ext x y
    have h1 : (piKronecker (fun _ : I ↦ U) * S) x y =
        (piKronecker (fun _ : I ↦ U) * X) x (y ∘ Sum.inl) * detTensors (y ∘ Sum.inr) := by
      simp [Matrix.mul_apply, S, Finset.sum_mul, mul_assoc]
    rw [h1, hX U hU, Matrix.mul_apply, Matrix.mul_apply, hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    rw [← hdet (y ∘ Sum.inr), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [S, Matrix.of_apply, piKronecker_apply, Fintype.prod_sum_type, Sum.elim_inl,
      Sum.elim_inr, Function.comp_apply, Sum.elim_comp_inl, Sum.elim_comp_inr]
    ring
  have h := mem_span_matching (by simp [hk]) hS
  -- the contraction with `k` columns `ε`
  let L : Matrix (I → Ω) (J ⊕ (Fin k × Ω) → Ω) ℂ →ₗ[ℂ] Matrix (I → Ω) (J → Ω) ℂ :=
    { toFun := fun Y ↦ Matrix.of fun x y ↦ ∑ e, detTensors e * Y x (Sum.elim y e)
      map_add' := fun Y Y' ↦ by ext; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c Y ↦ by ext; simp [Finset.mul_sum, mul_left_comm] }
  have hL : L S = ((Fintype.card Ω).factorial : ℂ) ^ k • X := by
    ext x y
    have : ∑ e : Fin k × Ω → Ω, detTensors e * detTensors e =
        ((Fintype.card Ω).factorial : ℂ) ^ k := by
      simp only [detTensors, ← Finset.prod_mul_distrib]
      rw [sum_prod_curry fun _ e ↦ detTensor e * detTensor e]
      simp [sum_detTensor_mul_self]
    simp only [L, S, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Sum.elim_comp_inl,
      Sum.elim_comp_inr, Matrix.smul_apply, smul_eq_mul, ← this, Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  have h' := Submodule.apply_mem_span_image_of_mem_span L h
  rw [hL] at h'
  have hne : ((Fintype.card Ω).factorial : ℂ) ^ k ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have h2 := Submodule.smul_mem _ (((Fintype.card Ω).factorial : ℂ) ^ k)⁻¹ h'
  rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h2
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
  exact ⟨σ, rfl⟩

/-- The first fundamental theorem for `SU(Ω)` with more factors on the right: the transposed
statement of `Matrix.exists_mem_span_junction`. -/
theorem exists_transpose_mem_span_junction (hle : Fintype.card I ≤ Fintype.card J)
    {X : Matrix (I → Ω) (J → Ω) ℂ}
    (hX : ∀ U ∈ specialUnitaryGroup Ω ℂ,
      piKronecker (fun _ : I ↦ U) * X = X * piKronecker fun _ : J ↦ U) :
    ∃ k : ℕ, Xᵀ ∈ Submodule.span ℂ (Set.range (junction (I := J) (J := I) (Ω := Ω) (k := k))) := by
  refine exists_mem_span_junction hle fun U hU ↦ ?_
  have hU' : Uᵀ ∈ specialUnitaryGroup Ω ℂ := by
    refine mem_specialUnitaryGroup_iff.mpr ⟨?_, by
      rw [det_transpose, (mem_specialUnitaryGroup_iff.mp hU).2]⟩
    rw [mem_unitaryGroup_iff]
    change Uᵀ * (star U)ᵀ = 1
    rw [← transpose_mul, mem_unitaryGroup_iff'.mp (mem_specialUnitaryGroup_iff.mp hU).1,
      transpose_one]
  have h := congrArg transpose (hX _ hU')
  rw [transpose_mul, transpose_mul] at h
  exact h.symm

end Matrix
