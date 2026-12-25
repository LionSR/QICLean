/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Algebra.Star.TensorProduct
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.MatrixAlgebra
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic.Linter.HaveILetI
public import QICLean.Init.EmptyIndex
import QICLean.Algebra.StarSubalgebra.BlockForm
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-!
# Direct-sum products and multiplicities of commuting star-subalgebras

For commuting unital star-subalgebras $\mathcal{A} \cong \bigoplus_\mu M_{n(\mu)}(\mathbb{C})$ and
$\mathcal{B} \cong \bigoplus_\nu M_{m(\nu)}(\mathbb{C})$, the central projections
$p_\mu \in \mathcal{A}$ and $q_\nu \in \mathcal{B}$ multiply to pairwise orthogonal self-adjoint
idempotents $e_{\mu\nu} = p_\mu q_\nu$ summing to $\mathbf{1}$. Multiplication defines a non-unital
star-homomorphism $\Phi_{\mu\nu} \colon M_{n(\mu)m(\nu)}(\mathbb{C}) \to \mathcal{A}\vee\mathcal{B}$
sending $a \otimes b$ to the block product and $\mathbf{1}$ to $e_{\mu\nu}$, vanishing if
$e_{\mu\nu} = 0$ and injective if $e_{\mu\nu} \neq 0$. Hence $\mathcal{A}\vee\mathcal{B}$ is
star-isomorphic to the direct sum of $M_{n(\mu)m(\nu)}(\mathbb{C})$ over active pairs
$e_{\mu\nu} \neq 0$.

On $M_I(\mathbb{C})$ for a finite coordinate set $I$, the ranges of $e_{\mu\nu}$ decompose
$\mathbb{C}^I$ as an internal direct sum, diagonal matrix units in each block pair have isomorphic
ranges, and the multiplicities $r_{\mu\nu} \in \mathbb{N}$ satisfy
$r_{\mu\nu} = 0 \iff e_{\mu\nu} = 0$,
$\dim_{\mathbb{C}} \operatorname{ran}(e_{\mu\nu}) = r_{\mu\nu} n(\mu) m(\nu)$, and
$\sum_{\mu,\nu} r_{\mu\nu} n(\mu) m(\nu) = |I|$. Together with
`StarSubalgebra.exists_unitary_conj_blockDiagonal_iff`, this gives the full decomposition and
multiplicity equation for arbitrary commuting star-subalgebras of $M_I(\mathbb{C})$.

## References

* B. Schumacher and R. F. Werner, *Reversible quantum cellular automata*,
  arXiv:quant-ph/0405174, Proposition `Cscom` and Equation `multip`, lines 2119--2138.
* M. M. Wolf, *Quantum Channels & Operations: A Guided Tour* (2012), Eq. (1.39) and Theorem 6.14.
-/

@[expose] public section

open scoped TensorProduct Kronecker Matrix DirectSum

namespace StarSubalgebra

private theorem sum_subtype_eq_sum_of_zero {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (P : ι → Prop) [DecidablePred P] (f : ι → M) (h0 : ∀ x, ¬ P x → f x = 0) :
    (∑ x : {x : ι // P x}, f x.val) = ∑ x : ι, f x := by
  rw [← Finset.sum_subtype (Finset.univ.filter P) (fun _ ↦ by simp)]
  exact Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx ↦ h0 x (by simpa using hx)

section ProjectionsAndProduct

variable {C : Type*} [Ring C] [Algebra ℂ C] [StarRing C] [StarModule ℂ C]
variable {α β : Type*} [DecidableEq α] [DecidableEq β] {n : α → ℕ} {m : β → ℕ}
variable {A B : StarSubalgebra ℂ C}

section BlockProj

variable (eA : A ≃⋆ₐ[ℂ] ∀ μ : α, Matrix (Fin (n μ)) (Fin (n μ)) ℂ)

/-- The block `μ` of a direct sum of full matrix algebras, embedded in the ambient algebra through
`eA.symm`. -/
noncomputable def singleBlockHom (μ : α) :
    Matrix (Fin (n μ)) (Fin (n μ)) ℂ →⋆ₙₐ[ℂ] C where
  toFun a := (eA.symm (Pi.single μ a) : C)
  map_zero' := by simp
  map_add' _ _ := by simp [Pi.single_add]
  map_mul' _ _ := by simp [Pi.single_mul]
  map_smul' _ _ := by simp [Pi.single_smul]
  map_star' a := by
    have hs : (Pi.single μ (star a) : ∀ μ' : α, Matrix (Fin (n μ')) (Fin (n μ')) ℂ) =
        star (Pi.single μ a) := by
      ext μ' r c
      by_cases h : μ' = μ
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    change (eA.symm (Pi.single μ (star a)) : C) = star (eA.symm (Pi.single μ a) : C)
    rw [hs, map_star]; rfl

private theorem sum_singleBlockHom [Fintype α] (f : ∀ μ : α, Matrix (Fin (n μ)) (Fin (n μ)) ℂ) :
    ∑ μ : α, singleBlockHom eA μ (f μ) = (eA.symm f : C) := by
  have hpi : (∑ μ : α, Pi.single μ (f μ)) = f := by
    funext μ
    rw [Finset.sum_apply, Finset.sum_eq_single μ]
    · exact Pi.single_eq_same _ _
    · exact fun ν _ hν => Pi.single_eq_of_ne hν.symm _
    · exact fun hμ => (hμ (Finset.mem_univ μ)).elim
  change (∑ μ : α, (eA.symm (Pi.single μ (f μ)) : C)) = (eA.symm f : C)
  rw [show (∑ μ : α, (eA.symm (Pi.single μ (f μ)) : C)) =
      ((∑ μ : α, eA.symm (Pi.single μ (f μ)) : A) : C) by simp, ← map_sum, hpi]

/-- Central block projection `p μ ∈ A` for summand `μ` of a direct-sum presentation.
Source: Schumacher--Werner, arXiv:quant-ph/0405174, Proposition `Cscom`, lines 2119--2138. -/
noncomputable def blockProj (μ : α) : C := (eA.symm (Pi.single μ 1) : C)

/-- Each central block projection belongs to its subalgebra. -/
theorem blockProj_mem (μ : α) : blockProj eA μ ∈ A := (eA.symm (Pi.single μ 1)).property

/-- Distinct central block projections are orthogonal, and each is idempotent. -/
theorem blockProj_mul (μ₁ μ₂ : α) :
    blockProj eA μ₁ * blockProj eA μ₂ = if μ₁ = μ₂ then blockProj eA μ₁ else 0 := by
  by_cases h : μ₁ = μ₂
  · subst h; change singleBlockHom eA μ₁ 1 * singleBlockHom eA μ₁ 1 = _
    rw [← map_mul, mul_one, ite_eq_left rfl]; rfl
  · change ((eA.symm (Pi.single μ₁ 1) * eA.symm (Pi.single μ₂ 1) : A) : C) = _
    rw [← map_mul]
    have h0 : (Pi.single μ₁ (1 : Matrix (Fin (n μ₁)) (Fin (n μ₁)) ℂ) :
        ∀ μ : α, Matrix (Fin (n μ)) (Fin (n μ)) ℂ) * Pi.single μ₂ 1 = 0 := by
      ext μ r c
      by_cases hμ : μ = μ₁
      · subst hμ; simp [Pi.single_eq_of_ne h]
      · simp [Pi.single_eq_of_ne hμ]
    simp [h, h0]

/-- Each central block projection is self-adjoint. -/
theorem star_blockProj (μ : α) : star (blockProj eA μ) = blockProj eA μ := by
  change star (singleBlockHom eA μ 1) = singleBlockHom eA μ 1; rw [← map_star, star_one]

/-- The central block projections of a direct-sum presentation sum to the identity. -/
theorem sum_blockProj [Fintype α] : ∑ μ : α, blockProj eA μ = 1 := by
  simpa [blockProj, singleBlockHom] using sum_singleBlockHom eA 1

end BlockProj

section JointProj

variable (eA : A ≃⋆ₐ[ℂ] ∀ μ : α, Matrix (Fin (n μ)) (Fin (n μ)) ℂ)
variable (eB : B ≃⋆ₐ[ℂ] ∀ ν : β, Matrix (Fin (m ν)) (Fin (m ν)) ℂ)

/-- Joint block projection `e μ ν = p μ * q ν` of two commuting direct-sum star-subalgebras.
Source: Schumacher--Werner, arXiv:quant-ph/0405174, Proposition `Cscom`, lines 2119--2138. -/
noncomputable def jointBlockProj (μ : α) (ν : β) : C := blockProj eA μ * blockProj eB ν

/-- Each joint block projection belongs to the algebraic join `A ⊔ B`. -/
theorem jointBlockProj_mem_sup (μ : α) (ν : β) : jointBlockProj eA eB μ ν ∈ A ⊔ B :=
  (A ⊔ B).mul_mem ((show A ≤ A ⊔ B from le_sup_left) (blockProj_mem eA μ))
    ((show B ≤ A ⊔ B from le_sup_right) (blockProj_mem eB ν))

/-- The joint block projections sum to the ambient identity. -/
theorem sum_jointBlockProj [Fintype α] [Fintype β] :
    ∑ μ : α, ∑ ν : β, jointBlockProj eA eB μ ν = 1 := by
  simp_rw [jointBlockProj, ← Finset.mul_sum, ← Finset.sum_mul, sum_blockProj, mul_one]

end JointProj

omit [StarModule ℂ C] in
/-- Every non-unital star-algebra homomorphism from a full complex matrix algebra that does not
annihilate the identity matrix is injective. -/
theorem nonUnitalStarAlgHom_matrix_injective_of_map_one_ne_zero
    {κ : Type*} [Fintype κ] [DecidableEq κ] (Φ : Matrix κ κ ℂ →⋆ₙₐ[ℂ] C) (h1 : Φ 1 ≠ 0) :
    Function.Injective Φ := by
  have hker : ∀ X : Matrix κ κ ℂ, Φ X = 0 → X = 0 := fun X hX ↦ by
    by_contra hne
    obtain ⟨a, b, hab⟩ : ∃ a b : κ, X a b ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (Matrix.ext hall)
    have hunit : ∀ i : κ,
        Matrix.single i a (X a b)⁻¹ * X * Matrix.single b i 1 = Matrix.single i i 1 := fun i ↦ by
      ext r s; simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
      by_cases hri : i = r
      · subst hri; by_cases hsi : i = s <;> simp [hsi, hab]
      · simp [hri]
    have hone : (∑ i : κ, Matrix.single i a (X a b)⁻¹ * X * Matrix.single b i 1) = 1 := by
      simp_rw [hunit]; exact Matrix.sum_single_one
    exact h1 <| by
      rw [← hone, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [map_mul, map_mul, hX, mul_zero, zero_mul]
  exact fun X Y hXY ↦ sub_eq_zero.mp (hker (X - Y) (by rw [map_sub, hXY, sub_self]))

section Commuting

variable (hAB : ∀ a ∈ A, ∀ b ∈ B, Commute a b)
variable (eA : A ≃⋆ₐ[ℂ] ∀ μ : α, Matrix (Fin (n μ)) (Fin (n μ)) ℂ)
variable (eB : B ≃⋆ₐ[ℂ] ∀ ν : β, Matrix (Fin (m ν)) (Fin (m ν)) ℂ)
include hAB

/-- Joint block projections of commuting factors are pairwise orthogonal idempotents. -/
theorem jointBlockProj_mul (μ₁ μ₂ : α) (ν₁ ν₂ : β) :
    jointBlockProj eA eB μ₁ ν₁ * jointBlockProj eA eB μ₂ ν₂ =
      if μ₁ = μ₂ ∧ ν₁ = ν₂ then jointBlockProj eA eB μ₁ ν₁ else 0 := by
  have hc := (hAB _ (blockProj_mem eA μ₂) _ (blockProj_mem eB ν₁)).symm.eq
  calc
    jointBlockProj eA eB μ₁ ν₁ * jointBlockProj eA eB μ₂ ν₂
        = (blockProj eA μ₁ * blockProj eA μ₂) * (blockProj eB ν₁ * blockProj eB ν₂) := by
            simp only [jointBlockProj, mul_assoc, ← mul_assoc (blockProj eB ν₁), hc]
    _ = if μ₁ = μ₂ ∧ ν₁ = ν₂ then jointBlockProj eA eB μ₁ ν₁ else 0 := by
          rw [blockProj_mul, blockProj_mul]
          by_cases hμ : μ₁ = μ₂ <;> by_cases hν : ν₁ = ν₂ <;> simp [hμ, hν, jointBlockProj]

/-- Each joint block projection of commuting factors is self-adjoint. -/
theorem star_jointBlockProj (μ : α) (ν : β) :
    star (jointBlockProj eA eB μ ν) = jointBlockProj eA eB μ ν := by
  rw [jointBlockProj, star_mul, star_blockProj, star_blockProj]
  exact (hAB _ (blockProj_mem eA μ) _ (blockProj_mem eB ν)).symm.eq

/-- The multiplication map `a ⊗ b ↦ a * b` from the tensor product of the blocks `μ` and `ν` of two
commuting subalgebras to the ambient algebra. -/
noncomputable def blockPairTensorMap (μ : α) (ν : β) :
    Matrix (Fin (n μ)) (Fin (n μ)) ℂ ⊗[ℂ] Matrix (Fin (m ν)) (Fin (m ν)) ℂ →⋆ₙₐ[ℂ] C :=
  let fA := singleBlockHom eA μ; let fB := singleBlockHom eB ν
  let lin : Matrix (Fin (n μ)) (Fin (n μ)) ℂ ⊗[ℂ] Matrix (Fin (m ν)) (Fin (m ν)) ℂ →ₗ[ℂ] C :=
    TensorProduct.lift
      { toFun := fun a ↦ ⟨⟨fun b ↦ fA a * fB b, fun _ _ ↦ by simp [map_add, mul_add]⟩,
          fun _ _ ↦ by simp [map_smul]⟩
        map_add' := fun _ _ ↦ by ext; simp [map_add, add_mul]
        map_smul' := fun _ _ ↦ by ext; simp [map_smul] }
  { toFun := lin, map_zero' := map_zero lin, map_add' := map_add lin, map_smul' := map_smul lin
    map_mul' := fun x y ↦ by
      induction x with
      | add _ _ hx₁ hx₂ => simp [add_mul, map_add, hx₁, hx₂]
      | tmul a₁ b₁ =>
          induction y with
          | add _ _ hy₁ hy₂ => simp [mul_add, map_add, hy₁, hy₂]
          | tmul a₂ b₂ =>
              rw [Algebra.TensorProduct.tmul_mul_tmul]
              change fA (a₁ * a₂) * fB (b₁ * b₂) = (fA a₁ * fB b₁) * (fA a₂ * fB b₂)
              have hc : fB b₁ * fA a₂ = fA a₂ * fB b₁ :=
                (hAB _ (eA.symm (Pi.single μ a₂)).property _
                  (eB.symm (Pi.single ν b₁)).property).symm.eq
              rw [map_mul, map_mul]; simp only [mul_assoc, ← mul_assoc (fA a₂), ← hc]
    map_star' := fun x ↦ by
      induction x with
      | add _ _ hx₁ hx₂ => simp [star_add, map_add, hx₁, hx₂]
      | tmul a b =>
          rw [TensorProduct.star_tmul]; change fA (star a) * fB (star b) = star (fA a * fB b)
          rw [map_star, map_star, star_mul]
          exact (hAB _ (star (eA.symm (Pi.single μ a))).property _
            (star (eB.symm (Pi.single ν b))).property).eq }

/-- Block-pair multiplication star-algebra homomorphism `Φ μ ν : M_{n μ × m ν}(ℂ) →⋆ₙₐ[ℂ] C`
sending `a ⊗ₖ b` to the product of the corresponding block elements in `A` and `B`.
Source: Schumacher--Werner, arXiv:quant-ph/0405174, Proposition `Cscom`, lines 2131--2137. -/
noncomputable def blockPairMulMap (μ : α) (ν : β) :
    Matrix (Fin (n μ) × Fin (m ν)) (Fin (n μ) × Fin (m ν)) ℂ →⋆ₙₐ[ℂ] C :=
  (blockPairTensorMap hAB eA eB μ ν).comp
    (Matrix.kroneckerStarAlgEquiv (Fin (n μ)) (Fin (m ν)) ℂ).symm.toNonUnitalStarAlgHom

/-- On a Kronecker product, `blockPairMulMap` multiplies the corresponding block elements. -/
@[simp]
theorem blockPairMulMap_kronecker (μ : α) (ν : β)
    (a : Matrix (Fin (n μ)) (Fin (n μ)) ℂ) (b : Matrix (Fin (m ν)) (Fin (m ν)) ℂ) :
    blockPairMulMap hAB eA eB μ ν (a ⊗ₖ b) =
      (eA.symm (Pi.single μ a) : C) * (eB.symm (Pi.single ν b) : C) := by
  change blockPairTensorMap hAB eA eB μ ν
    ((Matrix.kroneckerStarAlgEquiv (Fin (n μ)) (Fin (m ν)) ℂ).symm (a ⊗ₖ b)) = _
  rw [Matrix.kroneckerStarAlgEquiv_symm_apply, kroneckerLinearEquiv_symm_kronecker]; rfl

/-- `blockPairMulMap` sends the block identity to the joint projection `e μ ν = p μ * q ν`. -/
@[simp]
theorem blockPairMulMap_one (μ : α) (ν : β) :
    blockPairMulMap hAB eA eB μ ν 1 = jointBlockProj eA eB μ ν := by
  rw [← Matrix.one_kronecker_one, blockPairMulMap_kronecker]; rfl

/-- Every value of `blockPairMulMap` belongs to the algebraic join `A ⊔ B`. -/
theorem blockPairMulMap_mem_sup (μ : α) (ν : β)
    (M : Matrix (Fin (n μ) × Fin (m ν)) (Fin (n μ) × Fin (m ν)) ℂ) :
    blockPairMulMap hAB eA eB μ ν M ∈ A ⊔ B := by
  set x := (Matrix.kroneckerStarAlgEquiv (Fin (n μ)) (Fin (m ν)) ℂ).symm M
  change blockPairTensorMap hAB eA eB μ ν x ∈ A ⊔ B
  induction x with
  | add _ _ hx₁ hx₂ => rw [map_add]; exact (A ⊔ B).add_mem hx₁ hx₂
  | tmul a b =>
      exact (A ⊔ B).mul_mem ((show A ≤ A ⊔ B from le_sup_left) (eA.symm (Pi.single μ a)).property)
        ((show B ≤ A ⊔ B from le_sup_right) (eB.symm (Pi.single ν b)).property)

/-- If the joint block projection vanishes, then the block-pair representation vanishes.
Source: Schumacher--Werner, arXiv:quant-ph/0405174, lines 2135--2137. -/
theorem blockPairMulMap_eq_zero_of_jointBlockProj_eq_zero {μ : α} {ν : β}
    (h0 : jointBlockProj eA eB μ ν = 0) : blockPairMulMap hAB eA eB μ ν = 0 := by
  ext M
  rw [← one_mul M, map_mul, blockPairMulMap_one, h0, zero_mul]; rfl

/-- If the joint block projection is nonzero, then the block-pair representation is injective.
Source: Schumacher--Werner, arXiv:quant-ph/0405174, Proposition `Cscom`, lines 2119--2138. -/
theorem blockPairMulMap_injective_of_jointBlockProj_ne_zero {μ : α} {ν : β}
    (hne : jointBlockProj eA eB μ ν ≠ 0) : Function.Injective (blockPairMulMap hAB eA eB μ ν) :=
  nonUnitalStarAlgHom_matrix_injective_of_map_one_ne_zero _ (by rwa [blockPairMulMap_one])

/-- Images of distinct block pairs multiply to zero. -/
theorem blockPairMulMap_mul_eq_zero_of_ne {μ₁ μ₂ : α} {ν₁ ν₂ : β} (hne : (μ₁, ν₁) ≠ (μ₂, ν₂))
    (M₁ : Matrix (Fin (n μ₁) × Fin (m ν₁)) (Fin (n μ₁) × Fin (m ν₁)) ℂ)
    (M₂ : Matrix (Fin (n μ₂) × Fin (m ν₂)) (Fin (n μ₂) × Fin (m ν₂)) ℂ) :
    blockPairMulMap hAB eA eB μ₁ ν₁ M₁ * blockPairMulMap hAB eA eB μ₂ ν₂ M₂ = 0 := by
  have hnot : ¬ (μ₁ = μ₂ ∧ ν₁ = ν₂) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
  rw [← mul_one M₁, ← one_mul M₂, map_mul, map_mul, blockPairMulMap_one, blockPairMulMap_one,
    mul_assoc, ← mul_assoc (jointBlockProj eA eB μ₁ ν₁), jointBlockProj_mul hAB,
    ite_eq_right hnot, zero_mul, mul_zero]

/-- The sum of the multiplication maps over the pairs of blocks whose joint projection is nonzero,
as a star homomorphism onto the join of the two commuting subalgebras. -/
noncomputable def activeBlockPairSumHom [Fintype α] [Fintype β]
    [DecidablePred (fun p : α × β ↦ jointBlockProj eA eB p.1 p.2 ≠ 0)] :
    (∀ p : {p : α × β // jointBlockProj eA eB p.1 p.2 ≠ 0},
      Matrix (Fin (n p.val.1) × Fin (m p.val.2))
        (Fin (n p.val.1) × Fin (m p.val.2)) ℂ) →⋆ₐ[ℂ] ↥(A ⊔ B) :=
  let hone :
      (∑ p : {p : α × β // jointBlockProj eA eB p.1 p.2 ≠ 0},
        blockPairMulMap hAB eA eB p.val.1 p.val.2 1) = 1 := by
    simp only [blockPairMulMap_one]
    rw [sum_subtype_eq_sum_of_zero _ (fun p : α × β ↦ jointBlockProj eA eB p.1 p.2)
      (fun _ hp ↦ not_not.mp hp), Fintype.sum_prod_type, sum_jointBlockProj]
  let ambient :
      (∀ p : {p : α × β // jointBlockProj eA eB p.1 p.2 ≠ 0},
        Matrix (Fin (n p.val.1) × Fin (m p.val.2))
          (Fin (n p.val.1) × Fin (m p.val.2)) ℂ) →⋆ₐ[ℂ] C :=
    { toFun := fun X ↦ ∑ p, blockPairMulMap hAB eA eB p.val.1 p.val.2 (X p)
      map_one' := by simp only [Pi.one_apply]; exact hone
      map_mul' := fun X Y ↦ by
        simp only [Pi.mul_apply]; symm; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_eq_single p]
        · exact (map_mul (blockPairMulMap hAB eA eB p.val.1 p.val.2) (X p) (Y p)).symm
        · exact fun q _ hqp ↦ blockPairMulMap_mul_eq_zero_of_ne hAB eA eB
            (fun h ↦ hqp (Subtype.ext h.symm)) (X p) (Y q)
        · exact fun hp ↦ absurd (Finset.mem_univ p) hp
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      commutes' := fun c ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, Pi.smul_apply, Pi.one_apply, map_smul,
          ← Finset.smul_sum, hone]
      map_star' := fun _ ↦ by simp only [Pi.star_apply, map_star, star_sum] }
  ambient.codRestrict (A ⊔ B) fun X ↦
    (A ⊔ B).sum_mem fun p _ ↦ by exact blockPairMulMap_mem_sup hAB eA eB p.val.1 p.val.2 (X p)

private theorem activeBlockPairSumHom_apply_kronecker [Fintype α] [Fintype β]
    [DecidablePred (fun p : α × β ↦ jointBlockProj eA eB p.1 p.2 ≠ 0)] (a : A) (b : B) :
    (activeBlockPairSumHom hAB eA eB (fun p ↦ eA a p.val.1 ⊗ₖ eB b p.val.2) : C) =
      (a : C) * (b : C) := by
  change (∑ p : {p : α × β // jointBlockProj eA eB p.1 p.2 ≠ 0},
      blockPairMulMap hAB eA eB p.val.1 p.val.2 (eA a p.val.1 ⊗ₖ eB b p.val.2)) = (a : C) * (b : C)
  rw [sum_subtype_eq_sum_of_zero _
    (fun p : α × β ↦ blockPairMulMap hAB eA eB p.1 p.2 (eA a p.1 ⊗ₖ eB b p.2))
    (fun p hp ↦ by
      rw [blockPairMulMap_eq_zero_of_jointBlockProj_eq_zero hAB eA eB (not_not.mp hp)]; rfl),
    Fintype.sum_prod_type]
  simp_rw [blockPairMulMap_kronecker, ← Finset.mul_sum, ← Finset.sum_mul]
  simpa [singleBlockHom] using
    congrArg₂ (· * ·) (sum_singleBlockHom eA (eA a)) (sum_singleBlockHom eB (eB b))

private theorem activeBlockPairSumHom_bijective [Fintype α] [Fintype β]
    [DecidablePred (fun p : α × β ↦ jointBlockProj eA eB p.1 p.2 ≠ 0)] :
    Function.Bijective (activeBlockPairSumHom hAB eA eB) := by
  refine ⟨fun X Y hXY ↦ funext fun p ↦ ?_, fun z ↦ ?_⟩
  · have hval : (∑ q : {p : α × β // jointBlockProj eA eB p.1 p.2 ≠ 0},
        blockPairMulMap hAB eA eB q.val.1 q.val.2 (X q - Y q)) = 0 :=
      congrArg Subtype.val (show activeBlockPairSumHom hAB eA eB (X - Y) = 0 by
        rw [map_sub, hXY, sub_self])
    have hmul : jointBlockProj eA eB p.val.1 p.val.2 *
        (∑ q : {p : α × β // jointBlockProj eA eB p.1 p.2 ≠ 0},
          blockPairMulMap hAB eA eB q.val.1 q.val.2 (X q - Y q)) = 0 := by rw [hval, mul_zero]
    rw [Finset.mul_sum, Finset.sum_eq_single p] at hmul
    · rw [← blockPairMulMap_one hAB eA eB p.val.1 p.val.2, ← map_mul, one_mul] at hmul
      exact sub_eq_zero.mp (blockPairMulMap_injective_of_jointBlockProj_ne_zero hAB eA eB p.property
        (hmul.trans (map_zero _).symm))
    · exact fun q _ hqp ↦ by
        rw [← blockPairMulMap_one hAB eA eB p.val.1 p.val.2]
        exact blockPairMulMap_mul_eq_zero_of_ne hAB eA eB
          (fun h ↦ hqp (Subtype.ext h.symm)) 1 (X q - Y q)
    · exact fun hp ↦ absurd (Finset.mem_univ p) hp
  · have hle : A ⊔ B ≤ StarAlgHom.range ((A ⊔ B).subtype.comp (activeBlockPairSumHom hAB eA eB)) :=
      sup_le
        (fun a ha ↦ ⟨fun p ↦ eA ⟨a, ha⟩ p.val.1 ⊗ₖ 1, by
          simpa using activeBlockPairSumHom_apply_kronecker hAB eA eB ⟨a, ha⟩ 1⟩)
        (fun b hb ↦ ⟨fun p ↦ 1 ⊗ₖ eB ⟨b, hb⟩ p.val.2, by
          simpa using activeBlockPairSumHom_apply_kronecker hAB eA eB 1 ⟨b, hb⟩⟩)
    obtain ⟨X, hX⟩ := hle z.property; exact ⟨X, Subtype.ext hX⟩

/-- **Schumacher--Werner Proposition `Cscom` (direct-sum product decomposition).**
For two commuting unital star-subalgebras presented as finite direct sums of full complex matrix
algebras, `A ⊔ B` is star-isomorphic to the direct sum of `M_{n μ × m ν}(ℂ)` over active pairs
`(μ, ν)` with `e μ ν ≠ 0`.
Source: Schumacher--Werner, arXiv:quant-ph/0405174, Proposition `Cscom`, lines 2119--2138. -/
noncomputable def commutingSupEquivPiMatrix [Finite α] [Finite β] :
    ↥(A ⊔ B) ≃⋆ₐ[ℂ]
      ∀ p : {p : α × β // jointBlockProj eA eB p.1 p.2 ≠ 0},
        Matrix (Fin (n p.val.1) × Fin (m p.val.2)) (Fin (n p.val.1) × Fin (m p.val.2)) ℂ := by
  classical
  haveI := Fintype.ofFinite α; haveI := Fintype.ofFinite β
  exact (StarAlgEquiv.ofBijective (activeBlockPairSumHom hAB eA eB)
    (by exact activeBlockPairSumHom_bijective hAB eA eB)).symm

open scoped Classical in
/-- The inverse of `commutingSupEquivPiMatrix` sums the active block-pair multiplication images. -/
theorem commutingSupEquivPiMatrix_symm_coe [Fintype α] [Fintype β]
    (X : ∀ p : {p : α × β // jointBlockProj eA eB p.1 p.2 ≠ 0},
      Matrix (Fin (n p.val.1) × Fin (m p.val.2)) (Fin (n p.val.1) × Fin (m p.val.2)) ℂ) :
    ((commutingSupEquivPiMatrix hAB eA eB).symm X : C) =
      ∑ p : {p : α × β // jointBlockProj eA eB p.1 p.2 ≠ 0},
        blockPairMulMap hAB eA eB p.val.1 p.val.2 (X p) :=
  Finset.sum_congr (by ext p; simp) fun _ _ ↦ rfl

/-- In the direct-sum product coordinates, an ambient product `a * b` has active `(μ, ν)`-block
equal to `eA a μ ⊗ₖ eB b ν`. -/
theorem commutingSupEquivPiMatrix_apply_mul [Finite α] [Finite β]
    (a : A) (b : B) (p : {p : α × β // jointBlockProj eA eB p.1 p.2 ≠ 0}) :
    commutingSupEquivPiMatrix hAB eA eB
      ⟨(a : C) * (b : C), (A ⊔ B).mul_mem ((show A ≤ A ⊔ B from le_sup_left) a.property)
        ((show B ≤ A ⊔ B from le_sup_right) b.property)⟩ p = eA a p.val.1 ⊗ₖ eB b p.val.2 := by
  classical
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  have hsymm :
      (commutingSupEquivPiMatrix hAB eA eB).symm (fun q ↦ eA a q.val.1 ⊗ₖ eB b q.val.2) =
        ⟨(a : C) * (b : C), (A ⊔ B).mul_mem ((show A ≤ A ⊔ B from le_sup_left) a.property)
          ((show B ≤ A ⊔ B from le_sup_right) b.property)⟩ := by
    apply Subtype.ext; rw [commutingSupEquivPiMatrix_symm_coe]
    exact activeBlockPairSumHom_apply_kronecker hAB eA eB a b
  rw [← hsymm, StarAlgEquiv.apply_symm_apply]

open scoped Classical in
/-- Complex dimension of `A ⊔ B`: the sum of `(n μ * m ν)^2` over active pairs `(μ, ν)`. -/
theorem finrank_sup_of_equiv_pi_matrix [Fintype α] [Fintype β] :
    Module.finrank ℂ ↥(A ⊔ B) =
      ∑ p ∈ Finset.univ.filter (fun p : α × β ↦ jointBlockProj eA eB p.1 p.2 ≠ 0),
        (n p.1 * m p.2) ^ 2 := by
  rw [(commutingSupEquivPiMatrix hAB eA eB).toAlgEquiv.toLinearEquiv.finrank_eq,
    Module.finrank_pi_fintype ℂ, Finset.sum_subtype
      (p := fun p : α × β ↦ jointBlockProj eA eB p.1 p.2 ≠ 0)
      (Finset.univ.filter (fun p : α × β ↦ jointBlockProj eA eB p.1 p.2 ≠ 0))
      (fun _ ↦ by simp)]
  exact Finset.sum_congr rfl fun p _ ↦ by simp [Module.finrank_matrix, sq]

end Commuting

end ProjectionsAndProduct

section Multiplicity

variable {I : Type*} [Fintype I] [DecidableEq I]

private noncomputable def piRangeEquivRangeSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : ι → Matrix I I ℂ) (hQ : ∀ a b, Q a * Q b = if a = b then Q a else 0) :
    (∀ a : ι, LinearMap.range (Matrix.mulVecLin (Q a))) ≃ₗ[ℂ]
      LinearMap.range (Matrix.mulVecLin (∑ a : ι, Q a)) :=
  have hQ_vec : ∀ (b a : ι) (v : LinearMap.range (Matrix.mulVecLin (Q a))),
      Q b *ᵥ (v : I → ℂ) = if b = a then (v : I → ℂ) else 0 := by
    rintro b a ⟨_, u, rfl⟩; change Q b *ᵥ (Q a *ᵥ u) = _
    rw [Matrix.mulVec_mulVec, hQ b a]
    split_ifs with h
    · subst h; rfl
    · simp
  have hS : (∑ a : ι, Q a) * (∑ a : ι, Q a) = ∑ a : ι, Q a := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single a]
    · rw [hQ a a, ite_eq_left rfl]
    · exact fun b _ hba ↦ by rw [hQ a b, ite_eq_right hba.symm]
    · exact fun ha ↦ absurd (Finset.mem_univ a) ha
  have hproj : ∀ (v : ∀ a : ι, LinearMap.range (Matrix.mulVecLin (Q a))) (b : ι),
      Q b *ᵥ (∑ a : ι, (v a : I → ℂ)) = (v b : I → ℂ) := fun v b ↦ by
    rw [Matrix.mulVec_sum, Finset.sum_eq_single b]
    · rw [hQ_vec b b (v b), ite_eq_left rfl]
    · exact fun a _ hab ↦ by rw [hQ_vec b a (v a), ite_eq_right hab.symm]
    · exact fun hb ↦ absurd (Finset.mem_univ b) hb
  { toFun := fun v ↦ ⟨∑ a : ι, (v a : I → ℂ), ⟨∑ a : ι, (v a : I → ℂ), by
      change (∑ b : ι, Q b) *ᵥ (∑ a : ι, (v a : I → ℂ)) = ∑ a : ι, (v a : I → ℂ)
      rw [Matrix.sum_mulVec]; exact Finset.sum_congr rfl fun b _ ↦ hproj v b⟩⟩
    map_add' := fun _ _ ↦ Subtype.ext (by
      simp only [Pi.add_apply, Submodule.coe_add, Finset.sum_add_distrib])
    map_smul' := fun _ _ ↦ Subtype.ext (by
      simp only [Pi.smul_apply, Submodule.coe_smul, Finset.smul_sum, RingHom.id_apply])
    invFun := fun w a ↦ ⟨Matrix.mulVecLin (Q a) (w : I → ℂ), ⟨w, rfl⟩⟩
    left_inv := fun v ↦ funext fun b ↦ Subtype.ext (hproj v b)
    right_inv := fun ⟨_, u, rfl⟩ ↦ Subtype.ext (by
      change (∑ a : ι, Q a *ᵥ ((∑ a : ι, Q a) *ᵥ u)) = (∑ a : ι, Q a) *ᵥ u
      rw [← Matrix.sum_mulVec, Matrix.mulVec_mulVec, hS]) }

omit [DecidableEq I] in
/-- For a non-unital star-algebra homomorphism `Φ : M_κ(ℂ) →⋆ₙₐ[ℂ] M_I(ℂ)` from a nonempty full
matrix algebra, `finrank (range (Φ 1)) = |κ| * finrank (range (Φ (E_{i₀, i₀})))`.
Source: Schumacher--Werner, arXiv:quant-ph/0405174, Propositions `Cshom` and `Cscom`,
lines 2101--2138. -/
theorem finrank_range_map_one_eq_card_mul {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Φ : Matrix κ κ ℂ →⋆ₙₐ[ℂ] Matrix I I ℂ) (i₀ : κ) :
    Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin (Φ 1))) =
      Fintype.card κ *
        Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin (Φ (Matrix.single i₀ i₀ 1)))) := by
  classical
  let P : κ → Matrix I I ℂ := fun i ↦ Φ (Matrix.single i i 1)
  have hP_orth : ∀ i j : κ, P i * P j = if i = j then P i else 0 := by
    intro i j; change Φ (Matrix.single i i 1) * Φ (Matrix.single j j 1) = _
    rw [← map_mul]; by_cases hij : i = j
    · subst hij; simp [P, Matrix.single_mul_single_same]
    · have h0 : Matrix.single i i (1 : ℂ) * Matrix.single j j 1 = 0 := by
        ext a b; rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun k _ ↦ by
          simp only [Matrix.single, Matrix.of_apply, mul_ite, mul_one, mul_zero,
            ite_eq_right_iff, one_ne_zero, imp_false]
          exact fun ⟨h1, _⟩ ⟨_, h2⟩ ↦ hij (h2.trans h1.symm)
      simp [hij, h0]
  have hP_sum : ∑ i : κ, P i = Φ 1 := by simp only [P, ← map_sum, Matrix.sum_single_one]
  have hiso : ∀ i : κ,
      LinearMap.range (Matrix.mulVecLin (P i₀)) ≃ₗ[ℂ] LinearMap.range (Matrix.mulVecLin (P i)) := by
    intro i
    have hE_left : ∀ a b : κ, Φ (Matrix.single a b 1) * Φ (Matrix.single b a 1) = P a :=
      fun a b ↦ by rw [← map_mul, Matrix.single_mul_single_same, mul_one]
    have hE_mem : ∀ (a b : κ) (v : I → ℂ),
        Φ (Matrix.single a b 1) *ᵥ v ∈ LinearMap.range (Matrix.mulVecLin (P a)) := fun a b v ↦
      ⟨Φ (Matrix.single a b 1) *ᵥ v, by
        change P a *ᵥ (Φ (Matrix.single a b 1) *ᵥ v) = _
        rw [Matrix.mulVec_mulVec]; dsimp [P]
        rw [← map_mul, Matrix.single_mul_single_same, one_mul]⟩
    exact
      { toFun := fun v ↦ ⟨Φ (Matrix.single i i₀ 1) *ᵥ (v : I → ℂ), hE_mem i i₀ v⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp only [Submodule.coe_add, Matrix.mulVec_add])
        map_smul' := fun _ _ ↦ Subtype.ext (by
          simp only [Submodule.coe_smul, Matrix.mulVec_smul, RingHom.id_apply])
        invFun := fun w ↦ ⟨Φ (Matrix.single i₀ i 1) *ᵥ (w : I → ℂ), hE_mem i₀ i w⟩
        left_inv := fun ⟨_, u, rfl⟩ ↦ Subtype.ext (by
          change Φ (Matrix.single i₀ i 1) *ᵥ (Φ (Matrix.single i i₀ 1) *ᵥ (P i₀ *ᵥ u)) = P i₀ *ᵥ u
          rw [Matrix.mulVec_mulVec, hE_left i₀ i, Matrix.mulVec_mulVec, hP_orth, ite_eq_left rfl])
        right_inv := fun ⟨_, u, rfl⟩ ↦ Subtype.ext (by
          change Φ (Matrix.single i i₀ 1) *ᵥ (Φ (Matrix.single i₀ i 1) *ᵥ (P i *ᵥ u)) = P i *ᵥ u
          rw [Matrix.mulVec_mulVec, hE_left i i₀, Matrix.mulVec_mulVec, hP_orth, ite_eq_left rfl]) }
  rw [← hP_sum, ← (piRangeEquivRangeSum P hP_orth).finrank_eq, Module.finrank_pi_fintype ℂ]
  calc
    _ = ∑ _i : κ, Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin (P i₀))) :=
      Finset.sum_congr rfl fun i _ => (hiso i).finrank_eq.symm
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl

section BlockMultiplicity

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {n : α → ℕ} {m : β → ℕ}
variable {A B : StarSubalgebra ℂ (Matrix I I ℂ)}
variable (hAB : ∀ a ∈ A, ∀ b ∈ B, Commute a b)
variable (eA : A ≃⋆ₐ[ℂ] ∀ μ : α, Matrix (Fin (n μ)) (Fin (n μ)) ℂ)
variable (eB : B ≃⋆ₐ[ℂ] ∀ ν : β, Matrix (Fin (m ν)) (Fin (m ν)) ℂ)
include hAB

private theorem jointBlockProj_mul_prod (p q : α × β) :
    jointBlockProj eA eB p.1 p.2 * jointBlockProj eA eB q.1 q.2 =
      if p = q then jointBlockProj eA eB p.1 p.2 else 0 := by
  rcases p with ⟨μ₁, ν₁⟩; rcases q with ⟨μ₂, ν₂⟩; rw [jointBlockProj_mul hAB]
  by_cases h : (μ₁, ν₁) = (μ₂, ν₂)
  · cases h; simp
  · have hnot : ¬ (μ₁ = μ₂ ∧ ν₁ = ν₂) := fun ⟨h1, h2⟩ ↦ h (Prod.ext h1 h2)
    simp [h, hnot]

/-- The ranges of the joint block projections decompose `I → ℂ` as an internal direct sum.
Source: Schumacher--Werner, arXiv:quant-ph/0405174, Proposition `Cscom`, lines 2119--2138. -/
theorem isInternal_range_jointBlockProj [Finite α] [Finite β] :
    DirectSum.IsInternal
      (fun p : α × β ↦ LinearMap.range (Matrix.mulVecLin (jointBlockProj eA eB p.1 p.2))) := by
  classical
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  let Q : α × β → Matrix I I ℂ := fun p ↦ jointBlockProj eA eB p.1 p.2
  have hsum : ∑ p : α × β, Q p = 1 := by rw [Fintype.sum_prod_type]; exact sum_jointBlockProj eA eB
  let eFull : (⨁ p : α × β, LinearMap.range (Matrix.mulVecLin (Q p))) ≃ₗ[ℂ] (I → ℂ) :=
    (DirectSum.linearEquivFunOnFintype ℂ (α × β) _).trans <|
      (piRangeEquivRangeSum Q (jointBlockProj_mul_prod hAB eA eB)).trans <|
        (LinearEquiv.ofEq _ ⊤ (by rw [hsum, Matrix.mulVecLin_one, LinearMap.range_id])).trans
          Submodule.topEquiv
  have hcoe : DirectSum.coeLinearMap
      (fun p : α × β ↦ LinearMap.range (Matrix.mulVecLin (Q p))) = eFull.toLinearMap := by
    refine DirectSum.linearMap_ext ℂ fun p ↦ LinearMap.ext fun v ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.coeLinearMap_lof]
    change (v : I → ℂ) = ∑ q : α × β,
      ((DirectSum.of (fun r : α × β ↦ LinearMap.range (Matrix.mulVecLin (Q r))) p v q :
        LinearMap.range (Matrix.mulVecLin (Q q))) : I → ℂ)
    rw [Finset.sum_eq_single p]
    · rw [DirectSum.of_eq_same]
    · exact fun q _ hqp ↦ by rw [DirectSum.of_apply, dite_eq_right hqp.symm]; rfl
    · exact fun hp ↦ absurd (Finset.mem_univ p) hp
  rw [DirectSum.IsInternal, show (DirectSum.coeAddMonoidHom
      (fun p : α × β ↦ LinearMap.range (Matrix.mulVecLin (jointBlockProj eA eB p.1 p.2))) :
        _ → _) = eFull from congrArg DFunLike.coe hcoe]
  exact eFull.bijective

variable (hn : ∀ μ, 0 < n μ) (hm : ∀ ν, 0 < m ν)

/-- Ambient representation multiplicity `r μ ν` of block pair `(μ, ν)`: range dimension of a
minimal diagonal matrix unit under `blockPairMulMap hAB eA eB μ ν`.
Source: Schumacher--Werner, arXiv:quant-ph/0405174, Proposition `Cscom` and Equation `multip`,
lines 2119--2138. -/
noncomputable def blockPairMultiplicity (μ : α) (ν : β) : ℕ :=
  Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin
    (blockPairMulMap hAB eA eB μ ν
      (Matrix.single (⟨0, hn μ⟩, ⟨0, hm ν⟩) (⟨0, hn μ⟩, ⟨0, hm ν⟩) 1))))

/-- The range of `e μ ν` has dimension `r μ ν * n μ * m ν`.
Source: Schumacher--Werner, arXiv:quant-ph/0405174, Proposition `Cscom`, lines 2119--2138. -/
theorem finrank_range_jointBlockProj (μ : α) (ν : β) :
    Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin (jointBlockProj eA eB μ ν))) =
      blockPairMultiplicity hAB eA eB hn hm μ ν * n μ * m ν := by
  have h := finrank_range_map_one_eq_card_mul (blockPairMulMap hAB eA eB μ ν)
    (⟨0, hn μ⟩, ⟨0, hm ν⟩)
  rw [blockPairMulMap_one] at h
  rw [h]; simp only [blockPairMultiplicity, Fintype.card_prod, Fintype.card_fin]; ring

/-- A block pair has multiplicity zero if and only if its joint block projection vanishes. -/
theorem blockPairMultiplicity_eq_zero_iff (μ : α) (ν : β) :
    blockPairMultiplicity hAB eA eB hn hm μ ν = 0 ↔ jointBlockProj eA eB μ ν = 0 := by
  have hdim := finrank_range_jointBlockProj hAB eA eB hn hm μ ν
  have hnm : n μ * m ν ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt (hn μ)) (Nat.ne_of_gt (hm ν))
  constructor
  · intro hr0
    have hfr0 : Module.finrank ℂ (jointBlockProj eA eB μ ν).mulVecLin.range = 0 := by
      rw [hdim, hr0, zero_mul, zero_mul]
    exact Matrix.mulVecLin_injective <|
      (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hfr0)).trans
        Matrix.mulVecLin_zero.symm
  · intro he0
    have hfr0 : Module.finrank ℂ
        (LinearMap.range (Matrix.mulVecLin (jointBlockProj eA eB μ ν))) = 0 := by
      rw [he0, Matrix.mulVecLin_zero, LinearMap.range_zero, finrank_bot]
    rw [hdim, mul_assoc] at hfr0; exact (Nat.mul_eq_zero.mp hfr0).resolve_right hnm

/-- **Schumacher--Werner Equation `multip`.**
`∑ μ, ∑ ν, r μ ν * n μ * m ν = Fintype.card I`.
Source: Schumacher--Werner, arXiv:quant-ph/0405174, Proposition `Cscom` and Equation `multip`,
lines 2119--2138. -/
theorem sum_blockPairMultiplicity_mul_eq_card [Fintype α] [Fintype β] :
    ∑ μ : α, ∑ ν : β, blockPairMultiplicity hAB eA eB hn hm μ ν * n μ * m ν =
      Fintype.card I := by
  have hsum := (piRangeEquivRangeSum (fun p : α × β ↦ jointBlockProj eA eB p.1 p.2)
    (jointBlockProj_mul_prod hAB eA eB)).finrank_eq
  rw [Module.finrank_pi_fintype ℂ,
    show (∑ p : α × β, jointBlockProj eA eB p.1 p.2) = 1 by
      rw [Fintype.sum_prod_type, sum_jointBlockProj],
    Matrix.mulVecLin_one, LinearMap.range_id, finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.sum_prod_type] at hsum
  simp_rw [← finrank_range_jointBlockProj hAB eA eB hn hm]; exact hsum

end BlockMultiplicity

/-- **Single-block multiplicity equation (`r * p * q = |I|`).**
When two commuting unital star-subalgebras of `Matrix I I ℂ` are full matrix algebras of positive
sizes `p` and `q`, there exists `r : ℕ` with `r * p * q = Fintype.card I` and `0 < r` whenever
`I` is nonempty.
Source: Schumacher--Werner, arXiv:quant-ph/0405174, Equation `multip`, lines 2124--2128. -/
theorem exists_multiplicity_mul_eq_card_of_equiv_matrix
    {A B : StarSubalgebra ℂ (Matrix I I ℂ)}
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hAB : ∀ a ∈ A, ∀ b ∈ B, Commute a b)
    (eA : A ≃⋆ₐ[ℂ] Matrix (Fin p) (Fin p) ℂ) (eB : B ≃⋆ₐ[ℂ] Matrix (Fin q) (Fin q) ℂ) :
    ∃ r : ℕ, r * p * q = Fintype.card I ∧ (Nonempty I → 0 < r) := by
  let toUnit (k : ℕ) : Matrix (Fin k) (Fin k) ℂ ≃⋆ₐ[ℂ] (Unit → Matrix (Fin k) (Fin k) ℂ) :=
    { toFun := fun x _ ↦ x, invFun := fun f ↦ f (), left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ funext fun () ↦ rfl, map_mul' := fun _ _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, map_star' := fun _ ↦ rfl }
  let eA' := eA.trans (toUnit p); let eB' := eB.trans (toUnit q)
  have h := sum_blockPairMultiplicity_mul_eq_card hAB eA' eB' (fun _ ↦ hp) (fun _ ↦ hq)
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at h
  refine ⟨blockPairMultiplicity hAB eA' eB' (fun _ ↦ hp) (fun _ ↦ hq) () (), h, fun hne ↦ ?_⟩
  have hcard : 0 < Fintype.card I := Fintype.card_pos_iff.mpr hne
  exact Nat.pos_of_ne_zero fun hr ↦ by rw [hr, zero_mul, zero_mul] at h; omega

end Multiplicity

section ArbitraryStarSubalgebras

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Wedderburn star-algebra decomposition for matrix star-subalgebras.**
Every unital star-subalgebra of `Matrix I I ℂ` is star-isomorphic to a finite direct sum of full
complex matrix algebras of positive block sizes, obtained from
`StarSubalgebra.exists_unitary_conj_blockDiagonal_iff`.
Source: Wolf (2012), Eq. (1.39) and Theorem 6.14; Schumacher--Werner, arXiv:quant-ph/0405174,
Proposition `Csform`, lines 2082--2098 (the abstract finite-dimensional C*-algebra to
matrix-realized Gelfand--Naimark scope restriction is documented in
`docs/paper-gaps/sw04_csform_matrix_scope.tex`). -/
theorem exists_starAlgEquiv_pi_matrix (S : StarSubalgebra ℂ (Matrix I I ℂ)) :
    ∃ (K : ℕ) (d : Fin K → ℕ), (∀ k, 0 < d k) ∧
      Nonempty (↥S ≃⋆ₐ[ℂ] ∀ k : Fin K, Matrix (Fin (d k)) (Fin (d k)) ℂ) := by
  classical
  obtain ⟨K, d, m, e, U, hU, hd, hm, hiff⟩ := S.exists_unitary_conj_blockDiagonal_iff
  have hU1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have h1U : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  let blkHom : (∀ k : Fin K, Matrix (Fin (d k)) (Fin (d k)) ℂ) →⋆ₐ[ℂ]
      Matrix ((k : Fin K) × (Fin (m k) × Fin (d k)))
        ((k : Fin K) × (Fin (m k) × Fin (d k))) ℂ :=
    { toFun := fun B ↦ Matrix.blockDiagonal' fun k ↦ (1 : Matrix (Fin (m k)) (Fin (m k)) ℂ) ⊗ₖ B k
      map_one' := by
        simp only [Pi.one_apply, Matrix.one_kronecker_one]
        exact Matrix.blockDiagonal'_one
      map_mul' := fun _ _ ↦ by
        rw [← Matrix.blockDiagonal'_mul]; congr 1; funext k
        rw [← Matrix.mul_kronecker_mul, one_mul]; rfl
      map_zero' := by
        simp only [Pi.zero_apply, Matrix.kronecker_zero]
        exact Matrix.blockDiagonal'_zero
      map_add' := fun _ _ ↦ by
        rw [← Matrix.blockDiagonal'_add]; congr 1; funext k; exact Matrix.kronecker_add _ _ _
      commutes' := fun c ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, Pi.smul_apply, Pi.one_apply,
          Matrix.kronecker_smul, Matrix.one_kronecker_one]
        change Matrix.blockDiagonal' (c • (1 : ∀ k : Fin K,
          Matrix (Fin (m k) × Fin (d k)) (Fin (m k) × Fin (d k)) ℂ)) = _
        rw [Matrix.blockDiagonal'_smul, Matrix.blockDiagonal'_one]
      map_star' := fun B ↦ by
        ext ⟨k₁, i₁, j₁⟩ ⟨k₂, i₂, j₂⟩; by_cases hk : k₁ = k₂
        · subst hk; simp [Matrix.star_eq_conjTranspose, Matrix.blockDiagonal'_apply_eq,
            Matrix.kroneckerMap_apply, Matrix.one_apply]
          by_cases hi : i₁ = i₂ <;> simp [hi, eq_comm]
        · simp [Matrix.star_eq_conjTranspose, Matrix.blockDiagonal'_apply_ne _ _ _ hk,
            Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hk)] }
  let conjU := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) ⟨U, hU⟩
  let fullHom :=
    conjU.toStarAlgHom.comp ((Matrix.reindexStarAlgEquiv ℂ ℂ e).toStarAlgHom.comp blkHom)
  have hmem : ∀ B, fullHom B ∈ S := fun B ↦ (hiff _).mpr ⟨B, by
    change star U * (U * Matrix.reindex e e (blkHom B) * star U) * U =
      Matrix.reindex e e (blkHom B)
    simp only [mul_assoc, ← mul_assoc (star U) U, h1U, one_mul, mul_one]⟩
  let ψ := fullHom.codRestrict S hmem
  have hbij : Function.Bijective ψ := ⟨fun B₁ B₂ hB ↦ by
    have hre : blkHom B₁ = blkHom B₂ :=
      (Matrix.reindexStarAlgEquiv ℂ ℂ e).injective (conjU.injective (congrArg Subtype.val hB))
    funext k; ext j₁ j₂
    simpa only [blkHom, StarAlgHom.coe_mk', AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, Matrix.blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply,
      Matrix.one_apply_eq, one_mul] using
      congrArg (fun X ↦ X ⟨k, (⟨0, hm k⟩, j₁)⟩ ⟨k, (⟨0, hm k⟩, j₂)⟩) hre,
    fun ⟨A, hA⟩ ↦ by
      obtain ⟨B, hAB⟩ := (hiff A).mp hA; refine ⟨B, Subtype.ext ?_⟩
      change U * Matrix.reindex e e (Matrix.blockDiagonal' fun k ↦
        (1 : Matrix (Fin (m k)) (Fin (m k)) ℂ) ⊗ₖ B k) * star U = A
      rw [← hAB]; simp only [mul_assoc, ← mul_assoc U (star U), hU1, one_mul, mul_one]⟩
  exact ⟨K, d, hd, ⟨(StarAlgEquiv.ofBijective ψ hbij).symm⟩⟩

/-- **Schumacher--Werner Proposition `Cscom` and Equation `multip` for arbitrary commuting
matrix star-subalgebras.**
Any two commuting unital star-subalgebras `A, B` of `Matrix I I ℂ` admit direct-sum matrix
decompositions with multiplicities `r μ ν` such that `A ⊔ B` is star-isomorphic to the direct sum
of `M_{n μ × m ν}(ℂ)` over pairs with `r μ ν ≠ 0`, and
`∑ μ, ∑ ν, r μ ν * n μ * m ν = Fintype.card I`.
Source: Schumacher--Werner, arXiv:quant-ph/0405174, Proposition `Cscom` and Equation `multip`,
lines 2119--2138. -/
theorem exists_commutingSup_decomp_and_multiplicity
    (A B : StarSubalgebra ℂ (Matrix I I ℂ)) (hAB : ∀ a ∈ A, ∀ b ∈ B, Commute a b) :
    ∃ (KA KB : ℕ) (n : Fin KA → ℕ) (m : Fin KB → ℕ) (r : Fin KA → Fin KB → ℕ),
      (∀ μ, 0 < n μ) ∧ (∀ ν, 0 < m ν) ∧
      Nonempty (↥A ≃⋆ₐ[ℂ] ∀ μ : Fin KA, Matrix (Fin (n μ)) (Fin (n μ)) ℂ) ∧
      Nonempty (↥B ≃⋆ₐ[ℂ] ∀ ν : Fin KB, Matrix (Fin (m ν)) (Fin (m ν)) ℂ) ∧
      Nonempty (↥(A ⊔ B) ≃⋆ₐ[ℂ]
        ∀ p : {p : Fin KA × Fin KB // r p.1 p.2 ≠ 0},
          Matrix (Fin (n p.val.1) × Fin (m p.val.2)) (Fin (n p.val.1) × Fin (m p.val.2)) ℂ) ∧
      ∑ μ : Fin KA, ∑ ν : Fin KB, r μ ν * n μ * m ν = Fintype.card I := by
  obtain ⟨KA, n, hn, ⟨eA⟩⟩ := exists_starAlgEquiv_pi_matrix A
  obtain ⟨KB, m, hm, ⟨eB⟩⟩ := exists_starAlgEquiv_pi_matrix B
  let r := blockPairMultiplicity hAB eA eB hn hm
  let eIdx := Equiv.subtypeEquivRight fun p : Fin KA × Fin KB ↦
    not_congr (blockPairMultiplicity_eq_zero_iff hAB eA eB hn hm p.1 p.2).symm
  let ePi :
      (∀ p : {p : Fin KA × Fin KB // jointBlockProj eA eB p.1 p.2 ≠ 0},
        Matrix (Fin (n p.val.1) × Fin (m p.val.2)) (Fin (n p.val.1) × Fin (m p.val.2)) ℂ) ≃⋆ₐ[ℂ]
      (∀ p : {p : Fin KA × Fin KB // r p.1 p.2 ≠ 0},
        Matrix (Fin (n p.val.1) × Fin (m p.val.2)) (Fin (n p.val.1) × Fin (m p.val.2)) ℂ) :=
    { toFun := fun f p ↦ f (eIdx.symm p), invFun := fun g p ↦ g (eIdx p),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, map_star' := fun _ ↦ rfl }
  exact ⟨KA, KB, n, m, r, hn, hm, ⟨eA⟩, ⟨eB⟩,
    ⟨(commutingSupEquivPiMatrix hAB eA eB).trans ePi⟩,
    sum_blockPairMultiplicity_mul_eq_card hAB eA eB hn hm⟩

end ArbitraryStarSubalgebras

end StarSubalgebra
