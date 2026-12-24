/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.KrausMap.KrausMap
public import QICLean.Channel.TransferMatrix.Basic
public import QICLean.Channel.Schwarz.PositiveMapProperties

/-!
# Self-dual channels (Wolf §2.3, Proposition 2.6)

Let $T : M_d(\mathbb C) \to M_d(\mathbb C)$ be completely positive and let $T^*$ be
its dual, characterized by
\(\operatorname{tr}[A\, T^*(B)] = \operatorname{tr}[T(A)\, B]\). Wolf's
Proposition 2.6 states that

1. $T = T^*$,
2. the transfer matrix \(\operatorname{tr}[\sigma_\alpha^\dagger T(\sigma_\beta)]\)
   is Hermitian,
3. \(T(X) = \sum_j K_j X K_j^\dagger\) for a family of Hermitian $K_j$

are equivalent.

## Basis convention

Wolf's transfer matrix \(\operatorname{tr}[F_\alpha^\dagger T(G_\beta)]\)
(Equation (2.20)) is built from two orthonormal families; condition 2 is the special
case $F_\alpha = G_\alpha = \sigma_\alpha$. Orthonormality is with respect to the
Hilbert-Schmidt inner product
\(\operatorname{tr}[\sigma_\alpha^\dagger \sigma_\beta] = \delta_{\alpha\beta}\)
(Equation (2.18) with $P = \mathbf 1$), and this is the convention carried by
`HilbertSchmidtOrthonormal`. Hermiticity of the family plays no role in the
equivalence; a Hermitian Hilbert-Schmidt orthonormal basis is precisely a
`TracePairingSelfDualBasis`, since for $\sigma_\alpha^\dagger = \sigma_\alpha$ the
two pairings \(\operatorname{tr}[\sigma_\alpha^\dagger X]\) and
\(\operatorname{tr}[\sigma_\alpha X]\) coincide.

## Main definitions

* `HilbertSchmidtOrthonormal` —
  \(\operatorname{tr}[\sigma_\alpha^\dagger \sigma_\beta] = \delta_{\alpha\beta}\)
  (Wolf Equation (2.18) with $P = \mathbf 1$)
* `transferMatrixOfBasis` — Wolf Equation (2.20) for identical families
  $F_\alpha = G_\alpha$

## Main results

* `self_dual_tfae` — Wolf Proposition 2.6: the three-way equivalence
* `transferMatrixOfBasis_isHermitian_iff` — condition 1 versus condition 2
* `transferMatrix_isHermitian_iff_traceAdjointMap_eq_self` — condition 2 for the
  matrix-unit transfer matrix of `QICLean.Channel.TransferMatrix.Basic`

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Section 2.3,
  Proposition 2.6][Wolf2012Quantum]
-/

@[expose] public section

open Matrix
open scoped ComplexStarModule

variable {D : ℕ}

/-! ### Hilbert-Schmidt orthonormal families -/

/-- A family of matrices is **Hilbert-Schmidt orthonormal** when
\(\operatorname{tr}[\sigma_\alpha^\dagger \sigma_\beta] = \delta_{\alpha\beta}\)
(Wolf Equation (2.18) with $P = \mathbf 1$). -/
def HilbertSchmidtOrthonormal {ι : Type*} [DecidableEq ι]
    (σ : ι → Matrix (Fin D) (Fin D) ℂ) : Prop :=
  ∀ α β, Matrix.trace ((σ α)ᴴ * σ β) = if α = β then 1 else 0

namespace HilbertSchmidtOrthonormal

variable {ι : Type*} [Finite ι] [DecidableEq ι]
variable {σ : Module.Basis ι ℂ (Matrix (Fin D) (Fin D) ℂ)}

/-- In a Hilbert-Schmidt orthonormal basis the coordinates of $X$ are the pairings
\(\operatorname{tr}[\sigma_\alpha^\dagger X]\). -/
theorem repr_apply (hσ : HilbertSchmidtOrthonormal (σ ·))
    (X : Matrix (Fin D) (Fin D) ℂ) (α : ι) :
    σ.repr X α = Matrix.trace ((σ α)ᴴ * X) := by
  let _ := Fintype.ofFinite ι
  conv_rhs => rw [← σ.sum_repr X]
  rw [Matrix.mul_sum, Matrix.trace_sum]
  simp_rw [Matrix.mul_smul, Matrix.trace_smul, hσ α, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  simp

/-- A Hermitian Hilbert-Schmidt orthonormal basis is trace-self-dual: for
$\sigma_\alpha^\dagger = \sigma_\alpha$ the coordinate functionals are
$X \mapsto \operatorname{tr}[\sigma_\alpha X]$. -/
theorem tracePairingSelfDualBasis (hσ : HilbertSchmidtOrthonormal (σ ·))
    (hherm : ∀ α, (σ α)ᴴ = σ α) : TracePairingSelfDualBasis σ := by
  intro α X
  rw [hσ.repr_apply X α, hherm]

/-- A matrix pairing to zero against every member of a Hilbert-Schmidt orthonormal
basis is zero. -/
theorem eq_zero_of_trace_conjTranspose_mul (hσ : HilbertSchmidtOrthonormal (σ ·))
    {X : Matrix (Fin D) (Fin D) ℂ} (h : ∀ α, Matrix.trace ((σ α)ᴴ * X) = 0) :
    X = 0 := by
  refine σ.repr.injective ?_
  ext α
  simp [hσ.repr_apply X α, h α]

end HilbertSchmidtOrthonormal

/-! ### The transfer matrix in a single orthonormal family -/

/-- The **transfer matrix** of $T$ in the family $\sigma$ used on both sides,
\(\operatorname{tr}[\sigma_\alpha^\dagger T(\sigma_\beta)]\). This is Wolf
Equation (2.20) with $F_\alpha = G_\alpha = \sigma_\alpha$. -/
noncomputable def transferMatrixOfBasis {ι : Type*}
    (σ : ι → Matrix (Fin D) (Fin D) ℂ)
    (T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) :
    Matrix ι ι ℂ :=
  Matrix.of fun α β => Matrix.trace ((σ α)ᴴ * T (σ β))

@[simp]
theorem transferMatrixOfBasis_apply {ι : Type*}
    (σ : ι → Matrix (Fin D) (Fin D) ℂ)
    (T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) (α β : ι) :
    transferMatrixOfBasis σ T α β = Matrix.trace ((σ α)ᴴ * T (σ β)) := rfl

/-- For a Hermiticity-preserving map the dual map is represented by the Hermitian
conjugate transfer matrix (Wolf §2.3, paragraph following Equation (2.20)). -/
theorem transferMatrixOfBasis_conjTranspose {ι : Type*}
    (σ : ι → Matrix (Fin D) (Fin D) ℂ)
    (T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (hHP : ∀ X, T Xᴴ = (T X)ᴴ) :
    (transferMatrixOfBasis σ T)ᴴ =
      transferMatrixOfBasis σ (Matrix.traceAdjointMap T) := by
  ext α β
  rw [Matrix.conjTranspose_apply, transferMatrixOfBasis_apply,
    transferMatrixOfBasis_apply, ← Matrix.trace_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← hHP,
    Matrix.trace_mul_comm, Matrix.trace_mul_comm ((σ α)ᴴ)]
  exact (Matrix.trace_traceAdjointMap_mul T (σ β) ((σ α)ᴴ)).symm

/-- The transfer matrix in a Hilbert-Schmidt orthonormal basis determines the map:
\(\widehat T = \widehat S\) forces $T = S$. Pairing the difference against every
basis element gives \(\operatorname{tr}[\sigma_\alpha^\dagger (T - S)(\sigma_\beta)]
= 0\), and nondegeneracy of the Hilbert-Schmidt pairing forces
\((T - S)(\sigma_\beta) = 0\) on a basis. -/
private theorem transferMatrixOfBasis_injective {ι : Type*} [Finite ι] [DecidableEq ι]
    {σ : Module.Basis ι ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hσ : HilbertSchmidtOrthonormal (σ ·)) :
    Function.Injective (transferMatrixOfBasis (D := D) (σ ·)) := by
  intro S T h
  refine σ.ext fun β => ?_
  refine sub_eq_zero.mp (hσ.eq_zero_of_trace_conjTranspose_mul fun α => ?_)
  have hαβ := congrFun (congrFun h α) β
  rw [transferMatrixOfBasis_apply, transferMatrixOfBasis_apply] at hαβ
  rw [Matrix.mul_sub, Matrix.trace_sub, hαβ]
  simp

/-- **Wolf Proposition 2.6, conditions 1 and 2**: for a Hermiticity-preserving map the
transfer matrix in a Hilbert-Schmidt orthonormal basis used on both sides is
Hermitian exactly when the map equals its dual. -/
theorem transferMatrixOfBasis_isHermitian_iff {ι : Type*} [Finite ι] [DecidableEq ι]
    {σ : Module.Basis ι ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hσ : HilbertSchmidtOrthonormal (σ ·))
    {T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ}
    (hHP : ∀ X, T Xᴴ = (T X)ᴴ) :
    (transferMatrixOfBasis (σ ·) T).IsHermitian ↔ Matrix.traceAdjointMap T = T := by
  change (transferMatrixOfBasis (σ ·) T)ᴴ = transferMatrixOfBasis (σ ·) T ↔ _
  rw [transferMatrixOfBasis_conjTranspose (σ ·) T hHP]
  exact ⟨fun h => transferMatrixOfBasis_injective hσ h, fun h => by rw [h]⟩

/-! ### Kraus families and the dual map -/

/-- **Wolf Proposition 2.6, direction \(1 \to 3\)**: a map with the two Kraus
representations \(T(X) = \sum_j K_j X K_j^\dagger\) and
\(T(X) = \sum_j K_j^\dagger X K_j\) is written as
\(T(X) = \frac{1}{2} \sum_j (K_j X K_j^\dagger + K_j^\dagger X K_j)\). With the Hermitian parts
\(A_j = (K_j + K_j^\dagger)/2\) and \(B_j = i(K_j^\dagger - K_j)/2\) of \(K_j = A_j + i B_j\),
each summand is \(2 (A_j X A_j + B_j X B_j)\), so the \(A_j\) and \(B_j\) are Kraus operators
of \(T\). -/
theorem exists_hermitian_kraus_of_self_dual {r : ℕ}
    (K : Fin r → Matrix (Fin D) (Fin D) ℂ)
    (T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (hK : ∀ X, T X = ∑ i : Fin r, K i * X * (K i)ᴴ)
    (hKdual : ∀ X, T X = ∑ i : Fin r, (K i)ᴴ * X * K i) :
    ∃ (s : ℕ) (L : Fin s → Matrix (Fin D) (Fin D) ℂ),
      (∀ j, (L j)ᴴ = L j) ∧ ∀ X, T X = ∑ j : Fin s, L j * X * (L j)ᴴ := by
  let L : Fin r ⊕ Fin r → Matrix (Fin D) (Fin D) ℂ :=
    Sum.elim (fun i ↦ (ℜ (K i) : Matrix (Fin D) (Fin D) ℂ)) fun i ↦ ℑ (K i)
  have hL (p : Fin r ⊕ Fin r) : (L p)ᴴ = L p := by
    rcases p with i | i
    exacts [(ℜ (K i)).property, (ℑ (K i)).property]
  refine ⟨r + r, L ∘ finSumFinEquiv.symm, fun j ↦ hL _, fun X ↦ ?_⟩
  have hterm (i : Fin r) : K i * X * (K i)ᴴ + (K i)ᴴ * X * K i =
      (2 : ℂ) • (L (.inl i) * X * L (.inl i) + L (.inr i) * X * L (.inr i)) := by
    have hK : K i = L (.inl i) + Complex.I • L (.inr i) :=
      (realPart_add_I_smul_imaginaryPart (K i)).symm
    rw [hK, conjTranspose_add, conjTranspose_smul, hL, hL, Complex.star_def, Complex.conj_I]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      neg_smul, smul_neg, Matrix.neg_mul, Matrix.mul_neg, smul_smul, Complex.I_mul_I]
    module
  have h2 : (2 : ℂ) • T X = (2 : ℂ) • ∑ p, L p * X * (L p)ᴴ := by
    rw [two_smul]
    nth_rw 2 [hKdual X]
    rw [hK X, ← Finset.sum_add_distrib, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hterm, hL, hL]
  rw [smul_right_injective _ (two_ne_zero' ℂ) h2]
  exact (Equiv.sum_comp finSumFinEquiv.symm fun p ↦ L p * X * (L p)ᴴ).symm

/-! ### The self-dual channel proposition -/

/-- **Wolf Proposition 2.6 (self-dual channels)**: for a completely positive map
$T : M_d(\mathbb C) \to M_d(\mathbb C)$ the following are equivalent.

1. $T$ equals its dual $T^*$, characterized by
   \(\operatorname{tr}[A\, T^*(B)] = \operatorname{tr}[T(A)\, B]\).
2. The transfer matrix \(\operatorname{tr}[\sigma_\alpha^\dagger T(\sigma_\beta)]\)
   in one Hilbert-Schmidt orthonormal basis $\sigma$ used on both sides is
   Hermitian.
3. $T$ admits a family of Hermitian Kraus operators. -/
theorem self_dual_tfae {ι : Type*} [Finite ι] [DecidableEq ι]
    {T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ}
    (hT : IsCPMap T)
    {σ : Module.Basis ι ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hσ : HilbertSchmidtOrthonormal (σ ·)) :
    List.TFAE [
      Matrix.traceAdjointMap T = T,
      (transferMatrixOfBasis (σ ·) T).IsHermitian,
      ∃ (r : ℕ) (K : Fin r → Matrix (Fin D) (Fin D) ℂ),
        (∀ j, (K j)ᴴ = K j) ∧ ∀ X, T X = ∑ j : Fin r, K j * X * (K j)ᴴ
    ] := by
  tfae_have h21 : 2 ↔ 1 :=
    transferMatrixOfBasis_isHermitian_iff hσ (IsPositiveMap.map_conjTranspose hT.isPositiveMap)
  tfae_have h31 : 3 → 1 := by
    rintro ⟨r, K, hherm, hK⟩
    have hTeq : T = Kraus.mapLM K := LinearMap.ext hK
    refine LinearMap.ext fun X => ?_
    rw [hTeq, Kraus.traceAdjointMap_mapLM, Kraus.adjointMapLM_apply, Kraus.adjointMap_apply,
      Kraus.mapLM_apply, Kraus.map_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [hherm i]
  tfae_have h13 : 1 → 3 := by
    intro h1
    obtain ⟨r, K, hK⟩ := hT
    have hTeq : T = Kraus.mapLM K := LinearMap.ext hK
    have hKdual : ∀ X, T X = ∑ i : Fin r, (K i)ᴴ * X * K i := by
      intro X
      conv_lhs => rw [← h1]
      rw [hTeq, Kraus.traceAdjointMap_mapLM, Kraus.adjointMapLM_apply, Kraus.adjointMap_apply]
    exact exists_hermitian_kraus_of_self_dual K T hK hKdual
  tfae_finish

/-! ### Condition 2 in the basis of matrix units -/

/-- For a Hermiticity-preserving map the matrix-unit transfer matrix of the dual
map is the Hermitian conjugate transfer matrix (Wolf §2.3, paragraph following
Equation (2.20)). -/
theorem transferMatrix_conjTranspose_eq_traceAdjointMap
    (T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (hHP : ∀ X, T Xᴴ = (T X)ᴴ) :
    (transferMatrix T)ᴴ = transferMatrix (Matrix.traceAdjointMap T) := by
  ext ⟨j, i⟩ ⟨l, k⟩
  rw [Matrix.conjTranspose_apply, transferMatrix_apply, transferMatrix_apply,
    Matrix.traceAdjointMap_apply_apply, Matrix.trace_single_mul]
  have hswap := hHP (Matrix.single i j (1 : ℂ))
  rw [Matrix.conjTranspose_single, star_one] at hswap
  rw [hswap]
  simp

/-- **Wolf Proposition 2.6, conditions 1 and 2 in matrix units**: a completely positive
map equals its dual exactly when its matrix-unit transfer matrix is Hermitian. -/
theorem transferMatrix_isHermitian_iff_traceAdjointMap_eq_self
    {T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ}
    (hT : IsCPMap T) :
    (transferMatrix T).IsHermitian ↔ Matrix.traceAdjointMap T = T := by
  change (transferMatrix T)ᴴ = transferMatrix T ↔ _
  rw [transferMatrix_conjTranspose_eq_traceAdjointMap T
    (IsPositiveMap.map_conjTranspose hT.isPositiveMap)]
  exact ⟨fun h => transferMatrix_injective h, fun h => by rw [h]⟩
