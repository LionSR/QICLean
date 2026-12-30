/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.ProductGap
public import QICLean.Channel.Entanglement.SchmidtNumber
public import QICLean.Channel.Schmidt.ProductVector
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Optimal quantitative entanglement witness from product tests

Summing the measured expectations gives a linear statistic. Its sharp
lower bound on the full separable cone is the product gap times the
trace. An explicit inequality handles perturbations of exact kernel
certificates.
-/

@[expose] public section

open scoped Matrix ComplexOrder Kronecker

namespace Matrix

variable {ι m n : Type*} [Fintype m] [Fintype n]
  {x : ι → m → ℂ} {y : ι → n → ℂ}

/-- Squared mass is unchanged by conjugation. -/
@[simp] theorem vectorMass_star (u : m → ℂ) : vectorMass (star u) = vectorMass u := by
  simp [vectorMass]

/-- Trace of a pure, possibly unnormalized operator. -/
theorem trace_vecMulVec_eq_vectorMass (u : m → ℂ) :
    (vecMulVec u (star u)).trace = (vectorMass u : ℂ) := by
  rw [trace_vecMulVec, dotProduct_comm, dotProduct, vectorMass, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    rfl

private theorem pure_pairing (u x : m → ℂ) :
    star x ⬝ᵥ vecMulVec u (star u) *ᵥ x = ((‖star u ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
  rw [star_dotProduct_vecMulVec_mulVec, star_dotProduct x u, mul_comm,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  rfl

variable [Fintype ι]

/-- The measured sum of product expectations, using the real part
to include all matrices in the domain. -/
noncomputable def productSignal (x : ι → m → ℂ) (y : ι → n → ℂ)
    (A : Matrix (m × n) (m × n) ℂ) : ℝ :=
  ∑ i, (productProbe A (x i) (y i)).re

/-- On a pure product input the statistic is exactly the product energy. -/
theorem productSignal_pure (x : ι → m → ℂ) (y : ι → n → ℂ) (u : m → ℂ) (v : n → ℂ) :
    productSignal x y (vecMulVec (vecKronecker u v) (star (vecKronecker u v))) =
      productEnergy x y (star u) (star v) := by
  rw [vecMulVec_vecKronecker]
  simp only [productSignal, productProbe_kronecker, pure_pairing, ← Complex.ofReal_mul,
    Complex.ofReal_re, productEnergy]

/-- Additivity over an arbitrary finite decomposition. -/
theorem productSignal_sum {κ : Type*} (s : Finset κ) (A : κ → Matrix (m × n) (m × n) ℂ) :
    productSignal x y (∑ j ∈ s, A j) = ∑ j ∈ s, productSignal x y (A j) := by
  simp only [productSignal, productProbe, Matrix.sum_mul, trace_sum, Complex.re_sum]
  rw [Finset.sum_comm]

/-- The gap is attained by a normalized pure product state. -/
theorem exists_productSignal_eq_gap [Nonempty m] [Nonempty n]
    (x : ι → m → ℂ) (y : ι → n → ℂ) :
    ∃ u v, vectorMass u = 1 ∧ vectorMass v = 1 ∧
      productSignal x y (vecMulVec (vecKronecker u v) (star (vecKronecker u v))) =
        productGap x y := by
  obtain ⟨u, v, hu, hv, he⟩ := exists_productEnergy_eq_gap x y
  exact ⟨star u, star v, by simpa using hu, by simpa using hv,
    by rw [productSignal_pure, star_star, star_star, he]⟩

variable {a b : ℕ} {X : ι → Fin a → ℂ} {Y : ι → Fin b → ℂ}
  {ρ : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ}
variable [NeZero a] [NeZero b]

/-- The product gap controls the full separable cone with no normalization. -/
theorem IsSeparable.productGap_mul_trace_le (hs : ρ.IsSeparable)
    (X : ι → Fin a → ℂ) (Y : ι → Fin b → ℂ) :
    productGap X Y * ρ.trace.re ≤ productSignal X Y ρ := by
  obtain ⟨κ, _, ψ, hψ, rfl⟩ := hs.hasSchmidtNumberLE_one
  rw [productSignal_sum, trace_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨u, v, he⟩ := hasSchmidtRankLE_one_iff_exists_vecKronecker.mp (hψ j)
  rw [he, productSignal_pure, trace_vecMulVec_eq_vectorMass, Complex.ofReal_re,
    vectorMass_vecKronecker]
  simpa only [vectorMass_star] using productGap_mul_le X Y (star u) (star v)

/-- The exact minimum over trace-one separable states. -/
theorem isLeast_productSignal_separable (X : ι → Fin a → ℂ) (Y : ι → Fin b → ℂ) :
    IsLeast {r | ∃ A : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ,
      A.IsSeparable ∧ A.trace = 1 ∧ productSignal X Y A = r} (productGap X Y) := by
  constructor
  · obtain ⟨u, v, hu, hv, he⟩ := exists_productSignal_eq_gap X Y
    refine ⟨_, ?_, ?_, he⟩
    · rw [vecMulVec_vecKronecker]
      exact isSeparable_kronecker (posSemidef_vecMulVec_self_star u)
        (posSemidef_vecMulVec_self_star v)
    · rw [trace_vecMulVec_eq_vectorMass, vectorMass_vecKronecker, hu, hv, one_mul,
        Complex.ofReal_one]
  · rintro _ ⟨A, hA, ht, rfl⟩
    simpa only [ht, Complex.one_re, mul_one] using hA.productGap_mul_trace_le X Y

/-- A noisy kernel test. A uniform error `ε` per product expectation costs
at most the number of probes times `ε`. -/
theorem not_isSeparable_of_product_errors {ε : ℝ}
    (he : ∀ i, (productProbe ρ (X i) (Y i)).re ≤ ε)
    (hg : Fintype.card ι * ε < productGap X Y * ρ.trace.re) :
    ¬ ρ.IsSeparable := by
  intro hs
  refine hg.not_ge ((hs.productGap_mul_trace_le X Y).trans ?_)
  simpa only [productSignal, Finset.card_univ, nsmul_eq_mul] using
    (Finset.sum_le_card_nsmul Finset.univ _ ε fun i _ => he i)

end Matrix
