/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Kronecker.ProductDistanceTensor
public import QICLean.Channel.Entanglement.Separable
import QICLean.Algebra.Matrix.MatrixAux

/-!
# A product-kernel test for entanglement

Any family of product vectors gives zero expectations on at least
one nonzero separable state exactly when it admits a product extension.
This criterion uses neither density normalization nor orthogonality
between the tests. For Hermitian matrices we also exclude every
nonzero product vector from the range.
-/

@[expose] public section

open scoped Matrix ComplexOrder Kronecker

namespace Matrix

variable {ι m n : Type*} [Fintype m] [Fintype n]
  {x : ι → m → ℂ} {y : ι → n → ℂ}

/-- Expectation of a matrix on an unnormalized product vector. -/
noncomputable def productProbe (A : Matrix (m × n) (m × n) ℂ) (u : m → ℂ) (v : n → ℂ) : ℂ :=
  trace (A * (vecMulVec u (star u) ⊗ₖ vecMulVec v (star v)))

/-- Quadratic form of a product probe. -/
theorem productProbe_eq (A : Matrix (m × n) (m × n) ℂ) (u : m → ℂ) (v : n → ℂ) :
    productProbe A u v = star (vecKronecker u v) ⬝ᵥ A *ᵥ vecKronecker u v := by
  rw [productProbe, ← vecMulVec_vecKronecker, trace_mul_vecMulVec_star]

/-- Product probes separate into local expectations on a product matrix. -/
theorem productProbe_kronecker (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (u : m → ℂ) (v : n → ℂ) :
    productProbe (A ⊗ₖ B) u v = (star u ⬝ᵥ A *ᵥ u) * (star v ⬝ᵥ B *ᵥ v) := by
  rw [productProbe, ← mul_kronecker_mul, trace_kronecker, trace_mul_vecMulVec_star,
    trace_mul_vecMulVec_star]

/-- Positivity turns a zero expectation into a kernel vector. -/
theorem PosSemidef.productProbe_eq_zero_iff {A : Matrix (m × n) (m × n) ℂ}
    (hA : A.PosSemidef) {u : m → ℂ} {v : n → ℂ} :
    productProbe A u v = 0 ↔ A *ᵥ vecKronecker u v = 0 := by
  rw [productProbe_eq, hA.dotProduct_mulVec_zero_iff]

/-- The orthogonal complement of an unextendible family is a completely
entangled subspace. -/
theorem ProductUnextendible.eq_zero_of_orthogonal (h : ProductUnextendible x y)
    {u : m → ℂ} {v : n → ℂ}
    (hz : ∀ i, star (vecKronecker u v) ⬝ᵥ vecKronecker (x i) (y i) = 0) :
    u = 0 ∨ v = 0 := by
  have he : star (vecKronecker u v) = vecKronecker (star u) (star v) := by
    ext ⟨i, j⟩
    simp [star_mul']
  have hp := h (star u) (star v) fun i => by
    simpa only [he, vecKronecker_dotProduct_vecKronecker, mul_eq_zero] using hz i
  simpa using hp

/-- A Hermitian matrix with these kernel vectors has no nonzero product
vector in its range. No positivity assumption is needed. -/
theorem ProductUnextendible.no_product_in_range (h : ProductUnextendible x y)
    {A : Matrix (m × n) (m × n) ℂ} (ha : A.IsHermitian)
    (hz : ∀ i, A *ᵥ vecKronecker (x i) (y i) = 0)
    {u : m → ℂ} {v : n → ℂ} (hm : vecKronecker u v ∈ Set.range A.mulVec) :
    u = 0 ∨ v = 0 := by
  obtain ⟨w, hw⟩ := hm
  apply h.eq_zero_of_orthogonal
  intro i
  rw [← hw, ← ha.eq, ← star_dotProduct_mulVec, hz, dotProduct_zero]

variable {a b : ℕ} {X : ι → Fin a → ℂ} {Y : ι → Fin b → ℂ}
  {ρ : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ}

/-- Only the zero separable operator can vanish on all the probes. -/
theorem ProductUnextendible.eq_zero_of_isSeparable (h : ProductUnextendible X Y)
    (hs : ρ.IsSeparable) (hz : ∀ i, productProbe ρ (X i) (Y i) = 0) :
    ρ = 0 := by
  obtain ⟨κ, _, A, B, hp, rfl⟩ := hs
  have hh (i : ι) (j : κ) : A j *ᵥ X i = 0 ∨ B j *ᵥ Y i = 0 := by
    have he := hz i
    simp only [productProbe, Matrix.sum_mul, trace_sum, ← mul_kronecker_mul, trace_kronecker,
      trace_mul_vecMulVec_star] at he
    have hn := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg
      ((hp k).1.dotProduct_mulVec_nonneg (X i))
      ((hp k).2.dotProduct_mulVec_nonneg (Y i))).mp he j (Finset.mem_univ _)
    rwa [mul_eq_zero, (hp j).1.dotProduct_mulVec_zero_iff,
      (hp j).2.dotProduct_mulVec_zero_iff] at hn
  apply Finset.sum_eq_zero
  intro j _
  rcases h.eq_zero_or_eq_zero (fun i => hh i j) with hA | hB
  · rw [hA, zero_kronecker]
  · rw [hB, kronecker_zero]

/-- The kernel test for entanglement of a nonzero operator. -/
theorem ProductUnextendible.not_isSeparable (h : ProductUnextendible X Y) (hn : ρ ≠ 0)
    (hz : ∀ i, ρ *ᵥ vecKronecker (X i) (Y i) = 0) : ¬ ρ.IsSeparable :=
  fun hs => hn (h.eq_zero_of_isSeparable hs fun i =>
    hs.posSemidef.productProbe_eq_zero_iff.mpr (hz i))

/-- An extension yields a rank-one counterexample to the test, so
unextendibility is the exact condition on a prescribed list of probes. -/
theorem productUnextendible_iff_separable_probe :
    ProductUnextendible X Y ↔ ∀ A : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ,
      A.IsSeparable → (∀ i, productProbe A (X i) (Y i) = 0) → A = 0 := by
  refine ⟨fun h _ => h.eq_zero_of_isSeparable, fun h u v huv => ?_⟩
  by_contra! hn
  let p := star u
  let q := star v
  have he := h _ (isSeparable_kronecker (posSemidef_vecMulVec_self_star p)
    (posSemidef_vecMulVec_self_star q)) fun i => by
      rw [productProbe_kronecker, star_dotProduct_vecMulVec_mulVec,
        star_dotProduct_vecMulVec_mulVec]
      rcases huv i with hu | hv
      · simp [p, hu]
      · simp [q, hv]
  rw [← vecMulVec_vecKronecker] at he
  have hne := vecKronecker_ne_zero (star_ne_zero.mpr hn.1) (star_ne_zero.mpr hn.2)
  exact vecMulVec_ne_zero hne (star_ne_zero.mpr hne) he

/-- A nonzero bipartite matrix is entangled as soon as its kernel
contains `a+b-1` product vectors in local general position. -/
theorem not_isSeparable_of_product_kernel [Fintype ι]
    (hx : FullSpark X) (hy : FullSpark Y) (hc : a + b ≤ Fintype.card ι + 1)
    (hn : ρ ≠ 0) (hz : ∀ i, ρ *ᵥ vecKronecker (X i) (Y i) = 0) : ¬ ρ.IsSeparable :=
  (hx.productUnextendible hy hc).not_isSeparable hn hz

end Matrix
