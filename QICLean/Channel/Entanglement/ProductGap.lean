/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.ProductKernel

/-!
# The optimal positive gap of product probes

Use squared Euclidean mass to state the estimate for arbitrary vectors
in coordinates. The minimum on the two unit spheres is attained, and
it is positive precisely for unextendible families.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

variable {ι m n : Type*} [Fintype m] [Fintype n]
  {x : ι → m → ℂ} {y : ι → n → ℂ}

/-- Squared Euclidean norm written directly on the coordinate space. -/
noncomputable def vectorMass (u : m → ℂ) : ℝ := ∑ i, ‖u i‖ ^ 2

/-- Squared mass is nonnegative. -/
theorem vectorMass_nonneg (u : m → ℂ) : 0 ≤ vectorMass u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Squared mass vanishes exactly at the zero vector. -/
@[simp] theorem vectorMass_eq_zero_iff {u : m → ℂ} : vectorMass u = 0 ↔ u = 0 := by
  simp [vectorMass, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _, funext_iff]

/-- Mass is multiplicative under tensoring. -/
theorem vectorMass_vecKronecker (u : m → ℂ) (v : n → ℂ) :
    vectorMass (vecKronecker u v) = vectorMass u * vectorMass v := by
  simp only [vectorMass, Fintype.sum_prod_type, vecKronecker_apply, norm_mul, mul_pow,
    Finset.sum_mul_sum]

variable [Fintype ι]

/-- Sum of squared responses of a product functional. -/
noncomputable def productEnergy (x : ι → m → ℂ) (y : ι → n → ℂ) (u : m → ℂ) (v : n → ℂ) : ℝ :=
  ∑ i, ‖u ⬝ᵥ x i‖ ^ 2 * ‖v ⬝ᵥ y i‖ ^ 2

/-- The energy is a sum of nonnegative terms. -/
theorem productEnergy_nonneg (x : ι → m → ℂ) (y : ι → n → ℂ) (u : m → ℂ) (v : n → ℂ) :
    0 ≤ productEnergy x y u v :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Zero energy is the algebraic annihilation condition. -/
theorem productEnergy_eq_zero_iff {u : m → ℂ} {v : n → ℂ} :
    productEnergy x y u v = 0 ↔ ∀ i, u ⬝ᵥ x i = 0 ∨ v ⬝ᵥ y i = 0 := by
  simp [productEnergy, Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)]

/-- Homogeneity under independent rescalings. -/
theorem productEnergy_smul (x : ι → m → ℂ) (y : ι → n → ℂ) (u : m → ℂ) (v : n → ℂ)
    (c d : ℂ) :
    productEnergy x y (c • u) (d • v) = ‖c‖ ^ 2 * ‖d‖ ^ 2 * productEnergy x y u v := by
  simp only [productEnergy, smul_dotProduct, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

variable [Nonempty m] [Nonempty n]

/-- Compactness of the unit spheres gives an attained global minimum.
The homogeneous version also covers the zero vectors. -/
theorem exists_min_productEnergy (x : ι → m → ℂ) (y : ι → n → ℂ) :
    ∃ r : ℝ, (∃ u v, vectorMass u = 1 ∧ vectorMass v = 1 ∧ productEnergy x y u v = r) ∧
      ∀ u v, r * (vectorMass u * vectorMass v) ≤ productEnergy x y u v := by
  let S := Metric.sphere (0 : EuclideanSpace ℂ m) 1
  let T := Metric.sphere (0 : EuclideanSpace ℂ n) 1
  let f (p : EuclideanSpace ℂ m × EuclideanSpace ℂ n) :=
    productEnergy x y p.1.ofLp p.2.ofLp
  have hc : Continuous f := by
    unfold f productEnergy dotProduct
    fun_prop
  have hs : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have ht : T.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, hh⟩ := ((isCompact_sphere _ _).prod
    (isCompact_sphere _ _)).exists_isMinOn (hs.prod ht) hc.continuousOn
  have hu' : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hv' : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
  refine ⟨f (u, v), ⟨u.ofLp, v.ofLp, ?_, ?_, rfl⟩, ?_⟩
  · rw [vectorMass, ← EuclideanSpace.norm_sq_eq, hu', one_pow]
  · rw [vectorMass, ← EuclideanSpace.norm_sq_eq, hv', one_pow]
  intro a b
  by_cases ha : a = 0
  · rw [vectorMass_eq_zero_iff.mpr ha, zero_mul, mul_zero]
    exact productEnergy_nonneg _ _ _ _
  by_cases hb : b = 0
  · rw [vectorMass_eq_zero_iff.mpr hb, mul_zero, mul_zero]
    exact productEnergy_nonneg _ _ _ _
  let A : EuclideanSpace ℂ m := WithLp.toLp 2 a
  let B : EuclideanSpace ℂ n := WithLp.toLp 2 b
  have hA : A ≠ 0 := fun e => ha (congrArg WithLp.ofLp e)
  have hB : B ≠ 0 := fun e => hb (congrArg WithLp.ofLp e)
  have ha' : vectorMass a = ‖A‖ ^ 2 := (EuclideanSpace.norm_sq_eq A).symm
  have hb' : vectorMass b = ‖B‖ ^ 2 := (EuclideanSpace.norm_sq_eq B).symm
  have h : f (u, v) ≤ productEnergy x y ((‖A‖ : ℂ)⁻¹ • a) ((‖B‖ : ℂ)⁻¹ • b) := by
    apply hh (a := ((‖A‖ : ℂ)⁻¹ • A, (‖B‖ : ℂ)⁻¹ • B))
    exact ⟨mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hA),
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hB)⟩
  rw [productEnergy_smul, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real, norm_norm,
    norm_norm, inv_pow, inv_pow, ← mul_inv, inv_mul_eq_div] at h
  rw [ha', hb']
  exact (le_div_iff₀ (by positivity)).mp h

/-- Optimal lower constant in the homogeneous product estimate. -/
noncomputable def productGap (x : ι → m → ℂ) (y : ι → n → ℂ) : ℝ :=
  (exists_min_productEnergy x y).choose

/-- The gap is attained on a pair of unit functionals. -/
theorem exists_productEnergy_eq_gap (x : ι → m → ℂ) (y : ι → n → ℂ) :
    ∃ u v, vectorMass u = 1 ∧ vectorMass v = 1 ∧ productEnergy x y u v = productGap x y :=
  (exists_min_productEnergy x y).choose_spec.1

/-- Homogeneous product estimate for arbitrary functionals. -/
theorem productGap_mul_le (x : ι → m → ℂ) (y : ι → n → ℂ) (u : m → ℂ) (v : n → ℂ) :
    productGap x y * (vectorMass u * vectorMass v) ≤ productEnergy x y u v :=
  (exists_min_productEnergy x y).choose_spec.2 u v

/-- Nonnegativity of the product gap. -/
theorem productGap_nonneg (x : ι → m → ℂ) (y : ι → n → ℂ) : 0 ≤ productGap x y := by
  obtain ⟨u, v, _, _, he⟩ := exists_productEnergy_eq_gap x y
  rw [← he]
  exact productEnergy_nonneg _ _ _ _

/-- A strictly positive product gap is equivalent to unextendibility. -/
theorem productGap_pos_iff : 0 < productGap x y ↔ ProductUnextendible x y := by
  constructor
  · intro h u v huv
    by_contra! hn
    have h₁ := (vectorMass_nonneg u).lt_of_ne (Ne.symm (mt vectorMass_eq_zero_iff.mp hn.1))
    have h₂ := (vectorMass_nonneg v).lt_of_ne (Ne.symm (mt vectorMass_eq_zero_iff.mp hn.2))
    exact (mul_pos h (mul_pos h₁ h₂)).not_ge
      ((productGap_mul_le x y u v).trans (productEnergy_eq_zero_iff.mpr huv).le)
  · intro h
    obtain ⟨u, v, hu, hv, he⟩ := exists_productEnergy_eq_gap x y
    refine (productGap_nonneg x y).lt_of_ne fun e => ?_
    rcases h u v (productEnergy_eq_zero_iff.mp (he.trans e.symm)) with hz | hz
    · exact zero_ne_one ((vectorMass_eq_zero_iff.mpr hz).symm.trans hu)
    · exact zero_ne_one ((vectorMass_eq_zero_iff.mpr hz).symm.trans hv)

end Matrix
