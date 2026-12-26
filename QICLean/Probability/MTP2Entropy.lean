/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Probability.ThresholdEntropy
public import QICLean.Entropy.VonNeumann.Bipartite

/-!
# Entanglement bound for square roots of log-supermodular laws

The two subsystems are arbitrary finite distributive lattices with separating
families of binary lattice homomorphisms. Their threshold covariances control the
entropy of the actual reduced pure state. All logarithms are natural.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder
open Matrix Real Finset Entropy

noncomputable section

namespace ProbabilityTheory

variable {α β ι κ : Type*} [Fintype α] [Fintype β]

/-- The nonnegative amplitude vector associated to a joint probability mass. -/
def sqrtAmplitude (P : α × β → ℝ) (z : α × β) : ℂ := ↑(√(P z))

variable [DistribLattice α] [DistribLattice β] {P : α × β → ℝ}

omit [Fintype α] in
/-- Disintegration at the level of masses, including rows of zero mass. -/
theorem IsMTP2.mul_conditionalRow (h : IsMTP2 P) (x : α) (y : β) :
    (∑ z, P (x, z)) * conditionalRow P x y = P (x, y) := by
  rcases (h.marginal.1 x).eq_or_lt with he | hx
  · have hy : P (x, y) ≤ ∑ z, P (x, z) :=
      single_le_sum (f := fun z ↦ P (x, z)) (fun _ _ ↦ h.1 _) (mem_univ y)
    change 0 = ∑ z, P (x, z) at he
    rw [← he, zero_mul]
    exact (h.1 _).antisymm (hy.trans_eq he.symm)
  exact mul_div_cancel₀ _ hx.ne'

/-- Tracing out the first register mixes the normalized conditional amplitude
vectors with the first marginal. -/
theorem IsMTP2.partialTraceLeft_sqrtAmplitude (h : IsMTP2 P) :
    partialTraceLeft (vecMulVec (sqrtAmplitude P) (star (sqrtAmplitude P))) =
      realEnsemble (fun x ↦ ∑ z, P (x, z)) (fun x y ↦ √(conditionalRow P x y)) := by
  apply Matrix.ext
  intro i j
  rw [partialTraceLeft_apply, realEnsemble, Matrix.sum_apply]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [vecMulVec_apply, sqrtAmplitude, Pi.star_apply, Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_apply, realOuter_apply, ← Complex.coe_smul, smul_eq_mul]
  norm_cast
  have he (y : β) : √(P (x, y)) = √(∑ z, P (x, z)) * √(conditionalRow P x y) :=
    by rw [← Real.sqrt_mul (h.marginal.1 x), h.mul_conditionalRow]
  rw [he i, he j, mul_mul_mul_comm, mul_self_sqrt (h.marginal.1 x)]

/-- Connected correlation of two binary observations across the cut. -/
def crossCov (P : α × β → ℝ) (s : LatticeHom α Bool) (t : LatticeHom β Bool) : ℝ :=
  bitCov P (s.comp LatticeHom.fst) (fun z ↦ if t z.2 then 1 else 0)

omit [Fintype α] [Fintype β] in
private theorem bit_mono (s : LatticeHom β Bool) {x y : β} (h : x ≤ y) :
    (if s x then (1 : ℝ) else 0) ≤ if s y then 1 else 0 := by
  have hs : s x ≤ s y := by rw [← sup_eq_right, ← map_sup, sup_eq_right.mpr h]
  split
  · next hx =>
    rw [hx] at hs
    have hy : s y = true := top_unique hs
    rw [ite_eq_left hy]
  · split <;> norm_num

theorem IsMTP2.crossCov_nonneg (h : IsMTP2 P) (h₁ : ∑ z, P z = 1)
    (s : LatticeHom α Bool) (t : LatticeHom β Bool) :
    0 ≤ crossCov P s t :=
  bitCov_nonneg h h₁ _ _ fun _ _ _ _ hxy ↦ bit_mono t hxy.2

omit [Fintype α] [Fintype β] in
private theorem rank_step (T : κ → LatticeHom β Bool) (J : Finset κ)
    (hT : ∀ x y, (∀ j ∈ J, T j x = T j y) → x = y)
    (x y : β) (hxy : x < y) :
    (∑ j ∈ J, if T j x then (1 : ℝ) else 0) + 1 ≤
      ∑ j ∈ J, if T j y then (1 : ℝ) else 0 := by
  classical
  have hn : ¬ ∀ j ∈ J, T j x = T j y := fun he ↦ hxy.ne (hT _ _ he)
  push Not at hn
  obtain ⟨j, hj, hne⟩ := hn
  have H := bit_mono (T j) hxy.le
  have he : T j x = false ∧ T j y = true := by
    cases hx : T j x <;> cases hy : T j y <;> simp_all
    norm_num at *
  rw [← add_sum_erase _ _ hj, ← add_sum_erase J (fun k ↦ if T k y then (1 : ℝ) else 0) hj,
    he.1, he.2]
  have h := sum_le_sum (s := J.erase j) (fun k _ ↦ bit_mono (T k) hxy.le)
  simpa [add_comm] using h

/-- Covariance against the conditional mean of a sum of bits is the sum
of the cross covariances. -/
theorem IsMTP2.bitCov_conditionalRow (h : IsMTP2 P) (s : LatticeHom α Bool)
    (T : κ → LatticeHom β Bool) (J : Finset κ) :
    bitCov (fun x ↦ ∑ y, P (x, y)) s
      (fun x ↦ ∑ y, conditionalRow P x y * ∑ j ∈ J, if T j y then 1 else 0) =
      ∑ j ∈ J, crossCov P s (T j) := by
  have he (x : α) :
      (∑ y, P (x, y)) * (∑ y, conditionalRow P x y *
        ∑ j ∈ J, if T j y then (1 : ℝ) else 0) =
      ∑ j ∈ J, ∑ y, P (x, y) * (if T j y then 1 else 0) := by
    rw [mul_sum, sum_comm (s := J)]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [← mul_assoc, h.mul_conditionalRow, mul_sum]
  have hs : bitMass P (s.comp LatticeHom.fst) true =
      bitMass (fun x ↦ ∑ y, P (x, y)) s true := by
    unfold bitMass
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ ?_
    change (∑ y, if s x then P (x, y) else 0) = _
    cases s x <;> simp
  simp only [crossCov, bitCov, he, hs, sum_sub_distrib, ← mul_sum, Fintype.sum_prod_type]
  congr 1
  · rw [sum_comm (s := J)]
    refine sum_congr rfl fun x _ ↦ ?_
    change (if s x then _ else _) = ∑ j ∈ J, ∑ y, if s x then _ else _
    cases s x <;> simp
  · rw [sum_comm (s := J)]


/-- **MTP₂ entropy bound.** For a nonnegative amplitude vector, the
entanglement in nats is bounded by the sum of the capped binary entropies
of twice the row sums of the cross covariances. No full-support assumption. -/
theorem IsMTP2.entropy_le [DecidableEq α] (h : IsMTP2 P)
    (h₁ : ∑ z, P z = 1) (S : ι → LatticeHom α Bool) (T : κ → LatticeHom β Bool)
    (I : Finset ι) (J : Finset κ)
    (hS : ∀ x y, (∀ i ∈ I, S i x = S i y) → x = y)
    (hT : ∀ x y, (∀ j ∈ J, T j x = T j y) → x = y) :
    vonNeumannEntropy (partialTraceRight
        (vecMulVec (sqrtAmplitude P) (star (sqrtAmplitude P))))
      (posSemidef_vecMulVec_self_star _).partialTraceRight.isHermitian ≤
        ∑ i ∈ I, cappedBinaryEntropy (2 * ∑ j ∈ J, crossCov P (S i) (T j)) := by
  classical
  let R (y : β) := ∑ j ∈ J, if T j y then (1 : ℝ) else 0
  let r (x : α) := ∑ y, conditionalRow P x y * R y
  let p (x : α) := ∑ y, P (x, y)
  let u (x : α) (y : β) := √(conditionalRow P x y)
  have hp₁ : ∑ x, p x = 1 := by rw [Fintype.sum_prod_type] at h₁; exact h₁
  have hu (x : α) (hx : 0 < p x) : ∑ j, u x j ^ 2 = 1 := by
    simp only [u, Real.sq_sqrt (h.conditionalRow_nonneg x _)]
    exact conditionalRow_sum hx
  have hm (x y : α) (hx : 0 < p x) (hy : 0 < p y) (hxy : x ≤ y) : r x ≤ r y :=
    sum_mul_le_sum_mul_of_holley (h.conditionalRow_nonneg x) (h.conditionalRow_nonneg y)
      (conditionalRow_sum hx) (conditionalRow_sum hy) (h.conditionalRow_holley hxy) R R
      fun _ _ _ _ huv ↦ sum_le_sum fun j _ ↦ bit_mono (T j) huv
  have hr (x y : α) (hx : 0 < p x) (hy : 0 < p y) (hxy : x ≤ y) :
      1 - ∑ j, u x j * u y j ≤ r y - r x :=
    one_sub_overlap_le_of_holley (h.conditionalRow_nonneg x) (h.conditionalRow_nonneg y)
      (conditionalRow_sum hx) (conditionalRow_sum hy) (h.conditionalRow_holley hxy) R
      (rank_step T J hT)
  rw [pure_marginal_entropy_eq, vonNeumannEntropy_congr h.partialTraceLeft_sqrtAmplitude _
    (realEnsemble_posSemidef h.marginal.1 u).isHermitian]
  refine (realEnsemble_entropy_le h.marginal hp₁ hu hm hr S I (fun x y _ _ ↦ hS x y)).trans ?_
  exact le_of_eq (sum_congr rfl fun i _ ↦ congrArg (fun z ↦ cappedBinaryEntropy (2 * z))
    (h.bitCov_conditionalRow (S i) T J))


section Products

variable {A B : Type*} (X : A → Type*) [∀ i, LinearOrder (X i)]

/-- A threshold observation on one coordinate of an ordered alphabet. -/
def siteThreshold (t : Σ i, X i) : LatticeHom (∀ i, X i) Bool where
  toFun x := decide (t.2 ≤ x t.1)
  map_sup' x y := by
    change decide (t.2 ≤ max (x t.1) (y t.1)) = _
    simp [le_max_iff]
  map_inf' x y := by
    change decide (t.2 ≤ x t.1 ⊓ y t.1) = _
    simp [le_inf_iff]

variable [Fintype A] [∀ i, Fintype (X i)]

/-- All thresholds except the trivial bottom level at each site. -/
def siteThresholds : Finset (Σ i, X i) := by
  classical
  exact univ.filter (fun t ↦ ∃ z, z < t.2)

theorem siteThresholds_separate (x y : ∀ i, X i)
    (h : ∀ t ∈ siteThresholds X, siteThreshold X t x = siteThreshold X t y) : x = y := by
  funext i
  rcases lt_trichotomy (x i) (y i) with hlt | he | hgt
  · have H := h ⟨i, y i⟩ (mem_filter.mpr ⟨mem_univ _, x i, hlt⟩)
    simp [siteThreshold, hlt.not_ge] at H
  · exact he
  · have H := h ⟨i, x i⟩ (mem_filter.mpr ⟨mem_univ _, y i, hgt⟩)
    simp [siteThreshold, hgt.not_ge] at H

variable (Y : B → Type*) [∀ j, LinearOrder (Y j)] [Fintype B] [∀ j, Fintype (Y j)]

/-- Entanglement bound in **bits** for arbitrary finite ordered site alphabets
and any cut into two finite sets of sites. -/
theorem IsMTP2.site_entropy_le [DecidableEq A] [DecidableEq B]
    {p : ((∀ i, X i) × (∀ j, Y j)) → ℝ} (h : IsMTP2 p) (h₁ : ∑ z, p z = 1) :
    vonNeumannEntropy (partialTraceRight
        (vecMulVec (sqrtAmplitude p) (star (sqrtAmplitude p))))
      (posSemidef_vecMulVec_self_star _).partialTraceRight.isHermitian / log 2 ≤
        ∑ i ∈ siteThresholds X, cappedBinaryEntropy
          (2 * ∑ j ∈ siteThresholds Y, crossCov p (siteThreshold X i) (siteThreshold Y j)) /
          log 2 := by
  have H := h.entropy_le h₁ (siteThreshold X) (siteThreshold Y) (siteThresholds X)
    (siteThresholds Y) (siteThresholds_separate X) (siteThresholds_separate Y)
  simpa only [div_eq_mul_inv, sum_mul] using
    div_le_div_of_nonneg_right H (Real.log_nonneg (by norm_num))

end Products

end ProbabilityTheory
