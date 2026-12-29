/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.TraceInequality.RelayRigidity
public import QICLean.Algebra.Kronecker.MaximallyEntangled
public import QICLean.Channel.KrausMap.KrausAction
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Deterministic saturation forces a unitary in the interior

Consider a source and a receiver with `D`-dimensional links to the
interior of a network. After fixing all additional internal resources,
a product operation on source, interior, and receiver has one matrix
for each endpoint and a joint measurement row in the interior. If the
operation is trace preserving and creates the full maximally entangled
state between the terminals, some interior row is the vectorization
of a nonzero scalar multiple of a unitary. This holds even when
the endpoint matrices depend on all measurement results.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped Matrix Kronecker ComplexOrder

namespace QuantumInfo.Repeater.Terminal

/-- First coordinate is the receiver's half, second is the sender's half. -/
abbrev Pair (D : ℕ) := Fin D × Fin D

/-- Endpoint indices followed by the matching indices held by the interior. -/
abbrev Links (D : ℕ) := Pair D × Pair D

variable {D : ℕ} {I : Type}

/-- Unnormalized joint vector of the endpoint links. -/
def matchVec (D : ℕ) (u : Links D) : ℂ := if u.1 = u.2 then 1 else 0

/-- Two maximally entangled states in endpoint-major order. -/
def input (D : ℕ) : Matrix (Links D) (Links D) ℂ :=
  ((D : ℂ) ^ 2)⁻¹ • vecMulVec (matchVec D) (star (matchVec D))

/-- Both endpoint links are normalized maximally entangled projectors. -/
theorem input_eq (D : ℕ) :
    input D = (omegaProj D ⊗ₖ omegaProj D).submatrix
      (Equiv.prodProdProdComm _ _ _ _) (Equiv.prodProdProdComm _ _ _ _) := by
  ext ⟨⟨a, b⟩, c, d⟩ ⟨⟨u, v⟩, w, z⟩
  simp only [input, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, Pi.star_apply,
    matchVec, Prod.mk.injEq, submatrix_apply, Equiv.prodProdProdComm, Equiv.coe_fn_mk,
    kronecker_apply, omegaProj_apply_ite, apply_ite star, star_one, star_zero, sq]
  split_ifs <;> simp_all

/-- One product Kraus operator after inserting the fixed internal
resource. The input-side endpoint factor is written transposed. -/
def branch (A B C : Matrix (Fin D) (Fin D) ℂ) : Matrix (Pair D) (Links D) ℂ :=
  Matrix.of fun y x ↦ A y.1 x.1.1 * B x.2.1 x.2.2 * C x.1.2 y.2

theorem branch_apply (A B C : Matrix (Fin D) (Fin D) ℂ) (y : Pair D) :
    (branch A B C *ᵥ matchVec D) y = (A * B * C) y.1 y.2 := by
  rw [mulVec_apply, dotProduct, Fintype.sum_prod_type]
  simp only [matchVec, mul_ite, mul_zero, mul_one, Fintype.sum_ite_eq]
  rw [Fintype.sum_prod_type]
  simp only [row, branch, of_apply, Matrix.mul_apply, Finset.sum_mul]
  exact sum_comm

private theorem sum_mass (A : Matrix (Fin D) (Fin D) ℂ) :
    Relay.mass A = ∑ i : Pair D, Complex.normSq (A i.2 i.1) := by
  rw [Relay.mass_eq, Fintype.sum_prod_type]

private theorem branch_sum (A B C : Matrix (Fin D) (Fin D) ℂ) :
    (∑ x, ∑ y, Complex.normSq (branch A B C y x)) =
    Relay.mass A * Relay.mass B * Relay.mass C := by
  let e : Links D × Pair D ≃ (Pair D × Pair D) × Pair D :=
    { toFun := fun z ↦ (((z.1.1.1, z.2.1), (z.1.2.2, z.1.2.1)), (z.2.2, z.1.1.2))
      invFun := fun z ↦ (((z.1.1.1, z.2.2), (z.1.2.2, z.1.2.1)), (z.1.1.2, z.2.1))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [sum_mass, sum_mass, sum_mass]
  have prod {X Y : Type} [Fintype X] [Fintype Y] (f : X → ℝ) (g : Y → ℝ) :
      (∑ x, f x) * ∑ y, g y = ∑ p : X × Y, f p.1 * g p.2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]
  rw [prod, prod, ← Fintype.sum_prod_type (fun p : Links D × Pair D ↦
    Complex.normSq (branch A B C p.2 p.1))]
  apply Fintype.sum_equiv e
  intro p
  simp only [branch, of_apply, Complex.normSq_mul]
  rfl

variable [Fintype I] {A B C : I → Matrix (Fin D) (Fin D) ℂ}

theorem total_mass (htp : Kraus.IsTP (fun i ↦ branch (A i) (B i) (C i))) :
    ∑ i, Relay.mass (A i) * Relay.mass (B i) * Relay.mass (C i) = (D : ℝ) ^ 4 := by
  simp_rw [← branch_sum]
  rw [sum_comm]
  have hh (x : Links D) :
      ∑ i, ∑ y, Complex.normSq (branch (A i) (B i) (C i) y x) = 1 := by
    have hx := congrArg (fun M : Matrix (Links D) (Links D) ℂ ↦ (M x x).re) htp
    simpa only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
      Complex.re_sum, Complex.star_def, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj,
      Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] using hx
  simp only [hh, sum_const, card_univ, nsmul_eq_mul, mul_one, Links, Pair,
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  ring

/-- Every vector in a decomposition of a rank-one correlation
matrix is collinear with the prescribed vector. -/
theorem collinear {Y : Type} (M : I → Y → ℂ) (y : Y → ℂ) {d : ℂ}
    (h : ∀ a b, ∑ i, M i a * star (M i b) = d * (y a * star (y b)))
    (i : I) (a b : Y) : y b * M i a = y a * M i b := by
  let w (j : I) := y b * M j a - y a * M j b
  have hw (c : Y) : ∑ j, w j * star (M j c) = 0 := by
    simp only [w, sub_mul, mul_assoc, sum_sub_distrib, ← Finset.mul_sum, h]
    ring
  have hv : ∑ j, w j * star (w j) = 0 := by
    conv_lhs => arg 2; ext j; rhs; unfold w
    simp only [star_sub, star_mul, mul_sub, ← mul_assoc, sum_sub_distrib, ← Finset.sum_mul, hw,
      zero_mul, sub_zero]
  have hz : w = 0 := by
    apply dotProduct_star_self_eq_zero.mp
    rw [dotProduct_comm]
    exact hv
  exact sub_eq_zero.mp (congrFun hz i)

/-- A rank-one correlation matrix fixes each vector in its
decomposition up to a scalar, and fixes the total scalar weight. -/
theorem scalar_of_correlations {Y : Type} (M : I → Y → ℂ) (y : Y → ℂ)
    {d : ℝ} (hy : ∃ a, y a ≠ 0)
    (h : ∀ a b, ∑ i, M i a * star (M i b) = (d : ℂ) * (y a * star (y b))) :
    ∃ z : I → ℂ, (∀ i a, M i a = z i * y a) ∧ ∑ i, Complex.normSq (z i) = d := by
  obtain ⟨b, hb⟩ := hy
  refine ⟨fun i ↦ M i b / y b, ?_, ?_⟩
  · intro i a
    have he := collinear M y h i a b
    field_simp
    simpa only [mul_comm] using he
  simp only [map_div₀, ← Finset.sum_div]
  apply (div_eq_iff ((Complex.normSq_pos.mpr hb).ne')).mpr
  have he := congrArg Complex.re (h b b)
  simpa only [Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.re_ofReal_mul] using he

/-- Exact preparation of the target implies the following entrywise
correlation identity for the unnormalized products. -/
theorem correlations (hD : 0 < D)
    (h : Kraus.map (fun i ↦ branch (A i) (B i) (C i)) (input D) = omegaProj D)
    (u v w t : Fin D) :
    ∑ i, (A i * B i * C i) u v * star ((A i * B i * C i) w t) =
      if u = v ∧ w = t then (D : ℂ) else 0 := by
  let K := fun i ↦ branch (A i) (B i) (C i)
  have hd : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hr : Kraus.mapLM K (vecMulVec (matchVec D) (star (matchVec D))) =
      (D : ℂ) ^ 2 • omegaProj D := by
    rw [← h]
    change _ = (D : ℂ) ^ 2 • Kraus.mapLM K (input D)
    rw [input, map_smul, smul_inv_smul₀ (pow_ne_zero 2 hd)]
  have he := congrArg (fun M : Matrix (Pair D) (Pair D) ℂ ↦ M (u, v) (w, t)) hr
  simp only [Kraus.mapLM_apply, Kraus.map, mul_vecMulVec, vecMulVec_mul, ← star_mulVec,
    K, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, branch_apply, Matrix.smul_apply,
    omegaProj_apply_ite, smul_eq_mul, mul_ite, mul_zero, sq, mul_assoc (D : ℂ),
    mul_inv_cancel₀ hd, mul_one] at he
  exact he

theorem scalar_branches (hD : 0 < D)
    (h : Kraus.map (fun i ↦ branch (A i) (B i) (C i)) (input D) = omegaProj D) :
    ∃ z : I → ℂ, (∀ i, A i * B i * C i = z i • 1) ∧
      ∑ i, Complex.normSq (z i) = (D : ℝ) := by
  let o : Fin D := ⟨0, hD⟩
  let M := fun i ↦ A i * B i * C i
  let W := fun i (x : Pair D) ↦ M i x.1 x.2
  let y := fun x : Pair D ↦ if x.1 = x.2 then (1 : ℂ) else 0
  have hw (a b : Pair D) :
      ∑ i, W i a * star (W i b) = ((D : ℝ) : ℂ) * (y a * star (y b)) := by
    simp only [W, M, correlations hD h, y, Complex.ofReal_natCast]
    split_ifs <;> simp_all
  obtain ⟨z, he, hz⟩ := scalar_of_correlations W y ⟨(o,o), by simp [y]⟩ hw
  refine ⟨z, ?_, hz⟩
  intro i
  ext u v
  simpa only [W, M, y, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using he i (u,v)

/-- A nonzero scaled unitary occurs among the interior measurement
rows reshaped as maps from the source links to the receiver links. -/
theorem exists_isometry (hD : 0 < D)
    (htp : Kraus.IsTP (fun i ↦ branch (A i) (B i) (C i)))
    (h : Kraus.map (fun i ↦ branch (A i) (B i) (C i)) (input D) = omegaProj D) :
    ∃ i, ∃ c : ℂ, c ≠ 0 ∧ (B i)ᴴ * B i = c • 1 := by
  obtain ⟨z, he, hz⟩ := scalar_branches hD h
  have hv (i : I) : (A i).det * (B i).det * (C i).det = z i ^ D := by
    rw [← det_mul, ← det_mul, he, det_smul, det_one, Fintype.card_fin, mul_one]
  have hne := hz.trans_ne (Nat.cast_ne_zero.mpr hD.ne')
  obtain ⟨i, _, hi⟩ := Relay.exists_rigid hD A B C z hv hne (by
    rw [hz, total_mass htp]; ring)
  exact ⟨i, hi⟩

end QuantumInfo.Repeater.Terminal
