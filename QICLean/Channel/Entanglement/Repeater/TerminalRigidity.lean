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
open scoped Matrix Kronecker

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

private theorem vanish (f : I → ℂ) (h : ∑ i, f i * star (f i) = 0) : ∀ i, f i = 0 := by
  have hh := congrArg Complex.re h
  simp only [Complex.star_def, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re,
    Complex.zero_re] at hh
  exact fun i ↦ Complex.normSq_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Complex.normSq_nonneg _)).mp hh _ (mem_univ i))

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
  refine ⟨fun i ↦ M i o o, ?_, ?_⟩
  · intro i
    ext u v
    by_cases huv : u = v
    · subst v
      have hz : ∑ j, (M j u u - M j o o) * star (M j u u - M j o o) = 0 := by
        simp only [M, star_sub, mul_sub, sub_mul, sum_sub_distrib, correlations hD h,
          and_self, ite_true, sub_self]
      simpa only [M, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using
        sub_eq_zero.mp (vanish _ hz i)
    have hz : ∑ j, M j u v * star (M j u v) = 0 := by
      simp only [M, correlations hD h, huv, and_self, ite_false]
    simpa [M, huv] using vanish _ hz i
  have he := congrArg Complex.re (correlations hD h o o o o)
  simpa only [M, Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    and_self, ite_true, Complex.natCast_re] using he

/-- A nonzero scaled unitary occurs among the interior measurement
rows reshaped as maps from the source links to the receiver links. -/
theorem exists_isometry (hD : 0 < D)
    (htp : Kraus.IsTP (fun i ↦ branch (A i) (B i) (C i)))
    (h : Kraus.map (fun i ↦ branch (A i) (B i) (C i)) (input D) = omegaProj D) :
    ∃ i, ∃ c : ℂ, c ≠ 0 ∧ (B i)ᴴ * B i = c • 1 := by
  obtain ⟨z, he, hz⟩ := scalar_branches hD h
  exact Relay.exists_rigid hD A B C z he hz (total_mass htp)

end QuantumInfo.Repeater.Terminal
