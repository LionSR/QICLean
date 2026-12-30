/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.OperatorSchmidt.Exchange
import QICLean.Algebra.Unitary.MatrixUnitaryBetween
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Dimension obstruction for rectangular bipartite isometries

Suppose an isometry from `X × Y` to `L × R` is a sum of `r` product
matrices. If `|X| > (r-1) |L|`, then `|R| ≥ r |Y|`. The proof probes
an arbitrary linear combination of the right factors using a nonzero
left input in the common kernel of just `r-1` constraints. Polarization
then gives mutually orthogonal subspaces in the right output.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Kronecker Matrix ComplexOrder

namespace Matrix
namespace ProductIsometry

variable {I X Y L R : Type} [Fintype X] [Fintype L]

private theorem dimension (M : Matrix L X ℂ) (h : ∀ x, M *ᵥ x = 0 → x = 0) :
    Fintype.card X ≤ Fintype.card L := by
  have ht : Function.Injective M.mulVecLin := LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.mpr h)
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective ht

private theorem common_kernel (M : Matrix L X ℂ) (h : Fintype.card L < Fintype.card X) :
    ∃ x : X → ℂ, x ≠ 0 ∧ M *ᵥ x = 0 := by
  by_contra! hn
  exact h.not_ge (dimension M fun x hx ↦ by_contra fun he ↦ hn x he hx)

variable [Fintype I]

/-- Choose a nonzero input on which all left factors give a prescribed
ratio of outputs. The common output vector is allowed to be zero here. -/
theorem probe (A : I → Matrix L X ℂ) (a : I → ℂ) (ha : a ≠ 0)
    (h : (Fintype.card I - 1) * Fintype.card L < Fintype.card X) :
    ∃ x : X → ℂ, x ≠ 0 ∧ ∃ u : L → ℂ, ∀ i, A i *ᵥ x = a i • u := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  change a i ≠ 0 at hi
  let M : Matrix ({j // j ≠ i} × L) X ℂ := Matrix.of fun p x ↦
    a i * A p.1.val p.2 x - a p.1.val * A i p.2 x
  have he : Fintype.card {j // j ≠ i} = Fintype.card I - 1 := by
    simp
  obtain ⟨x, hx, hm⟩ := common_kernel M (by rwa [Fintype.card_prod, he])
  refine ⟨x, hx, (a i)⁻¹ • A i *ᵥ x, fun j ↦ ?_⟩
  by_cases hj : j = i
  · rw [hj]; simp [smul_smul, hi]
  funext v
  have hv := congrFun hm (⟨j, hj⟩, v)
  simp only [M, mulVec, dotProduct, of_apply, sub_mul, sum_sub_distrib,
    mul_assoc, ← mul_sum, Pi.zero_apply] at hv
  simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  field_simp
  rw [mul_comm _ (a i)]
  exact sub_eq_zero.mp hv

omit [Fintype X] [Fintype L] [Fintype I] in
private def embed (x : X → ℂ) (B : Matrix R Y ℂ) : Matrix (X × R) Y ℂ :=
  Matrix.of fun p y ↦ x p.1 * B p.2 y

omit [Fintype L] [Fintype I] in
private theorem gram_embed [Fintype R] (x : X → ℂ) (B : Matrix R Y ℂ) :
    (embed x B)ᴴ * embed x B = (star x ⬝ᵥ x) • (Bᴴ * B) := by
  ext y z
  simp only [embed, Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply,
    of_apply, star_mul, Matrix.smul_apply, smul_eq_mul, dotProduct, Pi.star_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  ac_rfl

/-- Linear combination of right factors detected by a probe. -/
def combine (B : I → Matrix R Y ℂ) (a : I → ℂ) : Matrix R Y ℂ :=
  ∑ i, a i • B i

variable [Fintype Y] [DecidableEq Y]

omit [Fintype L] in
private theorem product_apply (A : I → Matrix L X ℂ) (B : I → Matrix R Y ℂ)
    (a : I → ℂ) (x : X → ℂ) (u : L → ℂ) (hx : ∀ i, A i *ᵥ x = a i • u) :
    (∑ i, A i ⊗ₖ B i) * embed x (1 : Matrix Y Y ℂ) = embed u (combine B a) := by
  ext ⟨l, r⟩ y
  rw [Matrix.sum_mul]
  simp only [Matrix.sum_apply, Matrix.mul_apply, embed, of_apply, combine, Fintype.sum_prod_type,
    kronecker_apply, Matrix.one_apply, mul_ite, mul_zero, mul_one, Fintype.sum_ite_eq',
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have hi : (∑ j, A i l j * x j) = a i * u l := congrFun (hx i) l
  calc
    _ = (∑ j, A i l j * x j) * B i r y := by
      rw [Finset.sum_mul]; exact sum_congr rfl fun j _ ↦ by ac_rfl
    _ = _ := by rw [hi]; ac_rfl

variable [Fintype R] [Nonempty Y] [DecidableEq X]
  {U : Matrix (L × R) (X × Y) ℂ} {c : ℂ} {A : I → Matrix L X ℂ} {B : I → Matrix R Y ℂ}

omit [Fintype Y] in
/-- Every nonzero combination of right factors is a scaled isometry.
This is forced by the dimension excess on the left. -/
theorem combine_gram [Finite Y] (hu : Uᴴ * U = c • 1) (hc : c ≠ 0)
    (hp : U = ∑ i, A i ⊗ₖ B i)
    (hd : (Fintype.card I - 1) * Fintype.card L < Fintype.card X)
    (a : I → ℂ) (ha : a ≠ 0) :
    ∃ w : ℂ, w ≠ 0 ∧ (combine B a)ᴴ * combine B a = w • 1 := by
  let := Fintype.ofFinite Y
  obtain ⟨x, hx, u, h⟩ := probe A a ha hd
  have he : U * embed x (1 : Matrix Y Y ℂ) = embed u (combine B a) := by
    rw [hp, product_apply A B a x u h]
  have hh : (star u ⬝ᵥ u) • ((combine B a)ᴴ * combine B a) =
      (c * (star x ⬝ᵥ x)) • (1 : Matrix Y Y ℂ) := by
    rw [← gram_embed, ← he, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hu,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, gram_embed, conjTranspose_one,
      Matrix.one_mul, smul_smul]
  have hcx := mul_ne_zero hc (mt dotProduct_star_self_eq_zero.mp hx)
  have hun : star u ⬝ᵥ u ≠ 0 := by
    intro h0
    obtain ⟨y⟩ := ‹Nonempty Y›
    have hy := congrArg (fun M ↦ M y y) hh
    exact hcx (by simpa only [h0, zero_mul, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] using hy.symm)
  refine ⟨(star u ⬝ᵥ u)⁻¹ * (c * (star x ⬝ᵥ x)), mul_ne_zero (inv_ne_zero hun) hcx, ?_⟩
  rw [← smul_smul, ← hh, inv_smul_smul₀ hun]

section

omit [Fintype X] [Fintype L] [DecidableEq X] [Nonempty Y] [Fintype Y]

omit [Fintype I] [DecidableEq Y] in
private theorem polarize (f : (I → ℂ) → Matrix R Y ℂ)
    (hadd : ∀ a b, f (a + b) = f a + f b)
    (hsmul : ∀ a, f (Complex.I • a) = Complex.I • f a)
    {y z : Y} (h : ∀ a, ((f a)ᴴ * f a) y z = 0) (a b : I → ℂ) :
    ((f a)ᴴ * f b) y z = 0 := by
  have ha (a b : I → ℂ) : ((f a)ᴴ * f b) y z + ((f b)ᴴ * f a) y z = 0 := by
    rw [add_comm]
    simpa only [hadd, conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
      Matrix.add_apply, h a, h b, zero_add, add_zero] using h (a + b)
  have hb := ha a (Complex.I • b)
  simp only [hsmul, conjTranspose_smul, Complex.star_def, Complex.conj_I,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul] at hb
  have he : Complex.I * (((f a)ᴴ * f b) y z - ((f b)ᴴ * f a) y z) = 0 := by
    linear_combination hb
  have he' := (mul_eq_zero.mp he).resolve_left Complex.I_ne_zero
  linear_combination (ha a b + he') / 2

/-- Stacking the right factors gives one column for each pair of
a right input and a product term. -/
def stack (B : I → Matrix R Y ℂ) : Matrix R (Y × I) ℂ :=
  Matrix.of fun r p ↦ B p.2 r p.1

omit [DecidableEq Y] in
private theorem cross {y z : Y} (h : ∀ a, ((combine B a)ᴴ * combine B a) y z = 0)
    (a b : I → ℂ) : ((combine B a)ᴴ * combine B b) y z = 0 := by
  apply polarize (combine B) _ _ h a b
  · intro x w
    simp only [combine, Pi.add_apply, add_smul, sum_add_distrib]
  intro x
  simp only [combine, Pi.smul_apply, ← smul_assoc, smul_eq_mul, Finset.smul_sum]

variable [Fintype Y]

omit [DecidableEq Y] [Fintype R] in
private theorem stack_apply (B : I → Matrix R Y ℂ) (x : Y × I → ℂ) (r : R) :
    (stack B *ᵥ x) r = ∑ y, combine B (fun i ↦ x (y, i)) r y := by
  simp only [mulVec, dotProduct, stack, of_apply, combine, Matrix.sum_apply, Matrix.smul_apply,
    Fintype.sum_prod_type, smul_eq_mul, mul_comm]

private theorem stack_injective
    (h : ∀ a : I → ℂ, a ≠ 0 → ∃ w : ℂ, w ≠ 0 ∧ (combine B a)ᴴ * combine B a = w • 1)
    (x : Y × I → ℂ) (hx : stack B *ᵥ x = 0) : x = 0 := by
  classical
  have ortho (y z : Y) (hyz : y ≠ z) (a b : I → ℂ) :
      ((combine B a)ᴴ * combine B b) y z = 0 := by
    refine cross (fun u ↦ ?_) a b
    by_cases hu : u = 0
    · simp [hu, combine]
    obtain ⟨w, _, hw⟩ := h u hu
    simp [hw, hyz]
  let a := fun y i ↦ x (y, i)
  have hz (y : Y) : a y = 0 := by
    by_contra hn
    obtain ⟨w, hw, he⟩ := h (a y) hn
    apply hw
    calc
      _ = ((combine B (a y))ᴴ * combine B (a y)) y y := by simp [he]
      _ = ∑ z, ((combine B (a y))ᴴ * combine B (a z)) y z := by
        symm
        exact sum_eq_single_of_mem y (mem_univ _) fun z _ hzy ↦
          ortho y z hzy.symm (a y) (a z)
      _ = ∑ r, star (combine B (a y) r y) * (stack B *ᵥ x) r := by
        simp only [Matrix.mul_apply, conjTranspose_apply, stack_apply, Finset.mul_sum]
        exact sum_comm
      _ = 0 := by simp [hx]
  funext p
  exact congrFun (hz p.1) p.2

end

/-- **Dimension gap for product expansions of scaled isometries.**
If all but one term cannot carry the left dimension, the right output
must fit a full copy of the right input for every term. -/
theorem card_le (hu : Uᴴ * U = c • 1) (hc : c ≠ 0)
    (hp : U = ∑ i, A i ⊗ₖ B i)
    (hd : (Fintype.card I - 1) * Fintype.card L < Fintype.card X) :
    Fintype.card I * Fintype.card Y ≤ Fintype.card R := by
  have hi := stack_injective (combine_gram hu hc hp hd)
  simpa [mul_comm] using dimension (stack B) hi

end ProductIsometry
namespace Exchange

/-- Rank alone would give `m ≤ r*n`. A permutation of an exchanged
rectangle cannot occupy the open interval just below that limit. -/
theorem gap {m n r : ℕ} (h : Exchange m n r) (hn : 0 < n) (hl : (r - 1) * n < m) :
    r * n ≤ m := by
  obtain ⟨e, A, B, he⟩ := h
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hu : (basisInclusion e.toEmbedding)ᴴ * basisInclusion e.toEmbedding =
      (1 : ℂ) • 1 := by
    rw [one_smul]
    exact basisInclusion_isIsometry e.toEmbedding
  have hp : basisInclusion e.toEmbedding = ∑ i, A i ⊗ₖ B i := by
    ext ⟨u, v⟩ ⟨x, y⟩
    simpa only [basisInclusion, submatrix_apply, id_eq, Equiv.toEmbedding_apply,
      Matrix.one_apply, Matrix.sum_apply, kronecker_apply, eq_comm] using he x y u v
  simpa only [Fintype.card_fin] using ProductIsometry.card_le hu one_ne_zero hp
    (by simpa only [Fintype.card_fin] using hl)

/-- The exact product length for every half-integral aspect ratio. -/
theorem half_iff {q k r : ℕ} (hk : 0 < k) :
    Exchange (q * (2 * k) + k) (2 * k) r ↔ q + 2 ≤ r := by
  constructor
  · intro h
    by_contra! hr
    have hb := h.mono (show r ≤ q + 1 by omega)
    have he := hb.gap (by omega) (by rw [Nat.add_sub_cancel]; omega)
    rw [Nat.succ_mul] at he
    omega
  intro h
  exact ((strip q (2 * k)).add_left (strip 2 k).symm).mono h

end Exchange

end Matrix
