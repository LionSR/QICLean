/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.SchmidtNumber
public import QICLean.Channel.Entanglement.SeparableOverlap

/-!
# Testing for full Schmidt number by a weighted projection

For a singular coefficient matrix X, project the trace functional
away from the rank-one projector onto a null vector, in a chosen
positive metric. This sharpens the ordinary trace test when the
state contains information besides the total singlet fraction.
-/

@[expose] public section

noncomputable section

namespace Matrix.FullDimension

open Finset
open scoped Matrix ComplexOrder MatrixOrder

variable {A X : Type} [Fintype A] [Fintype X]

private theorem cauchy {C : Matrix A A ℂ} (h : C.PosSemidef) (z x : A → ℂ) :
    ‖star (C *ᵥ z) ⬝ᵥ x‖ ^ 2 ≤
      (star (C *ᵥ z) ⬝ᵥ z).re * (star x ⬝ᵥ C *ᵥ x).re := by
  classical
  obtain ⟨R, hr⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  change C = Rᴴ * R at hr
  rw [h.isHermitian.star_mulVec_dotProduct, h.isHermitian.star_mulVec_dotProduct, hr]
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ)
    (WithLp.toLp 2 (R *ᵥ z)) (WithLp.toLp 2 (R *ᵥ x))) 2
  rw [mul_pow, EuclideanSpace.norm_toLp_sq_eq_re, EuclideanSpace.norm_toLp_sq_eq_re,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hh
  simpa only [WithLp.ofLp_toLp, Matrix.star_mulVec_dotProduct, mulVec_mulVec] using hh

variable [DecidableEq X]

/-- Unnormalized vectorization of the identity. -/
def eye (X : Type) [DecidableEq X] (a : X × X) : ℂ := if a.1 = a.2 then 1 else 0

/-- Vectorization of a rank-one projector. -/
def projector (u : X → ℂ) (a : X × X) : ℂ := u a.1 * star (u a.2)

theorem eye_norm : star (eye X) ⬝ᵥ eye X = Fintype.card X := by
  rw [dotProduct, Fintype.sum_prod_type]
  simp only [eye, Pi.star_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul,
    zero_mul, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul, mul_one]

theorem projector_trace {u : X → ℂ} (hu : star u ⬝ᵥ u = 1) :
    star (eye X) ⬝ᵥ projector u = 1 := by
  rw [dotProduct, Fintype.sum_prod_type]
  simp only [eye, Pi.star_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul,
    zero_mul, sum_ite_eq, mem_univ, ite_true]
  rw [dotProduct_comm] at hu
  exact hu

omit [DecidableEq X] in
theorem projector_kernel {x : X × X → ℂ} {u : X → ℂ}
    (h : schmidtCoeffMatrix x *ᵥ u = 0) : star (projector u) ⬝ᵥ x = 0 := by
  refine Eq.trans (b := star u ⬝ᵥ (schmidtCoeffMatrix x *ᵥ u)) ?_ (by rw [h, dotProduct_zero])
  rw [dotProduct, Fintype.sum_prod_type]
  conv_rhs => rw [dotProduct]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mulVec_apply, dotProduct, Finset.mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.star_apply, projector, star_mul, star_star, row_apply, schmidtCoeffMatrix]
  ac_rfl

omit [DecidableEq X] in
private theorem unit_kernel {x : X × X → ℂ} (h : schmidtRank x < Fintype.card X) :
    ∃ u : X → ℂ, star u ⬝ᵥ u = 1 ∧ schmidtCoeffMatrix x *ᵥ u = 0 := by
  classical
  have hd : (schmidtCoeffMatrix x).det = 0 :=
    Classical.byContradiction fun he ↦ h.ne (rank_of_det_ne_zero he)
  obtain ⟨u, hu, he⟩ := exists_mulVec_eq_zero_iff.mpr hd
  let r := ‖WithLp.toLp 2 u‖
  have hr : 0 < r := norm_pos_iff.mpr (fun hh ↦ hu (congrArg WithLp.ofLp hh))
  have hn : star u ⬝ᵥ u = ((r : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, show r ^ 2 = _ from EuclideanSpace.norm_toLp_sq_eq_re u]
    rw [dotProduct_comm, dotProduct]
    simp only [Pi.star_apply, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum,
      Complex.ofReal_re]
  refine ⟨(r : ℂ)⁻¹ • u, ?_, by rw [mulVec_smul, he, smul_zero]⟩
  rw [star_smul, smul_dotProduct, dotProduct_smul, hn, Complex.star_def,
    map_inv₀, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul]
  have hne := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp


variable {B C : Matrix (X × X) (X × X) ℂ} {s v : ℝ}

/-- A singular coefficient matrix loses an explicit amount of
squared overlap with the identity in a weighted metric. The
test needs an upper bound only on rank-one projectors. -/
theorem singular (hC : C.PosSemidef) (hB : B.IsHermitian)
    (hb : B *ᵥ eye X = eye X) (hc : C * B = (v : ℂ) • 1)
    (hv : 0 < v) (hs : 0 < s)
    (hW : ∀ u : X → ℂ, star u ⬝ᵥ u = 1 →
      Fintype.card X * (star (projector u) ⬝ᵥ B *ᵥ projector u).re ≤ s)
    {x : X × X → ℂ} (hx : schmidtRank x < Fintype.card X) :
    s * v * ‖star (eye X) ⬝ᵥ x‖ ^ 2 ≤
      Fintype.card X * (s - 1) * (star x ⬝ᵥ C *ᵥ x).re := by
  obtain ⟨u, hu, hux⟩ := unit_kernel hx
  let W := projector u
  let D : ℝ := Fintype.card X
  let z := (s : ℂ) • eye X - (D : ℂ) • B *ᵥ W
  have hp : star (eye X) ⬝ᵥ W = 1 := projector_trace hu
  have hq : star W ⬝ᵥ eye X = 1 := by rw [Matrix.star_dotProduct, hp, star_one]
  have he : C *ᵥ eye X = (v : ℂ) • eye X := by
    conv_lhs => rw [← hb, mulVec_mulVec, hc, smul_mulVec, one_mulVec]
  have hz : C *ᵥ z = (v : ℂ) • ((s : ℂ) • eye X - (D : ℂ) • W) := by
    unfold z
    rw [mulVec_sub, mulVec_smul, he, mulVec_smul, mulVec_mulVec, hc, smul_mulVec, one_mulVec,
      smul_sub, smul_comm (s : ℂ), smul_comm (D : ℂ)]
  have hf (y : X × X → ℂ) : star (C *ᵥ z) ⬝ᵥ y =
      (v : ℂ) * (s * (star (eye X) ⬝ᵥ y) - D * (star W ⬝ᵥ y)) := by
    rw [hz, star_smul, star_sub, star_smul, star_smul, smul_dotProduct, sub_dotProduct,
      smul_dotProduct, smul_dotProduct]
    simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
  have hxz : ‖star (C *ᵥ z) ⬝ᵥ x‖ ^ 2 = (s * v) ^ 2 * ‖star (eye X) ⬝ᵥ x‖ ^ 2 := by
    rw [hf, show star W ⬝ᵥ x = 0 from projector_kernel hux, mul_zero, sub_zero,
      norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs.le,
      Real.norm_of_nonneg hv.le]
    ring
  have hez : star (eye X) ⬝ᵥ z = (s : ℂ) * D - D := by
    have hD : star (eye X) ⬝ᵥ eye X = (D : ℂ) := by
      rw [eye_norm, show D = _ from rfl, Complex.ofReal_natCast]
    unfold z
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, hD,
      ← hB.star_mulVec_dotProduct, hb, hp, smul_eq_mul, smul_eq_mul, mul_one]
  have hwz : star W ⬝ᵥ z = (s : ℂ) - D * (star W ⬝ᵥ B *ᵥ W) := by
    unfold z
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, hq, smul_eq_mul, smul_eq_mul, mul_one]
  have hzle : (star (C *ᵥ z) ⬝ᵥ z).re ≤ s * v * (D * (s - 1)) := by
    rw [hf, hez, hwz]
    simp only [Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re]
    have hh : D * (star W ⬝ᵥ B *ᵥ W).re ≤ s := hW u hu
    have hn : 0 ≤ D := Nat.cast_nonneg _
    linear_combination v * D * hh
  have ht := (cauchy hC z x).trans (mul_le_mul_of_nonneg_right hzle (hC.re_dotProduct_nonneg x))
  rw [hxz, sq (s * v), mul_assoc (s * v), mul_assoc (s * v)] at ht
  exact le_of_mul_le_mul_left ht (mul_pos hs hv)


omit [DecidableEq X] in
/-- The absolute row sums after exchanging the second indices
bound the quadratic form on every vectorized pure projector. -/
theorem projector_bound (hB : B.IsHermitian)
    (h : ∀ i l, Fintype.card X * (∑ j, ∑ k, ‖B (i, j) (k, l)‖) ≤ s)
    (u : X → ℂ) (hu : star u ⬝ᵥ u = 1) :
    Fintype.card X * (star (projector u) ⬝ᵥ B *ᵥ projector u).re ≤ s := by
  let W := projector u
  let f (a b : X × X) := (star (W a) * (B a b * W b)).re
  let g (a b : X × X) := ‖B a b‖ * (‖u a.1‖ ^ 2 * ‖u b.2‖ ^ 2)
  have hfg (a b) : 2 * f a b ≤ g a b + g b a := by
    have hn : ‖B b a‖ = ‖B a b‖ := by
      rw [← hB.apply a b, norm_star]
    have hr := Complex.re_le_norm (star (W a) * (B a b * W b))
    refine (mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    simp only [g, hn, W, projector, norm_mul, norm_star]
    linear_combination ‖B a b‖ * sq_nonneg (‖u a.1‖ * ‖u b.2‖ - ‖u b.1‖ * ‖u a.2‖)
  have hle : (star W ⬝ᵥ B *ᵥ W).re ≤ ∑ a, ∑ b, g a b := by
    have hf : (star W ⬝ᵥ B *ᵥ W).re = ∑ a, ∑ b, f a b := by
      simp only [f, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
    rw [hf]
    have he := sum_le_sum (s := univ) fun a _ ↦ sum_le_sum (s := univ) fun b _ ↦ hfg a b
    simp only [← Finset.mul_sum, sum_add_distrib] at he
    have hs : (∑ a, ∑ b, g b a) = ∑ a, ∑ b, g a b := sum_comm
    rw [hs] at he
    linarith
  let e : ((X × X) × (X × X)) ≃ ((X × X) × (X × X)) :=
    { toFun := fun a ↦ ((a.1.1, a.2.1), (a.2.2, a.1.2))
      invFun := fun a ↦ ((a.1.1, a.2.2), (a.1.2, a.2.1))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hn : ∑ a, ‖u a‖ ^ 2 = 1 := by rw [← dotProduct_star_self_re, hu, Complex.one_re]
  refine (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)).trans ?_
  rw [← Fintype.sum_prod_type (fun a : (X × X) × (X × X) ↦ g a.1 a.2),
    ← e.sum_comp, Fintype.sum_prod_type]
  refine le_trans (b := ∑ a : X × X, s * (‖u a.1‖ ^ 2 * ‖u a.2‖ ^ 2)) ?_ ?_
  · rw [Finset.mul_sum]
    refine sum_le_sum fun a _ ↦ ?_
    rw [Fintype.sum_prod_type]
    change Fintype.card X * (∑ j, ∑ k, ‖B (a.1, j) (k, a.2)‖ *
      (‖u a.1‖ ^ 2 * ‖u a.2‖ ^ 2)) ≤ _
    simp only [← Finset.sum_mul]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h a.1 a.2) (by positivity)
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, hn, mul_one, le_refl]

omit [Fintype X] [DecidableEq X] in
/-- The same ensemble criterion on any finite register in a
chosen numbering. -/
theorem ensemble_iff {m : ℕ} (e : Fin m ≃ X) (ρ : Matrix (X × X) (X × X) ℂ) (k : ℕ) :
    HasSchmidtNumberLE k (ρ.submatrix (e.prodCongr e) (e.prodCongr e)) ↔
      ∃ (I : Type) (_ : Fintype I) (w : I → X × X → ℂ), (∀ i, schmidtRank (w i) ≤ k) ∧
        ρ = ∑ i, vecMulVec (w i) (star (w i)) := by
  constructor
  · rintro ⟨I, _, z, hz, he⟩
    let f := e.prodCongr e
    refine ⟨I, inferInstance, fun i ↦ z i ∘ f.symm, fun i ↦ ?_, ?_⟩
    · exact (rank_submatrix (schmidtCoeffMatrix (z i)) e.symm e.symm).trans_le (hz i)
    ext a b
    have h := congrArg (fun M ↦ M (f.symm a) (f.symm b)) he
    change ρ (f (f.symm a)) (f (f.symm b)) = _ at h
    simpa only [Equiv.apply_symm_apply, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply,
      Function.comp_apply] using h
  rintro ⟨I, _, z, hz, rfl⟩
  refine ⟨I, inferInstance, fun i ↦ z i ∘ (e.prodCongr e), fun i ↦ ?_, ?_⟩
  · exact (rank_submatrix (schmidtCoeffMatrix (z i)) e e).trans_le (hz i)
  ext a b
  simp only [submatrix_apply, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, Function.comp_apply]

/-- Unnormalized maximally entangled projector on the chosen alphabet. -/
def test (X : Type) [DecidableEq X] := vecMulVec (eye X) (star (eye X))

/-- Mixed-state witness for full Schmidt number. -/
theorem deficient {m k : ℕ} (e : Fin m ≃ X) {ρ : Matrix (X × X) (X × X) ℂ}
    (hr : HasSchmidtNumberLE k (ρ.submatrix (e.prodCongr e) (e.prodCongr e))) (hk : k < m)
    (hC : C.PosSemidef) (hB : B.IsHermitian)
    (hb : B *ᵥ eye X = eye X) (hc : C * B = (v : ℂ) • 1)
    (hv : 0 < v) (hs : 0 < s)
    (hrow : ∀ i l, Fintype.card X * (∑ j, ∑ p, ‖B (i, j) (p, l)‖) ≤ s) :
    s * v * (trace (test X * ρ)).re ≤ Fintype.card X * (s - 1) * (trace (C * ρ)).re := by
  obtain ⟨I, _, w, hw, rfl⟩ := (ensemble_iff e ρ k).mp hr
  simp only [trace_sum, Complex.re_sum, Finset.mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  have hi := (hw i).trans_lt (hk.trans_eq ((Fintype.card_fin m).symm.trans (Fintype.card_congr e)))
  have h := singular hC hB hb hc hv hs (projector_bound hB hrow) hi
  rw [trace_mul_vecMulVec_star, trace_mul_vecMulVec_star, test, vecMulVec_mulVec,
    dotProduct_smul, op_smul_eq_mul, mul_comm (star (w i) ⬝ᵥ eye X),
    Matrix.star_dotProduct (w i) (eye X), Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  exact h

end Matrix.FullDimension
