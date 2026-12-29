/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Polynomial.NewtonGirard
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.Pigeonhole

/-!
# A pencil with bounded normalized traces

If all invertible members of a complex matrix pencil satisfy a uniform bound
on normalized traces, infinitely many of them have the same characteristic
polynomial up to rescaling. The proof uses only that a bounded rational
function is constant, followed by the Newton identities.
-/

@[expose] public section

namespace Wielandt

open Polynomial Filter Topology

private theorem bounded_ratio {p q : ℂ[X]} (hq : q ≠ 0) {M : ℝ}
    (hb : ∀ᶠ z : ℂ in cofinite, ‖p.eval z‖ ≤ M * ‖q.eval z‖) :
    ∃ c : ℂ, p = C c * q := by
  induction hd : q.natDegree using Nat.strong_induction_on generalizing p q with
  | ind n ih =>
    have hall (z : ℂ) : ‖p.eval z‖ ≤ M * ‖q.eval z‖ :=
      le_of_tendsto_of_tendsto
        (p.continuous.norm.continuousWithinAt.tendsto (s := {z}ᶜ))
        ((continuous_const.mul q.continuous.norm).continuousWithinAt.tendsto (s := {z}ᶜ))
        (hb.filter_mono (nhdsNE_le_cofinite z))
    by_cases hz : n = 0
    · have hqc := eq_C_of_natDegree_eq_zero (hd.trans hz)
      have hpc : p.degree ≤ 0 := by
        by_contra! hp
        obtain ⟨r, hr⟩ := exists_gt (M * ‖q.coeff 0‖)
        let a : ℂ := ↑|r|
        obtain ⟨z, he⟩ := IsAlgClosed.exists_root (p - C a) (by rw [degree_sub_C hp]; exact hp.ne')
        have ha : p.eval z = a := by simpa [IsRoot, sub_eq_zero] using he
        have hh := hall z
        rw [ha, hqc, eval_C, show ‖a‖ = |r| from Complex.norm_of_nonneg (abs_nonneg r)] at hh
        exact (not_lt_of_ge hh) (hr.trans_le (le_abs_self r))
      have hne : q.coeff 0 ≠ 0 := fun h ↦ hq (hqc.trans (by rw [h, map_zero]))
      refine ⟨p.coeff 0 / q.coeff 0, ?_⟩
      calc
        p = C (p.coeff 0) := eq_C_of_degree_le_zero hpc
        _ = C (p.coeff 0 / q.coeff 0) * C (q.coeff 0) := by
          rw [← map_mul, div_mul_cancel₀ _ hne]
        _ = _ := by rw [← hqc]
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root q (fun h ↦ hz
      (hd.symm.trans (by rw [natDegree, h]; rfl)))
    have hp : p.IsRoot a := by
      have h := hall a
      rw [show q.eval a = 0 from ha, norm_zero, mul_zero] at h
      exact norm_le_zero_iff.mp h
    obtain ⟨u, rfl⟩ := dvd_iff_isRoot.mpr hp
    obtain ⟨v, rfl⟩ := dvd_iff_isRoot.mpr ha
    have hv : v ≠ 0 := right_ne_zero_of_mul hq
    rw [natDegree_mul (X_sub_C_ne_zero _) hv, natDegree_X_sub_C] at hd
    obtain ⟨c, hc⟩ := ih v.natDegree (by omega) (p := u) hv (by
      filter_upwards [hb, eventually_cofinite_ne a] with z h hz
      rw [eval_mul, eval_mul, eval_sub, eval_X, eval_C, norm_mul, norm_mul, mul_left_comm M] at h
      exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz))).mp h) rfl
    exact ⟨c, by rw [hc, mul_left_comm]⟩

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem eval_trace (M : Matrix I I ℂ[X]) (z : ℂ) :
    (evalRingHom z) M.trace = ((evalRingHom z).mapMatrix M).trace := by
  simp [Matrix.trace, Matrix.diag, map_sum]

private theorem finite_roots (c : ℂ) {n : ℕ} (hn : 0 < n) :
    Finite {z : ℂ // z ^ n = c} := by
  have he : (X ^ n - C c : ℂ[X]) ≠ 0 :=
    ne_zero_of_natDegree_gt (by rwa [natDegree_X_pow_sub_C])
  have hf := finite_setOfPred_isRoot he
  simp [Polynomial.IsRoot, sub_eq_zero] at hf
  exact hf.to_subtype

/-- With uniformly bounded normalized traces on a pencil, infinitely many
invertible members have one characteristic polynomial up to rescaling. -/
theorem infinite_charpoly_fiber_of_trace_bound [Nonempty I] (A B : Matrix I I ℂ)
    (hu : IsUnit A) {C₀ : ℝ}
    (hb : ∀ z : ℂ, IsUnit (A + z • B) → ∀ i : ℕ,
      ‖((A + z • B) ^ i).trace‖ ^ Fintype.card I ≤ C₀ * ‖(A + z • B).det‖ ^ i) :
    ∃ p : ℂ[X], {z : ℂ | ∃ c : ℂ, c ≠ 0 ∧ IsUnit (A + z • B) ∧
      (c • (A + z • B)).charpoly = p}.Infinite := by
  let M : Matrix I I ℂ[X] := C.mapMatrix A + (X : ℂ[X]) • C.mapMatrix B
  let n := Fintype.card I
  have hn : 0 < n := Fintype.card_pos
  have he (z : ℂ) : (evalRingHom z).mapMatrix M = A + z • B := by
    ext i j
    change eval z (C (A i j) + X * C (B i j)) = A i j + z * B i j
    rw [eval_add, eval_C, eval_mul, eval_X, eval_C]
  have hd (z : ℂ) : (evalRingHom z) M.det = (A + z • B).det := by rw [RingHom.map_det, he]
  have hdet : M.det ≠ 0 := by
    have h0 := (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hu))
    intro hz
    have h := hd 0
    simp [hz, h0.symm] at h
  let T := {z : ℂ | ¬M.det.IsRoot z}
  have hTin : T.Infinite := (finite_setOfPred_isRoot hdet).infinite_compl
  have ht (z : T) : (A + z.val • B).det ≠ 0 := by
    rw [← hd]
    exact z.property
  have hu' (z : T) : IsUnit (A + z.val • B) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ht z))
  have hratio (i : Fin (n + 1)) :
      ∃ c : ℂ, (M ^ i.val).trace ^ n = C c * M.det ^ i.val := by
    refine bounded_ratio (pow_ne_zero _ hdet) (M := C₀) ?_
    filter_upwards [(finite_setOfPred_isRoot hdet).compl_mem_cofinite] with z hz
    rw [← coe_evalRingHom, map_pow, eval_trace, map_pow, he, map_pow, hd, norm_pow, norm_pow]
    exact hb z (hu' ⟨z, hz⟩) i.val
  choose c hc using hratio
  choose a ha using fun z : T ↦ IsAlgClosed.exists_pow_nat_eq
    (A + z.val • B).det⁻¹ hn
  let D (z : T) := a z • (A + z.val • B)
  have hc' (z : T) (i : Fin (n + 1)) : ((D z) ^ i.val).trace ^ n = c i := by
    have h := congrArg (evalRingHom z.val) (hc i)
    rw [map_pow, eval_trace, map_pow, he, map_mul, map_pow, hd,
      coe_evalRingHom, eval_C] at h
    unfold D
    rw [smul_pow, Matrix.trace_smul, smul_eq_mul, mul_pow, pow_right_comm, ha, h, inv_pow,
      mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ (ht z)), mul_one]
  let : Infinite T := hTin.to_subtype
  let : ∀ i, Finite {z : ℂ // z ^ n = c i} := fun i ↦ finite_roots (c i) hn
  let g (z : T) (i : Fin (n + 1)) : {w : ℂ // w ^ n = c i} :=
    ⟨((D z) ^ i.val).trace, hc' z i⟩
  obtain ⟨v, hv⟩ := Finite.exists_infinite_fiber g
  have hF : (g ⁻¹' {v}).Infinite := Set.infinite_coe_iff.mp hv
  obtain ⟨w, hw⟩ := hF.nonempty
  refine ⟨(D w).charpoly, (hF.image Subtype.val_injective.injOn).mono ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hne : a z ≠ 0 := fun h ↦ (inv_ne_zero (ht z))
    ((ha z).symm.trans (by rw [h, zero_pow hn.ne']))
  refine ⟨a z, hne, hu' z, Matrix.charpoly_eq_of_trace_pow_eq_of_le_card (D z) (D w) ?_⟩
  intro i _ hi
  have h : g z = g w := (show g z = v from hz).trans (show g w = v from hw).symm
  exact congrArg Subtype.val (congrFun h ⟨i, Nat.lt_succ_of_le hi⟩)

end Wielandt
