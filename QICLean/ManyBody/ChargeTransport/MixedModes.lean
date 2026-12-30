/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ModePowers
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Multilinear dependence of iterated commutators on their fields

For a family of on-site observables, a mode commutator preserves
both the support and the conservation law. The mixed action accepts
a different field in every slot and recovers the original derivation
power on the diagonal.
-/

@[expose] public section

open Matrix GaussianFilter Finset
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {q : V → Matrix (Config X) (Config X) ℂ} {S : Finset V}
  {ι : Type*} {T : ι → Finset V} {Φ : Interaction X T}
  {B : Matrix (Config X) (Config X) ℂ} {m : ℝ} {c : V → ℂ} {k : ℕ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- Dependence of a single commutator on the real field. -/
noncomputable def modeDerivation (q : V → Op) :
    (V → ℝ) →ₗ[ℝ] (Op →L[ℂ] Op) where
  toFun f := commutatorCLM (chargeMode q fun x ↦ f x)
  map_add' f g := by
    apply ContinuousLinearMap.ext
    intro A
    change _ = commutatorCLM (chargeMode q fun x ↦ f x) A +
      commutatorCLM (chargeMode q fun x ↦ g x) A
    simp only [commutatorCLM_apply, Pi.add_apply,
      Complex.ofReal_add, chargeMode, add_smul, sum_add_distrib, Matrix.add_mul, Matrix.mul_add]
    abel
  map_smul' a f := by
    apply ContinuousLinearMap.ext
    intro A
    change _ = a • commutatorCLM (chargeMode q fun x ↦ f x) A
    simp only [commutatorCLM_apply,
      Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, chargeMode, mul_smul, ← Finset.smul_sum,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub, Complex.coe_smul]

/-- Apply k commutators with independently chosen profiles. -/
noncomputable def mixedModes (q : V → Op) (k : ℕ) :
    (Fin k → V → ℝ) →ₘₗ[ℝ] (Op →L[ℂ] Op) :=
  (MultilinearMap.mkPiAlgebraFin ℝ k (Op →L[ℂ] Op)).compLinearMap fun _ ↦ modeDerivation q

theorem mixedModes_const (q : V → Op) (k : ℕ) (f : V → ℝ) :
    mixedModes q k (fun _ ↦ f) = commutatorCLM (chargeMode q fun x ↦ f x) ^ k :=
  MultilinearMap.mkPiAlgebraFin_apply_const (R := ℝ) (n := k) (modeDerivation q f)

theorem mixedModes_zero (q : V → Op) (f : Fin 0 → V → ℝ) (B : Op) :
    mixedModes q 0 f B = B := by
  change (List.ofFn (fun j ↦ modeDerivation q (f j))).prod B = _
  rw [List.ofFn_zero, List.prod_nil]
  rfl

theorem mixedModes_succ (q : V → Op) (f : Fin (k + 1) → V → ℝ) (B : Op) :
    mixedModes q (k + 1) f B =
      modeDerivation q (f 0) (mixedModes q k (fun j ↦ f j.succ) B) := by
  change (List.ofFn (fun j ↦ modeDerivation q (f j))).prod B = _
  rw [List.ofFn_succ, List.prod_cons]
  rfl

namespace IsOnSiteObservable

variable (hq : IsOnSiteObservable q)
  (hB : B ∈ supportedOperators X S) (hc : Commute B (regionCharge q Finset.univ))
  (hm : ∀ x, ‖q x - c x • 1‖ ≤ m)

include hq hB hc in
/-- One derivative has the original support and is still neutral. -/
theorem modeDerivation_mem (f : V → ℝ) :
    modeDerivation q f B ∈ supportedOperators X S ∧
      Commute (modeDerivation q f B) (regionCharge q Finset.univ) := by
  let g (x : V) : ℂ := f x
  have hg : Commute (chargeMode q g) (regionCharge q Finset.univ) :=
    Commute.sum_left _ _ _ fun x _ ↦ Commute.sum_right _ _ _ fun y _ ↦
      (hq.commute x y).smul_left _
  refine ⟨?_, (hg.mul_left hc).sub_left (hc.mul_left hg)⟩
  have hl : localMode q S g 0 0 ∈ supportedOperators X S :=
    sum_mem fun x hx ↦ SMulMemClass.smul_mem _ (sub_mem
      (supportedOperators_mono (singleton_subset_iff.mpr hx) (hq.mem x))
      (SMulMemClass.smul_mem _ (one_mem _)))
  have he := hq.commutator_pow_eq_local hB hc g 0 0 1
  rw [pow_one, pow_one] at he
  change commutatorCLM (chargeMode q g) B ∈ _
  rw [he]
  exact sub_mem (mul_mem hl hB) (mul_mem hB hl)

include hq hB hc in
theorem mixedModes_mem (f : Fin k → V → ℝ) :
    mixedModes q k f B ∈ supportedOperators X S ∧
      Commute (mixedModes q k f B) (regionCharge q Finset.univ) := by
  induction k with
  | zero =>
    rw [mixedModes_zero]
    exact ⟨hB, hc⟩
  | succ k ih =>
    rw [mixedModes_succ]
    obtain ⟨hs, ht⟩ := ih (fun j ↦ f j.succ)
    exact hq.modeDerivation_mem hs ht _

end IsOnSiteObservable

end ManyBody
