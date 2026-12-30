/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Channel.Entanglement.SingletProduct
public import QICLean.Channel.Entanglement.QubitRecurrence

/-!
# Schmidt number of independent isotropic pairs

The singular-vector test detects full dimension for tensor products
down to a noise scale polynomial in the number of letters for fixed
local dimension. A specialization uses the two-copy fidelity discussed
after Eq. (16) in Terhal and Horodecki (quant-ph/9911117).
-/

@[expose] public section

noncomputable section

namespace Matrix.FullDimension

open Finset QuantumInfo
open scoped Matrix ComplexOrder MatrixOrder

/-- Isotropic state parametrized by singlet fraction. -/
def isotropic (d : ℕ) (f : ℝ) : Pair d :=
  (f : ℂ) • omegaProj d + (((1 - f) / ((d : ℝ) ^ 2 - 1) : ℝ) : ℂ) • (1 - omegaProj d)

theorem isotropic_two (f : ℝ) : isotropic 2 f = isotropicState2 f := by
  norm_num [isotropic, isotropicState2]

variable {d : ℕ} {f : ℝ}

theorem isotropic_posSemidef (hd : 1 < d) (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    (isotropic d f).PosSemidef := by
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  have h := div_nonneg (sub_nonneg.mpr hf.2)
    (sub_nonneg.mpr (show 1 ≤ (d : ℝ) ^ 2 by nlinarith))
  exact ((omegaProj_posSemidef d).smul (show (0 : ℂ) ≤ f by exact_mod_cast hf.1)).add
    ((one_sub_omegaProj_posSemidef d).smul (by exact_mod_cast h))

theorem trace_isotropic (hd : 1 < d) (f : ℝ) : trace (isotropic d f) = 1 := by
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  have hv : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  rw [isotropic, trace_add, trace_smul, trace_smul, trace_sub, trace_omegaProj
    (Nat.zero_lt_of_lt hd), trace_one, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul, mul_one, smul_eq_mul]
  rw [Nat.cast_mul, ← sq, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
    div_mul_cancel₀ _ hv, ← Complex.ofReal_add, add_sub_cancel]

theorem fraction_isotropic (hd : 1 < d) (f : ℝ) :
    trace (omegaProj d * isotropic d f) = (f : ℂ) := by
  rw [isotropic, mul_add, Matrix.mul_smul, Matrix.mul_smul, omegaProj_mul_self,
    mul_sub, Matrix.mul_one, omegaProj_mul_self, sub_self, smul_zero, add_zero,
    trace_smul, trace_omegaProj (Nat.zero_lt_of_lt hd), smul_eq_mul, mul_one]

/-- A full-dimension guarantee for independent isotropic pairs.
Every numbering of each party's joint word is allowed. -/
theorem isotropic_full {I : Type} [Fintype I] {D : I → ℕ} {F : I → ℝ}
    (hd : ∀ i, 1 < D i) (hp : ∀ i, F i ∈ Set.Ioc (0 : ℝ) 1) (hl : ∀ i, 1 ≤ D i * F i)
    {m k : ℕ} (e : Fin m ≃ Word D) (hs : score D (fun i ↦ ratio (D i) (F i)) < 2) :
    HasSchmidtNumberLE k ((gather D (fun i ↦ isotropic (D i) (F i))).submatrix
      (e.prodCongr e) (e.prodCongr e)) ↔ m ≤ k := by
  refine ⟨full D hd e (fun i ↦ trace_isotropic (hd i) _) (fun i ↦
    fraction_isotropic (hd i) _) hp hl hs, fun h ↦ ?_⟩
  exact (upper D e (ρ := fun i ↦ isotropic (D i) (F i)) fun i ↦
    isotropic_posSemidef (hd i) ⟨(hp i).1.le, (hp i).2⟩).mono h

/-- Full dimension for the standard party-major tensor power. -/
theorem isotropic_copies {n k : ℕ} (hd : 1 < d) (hp : f ∈ Set.Ioc (0 : ℝ) 1)
    (hl : 1 ≤ d * f) (e : Fin (d ^ n) ≃ (Fin n → Fin d))
    (hs : (1 + (d - 1 : ℝ) * ratio d f) ^ n < 2) :
    HasSchmidtNumberLE k ((bipartiteCopies n (isotropic d f)).submatrix
      (e.prodCongr e) (e.prodCongr e)) ↔ d ^ n ≤ k := by
  exact isotropic_full (D := fun _ : Fin n ↦ d) (F := fun _ ↦ f) (fun _ ↦ hd)
    (fun _ ↦ hp) (fun _ ↦ hl) e (by simpa only [score, prod_const, card_univ,
      Fintype.card_fin] using hs)

/-- At the fidelity discussed after Eq. (16) of quant-ph/9911117,
two copies have Schmidt number four. -/
theorem two_qubit_copies (e : Fin 4 ≃ (Fin 2 → Fin 2)) (k : ℕ) :
    HasSchmidtNumberLE k ((bipartiteCopies 2 (isotropicState2 (Real.sqrt 3 / 2))).submatrix
      (e.prodCongr e) (e.prodCongr e)) ↔ 4 ≤ k := by
  let f := Real.sqrt 3 / 2
  have hsq : f ^ 2 = 3 / 4 := by
    unfold f
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h0 : 0 < f := by unfold f; positivity
  have h1 : f ≤ 1 := by nlinarith
  have hl : 1 ≤ ((2 : ℕ) : ℝ) * f := by push_cast; nlinarith
  have hr := ratio_spec (by decide : 1 < 2) ⟨h0, h1⟩ hl
  have ht : ratio 2 f ≤ 2 / 5 := by
    have ha : 25 / 29 ≤ f := by nlinarith
    have hb := hr.2
    norm_num at hb
    have hc : f * (ratio 2 f) ^ 2 ≤ f * (2 / 5) ^ 2 := by linarith
    nlinarith [le_of_mul_le_mul_left hc h0]
  rw [← isotropic_two]
  apply isotropic_copies (n := 2) (d := 2) (by decide) ⟨h0, h1⟩ hl e
  norm_num
  nlinarith [hr.1.1]

end Matrix.FullDimension
