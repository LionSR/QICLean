/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilityTypeIPencilCoords
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Kraus.Wielandt.ConfusabilitySpan

/-!
# Adapted Type II pencil coordinates and Kronecker normal form at \(D = 6\)

Constructs the canonical \(3 \times 6\) Type II Kronecker pencil \(L_1 \oplus L_2 \oplus
0_{3 \times 1}\), its parameterized slice embedding, existence of a Type II pair inside any
\(3\)-dimensional rank-\(3\) left kernel, and the adapted Type II coordinate basis:

* `Kraus.typeIIBase1` and `Kraus.typeIIBase2` — the canonical \(3 \times 6\) pencil blocks
  \(L_1 \oplus L_2 \oplus 0_{3 \times 1}\);
* `Kraus.typeIISliceLin` and `Kraus.typeIISliceLin_inj` — the linear slice embedding sending
  \((a \mid b \mid d) \in M_3(\mathbb{C})\) to \((u a \mid v a \mid u^2 b \mid u v b \mid v^2 b
  \mid d) \in M_{3 \times 6}(\mathbb{C})\), injective for \((u, v) \neq (0, 0)\);
* `Kraus.exists_typeII_pair_of_three_dim_leftKernel` — every subspace \(K_L\) of dimension at
  least \(3\) of rank-\(3\) operators killed on the left by a rank-\(3\) idempotent \(Q'\) with
  pairwise \(\dim_{\mathbb{C}}(\ker C_1 \cap \ker C_2) \le 1\) contains a Type II pair with
  \(\dim_{\mathbb{C}}(\ker C_1 \cap \ker C_2) = 1\);
* `Kraus.exists_typeII_adapted_basis` — invertible matrices \(U_{\mathrm{out}}, S_{\mathrm{in}}
  \in M_6(\mathbb{C})\) placing any Type II pair into canonical Type II normal form while keeping
  the last three columns of \(U_{\mathrm{out}}\) inside \(\operatorname{ran}(Q')\).

These coordinate constructions support the \(D = 6\) Type II pencil obstruction; see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.typeIIBase1`
* `Kraus.typeIIBase2`
* `Kraus.typeIISliceLin`
* `Kraus.typeIISliceLin_apply`
* `Kraus.typeIISliceLin_inj`
* `Kraus.exists_typeII_pair_of_three_dim_leftKernel`
* `Kraus.exists_typeII_adapted_basis`

## References

* R. Duan, arXiv:0906.2527, Lemma 1; T. S. Cubitt, J. Chen, A. W. Harrow, arXiv:0906.2547;
  M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, arXiv:0909.5347, Theorem 2 (lines 736--771).
-/

@[expose] public section

noncomputable section

open scoped Matrix
open Matrix

namespace Kraus

local notation "Mat3" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Mat36" => Matrix (Fin 3) (Fin 6) ℂ
local notation "Mat6" => Matrix (Fin 6) (Fin 6) ℂ

/-! ### Canonical Type II pencil blocks and slice embedding -/

/-- First canonical \(3 \times 6\) Type II Kronecker pencil block \(L_1 \oplus L_2 \oplus
0_{3 \times 1}\) with nonzero entries \((0, 0), (1, 2), (2, 3)\). -/
def typeIIBase1 : Mat36 :=
  fun i j ↦ if (i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val = 2) ∨
    (i.val = 2 ∧ j.val = 3) then 1 else 0

/-- Second canonical \(3 \times 6\) Type II Kronecker pencil block \(L_1 \oplus L_2 \oplus
0_{3 \times 1}\) with nonzero entries \((0, 1), (1, 3), (2, 4)\). -/
def typeIIBase2 : Mat36 :=
  fun i j ↦ if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 3) ∨
    (i.val = 2 ∧ j.val = 4) then 1 else 0

/-- The `3 × 6` matrix whose columns are the columns of `M` weighted by the monomials
`u, v`, then `u², uv, v²`, then `1`. -/
def typeIISliceFun (u v : ℂ) (M : Mat3) : Mat36 :=
  fun i j ↦
    if j.val = 0 then u * M i 0
    else if j.val = 1 then v * M i 0
    else if j.val = 2 then u ^ 2 * M i 1
    else if j.val = 3 then u * v * M i 1
    else if j.val = 4 then v ^ 2 * M i 1
    else M i 2

/-- Linear slice embedding \(M_3(\mathbb{C}) \to M_{3 \times 6}(\mathbb{C})\) sending columns
\((a \mid b \mid d)\) to \((u a \mid v a \mid u^2 b \mid u v b \mid v^2 b \mid d)\). -/
def typeIISliceLin (u v : ℂ) : Mat3 →ₗ[ℂ] Mat36 where
  toFun := typeIISliceFun u v
  map_add' A B := Matrix.ext fun i j ↦ by
    simp only [typeIISliceFun, Matrix.add_apply]
    fin_cases j <;> simp <;> ring
  map_smul' c A := Matrix.ext fun i j ↦ by
    simp only [typeIISliceFun, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    fin_cases j <;> simp <;> ring

/-- Entrywise formula for `typeIISliceLin`. -/
lemma typeIISliceLin_apply (u v : ℂ) (M : Mat3) (i : Fin 3) (j : Fin 6) :
    typeIISliceLin u v M i j =
      if j.val = 0 then u * M i 0
      else if j.val = 1 then v * M i 0
      else if j.val = 2 then u ^ 2 * M i 1
      else if j.val = 3 then u * v * M i 1
      else if j.val = 4 then v ^ 2 * M i 1
      else M i 2 := rfl

/-- Injectivity of `typeIISliceLin u v` whenever \((u, v) \neq (0, 0)\). -/
lemma typeIISliceLin_inj {u v : ℂ} (huv : u ≠ 0 ∨ v ≠ 0) :
    Function.Injective (typeIISliceLin u v) := by
  intro A B h
  ext i j
  fin_cases j
  · rcases huv with hu | hv
    · have h0 := congrFun (congrFun h i) 0
      simp only [typeIISliceLin_apply] at h0
      norm_num at h0
      exact h0.resolve_right hu
    · have h1 := congrFun (congrFun h i) 1
      simp only [typeIISliceLin_apply] at h1
      norm_num at h1
      exact h1.resolve_right hv
  · rcases huv with hu | hv
    · have h2 := congrFun (congrFun h i) 2
      simp only [typeIISliceLin_apply] at h2
      norm_num at h2
      exact h2.resolve_right hu
    · have h4 := congrFun (congrFun h i) 4
      simp only [typeIISliceLin_apply] at h4
      norm_num at h4
      exact h4.resolve_right hv
  · have h5 := congrFun (congrFun h i) 5
    simp only [typeIISliceLin_apply] at h5
    norm_num at h5
    exact h5

/-! ### Existence of a Type II pair inside a \(3\)-dimensional left kernel -/

private lemma exists_independent_triple_in_leftKernel {KL : Submodule ℂ Mat6}
    (hKL3 : 3 ≤ Module.finrank ℂ KL) :
    ∃ A₁ ∈ KL, ∃ A₂ ∈ KL, ∃ A₃ ∈ KL, LinearIndependent ℂ ![A₁, A₂, A₃] := by
  let b := Module.finBasis ℂ KL
  let i0 : Fin (Module.finrank ℂ KL) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank ℂ KL) := ⟨1, by omega⟩
  let i2 : Fin (Module.finrank ℂ KL) := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have h02 : i0 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
  have h12 : i1 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  let A₁ : Mat6 := (b i0).val
  let A₂ : Mat6 := (b i1).val
  let A₃ : Mat6 := (b i2).val
  have hA₁ : A₁ ∈ KL := (b i0).property
  have hA₂ : A₂ ∈ KL := (b i1).property
  have hA₃ : A₃ ∈ KL := (b i2).property
  have hli3 : LinearIndependent ℂ ![A₁, A₂, A₃] := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    have h0 : c 0 • b i0 + c 1 • b i1 + c 2 • b i2 = 0 := Subtype.ext <| by
      simpa [Fin.sum_univ_three, A₁, A₂, A₃, add_assoc] using hc
    have hr := fun idx ↦ congrArg (fun x ↦ b.repr x idx) h0
    have hr0 := hr i0; have hr1 := hr i1; have hr2 := hr i2
    simp only [map_add, LinearEquiv.map_smul, map_zero, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne h01, Finsupp.single_eq_of_ne h01.symm,
      Finsupp.single_eq_of_ne h02, Finsupp.single_eq_of_ne h02.symm,
      Finsupp.single_eq_of_ne h12, Finsupp.single_eq_of_ne h12.symm,
      mul_one, mul_zero, add_zero, zero_add] at hr0 hr1 hr2
    fin_cases k; exacts [hr0, hr1, hr2]
  exact ⟨A₁, hA₁, A₂, hA₂, A₃, hA₃, hli3⟩

/-- **Existence of a Type II pair in a \(3\)-dimensional rank-\(3\) left kernel.** Let
\(Q' \in M_6(\mathbb{C})\) be a rank-\(3\) idempotent and let \(K_L \le M_6(\mathbb{C})\) have
dimension at least \(3\) such that every \(C \in K_L\) satisfies \(Q' C = 0\), every nonzero
\(C \in K_L\) has rank \(3\), and every linearly independent pair \(C_1, C_2 \in K_L\) satisfies
\(\dim_{\mathbb{C}}(\ker C_1 \cap \ker C_2) \le 1\). Then \(K_L\) contains a linearly independent
pair \(C_1, C_2\) with \(\dim_{\mathbb{C}}(\ker C_1 \cap \ker C_2) = 1\). -/
theorem exists_typeII_pair_of_three_dim_leftKernel {Q' : Mat6}
    (hQ'idem : Q' * Q' = Q') (hQ'3 : Q'.rank = 3)
    {KL : Submodule ℂ Mat6} (hKL3 : 3 ≤ Module.finrank ℂ KL)
    (hQ'KL : ∀ C ∈ KL, Q' * C = 0)
    (hrank3 : ∀ C ∈ KL, C ≠ 0 → C.rank = 3)
    (hinter_le1 : ∀ C₁ ∈ KL, ∀ C₂ ∈ KL, LinearIndependent ℂ ![C₁, C₂] →
      Module.finrank ℂ (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin :
        Submodule ℂ (Fin 6 → ℂ)) ≤ 1) :
    ∃ C₁ ∈ KL, ∃ C₂ ∈ KL, LinearIndependent ℂ ![C₁, C₂] ∧
      Module.finrank ℂ (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin :
        Submodule ℂ (Fin 6 → ℂ)) = 1 := by
  obtain ⟨A₁, hA₁, A₂, hA₂, A₃, hA₃, hli3⟩ := exists_independent_triple_in_leftKernel hKL3
  have hli12 : LinearIndependent ℂ ![A₁, A₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    have h := Fintype.linearIndependent_iff.mp hli3 ![c 0, c 1, 0]
      (by simpa [Fin.sum_univ_three, Fin.sum_univ_two] using hc)
    fin_cases k; exacts [h 0, h 1]
  have hli23 : LinearIndependent ℂ ![A₂, A₃] := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    have h := Fintype.linearIndependent_iff.mp hli3 ![0, c 0, c 1]
      (by simpa [Fin.sum_univ_three, Fin.sum_univ_two] using hc)
    fin_cases k; exacts [h 1, h 2]
  have hfinish : ∀ C₁ ∈ KL, ∀ C₂ ∈ KL, LinearIndependent ℂ ![C₁, C₂] →
      (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin :
        Submodule ℂ (Fin 6 → ℂ)) ≠ ⊥ →
      ∃ D₁ ∈ KL, ∃ D₂ ∈ KL, LinearIndependent ℂ ![D₁, D₂] ∧
        Module.finrank ℂ (LinearMap.ker D₁.mulVecLin ⊓ LinearMap.ker D₂.mulVecLin :
          Submodule ℂ (Fin 6 → ℂ)) = 1 := fun C₁ hC₁ C₂ hC₂ hli hne ↦ by
    have hle1 := hinter_le1 C₁ hC₁ C₂ hC₂ hli
    have hpos : 0 < Module.finrank ℂ (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin :
        Submodule ℂ (Fin 6 → ℂ)) :=
      Nat.pos_of_ne_zero fun h0 ↦ hne (Submodule.finrank_eq_zero.mp h0)
    exact ⟨C₁, hC₁, C₂, hC₂, hli, by omega⟩
  by_cases hdisj : (LinearMap.ker A₁.mulVecLin ⊓ LinearMap.ker A₂.mulVecLin :
      Submodule ℂ (Fin 6 → ℂ)) = ⊥
  · obtain ⟨Uout, Sin, hUunit, hSunit, hA₁_nf, hA₂_nf, hUbot⟩ :=
      exists_typeI_adapted_basis hQ'idem hQ'3 (hQ'KL A₁ hA₁) (hQ'KL A₂ hA₂)
        (hrank3 A₁ hA₁ (hli3.ne_zero 0)) (hrank3 A₂ hA₂ (hli3.ne_zero 1)) hdisj
    have hUdet : IsUnit Uout.det := (Matrix.isUnit_iff_isUnit_det Uout).mp hUunit
    have hSdet : IsUnit Sin.det := (Matrix.isUnit_iff_isUnit_det Sin).mp hSunit
    have hU_inj : ∀ v : Fin 6 → ℂ, Uout *ᵥ v = 0 → v = 0 := fun v hv ↦ by
      have h1 := congrArg (Uout⁻¹ *ᵥ ·) hv
      simpa [mulVec_mulVec, Matrix.nonsing_inv_mul Uout hUdet] using h1
    have hS_inj : ∀ v : Fin 6 → ℂ, Sin *ᵥ v = 0 → v = 0 := fun v hv ↦ by
      have h1 := congrArg (Sin⁻¹ *ᵥ ·) hv
      simpa [mulVec_mulVec, Matrix.nonsing_inv_mul Sin hSdet] using h1
    have hA₁S : A₁ * Sin = Uout * embedTop36 (horizStack3 1 0) := by
      rw [← hA₁_nf, ← Matrix.mul_assoc Uout, ← Matrix.mul_assoc Uout,
        Matrix.mul_nonsing_inv Uout hUdet, Matrix.one_mul]
    have hUtop_kill : ∀ a : Fin 3, Q' *ᵥ Uout.col ⟨a.val, by omega⟩ = 0 := fun a ↦ by
      have hcol : Uout.col ⟨a.val, by omega⟩ = (A₁ * Sin).col ⟨a.val, by omega⟩ := by
        rw [hA₁S]; ext i
        rw [Matrix.col_apply, Matrix.col_apply, Matrix.mul_apply]
        rw [Finset.sum_eq_single (⟨a.val, by omega⟩ : Fin 6)]
        · simp [embedTop36, horizStack3, a.isLt]
        · intro k _ hk
          by_cases hk3 : k.val < 3
          · have hne : (⟨k.val, hk3⟩ : Fin 3) ≠ a := fun h ↦
              hk (Fin.ext (show k.val = a.val from congrArg (Fin.val : Fin 3 → ℕ) h))
            simp [embedTop36, horizStack3, hk3, a.isLt, one_apply_ne hne]
          · simp [embedTop36, hk3]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcol, ← col_mul_eq_mulVec_col, ← Matrix.mul_assoc, hQ'KL A₁ hA₁, Matrix.zero_mul]; rfl
    set M₃ : Mat6 := Uout⁻¹ * A₃ * Sin
    have hM₃_bot : ∀ a : Fin 3, ∀ j : Fin 6, M₃ ⟨a.val + 3, by omega⟩ j = 0 := fun a j ↦ by
      set v : Fin 6 → ℂ := M₃.col j
      have hUv : Uout *ᵥ v = (A₃ * Sin).col j := by
        rw [← col_mul_eq_mulVec_col, show Uout * M₃ = A₃ * Sin by
          simp only [M₃, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Uout hUdet, Matrix.one_mul]]
      have hQUv : Q' *ᵥ (Uout *ᵥ v) = 0 := by
        rw [hUv, ← col_mul_eq_mulVec_col, ← Matrix.mul_assoc, hQ'KL A₃ hA₃, Matrix.zero_mul]; rfl
      have hUsplit : Uout *ᵥ v = (∑ b : Fin 3, v ⟨b.val, by omega⟩ • Uout.col ⟨b.val, by omega⟩) +
          (∑ b : Fin 3, v ⟨b.val + 3, by omega⟩ • Uout.col ⟨b.val + 3, by omega⟩) := by
        ext i; simp only [mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_three, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, col_apply]; norm_num; ring
      rw [hUsplit, mulVec_add, mulVec_sum, mulVec_sum] at hQUv
      have hsum1 : ∑ b : Fin 3, Q' *ᵥ (v ⟨b.val, by omega⟩ • Uout.col ⟨b.val, by omega⟩) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by rw [mulVec_smul, hUtop_kill b, smul_zero]
      have hsum2 : ∑ b : Fin 3, Q' *ᵥ (v ⟨b.val + 3, by omega⟩ • Uout.col ⟨b.val + 3, by omega⟩) =
          Uout *ᵥ (fun k : Fin 6 ↦ if k.val < 3 then 0 else v k) := by
        ext i; simp only [mulVec_smul, hUbot, mulVec, dotProduct, Fin.sum_univ_six,
          Fin.sum_univ_three]
        norm_num; ring
      rw [hsum1, zero_add, hsum2] at hQUv
      have hv0 := congrFun (hU_inj _ hQUv) ⟨a.val + 3, by omega⟩
      simpa [v, col_apply, show ¬ (a.val + 3 < 3) by omega] using hv0
    let X : Mat3 := fun a b ↦ M₃ ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
    let Y : Mat3 := fun a b ↦ M₃ ⟨a.val, by omega⟩ ⟨b.val + 3, by omega⟩
    have hM₃_vec : ∀ w₁ w₂ : Fin 3 → ℂ,
        let z : Fin 6 → ℂ := fun k ↦
          if hk : k.val < 3 then w₁ ⟨k.val, hk⟩ else w₂ ⟨k.val - 3, by omega⟩
        (M₃ *ᵥ z = 0 ↔ X *ᵥ w₁ + Y *ᵥ w₂ = 0) := fun w₁ w₂ ↦ by
      dsimp only; constructor
      · intro h; ext a
        have ha := congrFun h ⟨a.val, by omega⟩
        simp only [mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_three, Pi.add_apply,
          Pi.zero_apply, X, Y] at ha ⊢
        norm_num at ha ⊢; linear_combination ha
      · intro h; ext i
        by_cases hi : i.val < 3
        · have ha := congrFun h ⟨i.val, hi⟩
          simp only [mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_three, Pi.add_apply,
            Pi.zero_apply, X, Y] at ha ⊢
          norm_num at ha ⊢; linear_combination ha
        · have hi' : i = ⟨(i.val - 3) + 3, by omega⟩ :=
            Fin.ext (show i.val = (i.val - 3) + 3 by omega)
          rw [hi', mulVec, dotProduct, Pi.zero_apply]
          exact Finset.sum_eq_zero fun j _ ↦ by rw [hM₃_bot ⟨i.val - 3, by omega⟩ j, zero_mul]
    have hA₃_ker : ∀ z : Fin 6 → ℂ, M₃ *ᵥ z = 0 → A₃ *ᵥ (Sin *ᵥ z) = 0 := fun z hz ↦ by
      have h1 := congrArg (Uout *ᵥ ·) hz
      rw [mulVec_mulVec, show Uout * M₃ = A₃ * Sin by
        simp only [M₃, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Uout hUdet, Matrix.one_mul],
        ← mulVec_mulVec, mulVec_zero] at h1
      exact h1
    by_cases hXinj : Function.Injective X.mulVecLin
    · let eX : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) := LinearEquiv.ofBijective X.mulVecLin
        ⟨hXinj, LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
          (LinearMap.finrank_range_of_inj hXinj))⟩
      obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue (eX.symm.toLinearMap.comp Y.mulVecLin)
      obtain ⟨w, hweig⟩ := hlam.exists_hasEigenvector
      have hYw : Y *ᵥ w = lam • (X *ᵥ w) := by
        have h1 := congrArg eX hweig.apply_eq_smul
        rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eX.apply_symm_apply,
          eX.map_smul] at h1
        exact h1
      let z : Fin 6 → ℂ := fun k ↦
        if hk : k.val < 3 then (-lam) • w ⟨k.val, hk⟩ else w ⟨k.val - 3, by omega⟩
      have hzne : z ≠ 0 := fun h0 ↦ hweig.2 <| funext fun a ↦ by
        have h1 := congrFun h0 ⟨a.val + 3, by omega⟩
        simp only [z, show ¬ (a.val + 3 < 3) by omega, ↓reduceDIte, Pi.zero_apply] at h1
        have ha : (⟨a.val + 3 - 3, by omega⟩ : Fin 3) = a :=
        Fin.ext (show a.val + 3 - 3 = a.val by omega)
        rwa [ha] at h1
      have hC₁mem : A₁ + lam • A₂ ∈ KL := KL.add_mem hA₁ (KL.smul_mem lam hA₂)
      have hli_new : LinearIndependent ℂ ![A₁ + lam • A₂, A₃] := by
        rw [Fintype.linearIndependent_iff]; intro c hc k
        have h := Fintype.linearIndependent_iff.mp hli3 ![c 0, c 0 * lam, c 1] (by
          have hsum : c 0 • (A₁ + lam • A₂) + c 1 • A₃ = 0 := by simpa [Fin.sum_univ_two] using hc
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          rw [smul_add, smul_smul] at hsum; simpa [add_assoc] using hsum)
        fin_cases k; exacts [h 0, h 2]
      refine hfinish (A₁ + lam • A₂) hC₁mem A₃ hA₃ hli_new fun hbot ↦ ?_
      have hM₃z : M₃ *ᵥ z = 0 := (hM₃_vec ((-lam) • w) w).mpr <| by
        rw [mulVec_smul, hYw, neg_smul, neg_add_cancel]
      have hC₁z : (A₁ + lam • A₂) *ᵥ (Sin *ᵥ z) = 0 := by
        have hnf : Uout⁻¹ * (A₁ + lam • A₂) * Sin =
            embedTop36 (horizStack3 1 0) + lam • embedTop36 (horizStack3 0 1) := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hA₁_nf, hA₂_nf]
        have h0 : (Uout⁻¹ * (A₁ + lam • A₂) * Sin) *ᵥ z = 0 := by
          rw [hnf]; ext i
          fin_cases i <;>
            simp [mulVec, dotProduct, Fin.sum_univ_six, embedTop36, horizStack3, z,
              Matrix.one_apply, Fin.ext_iff]
        have h1 := congrArg (Uout *ᵥ ·) h0
        rw [mulVec_mulVec, ← Matrix.mul_assoc Uout, ← Matrix.mul_assoc Uout,
          Matrix.mul_nonsing_inv Uout hUdet, Matrix.one_mul, ← mulVec_mulVec, mulVec_zero] at h1
        exact h1
      have hSz_mem : Sin *ᵥ z ∈ (LinearMap.ker (A₁ + lam • A₂).mulVecLin ⊓
          LinearMap.ker A₃.mulVecLin : Submodule ℂ (Fin 6 → ℂ)) := ⟨hC₁z, hA₃_ker z hM₃z⟩
      exact hzne (hS_inj z ((Submodule.mem_bot ℂ).mp (hbot ▸ hSz_mem)))
    · have hXker_ne : LinearMap.ker X.mulVecLin ≠ ⊥ := fun h0 ↦ hXinj (LinearMap.ker_eq_bot.mp h0)
      obtain ⟨w, hwker, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hXker_ne
      let z : Fin 6 → ℂ := fun k ↦ if hk : k.val < 3 then w ⟨k.val, hk⟩ else 0
      have hzne : z ≠ 0 := fun h0 ↦ hwne <| funext fun a ↦ by
        have h1 := congrFun h0 ⟨a.val, by omega⟩
        simpa [z, a.isLt] using h1
      refine hfinish A₂ hA₂ A₃ hA₃ hli23 fun hbot ↦ ?_
      have hM₃z : M₃ *ᵥ z = 0 := (hM₃_vec w 0).mpr <| by
        rw [mulVec_zero, add_zero]; exact hwker
      have hA₂z : A₂ *ᵥ (Sin *ᵥ z) = 0 := by
        have h0 : (Uout⁻¹ * A₂ * Sin) *ᵥ z = 0 := by
          rw [hA₂_nf]; ext i
          simp only [mulVec, dotProduct, Fin.sum_univ_six, embedTop36, horizStack3, z,
            Pi.zero_apply]
          by_cases hi : i.val < 3 <;> simp [hi]
        have h1 := congrArg (Uout *ᵥ ·) h0
        rw [mulVec_mulVec, ← Matrix.mul_assoc Uout, ← Matrix.mul_assoc Uout,
          Matrix.mul_nonsing_inv Uout hUdet, Matrix.one_mul, ← mulVec_mulVec, mulVec_zero] at h1
        exact h1
      have hSz_mem : Sin *ᵥ z ∈ (LinearMap.ker A₂.mulVecLin ⊓
          LinearMap.ker A₃.mulVecLin : Submodule ℂ (Fin 6 → ℂ)) := ⟨hA₂z, hA₃_ker z hM₃z⟩
      exact hzne (hS_inj z ((Submodule.mem_bot ℂ).mp (hbot ▸ hSz_mem)))
  · exact hfinish A₁ hA₁ A₂ hA₂ hli12 hdisj

/-! ### Adapted Type II coordinate construction -/

private lemma exists_typeII_columns {Q' C₁ C₂ : Mat6}
    (hQ'idem : Q' * Q' = Q') (hQ'3 : Q'.rank = 3)
    (hQ'C₁ : Q' * C₁ = 0) (hQ'C₂ : Q' * C₂ = 0)
    (hcomb3 : ∀ α β : ℂ, α ≠ 0 ∨ β ≠ 0 → (α • C₁ + β • C₂).rank = 3)
    (hinter1 : Module.finrank ℂ (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin :
      Submodule ℂ (Fin 6 → ℂ)) = 1) :
    ∃ e₀ e₁ e₂ e₃ e₄ e₅ w₀ w₁ w₂ : Fin 6 → ℂ,
      LinearIndependent ℂ ![w₀, w₁, w₂] ∧ e₅ ≠ 0 ∧
      (C₁ *ᵥ e₀ = w₀ ∧ C₁ *ᵥ e₁ = 0 ∧ C₁ *ᵥ e₂ = w₁ ∧
        C₁ *ᵥ e₃ = w₂ ∧ C₁ *ᵥ e₄ = 0 ∧ C₁ *ᵥ e₅ = 0) ∧
      (C₂ *ᵥ e₀ = 0 ∧ C₂ *ᵥ e₁ = w₀ ∧ C₂ *ᵥ e₂ = 0 ∧
        C₂ *ᵥ e₃ = w₁ ∧ C₂ *ᵥ e₄ = w₂ ∧ C₂ *ᵥ e₅ = 0) := by
  set P' : Mat6 := 1 - Q'
  have hP'3 : P'.rank = 3 := by rw [rank_one_sub_idem hQ'idem, hQ'3]
  have hC₁3 : C₁.rank = 3 := by simpa using hcomb3 1 0 (Or.inl one_ne_zero)
  have hC₂3 : C₂.rank = 3 := by simpa using hcomb3 0 1 (Or.inr one_ne_zero)
  have hP'C₁ : P' * C₁ = C₁ := by simp [P', sub_mul, hQ'C₁]
  have hP'C₂ : P' * C₂ = C₂ := by simp [P', sub_mul, hQ'C₂]
  have hranC₁ : LinearMap.range C₁.mulVecLin = LinearMap.range P'.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq
      (by rintro _ ⟨v, rfl⟩; exact ⟨C₁ *ᵥ v, by
            change P' *ᵥ (C₁ *ᵥ v) = C₁ *ᵥ v; rw [mulVec_mulVec, hP'C₁]⟩)
      (by simp only [Matrix.finrank_range_mulVecLin, hC₁3, hP'3])
  have hranC₂ : LinearMap.range C₂.mulVecLin = LinearMap.range P'.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq
      (by rintro _ ⟨v, rfl⟩; exact ⟨C₂ *ᵥ v, by
            change P' *ᵥ (C₂ *ᵥ v) = C₂ *ᵥ v; rw [mulVec_mulVec, hP'C₂]⟩)
      (by simp only [Matrix.finrank_range_mulVecLin, hC₂3, hP'3])
  set K₁ : Submodule ℂ (Fin 6 → ℂ) := LinearMap.ker C₁.mulVecLin
  set K₂ : Submodule ℂ (Fin 6 → ℂ) := LinearMap.ker C₂.mulVecLin
  set K₀ : Submodule ℂ (Fin 6 → ℂ) := K₁ ⊓ K₂
  have hK₁3 : Module.finrank ℂ K₁ = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker C₁.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin, Matrix.finrank_range_mulVecLin] at hrn
    change C₁.rank + Module.finrank ℂ K₁ = 6 at hrn
    omega
  have hK₂3 : Module.finrank ℂ K₂ = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker C₂.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin, Matrix.finrank_range_mulVecLin] at hrn
    change C₂.rank + Module.finrank ℂ K₂ = 6 at hrn
    omega
  have hKsup5 : Module.finrank ℂ (K₁ ⊔ K₂ : Submodule ℂ (Fin 6 → ℂ)) = 5 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq K₁ K₂
    change _ + Module.finrank ℂ K₀ = _ at h; omega
  set A : Submodule ℂ (Fin 6 → ℂ) := K₂.map C₁.mulVecLin
  set B : Submodule ℂ (Fin 6 → ℂ) := K₁.map C₂.mulVecLin
  have hA_le : A ≤ LinearMap.range P'.mulVecLin := by
    rintro _ ⟨v, _, rfl⟩; rw [← hranC₁]; exact ⟨v, rfl⟩
  have hB_le : B ≤ LinearMap.range P'.mulVecLin := by
    rintro _ ⟨v, _, rfl⟩; rw [← hranC₂]; exact ⟨v, rfl⟩
  have hA2 : Module.finrank ℂ A = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (C₁.mulVecLin.domRestrict K₂)
    rw [show LinearMap.range (C₁.mulVecLin.domRestrict K₂) = A by ext y; simp [A],
      ← Submodule.finrank_map_subtype_eq K₂,
      show (LinearMap.ker (C₁.mulVecLin.domRestrict K₂)).map K₂.subtype = K₀ by
        ext v; simp [K₀, K₁, K₂, and_comm]] at hrn
    omega
  have hB2 : Module.finrank ℂ B = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (C₂.mulVecLin.domRestrict K₁)
    rw [show LinearMap.range (C₂.mulVecLin.domRestrict K₁) = B by ext y; simp [B],
      ← Submodule.finrank_map_subtype_eq K₁,
      show (LinearMap.ker (C₂.mulVecLin.domRestrict K₁)).map K₁.subtype = K₀ by
        ext v; simp [K₀, K₁, K₂, and_comm]] at hrn
    omega
  obtain ⟨x, hxnot⟩ : ∃ x : Fin 6 → ℂ, x ∉ (K₁ ⊔ K₂ : Submodule ℂ (Fin 6 → ℂ)) := by
    by_contra hall; push Not at hall
    have htop : (K₁ ⊔ K₂ : Submodule ℂ (Fin 6 → ℂ)) = ⊤ := eq_top_iff.mpr fun v _ ↦ hall v
    rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hKsup5; omega
  have hA_ne_B : A ≠ B := fun hAB ↦ by
    have hC₁x_notA : C₁ *ᵥ x ∉ A := fun ⟨k₂, hk₂, hEq⟩ ↦ hxnot <| by
      have hk₁ : x - k₂ ∈ K₁ := by
        change C₁ *ᵥ (x - k₂) = 0; rw [mulVec_sub, show C₁ *ᵥ k₂ = C₁ *ᵥ x from hEq, sub_self]
      rw [show x = (x - k₂) + k₂ by abel]; exact Submodule.add_mem_sup hk₁ hk₂
    have hspan_top : A ⊔ Submodule.span ℂ {C₁ *ᵥ x} = LinearMap.range P'.mulVecLin := by
      have hdisj : A ⊓ Submodule.span ℂ {C₁ *ᵥ x} = ⊥ := by
        rw [eq_bot_iff]; rintro y ⟨hyA, hyx⟩; rw [Submodule.mem_bot]
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyx
        by_cases hc : c = 0
        · simp [hc]
        · exact absurd (by simpa [inv_smul_smul₀ hc] using A.smul_mem c⁻¹ hyA) hC₁x_notA
      have hgr := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span ℂ {C₁ *ᵥ x})
      have hne : C₁ *ᵥ x ≠ 0 := fun h0 ↦ hC₁x_notA (h0 ▸ A.zero_mem)
      rw [hdisj, finrank_bot, add_zero, hA2, finrank_span_singleton hne] at hgr
      exact Submodule.eq_of_le_of_finrank_eq
        (sup_le hA_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hranC₁ ▸ ⟨x, rfl⟩))))
        (by rw [Matrix.finrank_range_mulVecLin]; omega)
    have hC₂x_mem : C₂ *ᵥ x ∈ A ⊔ Submodule.span ℂ {C₁ *ᵥ x} :=
      hspan_top.symm ▸ (hranC₂ ▸ ⟨x, rfl⟩)
    obtain ⟨a, haA, y, hy, hEq⟩ := Submodule.mem_sup.mp hC₂x_mem
    obtain ⟨lam, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hVsplit : (K₁ ⊔ K₂ : Submodule ℂ (Fin 6 → ℂ)) ⊔ Submodule.span ℂ {x} = ⊤ := by
      have hdisj : (K₁ ⊔ K₂ : Submodule ℂ (Fin 6 → ℂ)) ⊓ Submodule.span ℂ {x} = ⊥ := by
        rw [eq_bot_iff]; rintro y ⟨hyK, hyx⟩; rw [Submodule.mem_bot]
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyx
        by_cases hc : c = 0
        · simp [hc]
        · exact absurd (by simpa [inv_smul_smul₀ hc] using (K₁ ⊔ K₂).smul_mem c⁻¹ hyK) hxnot
      have hgr := Submodule.finrank_sup_add_finrank_inf_eq (K₁ ⊔ K₂) (Submodule.span ℂ {x})
      have hxne : x ≠ 0 := fun h0 ↦ hxnot (h0 ▸ (K₁ ⊔ K₂).zero_mem)
      rw [hdisj, finrank_bot, add_zero, hKsup5, finrank_span_singleton hxne] at hgr
      exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi, Fintype.card_fin]; omega)
    have hran_leA : LinearMap.range ((-lam) • C₁ + (1 : ℂ) • C₂).mulVecLin ≤ A := by
      rintro _ ⟨v, rfl⟩
      have hv : v ∈ (K₁ ⊔ K₂ : Submodule ℂ (Fin 6 → ℂ)) ⊔ Submodule.span ℂ {x} :=
        hVsplit ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hv with ⟨u, huK, y, hy, rfl⟩
      rcases Submodule.mem_sup.mp huK with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      have h1 : ((-lam) • C₁ + (1 : ℂ) • C₂) *ᵥ u₁ = C₂ *ᵥ u₁ := by
        rw [add_mulVec, smul_mulVec, one_smul, show C₁ *ᵥ u₁ = 0 from hu₁, smul_zero, zero_add]
      have h2 : ((-lam) • C₁ + (1 : ℂ) • C₂) *ᵥ u₂ = (-lam) • (C₁ *ᵥ u₂) := by
        rw [add_mulVec, smul_mulVec, one_smul, show C₂ *ᵥ u₂ = 0 from hu₂, add_zero]
      have h3 : ((-lam) • C₁ + (1 : ℂ) • C₂) *ᵥ x = a := by
        rw [add_mulVec, smul_mulVec, one_smul]
        have hEq' : a + lam • (C₁ *ᵥ x) = C₂ *ᵥ x := hEq
        rw [← hEq']; module
      change ((-lam) • C₁ + (1 : ℂ) • C₂) *ᵥ (u₁ + u₂ + c • x) ∈ A
      rw [mulVec_add, mulVec_add, mulVec_smul, h1, h2, h3]
      exact A.add_mem (A.add_mem (hAB ▸ ⟨u₁, hu₁, rfl⟩) (A.smul_mem _ ⟨u₂, hu₂, rfl⟩))
        (A.smul_mem c haA)
    have hle2 : ((-lam) • C₁ + (1 : ℂ) • C₂).rank ≤ 2 := by
      rw [← Matrix.finrank_range_mulVecLin]
      exact (Submodule.finrank_mono hran_leA).trans_eq hA2
    have h3 := hcomb3 (-lam) 1 (Or.inr one_ne_zero); omega
  have hAsupB : A ⊔ B = LinearMap.range P'.mulVecLin := by
    have hlt : A < A ⊔ B := lt_of_le_of_ne le_sup_left fun hEq ↦
      hA_ne_B (Submodule.eq_of_le_of_finrank_eq (hEq ▸ le_sup_right) (by omega)).symm
    have hgt2 := Submodule.finrank_lt_finrank_of_lt hlt
    have hle3 : Module.finrank ℂ (A ⊔ B : Submodule ℂ (Fin 6 → ℂ)) ≤ P'.rank := by
      rw [← Matrix.finrank_range_mulVecLin P']
      exact Submodule.finrank_mono (sup_le hA_le hB_le)
    exact Submodule.eq_of_le_of_finrank_eq (sup_le hA_le hB_le) (by
      rw [Matrix.finrank_range_mulVecLin]
      omega)
  have hAinfB1 : Module.finrank ℂ (A ⊓ B : Submodule ℂ (Fin 6 → ℂ)) = 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq A B
    rw [hAsupB, Matrix.finrank_range_mulVecLin] at h
    omega
  have hC₁x_notA : C₁ *ᵥ x ∉ A := fun ⟨k₂, hk₂, hEq⟩ ↦ hxnot <| by
    have hk₁ : x - k₂ ∈ K₁ := by
      change C₁ *ᵥ (x - k₂) = 0; rw [mulVec_sub, show C₁ *ᵥ k₂ = C₁ *ᵥ x from hEq, sub_self]
    rw [show x = (x - k₂) + k₂ by abel]; exact Submodule.add_mem_sup hk₁ hk₂
  have hC₂x_notB : C₂ *ᵥ x ∉ B := fun ⟨k₁, hk₁, hEq⟩ ↦ hxnot <| by
    have hk₂ : x - k₁ ∈ K₂ := by
      change C₂ *ᵥ (x - k₁) = 0; rw [mulVec_sub, show C₂ *ᵥ k₁ = C₂ *ᵥ x from hEq, sub_self]
    rw [show x = k₁ + (x - k₁) by abel]; exact Submodule.add_mem_sup hk₁ hk₂
  have hC₁x_mem : C₁ *ᵥ x ∈ A ⊔ B := hAsupB.symm ▸ (hranC₁ ▸ ⟨x, rfl⟩)
  obtain ⟨a₁, ha₁A, w₂, hw₂B, hC₁x_eq⟩ := Submodule.mem_sup.mp hC₁x_mem
  obtain ⟨k₂, hk₂, hk₂_eq⟩ := ha₁A
  have hw₂_notA : w₂ ∉ A := fun h ↦ hC₁x_notA (hC₁x_eq ▸ A.add_mem ⟨k₂, hk₂, hk₂_eq⟩ h)
  set x' : Fin 6 → ℂ := x - k₂
  have hC₁x' : C₁ *ᵥ x' = w₂ := by
    rw [mulVec_sub, show C₁ *ᵥ k₂ = a₁ from hk₂_eq, ← hC₁x_eq]; abel
  have hC₂x' : C₂ *ᵥ x' = C₂ *ᵥ x := by
    rw [mulVec_sub, show C₂ *ᵥ k₂ = 0 from hk₂, sub_zero]
  have hC₂x'_mem : C₂ *ᵥ x' ∈ A ⊔ B := hAsupB.symm ▸ (hranC₂ ▸ ⟨x', rfl⟩)
  obtain ⟨w₁, hw₁A, b₂, hb₂B, hC₂x'_eq⟩ := Submodule.mem_sup.mp hC₂x'_mem
  obtain ⟨k₁, hk₁, hk₁_eq⟩ := hb₂B
  have hw₁_notB : w₁ ∉ B := fun h ↦ hC₂x_notB (hC₂x' ▸ hC₂x'_eq ▸ B.add_mem h ⟨k₁, hk₁, hk₁_eq⟩)
  set e₃ : Fin 6 → ℂ := x' - k₁
  have hC₁e₃ : C₁ *ᵥ e₃ = w₂ := by
    rw [mulVec_sub, hC₁x', show C₁ *ᵥ k₁ = 0 from hk₁, sub_zero]
  have hC₂e₃ : C₂ *ᵥ e₃ = w₁ := by
    rw [mulVec_sub, show C₂ *ᵥ k₁ = b₂ from hk₁_eq, ← hC₂x'_eq]; abel
  have hAinfB_ne : (A ⊓ B : Submodule ℂ (Fin 6 → ℂ)) ≠ ⊥ := fun h0 ↦ by
    rw [h0, finrank_bot] at hAinfB1; omega
  obtain ⟨w₀, hw₀AB, hw₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hAinfB_ne
  obtain ⟨e₀, he₀K₂, hC₁e₀⟩ := hw₀AB.1
  obtain ⟨e₁, he₁K₁, hC₂e₁⟩ := hw₀AB.2
  obtain ⟨e₂, he₂K₂, hC₁e₂⟩ := hw₁A
  obtain ⟨e₄, he₄K₁, hC₂e₄⟩ := hw₂B
  have hK₀_ne : K₀ ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hinter1; omega
  obtain ⟨e₅, he₅K₀, he₅ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK₀_ne
  let wVec : Fin 3 → (Fin 6 → ℂ) := ![w₀, w₁, w₂]
  have hw_li : ∀ c : Fin 3 → ℂ, (∑ a : Fin 3, c a • wVec a) = 0 → ∀ a, c a = 0 := fun c hc a ↦ by
    have hsum : c 0 • w₀ + c 1 • w₁ + c 2 • w₂ = 0 := by
      simpa [Fin.sum_univ_three, wVec, add_assoc] using hc
    have hc2 : c 2 = 0 := by
      by_contra hne
      have hw₂A : w₂ ∈ A := by
        have h1 : c 2 • w₂ = -(c 0 • w₀ + c 1 • w₁) := eq_neg_of_add_eq_zero_right hsum
        have hmem : c 2 • w₂ ∈ A := h1 ▸ A.neg_mem (A.add_mem (A.smul_mem _ hw₀AB.1)
          (A.smul_mem _ ⟨e₂, he₂K₂, hC₁e₂⟩))
        simpa [inv_smul_smul₀ hne] using A.smul_mem (c 2)⁻¹ hmem
      exact hw₂_notA hw₂A
    rw [hc2, zero_smul, add_zero] at hsum
    have hc1 : c 1 = 0 := by
      by_contra hne
      have hw₁B : w₁ ∈ B := by
        have h1 : c 1 • w₁ = -(c 0 • w₀) := eq_neg_of_add_eq_zero_right hsum
        have hmem : c 1 • w₁ ∈ B := h1 ▸ B.neg_mem (B.smul_mem _ hw₀AB.2)
        simpa [inv_smul_smul₀ hne] using B.smul_mem (c 1)⁻¹ hmem
      exact hw₁_notB hw₁B
    rw [hc1, zero_smul, add_zero] at hsum
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hw₀ne
    fin_cases a; exacts [hc0, hc1, hc2]
  refine ⟨e₀, e₁, e₂, e₃, e₄, e₅, w₀, w₁, w₂, Fintype.linearIndependent_iff.mpr hw_li,
    he₅ne, ⟨hC₁e₀, he₁K₁, hC₁e₂, hC₁e₃, he₄K₁, he₅K₀.1⟩,
    ⟨he₀K₂, hC₂e₁, he₂K₂, hC₂e₃, hC₂e₄, he₅K₀.2⟩⟩

/-- **Adapted Type II basis construction.** Given a rank-\(3\) idempotent \(Q' \in M_6(\mathbb{C})\)
and a Type II pair \(C_1, C_2 \in M_6(\mathbb{C})\) with \(Q' C_1 = Q' C_2 = 0\),
\(\dim_{\mathbb{C}}(\ker C_1 \cap \ker C_2) = 1\), and every nontrivial linear combination
\(\alpha C_1 + \beta C_2\) of rank \(3\), there exist invertible \(U_{\mathrm{out}},
S_{\mathrm{in}} \in M_6(\mathbb{C})\) placing \(C_1, C_2\) into the canonical Type II block form
\(U_{\mathrm{out}}^{-1} C_1 S_{\mathrm{in}} = \operatorname{embedTop36}(\mathrm{typeIIBase1})\)
and
\(U_{\mathrm{out}}^{-1} C_2 S_{\mathrm{in}} = \operatorname{embedTop36}(\mathrm{typeIIBase2})\)
while keeping the last three columns of \(U_{\mathrm{out}}\) inside \(\operatorname{ran}(Q')\). -/
theorem exists_typeII_adapted_basis {Q' C₁ C₂ : Mat6}
    (hQ'idem : Q' * Q' = Q') (hQ'3 : Q'.rank = 3)
    (hQ'C₁ : Q' * C₁ = 0) (hQ'C₂ : Q' * C₂ = 0)
    (hcomb3 : ∀ α β : ℂ, α ≠ 0 ∨ β ≠ 0 → (α • C₁ + β • C₂).rank = 3)
    (hinter1 : Module.finrank ℂ (LinearMap.ker C₁.mulVecLin ⊓ LinearMap.ker C₂.mulVecLin :
      Submodule ℂ (Fin 6 → ℂ)) = 1) :
    ∃ Uout Sin : Mat6, IsUnit Uout ∧ IsUnit Sin ∧
      Uout⁻¹ * C₁ * Sin = embedTop36 typeIIBase1 ∧
      Uout⁻¹ * C₂ * Sin = embedTop36 typeIIBase2 ∧
      (∀ a : Fin 3, Q' *ᵥ Uout.col ⟨a.val + 3, by omega⟩ = Uout.col ⟨a.val + 3, by omega⟩) := by
  obtain ⟨e₀, e₁, e₂, e₃, e₄, e₅, w₀, w₁, w₂, hli, he₅ne,
      ⟨hC₁e₀, he₁K₁, hC₁e₂, hC₁e₃, he₄K₁, he₅K₁⟩,
      ⟨he₀K₂, hC₂e₁, he₂K₂, hC₂e₃, hC₂e₄, he₅K₂⟩⟩ :=
    exists_typeII_columns hQ'idem hQ'3 hQ'C₁ hQ'C₂ hcomb3 hinter1
  let bQ' : Module.Basis (Fin 3) ℂ (LinearMap.range Q'.mulVecLin) :=
    Module.finBasisOfFinrankEq ℂ _ ((Matrix.finrank_range_mulVecLin Q').trans hQ'3)
  let z : Fin 3 → (Fin 6 → ℂ) := fun a ↦ (bQ' a).val
  let wVec : Fin 3 → (Fin 6 → ℂ) := ![w₀, w₁, w₂]
  let eVec : Fin 6 → (Fin 6 → ℂ) := ![e₀, e₁, e₂, e₃, e₄, e₅]
  have hz_fix : ∀ a, Q' *ᵥ z a = z a := fun a ↦ by
    obtain ⟨v, hv⟩ := (bQ' a).property
    change Q' *ᵥ (bQ' a).val = (bQ' a).val; rw [← hv, mulVecLin_apply, mulVec_mulVec, hQ'idem]
  have hw_kill : ∀ a : Fin 3, Q' *ᵥ wVec a = 0 := fun a ↦ by
    fin_cases a
    · change Q' *ᵥ w₀ = 0; rw [← show C₁ *ᵥ e₀ = w₀ from hC₁e₀, mulVec_mulVec, hQ'C₁, zero_mulVec]
    · change Q' *ᵥ w₁ = 0; rw [← show C₁ *ᵥ e₂ = w₁ from hC₁e₂, mulVec_mulVec, hQ'C₁, zero_mulVec]
    · change Q' *ᵥ w₂ = 0; rw [← show C₂ *ᵥ e₄ = w₂ from hC₂e₄, mulVec_mulVec, hQ'C₂, zero_mulVec]
  have hw_li := Fintype.linearIndependent_iff.mp hli
  have hz_li : ∀ c : Fin 3 → ℂ, (∑ a : Fin 3, c a • z a) = 0 → ∀ a, c a = 0 := fun c hc ↦ by
    have hc' : (∑ a : Fin 3, c a • bQ' a : LinearMap.range Q'.mulVecLin) = 0 :=
      Subtype.ext (by simpa [z, Submodule.coe_sum, Submodule.coe_smul_of_tower] using hc)
    exact Fintype.linearIndependent_iff.mp bQ'.linearIndependent c hc'
  let Sin : Mat6 := fun i j ↦ eVec j i
  let Uout : Mat6 := fun i j ↦
    if hj : j.val < 3 then wVec ⟨j.val, hj⟩ i else z ⟨j.val - 3, by omega⟩ i
  have hSunit : IsUnit Sin := isUnit_of_forall_mulVec_eq_zero fun v hv ↦ by
    have hsum : v 0 • e₀ + v 1 • e₁ + v 2 • e₂ + v 3 • e₃ + v 4 • e₄ + v 5 • e₅ = 0 := by
      ext i; have hi := congrFun hv i
      simp only [Sin, mulVec, dotProduct, Fin.sum_univ_six, eVec, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hi ⊢
      linear_combination hi
    have hC₁v : v 0 • w₀ + v 2 • w₁ + v 3 • w₂ = 0 := by
      have h := congrArg (C₁ *ᵥ ·) hsum
      simp only [mulVec_add, mulVec_smul, mulVec_zero, show C₁ *ᵥ e₀ = w₀ from hC₁e₀,
        show C₁ *ᵥ e₁ = 0 from he₁K₁, show C₁ *ᵥ e₂ = w₁ from hC₁e₂, hC₁e₃,
        show C₁ *ᵥ e₄ = 0 from he₄K₁, show C₁ *ᵥ e₅ = 0 from he₅K₁, smul_zero, add_zero] at h
      exact h
    have hC₂v : v 1 • w₀ + v 3 • w₁ + v 4 • w₂ = 0 := by
      have h := congrArg (C₂ *ᵥ ·) hsum
      simp only [mulVec_add, mulVec_smul, mulVec_zero, show C₂ *ᵥ e₀ = 0 from he₀K₂,
        show C₂ *ᵥ e₁ = w₀ from hC₂e₁, show C₂ *ᵥ e₂ = 0 from he₂K₂, hC₂e₃,
        show C₂ *ᵥ e₄ = w₂ from hC₂e₄, show C₂ *ᵥ e₅ = 0 from he₅K₂, smul_zero, zero_add,
        add_zero] at h
      exact h
    have hc1 := hw_li ![v 0, v 2, v 3] (by simpa [Fin.sum_univ_three, wVec, add_assoc] using hC₁v)
    have hc2 := hw_li ![v 1, v 3, v 4] (by simpa [Fin.sum_univ_three, wVec, add_assoc] using hC₂v)
    have hv0 : v 0 = 0 := hc1 0
    have hv1 : v 1 = 0 := hc2 0
    have hv2 : v 2 = 0 := hc1 1
    have hv3 : v 3 = 0 := hc1 2
    have hv4 : v 4 = 0 := hc2 2
    have hv5 : v 5 = 0 := by
      rw [hv0, hv1, hv2, hv3, hv4] at hsum
      simp only [zero_smul, zero_add] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right he₅ne
    ext j; fin_cases j; exacts [hv0, hv1, hv2, hv3, hv4, hv5]
  have hUunit : IsUnit Uout := isUnit_of_forall_mulVec_eq_zero fun v hv ↦ by
    have hUvec : Uout *ᵥ v = (∑ a : Fin 3, v ⟨a.val, by omega⟩ • wVec a) +
        (∑ a : Fin 3, v ⟨a.val + 3, by omega⟩ • z a) := by
      ext i; simp only [Uout, mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_three,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]; norm_num; ring
    rw [hUvec] at hv
    set y₁ := ∑ a : Fin 3, v ⟨a.val, by omega⟩ • wVec a
    set y₂ := ∑ a : Fin 3, v ⟨a.val + 3, by omega⟩ • z a
    have hy₂0 : y₂ = 0 := by
      have h0 : Q' *ᵥ (y₁ + y₂) = 0 := by rw [hv, mulVec_zero]
      rw [mulVec_add, mulVec_sum, mulVec_sum] at h0
      have h1 : ∑ a : Fin 3, Q' *ᵥ (v ⟨a.val, by omega⟩ • wVec a) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by rw [mulVec_smul, hw_kill a, smul_zero]
      have h2 : ∑ a : Fin 3, Q' *ᵥ (v ⟨a.val + 3, by omega⟩ • z a) = y₂ :=
        Finset.sum_congr rfl fun a _ ↦ by rw [mulVec_smul, hz_fix a]
      rw [h1, h2, zero_add] at h0; exact h0
    have hy₁0 : y₁ = 0 := by rw [hy₂0, add_zero] at hv; exact hv
    have hc1 := hw_li (fun a ↦ v ⟨a.val, by omega⟩) hy₁0
    have hc2 := hz_li (fun a ↦ v ⟨a.val + 3, by omega⟩) hy₂0
    ext j; by_cases hj : j.val < 3
    · exact hc1 ⟨j.val, hj⟩
    · have hj' : j = ⟨(j.val - 3) + 3, by omega⟩ := Fin.ext (show j.val = (j.val - 3) + 3 by omega)
      rw [hj']; exact hc2 ⟨j.val - 3, by omega⟩
  have hUdet : IsUnit Uout.det := (Matrix.isUnit_iff_isUnit_det Uout).mp hUunit
  have hC₁_eq : C₁ * Sin = Uout * embedTop36 typeIIBase1 := Matrix.ext fun i j ↦ by
    have hL : (C₁ * Sin) i j = (C₁ *ᵥ eVec j) i := by rw [Matrix.mul_apply]; rfl
    rw [hL, Matrix.mul_apply, Fin.sum_univ_six]
    fin_cases j <;>
      simp [eVec, embedTop36, typeIIBase1, Uout, wVec, show C₁ *ᵥ e₀ = w₀ from hC₁e₀,
        show C₁ *ᵥ e₁ = 0 from he₁K₁, show C₁ *ᵥ e₂ = w₁ from hC₁e₂, hC₁e₃,
        show C₁ *ᵥ e₄ = 0 from he₄K₁, show C₁ *ᵥ e₅ = 0 from he₅K₁]
  have hC₂_eq : C₂ * Sin = Uout * embedTop36 typeIIBase2 := Matrix.ext fun i j ↦ by
    have hL : (C₂ * Sin) i j = (C₂ *ᵥ eVec j) i := by rw [Matrix.mul_apply]; rfl
    rw [hL, Matrix.mul_apply, Fin.sum_univ_six]
    fin_cases j <;>
      simp [eVec, embedTop36, typeIIBase2, Uout, wVec, show C₂ *ᵥ e₀ = 0 from he₀K₂,
        show C₂ *ᵥ e₁ = w₀ from hC₂e₁, show C₂ *ᵥ e₂ = 0 from he₂K₂, hC₂e₃,
        show C₂ *ᵥ e₄ = w₂ from hC₂e₄, show C₂ *ᵥ e₅ = 0 from he₅K₂]
  refine ⟨Uout, Sin, hUunit, hSunit, ?_, ?_, fun a ↦ ?_⟩
  · rw [Matrix.mul_assoc, hC₁_eq, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Uout hUdet,
      Matrix.one_mul]
  · rw [Matrix.mul_assoc, hC₂_eq, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Uout hUdet,
      Matrix.one_mul]
  · have hcol : Uout.col ⟨a.val + 3, by omega⟩ = z a := by
      ext k; rw [Matrix.col_apply]
      simp only [Uout, show ¬ (a.val + 3 < 3) by omega, ↓reduceDIte]
      have ha : (⟨a.val + 3 - 3, by omega⟩ : Fin 3) = a :=
        Fin.ext (show a.val + 3 - 3 = a.val by omega)
      rw [ha]
    rw [hcol]; exact hz_fix a

end Kraus

end
