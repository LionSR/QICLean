/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import QICLean.Init.EmptyIndex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import QICLean.Kraus.Wielandt.ConfusabilityGramReflection

/-!
# Non-scalar \(3\)-dimensional Gram-span rigidity in \(M_3(\mathbb{C})\)

This file defines the real Hermitian slice of a complex subspace of \(M_3(\mathbb{C})\) and proves
the non-scalar branch of the \(3\)-dimensional Gram-span common-eigenvector theorem:

1. **Real Hermitian slice:** for any self-adjoint complex subspace
   \(T \subseteq M_3(\mathbb{C})\), the real subspace
   `hermitianSlice T = {X ∈ T | Xᴴ = X}` satisfies
   \(\dim_{\mathbb{R}} \operatorname{hermitianSlice}(T) = \dim_{\mathbb{C}} T\).
2. **Non-scalar \(3\)-dimensional Gram-span common-eigenvector theorem:** if a self-adjoint
   subspace \(T \subseteq M_3(\mathbb{C})\) of dimension at most \(3\) contains
   \(I_3, P^2, U, P V, U^\dagger U + V^\dagger V\) for a non-scalar positive diagonal matrix
   \(P = \operatorname{diag}(p_0, p_1, p_2)\), then \(U\) and \(P^{-1} V\) share a common
   eigenvector in \(\mathbb{C}^3\).

**Scope restriction (general dimension \(D \ge 6\)):** supplies the non-scalar \(M_3(\mathbb{C})\)
common-eigenvector theorem consumed by `ConfusabilityGramCompression.lean` for the
\(D = 6, r \ge 12\) collapse; see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.hermitianSlice`
* `Kraus.finrank_hermitianSlice`
* `Kraus.exists_common_eigenvector_of_nonscalar_gramSpan_le_three`

## References

* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

@[expose] public section

noncomputable section

open scoped Matrix
open Matrix

namespace Kraus

local notation "Mat3" => Matrix (Fin 3) (Fin 3) ℂ

/-! ### Self-adjoint real slice -/

/-- The product of a complex conjugate with itself equals the squared modulus. -/
lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The real subspace of Hermitian matrices lying inside a complex subspace
\(T \subseteq M_D(\mathbb{C})\). -/
def hermitianSlice {D : ℕ} (T : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)) :
    Submodule ℝ (Matrix (Fin D) (Fin D) ℂ) where
  carrier := {X | X ∈ T ∧ Xᴴ = X}
  zero_mem' := ⟨T.zero_mem, conjTranspose_zero⟩
  add_mem' h1 h2 := ⟨T.add_mem h1.1 h2.1, by rw [conjTranspose_add, h1.2, h2.2]⟩
  smul_mem' r _ h := ⟨T.smul_mem (r : ℂ) h.1, by
    change ((r : ℂ) • _)ᴴ = (r : ℂ) • _
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, h.2]⟩

/-- Every element of a self-adjoint complex subspace \(T \subseteq M_D(\mathbb{C})\) decomposes
into its real and imaginary Hermitian parts inside `hermitianSlice T`. -/
lemma hermitianSlice_decomp {D : ℕ} {T : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hTadj : ∀ X ∈ T, Xᴴ ∈ T) (X : Matrix (Fin D) (Fin D) ℂ) (hX : X ∈ T) :
    (2⁻¹ : ℂ) • (X + Xᴴ) ∈ hermitianSlice T ∧
    (-(2⁻¹ * Complex.I)) • (X - Xᴴ) ∈ hermitianSlice T ∧
    X = (2⁻¹ : ℂ) • (X + Xᴴ) + Complex.I • ((-(2⁻¹ * Complex.I)) • (X - Xᴴ)) := by
  refine ⟨⟨T.smul_mem _ (T.add_mem hX (hTadj X hX)), by
      simp [conjTranspose_smul, conjTranspose_add, add_comm]⟩,
    ⟨T.smul_mem _ (T.sub_mem hX (hTadj X hX)), by
      simp [conjTranspose_smul, conjTranspose_sub, Complex.conj_I, ← smul_neg]⟩, ?_⟩
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination -((Xᴴ i j - X i j) / 2) * Complex.I_sq

/-- For any self-adjoint complex subspace \(T \subseteq M_D(\mathbb{C})\), the real dimension of
its Hermitian slice equals the complex dimension of \(T\). -/
theorem finrank_hermitianSlice {D : ℕ} (T : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ))
    (hTadj : ∀ X ∈ T, Xᴴ ∈ T) :
    Module.finrank ℝ (hermitianSlice T) = Module.finrank ℂ T := by
  set TH := hermitianSlice T
  let e : (TH × TH) ≃ₗ[ℝ] T :=
    { toFun := fun p ↦ ⟨p.1.val + Complex.I • p.2.val,
        T.add_mem p.1.prop.1 (T.smul_mem _ p.2.prop.1)⟩
      invFun := fun Z ↦
        (⟨_, (hermitianSlice_decomp hTadj Z.val Z.property).1⟩,
          ⟨_, (hermitianSlice_decomp hTadj Z.val Z.property).2.1⟩)
      map_add' := fun _ _ ↦ Subtype.ext (by simp [smul_add]; abel)
      map_smul' := fun r p ↦ Subtype.ext (by
        change (r : ℂ) • p.1.val + Complex.I • ((r : ℂ) • p.2.val) =
          (r : ℂ) • (p.1.val + Complex.I • p.2.val)
        rw [smul_add, smul_comm])
      left_inv := fun ⟨⟨A, _, hAh⟩, ⟨B, _, hBh⟩⟩ ↦ by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> ext i j
        · simp [hAh, hBh, conjTranspose_add, conjTranspose_smul, Complex.conj_I]; ring
        · simp only [conjTranspose_add, conjTranspose_smul, hAh, hBh, Complex.star_def,
            Complex.conj_I, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
          linear_combination -B i j * Complex.I_sq
      right_inv := fun ⟨Z, hZ⟩ ↦ Subtype.ext (hermitianSlice_decomp hTadj Z hZ).2.2.symm }
  have h1 : Module.finrank ℝ (TH × TH) = Module.finrank ℝ TH + Module.finrank ℝ TH :=
    Module.finrank_prod
  have h2 := Module.finrank_mul_finrank ℝ ℂ T; have h3 := e.finrank_eq
  rw [Complex.finrank_real_complex] at h2; omega

/-! ### Non-scalar \(3\)-dimensional Gram-span common-eigenvector theorem -/

private lemma nonscalar_span_hermitian_gd {T : Submodule ℂ Mat3} (hT3 : Module.finrank ℂ T ≤ 3)
    (hTadj : ∀ X ∈ T, Xᴴ ∈ T) {p : Fin 3 → ℝ} (hp : ∀ j, 0 < p j)
    (hPnon : ∃ i j : Fin 3, p i ≠ p j)
    (hI : (1 : Mat3) ∈ T) (hP2 : diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)) ∈ T) :
    ∃ H : Mat3, Hᴴ = H ∧
      (∀ X ∈ hermitianSlice T, ∃ r₀ r₁ r₂ : ℝ,
        X = (r₀ : ℂ) • (1 : Mat3) + (r₁ : ℂ) • diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)) +
          (r₂ : ℂ) • H) ∧
      (∀ X ∈ T, ∃ c₀ c₁ c₂ : ℂ,
        X = c₀ • (1 : Mat3) + c₁ • diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)) + c₂ • H) := by
  let P2 : Mat3 := diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)
  set TH := hermitianSlice T
  have hTH_le3 : Module.finrank ℝ TH ≤ 3 := by
    rw [finrank_hermitianSlice T hTadj]; exact hT3
  have hI_TH : (1 : Mat3) ∈ TH := ⟨hI, conjTranspose_one⟩
  have hP2_TH : P2 ∈ TH := ⟨hP2, diagonal_conjTranspose_ofReal (fun j ↦ p j ^ 2)⟩
  have hli : LinearIndependent ℝ ![((⟨1, hI_TH⟩ : TH)), (⟨P2, hP2_TH⟩ : TH)] := by
    rw [Fintype.linearIndependent_iff]; intro c hc t
    have hval : (c 0 : ℂ) • (1 : Mat3) + (c 1 : ℂ) • P2 = 0 := by
      simpa [Fin.sum_univ_two] using congrArg Subtype.val hc
    obtain ⟨i, j, hij⟩ := hPnon
    have hdiag : ∀ a : Fin 3, c 0 + c 1 * p a ^ 2 = 0 := fun a ↦ by
      have ha := congrFun (congrFun hval a) a
      simp only [Matrix.add_apply, Matrix.smul_apply, one_apply_eq, diagonal_apply_eq,
        Matrix.zero_apply, smul_eq_mul, mul_one, P2] at ha
      exact_mod_cast ha
    have hc1 : c 1 = 0 := (mul_eq_zero.mp (by linear_combination hdiag i - hdiag j :
      c 1 * (p i ^ 2 - p j ^ 2) = 0)).resolve_right
        (sub_ne_zero.mpr (fun h ↦ hij (by nlinarith only [h, hp i, hp j])))
    have hc0 : c 0 = 0 := by have hi := hdiag i; rw [hc1] at hi; linarith
    fin_cases t; exacts [hc0, hc1]
  let S2 : Submodule ℝ TH := Submodule.span ℝ {⟨1, hI_TH⟩, ⟨P2, hP2_TH⟩}
  have hS2_dim : Module.finrank ℝ S2 = 2 := by
    change Module.finrank ℝ (Submodule.span ℝ ({⟨1, hI_TH⟩, ⟨P2, hP2_TH⟩} : Set TH)) = 2
    rw [show ({(⟨1, hI_TH⟩ : TH), ⟨P2, hP2_TH⟩} : Set TH) =
        Set.range ![((⟨1, hI_TH⟩ : TH)), ⟨P2, hP2_TH⟩] by ext x; simp [or_comm],
      finrank_span_eq_card hli, Fintype.card_fin]
  obtain ⟨H_sub, hH_gen⟩ : ∃ H : TH, ∀ X : TH,
      ∃ r₀ r₁ r₂ : ℝ, X.val = (r₀ : ℂ) • (1 : Mat3) + (r₁ : ℂ) • P2 + (r₂ : ℂ) • H.val := by
    by_cases htop : S2 = ⊤
    · refine ⟨0, fun X ↦ ?_⟩
      obtain ⟨r₀, r₁, hr⟩ := Submodule.mem_span_pair.mp (htop.symm ▸ Submodule.mem_top : X ∈ S2)
      exact ⟨r₀, r₁, 0, by simpa using (congrArg Subtype.val hr).symm⟩
    · obtain ⟨H, hHnot⟩ : ∃ H : TH, H ∉ S2 := by
        by_contra hall; push Not at hall; exact htop (eq_top_iff.mpr fun x _ ↦ hall x)
      let S3 : Submodule ℝ TH := S2 ⊔ Submodule.span ℝ {H}
      have hS3_top : S3 = ⊤ := by
        have hlt : S2 < S3 := lt_of_le_of_ne le_sup_left
          (fun h ↦ hHnot (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self H)))
        have hdim_lt := Submodule.finrank_lt_finrank_of_lt hlt
        exact Submodule.eq_top_of_finrank_eq (by have := Submodule.finrank_le S3; omega)
      refine ⟨H, fun X ↦ ?_⟩
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hS3_top.symm ▸ Submodule.mem_top : X ∈ S3)
      obtain ⟨r₀, r₁, hr⟩ := Submodule.mem_span_pair.mp hy
      obtain ⟨r₂, hz⟩ := Submodule.mem_span_singleton.mp hz
      refine ⟨r₀, r₁, r₂, ?_⟩
      have hval := congrArg Subtype.val (hr.symm ▸ hz.symm ▸ hyz)
      ext i j; simpa [Complex.real_smul] using congrFun (congrFun hval.symm i) j
  refine ⟨H_sub.val, H_sub.property.2, fun X hX ↦ hH_gen ⟨X, hX⟩, fun X hX ↦ ?_⟩
  obtain ⟨hA, hB, hXeq⟩ := hermitianSlice_decomp hTadj X hX
  obtain ⟨a₀, a₁, a₂, hAe⟩ := hH_gen ⟨_, hA⟩
  obtain ⟨b₀, b₁, b₂, hBe⟩ := hH_gen ⟨_, hB⟩
  dsimp only at hAe hBe
  refine ⟨a₀ + Complex.I * b₀, a₁ + Complex.I * b₁, a₂ + Complex.I * b₂, ?_⟩
  rw [hXeq, hAe, hBe]; ext i j; simp [P2]; ring

private lemma nonscalar_reflection_contra_gd {H : Mat3} {p : Fin 3 → ℝ} (hp : ∀ j, 0 < p j)
    {u₁ u₂ v₀ v₂ : ℂ} {r₀ r₁ r₂ : ℝ} (hu2 : u₂ ≠ 0) (hv2 : v₂ ≠ 0)
    (hu12_im : (u₁ * star u₂).im = 0) (hv02_im : (v₀ * star v₂).im = 0)
    {ρ ε : ℝ} {w : Fin 3 → ℂ} (hε : ε = 1 ∨ ε = -1)
    (hd_pos : ∀ j, 0 < ‖u₂‖ ^ 2 + ‖v₂‖ ^ 2 * (p j ^ 2)⁻¹)
    (hcA : ‖u₂‖ ^ 2 * r₁ - ‖v₂‖ ^ 2 * ‖u₁‖ ^ 2 - r₂ * (u₁ * star u₂).re = 0)
    (hcB : ‖u₂‖ ^ 2 * r₀ + ‖v₂‖ ^ 2 * r₁ + 2 * (u₁ * star u₂).re * (v₀ * star v₂).re +
      r₂ ^ 2 / 4 - ρ ^ 2 = 0)
    (hcC : ‖v₂‖ ^ 2 * r₀ - ‖u₂‖ ^ 2 * ‖v₀‖ ^ 2 - r₂ * (v₀ * star v₂).re = 0)
    (hw_norm : dotProduct (star w)
      (diagonal (fun j ↦ ((‖u₂‖ ^ 2 + ‖v₂‖ ^ 2 * (p j ^ 2)⁻¹ : ℝ) : ℂ)) *ᵥ w) = 1)
    (hKform : H + diagonal (fun j ↦
        (u₁ * star u₂ * ((p j ^ 2 : ℝ) : ℂ) + v₀ * star v₂ * (((p j ^ 2)⁻¹ : ℝ) : ℂ) -
          ((r₂ / 2 : ℝ) : ℂ)) / ((‖u₂‖ ^ 2 + ‖v₂‖ ^ 2 * (p j ^ 2)⁻¹ : ℝ) : ℂ)) =
      ((-(ε * ρ) : ℝ) : ℂ) •
        diagonal (fun j ↦ (((‖u₂‖ ^ 2 + ‖v₂‖ ^ 2 * (p j ^ 2)⁻¹)⁻¹ : ℝ) : ℂ)) +
      ((2 * ε * ρ : ℝ) : ℂ) • vecMulVec w (star w)) :
    ∃ x : Fin 3 → ℂ, x ≠ 0 ∧
      (∃ μ : ℂ, (u₁ • diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)) + u₂ • H) *ᵥ x = μ • x) ∧
      (∃ ν : ℂ, (diagonal (fun j ↦ (((p j ^ 2)⁻¹ : ℝ) : ℂ)) *
        (v₀ • (1 : Mat3) + v₂ • H)) *ᵥ x = ν • x) := by
  set t : Fin 3 → ℝ := fun j ↦ p j ^ 2
  set s₁ : ℝ := ‖u₂‖ ^ 2; set s₂ : ℝ := ‖v₂‖ ^ 2
  set d : Fin 3 → ℝ := fun j ↦ s₁ + s₂ * (t j)⁻¹
  set P2 : Mat3 := diagonal fun j ↦ (t j : ℂ)
  set Pinv2 : Mat3 := diagonal fun j ↦ (((t j)⁻¹ : ℝ) : ℂ)
  have hs1 : 0 < s₁ := sq_pos_of_pos (norm_pos_iff.mpr hu2)
  have hs2 : 0 < s₂ := sq_pos_of_pos (norm_pos_iff.mpr hv2)
  set a₁ : ℝ := (u₁ * star u₂).re; set b₀ : ℝ := (v₀ * star v₂).re
  let α : ℝ := a₁ / s₁; let β : ℝ := b₀ / s₂
  have hratio : ∀ (x y : ℂ), y ≠ 0 → (x * star y).im = 0 →
      x = (((x * star y).re / ‖y‖ ^ 2 : ℝ) : ℂ) * y := fun x y hy him ↦ by
    have hre : x * star y = ((x * star y).re : ℂ) :=
      Complex.ext rfl (by rw [him, Complex.ofReal_im])
    have hmul : (x * star y) * y = x * ((‖y‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_assoc, star_mul_self_eq_norm_sq]
    have hne : ((‖y‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr hy)).ne'
    rw [hre] at hmul; simp only [Complex.ofReal_div]; field_simp [hne]; linear_combination -hmul
  have hu1_eq : u₁ = (α : ℂ) * u₂ := hratio u₁ u₂ hu2 hu12_im
  have hv0_eq : v₀ = (β : ℂ) * v₂ := hratio v₀ v₂ hv2 hv02_im
  have ha1_eq : a₁ = α * s₁ := (div_mul_cancel₀ a₁ hs1.ne').symm
  have hb0_eq : b₀ = β * s₂ := (div_mul_cancel₀ b₀ hs2.ne').symm
  have hu1_norm : ‖u₁‖ ^ 2 = α ^ 2 * s₁ := by
    rw [hu1_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hv0_norm : ‖v₀‖ ^ 2 = β ^ 2 * s₂ := by
    rw [hv0_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hr1 : r₁ = α ^ 2 * s₂ + α * r₂ := by
    have : s₁ * (r₁ - α ^ 2 * s₂ - α * r₂) = 0 := by rw [hu1_norm, ha1_eq] at hcA; linarith
    linarith [(mul_eq_zero.mp this).resolve_left hs1.ne']
  have hr0 : r₀ = β ^ 2 * s₁ + β * r₂ := by
    have : s₂ * (r₀ - β ^ 2 * s₁ - β * r₂) = 0 := by rw [hv0_norm, hb0_eq] at hcC; linarith
    linarith [(mul_eq_zero.mp this).resolve_left hs2.ne']
  let τ : ℝ := β * s₁ + α * s₂ + r₂ / 2
  have hερ : ε * ρ = τ ∨ ε * ρ = -τ := by
    have hρ_sq_τ : ρ ^ 2 = τ ^ 2 := by
      rw [hr0, hr1, ha1_eq, hb0_eq] at hcB; simp only [τ]; linarith
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rcases hε with rfl | rfl <;> simpa using hρ_sq_τ)
  have hPinv2P2 : Pinv2 * P2 = (1 : Mat3) :=
    diagonal_inv_mul_ofReal (fun j ↦ (sq_pos_of_pos (hp j)).ne')
  have hH_base : H = ((-(ε * ρ) : ℝ) : ℂ) • diagonal (fun j ↦ (((d j)⁻¹ : ℝ) : ℂ)) -
      diagonal (fun j ↦ (((α * s₁ * t j + β * s₂ * (t j)⁻¹ - r₂ / 2) / d j : ℝ) : ℂ)) +
      ((2 * (ε * ρ) : ℝ) : ℂ) • vecMulVec w (star w) := by
    have hdiag : diagonal (fun j ↦ (u₁ * star u₂ * (t j : ℂ) +
        v₀ * star v₂ * (((t j)⁻¹ : ℝ) : ℂ) - ((r₂ / 2 : ℝ) : ℂ)) / (d j : ℂ)) =
        diagonal (fun j ↦ (((α * s₁ * t j + β * s₂ * (t j)⁻¹ - r₂ / 2) / d j : ℝ) : ℂ)) := by
      congr 1; funext j
      rw [show u₁ * star u₂ = ((α * s₁ : ℝ) : ℂ) by
            rw [← ha1_eq]; exact Complex.ext rfl (by rw [hu12_im, Complex.ofReal_im]),
          show v₀ * star v₂ = ((β * s₂ : ℝ) : ℂ) by
            rw [← hb0_eq]; exact Complex.ext rfl (by rw [hv02_im, Complex.ofReal_im])]
      push_cast; rfl
    have h1 := eq_sub_of_add_eq hKform; rw [hdiag] at h1; rw [h1, mul_assoc 2 ε ρ]; abel
  have hC_diag : ∀ i : Fin 3, -((τ : ℂ) * (((d i)⁻¹ : ℝ) : ℂ)) -
      (((α * s₁ * t i + β * s₂ * (t i)⁻¹ - r₂ / 2) / d i : ℝ) : ℂ) +
      (α : ℂ) * (t i : ℂ) = -(β : ℂ) := fun i ↦ by
    have hR : -(τ * (d i)⁻¹) - (α * s₁ * t i + β * s₂ * (t i)⁻¹ - r₂ / 2) / d i + α * t i = -β := by
      have hdi : d i ≠ 0 := (hd_pos i).ne'
      have hpi : p i ≠ 0 := (hp i).ne'
      simp only [τ, d, t]; field_simp [hdi, hpi]; ring
    exact_mod_cast hR
  have hfinish : ∀ (M : Mat3) (x : Fin 3 → ℂ), x ≠ 0 → M *ᵥ x = 0 →
      H + (α : ℂ) • P2 = (-(β : ℂ)) • (1 : Mat3) + ((2 * τ : ℝ) : ℂ) • M →
      ∃ x : Fin 3 → ℂ, x ≠ 0 ∧ (∃ μ : ℂ, (u₁ • P2 + u₂ • H) *ᵥ x = μ • x) ∧
        (∃ ν : ℂ, (Pinv2 * (v₀ • (1 : Mat3) + v₂ • H)) *ᵥ x = ν • x) :=
    fun M x hxne hMx hH_alpha ↦ by
      have hH_beta : H + (β : ℂ) • (1 : Mat3) = (-(α : ℂ)) • P2 + ((2 * τ : ℝ) : ℂ) • M := by
        have h1 := congrArg (fun N : Mat3 ↦ N + (β : ℂ) • (1 : Mat3) - (α : ℂ) • P2) hH_alpha
        calc H + (β : ℂ) • (1 : Mat3)
            = (H + (α : ℂ) • P2) + (β : ℂ) • (1 : Mat3) - (α : ℂ) • P2 := by abel
          _ = ((-(β : ℂ)) • (1 : Mat3) + ((2 * τ : ℝ) : ℂ) • M) +
                (β : ℂ) • (1 : Mat3) - (α : ℂ) • P2 := h1
          _ = (-(α : ℂ)) • P2 + ((2 * τ : ℝ) : ℂ) • M := by simp only [neg_smul]; abel
      exact ⟨x, hxne,
        ⟨-(u₂ * (β : ℂ)), by
          rw [show u₁ • P2 + u₂ • H = u₂ • (H + (α : ℂ) • P2) by
                rw [hu1_eq, mul_comm, smul_add, smul_smul]; abel,
            hH_alpha, smul_mulVec, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec,
            hMx, smul_zero, add_zero, smul_smul]; simp⟩,
        ⟨-(v₂ * (α : ℂ)), by
          rw [show Pinv2 * (v₀ • (1 : Mat3) + v₂ • H) = v₂ • (Pinv2 * (H + (β : ℂ) • (1 : Mat3))) by
                rw [hv0_eq, mul_comm, mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_add,
                  Matrix.mul_smul, smul_add, smul_smul]; abel,
            hH_beta, smul_mulVec, ← mulVec_mulVec, add_mulVec, smul_mulVec, smul_mulVec,
            hMx, smul_zero, add_zero, mulVec_smul, mulVec_mulVec, hPinv2P2, one_mulVec,
            smul_smul]; simp⟩⟩
  rcases hερ with hsign | hsign
  · let ℓ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun x ↦ dotProduct (star w) x, map_add' := fun _ _ ↦ dotProduct_add _ _ _,
        map_smul' := fun _ _ ↦ by simp [dotProduct_smul] }
    have hker_ne : LinearMap.ker ℓ ≠ ⊥ := fun h0 ↦ by
      have hrn := LinearMap.finrank_range_add_finrank_ker ℓ
      have hle := (Submodule.finrank_le (LinearMap.range ℓ)).trans_eq (Module.finrank_self ℂ)
      rw [h0, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hrn; omega
    obtain ⟨x, hxker, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    refine hfinish (vecMulVec w (star w)) x hxne
      (by simp [vecMulVec_mulVec, show dotProduct (star w) x = 0 from hxker]) ?_
    rw [hH_base, hsign]; ext i j; by_cases hij : i = j
    · subst hij; have hC := hC_diag i
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply_eq,
        one_apply_eq, P2, smul_eq_mul, mul_one]
      push_cast at hC ⊢; linear_combination hC
    · simp [hij, P2]
  · let x : Fin 3 → ℂ := diagonal (fun j ↦ (d j : ℂ)) *ᵥ w
    have hxne : x ≠ 0 := fun h0 ↦ one_ne_zero (by
      rw [← hw_norm, show diagonal (fun j ↦ (d j : ℂ)) *ᵥ w = 0 from h0, dotProduct_zero])
    refine hfinish (diagonal (fun j ↦ (((d j)⁻¹ : ℝ) : ℂ)) - vecMulVec w (star w)) x hxne ?_ ?_
    · rw [sub_mulVec, mulVec_mulVec, diagonal_inv_mul_ofReal (fun j ↦ (hd_pos j).ne'), one_mulVec,
        vecMulVec_mulVec, show dotProduct (star w) x = 1 from hw_norm]; simp
    · rw [hH_base, hsign]; ext i j; by_cases hij : i = j
      · subst hij; have hC := hC_diag i
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply_eq,
          one_apply_eq, P2, smul_eq_mul, mul_one]
        push_cast at hC ⊢; linear_combination hC
      · simp [hij, P2]

/-- A real polynomial of degree at most \(2\) vanishing at three distinct points is zero. -/
private lemma quadratic_coeff_eq_zero_of_three_roots {t : Fin 3 → ℝ}
    (ht_inj : ∀ i j : Fin 3, i ≠ j → t i ≠ t j) {α β γ : ℝ}
    (hq : ∀ j : Fin 3, α * t j ^ 2 + γ * t j + β = 0) : α = 0 ∧ γ = 0 ∧ β = 0 := by
  have h0 := hq 0; have h1 := hq 1; have h2 := hq 2
  have h01 : α * (t 1 + t 0) + γ = 0 :=
    (mul_eq_zero.mp (by nlinarith : (t 1 - t 0) * (α * (t 1 + t 0) + γ) = 0)).resolve_left
      (sub_ne_zero.mpr (ht_inj 1 0 (by decide)))
  have h02 : α * (t 2 + t 0) + γ = 0 :=
    (mul_eq_zero.mp (by nlinarith : (t 2 - t 0) * (α * (t 2 + t 0) + γ) = 0)).resolve_left
      (sub_ne_zero.mpr (ht_inj 2 0 (by decide)))
  have hα : α = 0 := (mul_eq_zero.mp (by linarith : α * (t 2 - t 1) = 0)).resolve_right
    (sub_ne_zero.mpr (ht_inj 2 1 (by decide)))
  have hγ : γ = 0 := by rw [hα, zero_mul, zero_add] at h01; exact h01
  exact ⟨hα, hγ, by rw [hα, hγ] at h0; linarith⟩

/-- **Completing the square in the Gram relation.** Let \(H\) be Hermitian and
\(\Theta = \operatorname{diag}(t)\). If
\((u_1 \Theta + u_2 H)^\dagger (u_1 \Theta + u_2 H) +
(v_0 + v_2 H)^\dagger \Theta^{-1} (v_0 + v_2 H) = r_0 + r_1 \Theta + r_2 H\), then
\((H + Z)^\dagger D (H + Z)\) is diagonal, where \(D = |u_2|^2 + |v_2|^2 \Theta^{-1}\) and
\(D Z = u_1 \bar u_2 \Theta + v_0 \bar v_2 \Theta^{-1} - r_2 / 2\). -/
private lemma conj_diag_mul_eq_diag_of_gram_relation {H : Mat3} (hHh : Hᴴ = H) {t : Fin 3 → ℝ}
    {u₁ u₂ v₀ v₂ : ℂ} {r₀ r₁ r₂ : ℝ}
    (hd_ne : ∀ j, ‖u₂‖ ^ 2 + ‖v₂‖ ^ 2 * (t j)⁻¹ ≠ 0)
    (hstar : (u₁ • diagonal (fun j ↦ (t j : ℂ)) + u₂ • H)ᴴ *
          (u₁ • diagonal (fun j ↦ (t j : ℂ)) + u₂ • H) +
        (v₀ • (1 : Mat3) + v₂ • H)ᴴ * diagonal (fun j ↦ (((t j)⁻¹ : ℝ) : ℂ)) *
          (v₀ • (1 : Mat3) + v₂ • H) =
      (r₀ : ℂ) • (1 : Mat3) + (r₁ : ℂ) • diagonal (fun j ↦ (t j : ℂ)) + (r₂ : ℂ) • H) :
    let d : Fin 3 → ℝ := fun j ↦ ‖u₂‖ ^ 2 + ‖v₂‖ ^ 2 * (t j)⁻¹
    let z : Fin 3 → ℂ := fun j ↦
      (u₁ * star u₂ * (t j : ℂ) + v₀ * star v₂ * (((t j)⁻¹ : ℝ) : ℂ) - ((r₂ / 2 : ℝ) : ℂ)) /
        (d j : ℂ)
    (H + diagonal z)ᴴ * diagonal (fun j ↦ (d j : ℂ)) * (H + diagonal z) =
      diagonal fun j ↦ ((r₀ + r₁ * t j - ‖u₁‖ ^ 2 * t j ^ 2 - ‖v₀‖ ^ 2 * (t j)⁻¹ +
        d j * ‖z j‖ ^ 2 : ℝ) : ℂ) := by
  intro d z
  let P2 : Mat3 := diagonal fun j ↦ (t j : ℂ)
  let Pinv2 : Mat3 := diagonal fun j ↦ (((t j)⁻¹ : ℝ) : ℂ)
  let s₁ : ℝ := ‖u₂‖ ^ 2; let s₂ : ℝ := ‖v₂‖ ^ 2
  change (u₁ • P2 + u₂ • H)ᴴ * (u₁ • P2 + u₂ • H) +
    (v₀ • (1 : Mat3) + v₂ • H)ᴴ * Pinv2 * (v₀ • (1 : Mat3) + v₂ • H) =
      (r₀ : ℂ) • (1 : Mat3) + (r₁ : ℂ) • P2 + (r₂ : ℂ) • H at hstar
  have hP2h : P2ᴴ = P2 := diagonal_conjTranspose_ofReal t
  have hPinv2h : Pinv2ᴴ = Pinv2 := diagonal_conjTranspose_ofReal (fun j ↦ (t j)⁻¹)
  have hD0_eq : diagonal (fun j ↦ (d j : ℂ)) = (s₁ : ℂ) • (1 : Mat3) + (s₂ : ℂ) • Pinv2 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [d, s₁, s₂, Pinv2]
    · simp [hij, Pinv2]
  have hDZ_eq : diagonal (fun j ↦ (d j : ℂ)) * diagonal z =
      (u₁ * star u₂) • P2 + (v₀ * star v₂) • Pinv2 - ((r₂ / 2 : ℝ) : ℂ) • (1 : Mat3) := by
    rw [diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij
      simp [z, mul_div_cancel₀ _ (by exact_mod_cast hd_ne i : (d i : ℂ) ≠ 0),
        P2, Pinv2]
    · simp [hij, P2, Pinv2]
  have hZhD_eq : (diagonal z)ᴴ * diagonal (fun j ↦ (d j : ℂ)) =
      (star u₁ * u₂) • P2 + (star v₀ * v₂) • Pinv2 - ((r₂ / 2 : ℝ) : ℂ) • (1 : Mat3) := by
    have := congrArg conjTranspose hDZ_eq
    rw [conjTranspose_mul, diagonal_conjTranspose_ofReal d] at this
    simpa [conjTranspose_sub, conjTranspose_add, conjTranspose_smul, hP2h, hPinv2h,
      mul_comm] using this
  have hZhDZ : (diagonal z)ᴴ * diagonal (fun j ↦ (d j : ℂ)) * diagonal z =
      diagonal (fun j ↦ ((d j * ‖z j‖ ^ 2 : ℝ) : ℂ)) := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp only [diagonal_apply_eq, Pi.star_apply, Complex.star_def,
        Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; ring
    · simp [hij]
  have hU2 : (u₁ • P2 + u₂ • H)ᴴ * (u₁ • P2 + u₂ • H) =
      ((‖u₁‖ ^ 2 : ℝ) : ℂ) • (P2 * P2) + (s₁ : ℂ) • (H * H) +
      (star u₁ * u₂) • (P2 * H) + (u₁ * star u₂) • (H * P2) := by
    ext i j
    simp only [conjTranspose_add, conjTranspose_smul, hP2h, hHh, add_mul, mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, s₁,
      ← star_mul_self_eq_norm_sq]
    ring
  have hV2 : (v₀ • (1 : Mat3) + v₂ • H)ᴴ * Pinv2 * (v₀ • (1 : Mat3) + v₂ • H) =
      ((‖v₀‖ ^ 2 : ℝ) : ℂ) • Pinv2 + (s₂ : ℂ) • (H * Pinv2 * H) +
      (star v₀ * v₂) • (Pinv2 * H) + (v₀ * star v₂) • (H * Pinv2) := by
    ext i j
    simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_one, hHh, add_mul, mul_add,
      Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, s₂, ← star_mul_self_eq_norm_sq]
    ring
  rw [show (H + diagonal z)ᴴ * diagonal (fun j ↦ (d j : ℂ)) * (H + diagonal z) =
      H * diagonal (fun j ↦ (d j : ℂ)) * H +
      H * (diagonal (fun j ↦ (d j : ℂ)) * diagonal z) +
      ((diagonal z)ᴴ * diagonal (fun j ↦ (d j : ℂ))) * H +
      (diagonal z)ᴴ * diagonal (fun j ↦ (d j : ℂ)) * diagonal z by
    simp only [conjTranspose_add, hHh, add_mul, mul_add, mul_assoc]; abel,
    hZhDZ, hDZ_eq, hZhD_eq, hD0_eq]
  rw [hU2, hV2] at hstar
  ext i j; have hs := congrFun (congrFun hstar i) j
  by_cases hij : i = j
  · subst hij
    simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
      one_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq,
      diagonal_apply_eq, P2, Pinv2, diagonal_mul_diagonal, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_ofNat] at hs ⊢
    linear_combination hs
  · simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
      one_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, one_apply_ne hij,
      diagonal_apply_ne _ hij, P2, Pinv2, diagonal_mul_diagonal, smul_eq_mul,
      Complex.ofReal_div, Complex.ofReal_ofNat] at hs ⊢
    linear_combination hs

/-- **Coefficient identities from constant modulus.** With \(d(t) = |u_2|^2 + |v_2|^2 t^{-1}\) and
\(d(t) z(t) = u_1 \bar u_2 t + v_0 \bar v_2 t^{-1} - r_2 / 2\), where \(u_1 \bar u_2\) and
\(v_0 \bar v_2\) are real, suppose
\(d(t) (r_0 + r_1 t - |u_1|^2 t^2 - |v_0|^2 t^{-1} + d(t) |z(t)|^2) = \rho^2\)
at three distinct positive points. Then the coefficients of the resulting quadratic polynomial
in \(t\) vanish. -/
private lemma gram_coefficients_of_three_points {t : Fin 3 → ℝ} (ht_pos : ∀ j, 0 < t j)
    (ht_inj : ∀ i j : Fin 3, i ≠ j → t i ≠ t j) {u₁ u₂ v₀ v₂ : ℂ} {r₀ r₁ r₂ ρ : ℝ}
    (hd_pos : ∀ j, 0 < ‖u₂‖ ^ 2 + ‖v₂‖ ^ 2 * (t j)⁻¹)
    (hu12_im : (u₁ * star u₂).im = 0) (hv02_im : (v₀ * star v₂).im = 0)
    (hρ : ∀ j, (‖u₂‖ ^ 2 + ‖v₂‖ ^ 2 * (t j)⁻¹) *
      (r₀ + r₁ * t j - ‖u₁‖ ^ 2 * t j ^ 2 - ‖v₀‖ ^ 2 * (t j)⁻¹ +
        (‖u₂‖ ^ 2 + ‖v₂‖ ^ 2 * (t j)⁻¹) *
          ‖(u₁ * star u₂ * (t j : ℂ) + v₀ * star v₂ * (((t j)⁻¹ : ℝ) : ℂ) - ((r₂ / 2 : ℝ) : ℂ)) /
            ((‖u₂‖ ^ 2 + ‖v₂‖ ^ 2 * (t j)⁻¹ : ℝ) : ℂ)‖ ^ 2) = ρ ^ 2) :
    ‖u₂‖ ^ 2 * r₁ - ‖v₂‖ ^ 2 * ‖u₁‖ ^ 2 - r₂ * (u₁ * star u₂).re = 0 ∧
      ‖u₂‖ ^ 2 * r₀ + ‖v₂‖ ^ 2 * r₁ + 2 * (u₁ * star u₂).re * (v₀ * star v₂).re +
        r₂ ^ 2 / 4 - ρ ^ 2 = 0 ∧
      ‖v₂‖ ^ 2 * r₀ - ‖u₂‖ ^ 2 * ‖v₀‖ ^ 2 - r₂ * (v₀ * star v₂).re = 0 := by
  let s₁ : ℝ := ‖u₂‖ ^ 2; let s₂ : ℝ := ‖v₂‖ ^ 2
  let d : Fin 3 → ℝ := fun j ↦ s₁ + s₂ * (t j)⁻¹
  let dz : Fin 3 → ℂ := fun j ↦ u₁ * star u₂ * (t j : ℂ) + v₀ * star v₂ * (((t j)⁻¹ : ℝ) : ℂ) -
    ((r₂ / 2 : ℝ) : ℂ)
  let z : Fin 3 → ℂ := fun j ↦ dz j / (d j : ℂ)
  let a₁ : ℝ := (u₁ * star u₂).re; let b₀ : ℝ := (v₀ * star v₂).re
  have hre_sq : ∀ (x y : ℂ), (x * star y).im = 0 → (x * star y).re ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 :=
    fun x y him ↦ by
      have : ‖x * star y‖ ^ 2 = (x * star y).re ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]; ring
      rw [norm_mul, norm_star, mul_pow] at this; exact this.symm
  have ha₁_sq : a₁ ^ 2 = ‖u₁‖ ^ 2 * s₁ := hre_sq u₁ u₂ hu12_im
  have hb₀_sq : b₀ ^ 2 = ‖v₀‖ ^ 2 * s₂ := hre_sq v₀ v₂ hv02_im
  have hdz_norm : ∀ j : Fin 3, d j * (d j * ‖z j‖ ^ 2) = (a₁ * t j + b₀ * (t j)⁻¹ - r₂ / 2) ^ 2 :=
    fun j ↦ by
      have h1 : d j * (d j * ‖z j‖ ^ 2) = ‖dz j‖ ^ 2 := by
        simp only [z, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        field_simp [show d j ≠ 0 from (hd_pos j).ne']
      have hdz_im0 : (dz j).im = 0 := by
        have him : (dz j).im = (u₁ * star u₂).im * t j + (v₀ * star v₂).im * (t j)⁻¹ := by
          simp [dz]
        rw [him, hu12_im, hv02_im, zero_mul, zero_mul, add_zero]
      have hdz_re : (dz j).re = a₁ * t j + b₀ * (t j)⁻¹ - r₂ / 2 := by simp [dz, a₁, b₀]
      rw [h1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hdz_im0, hdz_re]; ring
  let cA : ℝ := s₁ * r₁ - s₂ * ‖u₁‖ ^ 2 - r₂ * a₁
  let cB : ℝ := s₁ * r₀ + s₂ * r₁ + 2 * a₁ * b₀ + r₂ ^ 2 / 4 - ρ ^ 2
  let cC : ℝ := s₂ * r₀ - s₁ * ‖v₀‖ ^ 2 - r₂ * b₀
  refine quadratic_coeff_eq_zero_of_three_roots ht_inj (α := cA) (β := cC) (γ := cB) fun j ↦ ?_
  have h1 : d j * (r₀ + r₁ * t j - ‖u₁‖ ^ 2 * t j ^ 2 - ‖v₀‖ ^ 2 * (t j)⁻¹ +
      d j * ‖z j‖ ^ 2) = ρ ^ 2 := hρ j
  have htj : t j ≠ 0 := (ht_pos j).ne'
  have h4 : (s₁ + s₂ * (t j)⁻¹) * (r₀ + r₁ * t j - ‖u₁‖ ^ 2 * t j ^ 2 - ‖v₀‖ ^ 2 * (t j)⁻¹) +
      (a₁ * t j + b₀ * (t j)⁻¹ - r₂ / 2) ^ 2 = ρ ^ 2 := by
    simp only [d] at h1; linear_combination h1 - hdz_norm j
  generalize t j = x at htj h4 ⊢
  field_simp [htj] at h4
  have hmul : 4 * x * (cA * x ^ 2 + cB * x + cC) = 0 := by
    simp only [cA, cB, cC]
    linear_combination h4 - 4 * x ^ 4 * ha₁_sq - 4 * hb₀_sq
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) htj)

/-- **Common eigenvector in Hermitian normal form.** Let \(H\) be Hermitian and
\(P = \operatorname{diag}(p) > 0\) of size \(3\). If
\((u_1 P^2 + u_2 H)^\dagger (u_1 P^2 + u_2 H) +
(v_0 + v_2 H)^\dagger P^{-2} (v_0 + v_2 H) = r_0 + r_1 P^2 + r_2 H\) with \(r_i\) real, then
\(u_1 P^2 + u_2 H\) and \(P^{-2} (v_0 + v_2 H)\) have a common eigenvector. -/
private lemma exists_common_eigenvector_of_gram_relation {H : Mat3} (hHh : Hᴴ = H)
    {p : Fin 3 → ℝ} (hp : ∀ j, 0 < p j) {u₁ u₂ v₀ v₂ : ℂ} {r₀ r₁ r₂ : ℝ}
    (hstar : (u₁ • diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)) + u₂ • H)ᴴ *
          (u₁ • diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)) + u₂ • H) +
        (v₀ • (1 : Mat3) + v₂ • H)ᴴ * diagonal (fun j ↦ (((p j ^ 2)⁻¹ : ℝ) : ℂ)) *
          (v₀ • (1 : Mat3) + v₂ • H) =
      (r₀ : ℂ) • (1 : Mat3) + (r₁ : ℂ) • diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)) + (r₂ : ℂ) • H) :
    ∃ v : Fin 3 → ℂ, v ≠ 0 ∧
      (∃ μ : ℂ, (u₁ • diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)) + u₂ • H) *ᵥ v = μ • v) ∧
      (∃ ν : ℂ, (diagonal (fun j ↦ (((p j ^ 2)⁻¹ : ℝ) : ℂ)) * (v₀ • (1 : Mat3) + v₂ • H)) *ᵥ v =
        ν • v) := by
  by_contra hno
  let P2 : Mat3 := diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)
  let Pinv2 : Mat3 := diagonal fun j ↦ (((p j ^ 2)⁻¹ : ℝ) : ℂ)
  let U' : Mat3 := u₁ • P2 + u₂ • H
  let W : Mat3 := v₀ • (1 : Mat3) + v₂ • H
  have hno' : ∀ v : Fin 3 → ℂ, v ≠ 0 → ¬ ((∃ μ : ℂ, U' *ᵥ v = μ • v) ∧
      (∃ ν : ℂ, (Pinv2 * W) *ᵥ v = ν • v)) := fun v hv h ↦ hno ⟨v, hv, h⟩
  have hnot_both0 : ¬ (u₂ = 0 ∧ v₂ = 0) := fun ⟨hu2, hv2⟩ ↦ hno' (Pi.single (0 : Fin 3) (1 : ℂ))
    (fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0 0))
    ⟨⟨u₁ * ((p 0 ^ 2 : ℝ) : ℂ), by
        ext i; simp [U', hu2, P2]; by_cases hi : i = 0 <;> simp [hi]⟩,
     ⟨v₀ * (((p 0 ^ 2)⁻¹ : ℝ) : ℂ), by
        rw [show Pinv2 * W = v₀ • Pinv2 by simp [W, hv2]]
        ext i; simp [Pinv2]; by_cases hi : i = 0 <;> simp [hi]⟩⟩
  let t : Fin 3 → ℝ := fun j ↦ p j ^ 2
  have ht_pos : ∀ j, 0 < t j := fun j ↦ sq_pos_of_pos (hp j)
  let s₁ : ℝ := ‖u₂‖ ^ 2; let s₂ : ℝ := ‖v₂‖ ^ 2
  let d : Fin 3 → ℝ := fun j ↦ s₁ + s₂ * (t j)⁻¹
  have hd_pos : ∀ j, 0 < d j := fun j ↦ by
    have h1 : 0 ≤ s₁ := sq_nonneg _
    have h2 : 0 ≤ s₂ * (t j)⁻¹ := mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (ht_pos j).le)
    by_cases hu2 : u₂ = 0
    · linarith [mul_pos (sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hnot_both0 ⟨hu2, h⟩))
        (inv_pos.mpr (ht_pos j))]
    · linarith [sq_pos_of_pos (norm_pos_iff.mpr hu2)]
  let dz : Fin 3 → ℂ := fun j ↦ u₁ * star u₂ * (t j : ℂ) + v₀ * star v₂ * (((t j)⁻¹ : ℝ) : ℂ) -
    ((r₂ / 2 : ℝ) : ℂ)
  let z : Fin 3 → ℂ := fun j ↦ dz j / (d j : ℂ)
  let lam : Fin 3 → ℂ := fun j ↦
    ((r₀ + r₁ * t j - ‖u₁‖ ^ 2 * t j ^ 2 - ‖v₀‖ ^ 2 * (t j)⁻¹ + d j * ‖z j‖ ^ 2 : ℝ) : ℂ)
  have hKeq : (H + diagonal z)ᴴ * diagonal (fun j ↦ (d j : ℂ)) * (H + diagonal z) =
      diagonal lam := conj_diag_mul_eq_diag_of_gram_relation hHh (fun j ↦ (hd_pos j).ne') hstar
  have hcontra_diag_eig : ∀ (v : Fin 3 → ℂ) (a : Fin 3) (μH : ℂ), v ≠ 0 → H *ᵥ v = μH • v →
      P2 *ᵥ v = (t a : ℂ) • v → Pinv2 *ᵥ v = (((t a)⁻¹ : ℝ) : ℂ) • v → False :=
    fun v a μH hvne hHv hP2v hPinv2v ↦ hno' v hvne
      ⟨⟨u₁ * (t a : ℂ) + u₂ * μH, by
          rw [show U' = u₁ • P2 + u₂ • H from rfl, add_mulVec, smul_mulVec, smul_mulVec,
            hP2v, hHv, smul_smul, smul_smul, ← add_smul]⟩,
       ⟨(((t a)⁻¹ : ℝ) : ℂ) * (v₀ + v₂ * μH), by
          rw [show W = v₀ • (1 : Mat3) + v₂ • H from rfl, ← mulVec_mulVec, add_mulVec,
            smul_mulVec, one_mulVec, smul_mulVec, hHv, smul_smul, ← add_smul, mulVec_smul, hPinv2v,
            smul_smul, mul_comm]⟩⟩
  have hp_inj : ∀ i j : Fin 3, i ≠ j → p i ≠ p j := fun i j hij hpij ↦ by
    have htij : t i = t j := by simp [t, hpij]
    have hdij : d i = d j := by simp [d, htij]
    have hzij : z i = z j := by simp [z, dz, hdij, htij]
    have hlij : lam i = lam j := by simp [lam, htij, hdij, hzij]
    obtain ⟨v, hvne, hsupp, μH, hHv⟩ :=
      exists_eigenvector_of_repeated_param_of_conj_diag_mul_eq_diag
        hHh hd_pos hKeq hij hdij hzij hlij
    have hdiag_v : ∀ f : Fin 3 → ℂ, f i = f j → diagonal f *ᵥ v = f i • v := fun f hfij ↦ by
      ext a; simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hai : a = i
      · subst hai; rfl
      · by_cases haj : a = j
        · subst haj; rw [hfij]
        · simp [hsupp a hai haj]
    exact hcontra_diag_eig v i μH hvne hHv
      (hdiag_v (fun a ↦ (t a : ℂ)) (by exact_mod_cast htij))
      (hdiag_v (fun a ↦ (((t a)⁻¹ : ℝ) : ℂ)) (by exact_mod_cast congrArg Inv.inv htij))
  have ht_inj : ∀ i j : Fin 3, i ≠ j → t i ≠ t j := fun i j hij h ↦
    hp_inj i j hij (by nlinarith only [h, hp i, hp j])
  have hoff : ∀ i j : Fin 3, i ≠ j → H i j ≠ 0 := fun i j hij h0 ↦ by
    obtain ⟨a, _, hHa⟩ := exists_std_eigenvector_of_entry_zero_of_conj_diag_mul_eq_diag
      hHh hd_pos hKeq hij h0
    let e : Fin 3 → ℂ := Pi.single a (1 : ℂ)
    refine hcontra_diag_eig e a (H a a)
      (fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [e] using congrFun h a)) ?_
      (by ext b; simp only [P2, e, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
          by_cases hba : b = a <;> simp [hba, t])
      (by ext b; simp only [Pinv2, e, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
          by_cases hba : b = a <;> simp [hba, t])
    ext b; rw [mulVec_single_one, Pi.smul_apply, smul_eq_mul]
    by_cases hba : b = a
    · subst hba; simp [e]
    · simp [e, hba, hHa b hba]
  have him_eq := mul_im_eq_of_conj_diag_mul_eq_diag hHh hd_pos hKeq hoff
  have hdz_im : ∀ j : Fin 3, d j * (z j).im =
      (u₁ * star u₂).im * t j + (v₀ * star v₂).im * (t j)⁻¹ := fun j ↦ by
    have hmul : (d j : ℂ) * z j = dz j := mul_div_cancel₀ _ (by exact_mod_cast (hd_pos j).ne')
    simpa [dz] using congrArg Complex.im hmul
  have ⟨hu12_im, _, hv02_im⟩ := quadratic_coeff_eq_zero_of_three_roots ht_inj
    (α := (u₁ * star u₂).im) (β := (v₀ * star v₂).im) (γ := -(d 0 * (z 0).im)) fun j ↦ by
      have hc : d j * (z j).im = d 0 * (z 0).im := by
        fin_cases j; exacts [rfl, him_eq.1.symm, him_eq.2.symm.trans him_eq.1.symm]
      have hj := hdz_im j; rw [hc] at hj
      have htj : t j ≠ 0 := (ht_pos j).ne'
      have h1 := congrArg (· * t j) hj; field_simp [htj] at h1; linarith
  have hzim : ∀ j : Fin 3, (z j).im = 0 := fun j ↦ by
    have hj := hdz_im j; rw [hu12_im, hv02_im, zero_mul, zero_mul, add_zero] at hj
    exact (mul_eq_zero.mp hj).resolve_left (hd_pos j).ne'
  obtain ⟨ρ, ε, w, _, hε, hdlam, hw_norm, hKform⟩ :=
    exists_eq_diag_add_rankOne_of_conj_diag_mul_eq_diag hHh hd_pos hKeq hoff hzim
  obtain ⟨hcA, hcB, hcC⟩ := gram_coefficients_of_three_points ht_pos ht_inj hd_pos hu12_im hv02_im
    fun j ↦ by have := hdlam j; simp only [lam] at this; exact_mod_cast this
  by_cases hu2 : u₂ = 0
  · have hv2 : v₂ ≠ 0 := fun h ↦ hnot_both0 ⟨hu2, h⟩
    have hu1 : u₁ = 0 := by
      simp only [hu2, norm_zero, star_zero, mul_zero, Complex.zero_re] at hcA
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        (by nlinarith only [hcA, sq_pos_of_pos (norm_pos_iff.mpr hv2)]))
    obtain ⟨ν, hν⟩ := Module.End.exists_eigenvalue (Pinv2 * W).mulVecLin
    obtain ⟨v, hveig⟩ := hν.exists_hasEigenvector
    exact hno' v hveig.2 ⟨⟨0, by simp [U', hu1, hu2]⟩, ⟨ν, hveig.apply_eq_smul⟩⟩
  · by_cases hv2 : v₂ = 0
    · have hv0 : v₀ = 0 := by
        simp only [hv2, norm_zero, star_zero, mul_zero, Complex.zero_re] at hcC
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp
          (by nlinarith only [hcC, sq_pos_of_pos (norm_pos_iff.mpr hu2)]))
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue U'.mulVecLin
      obtain ⟨v, hveig⟩ := hμ.exists_hasEigenvector
      exact hno' v hveig.2 ⟨⟨μ, hveig.apply_eq_smul⟩, ⟨0, by simp [W, hv0, hv2]⟩⟩
    · obtain ⟨x, hxne, hUx, hVx⟩ := nonscalar_reflection_contra_gd hp hu2 hv2 hu12_im hv02_im hε
        hd_pos hcA hcB hcC hw_norm hKform
      exact hno' x hxne ⟨hUx, hVx⟩

/-- **Non-scalar \(3\)-dimensional Gram-span common-eigenvector theorem.**
If a self-adjoint subspace \(T \subseteq M_3(\mathbb{C})\) of dimension at most \(3\) contains
\(I_3\), \(P^2\), \(U\), \(P V\), and \(U^\dagger U + V^\dagger V\) for a non-scalar positive
diagonal matrix \(P = \operatorname{diag}(p_0, p_1, p_2)\), then \(U\) and \(P^{-1} V\) share a
common eigenvector in \(\mathbb{C}^3\). -/
theorem exists_common_eigenvector_of_nonscalar_gramSpan_le_three {T : Submodule ℂ Mat3}
    (hT3 : Module.finrank ℂ T ≤ 3) (hTadj : ∀ X ∈ T, Xᴴ ∈ T)
    {p : Fin 3 → ℝ} (hp : ∀ j, 0 < p j) (hPnon : ∃ i j : Fin 3, p i ≠ p j) {U V : Mat3}
    (hI : (1 : Mat3) ∈ T) (hP2 : diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)) ∈ T)
    (hU : U ∈ T) (hPV : diagonal (fun j ↦ (p j : ℂ)) * V ∈ T)
    (hquad : Uᴴ * U + Vᴴ * V ∈ T) :
    ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ (∃ μ : ℂ, U *ᵥ v = μ • v) ∧
      (∃ ν : ℂ, (diagonal (fun j ↦ ((p j)⁻¹ : ℂ)) * V) *ᵥ v = ν • v) := by
  let P : Mat3 := diagonal fun j ↦ (p j : ℂ)
  let Pinv : Mat3 := diagonal fun j ↦ (((p j)⁻¹ : ℝ) : ℂ)
  let P2 : Mat3 := diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)
  let Pinv2 : Mat3 := diagonal fun j ↦ (((p j ^ 2)⁻¹ : ℝ) : ℂ)
  have hPinvP : Pinv * P = 1 := diagonal_inv_mul_ofReal (fun j ↦ (hp j).ne')
  have hP2_eq : P * P = P2 := by rw [diagonal_mul_diagonal_ofReal]; congr 1; funext j; simp [sq]
  have hPinv2_eq : Pinv * Pinv = Pinv2 := by
    rw [diagonal_mul_diagonal_ofReal]; congr 1; funext j; simp [sq]
  obtain ⟨H, hHh, hTH_span, hT_span⟩ := nonscalar_span_hermitian_gd hT3 hTadj hp hPnon hI hP2
  obtain ⟨u₀, u₁, u₂, hUeq⟩ := hT_span U hU
  obtain ⟨v₀, v₁, v₂, hPVeq⟩ := hT_span (P * V) hPV
  let U' : Mat3 := u₁ • P2 + u₂ • H
  let V' : Mat3 := Pinv * (v₀ • (1 : Mat3) + v₂ • H)
  have hU'eq : U' = U - u₀ • (1 : Mat3) := by simp only [U', P2, hUeq]; abel
  have hV'eq : V' = V - v₁ • P := by
    have h1 : P * V - v₁ • P2 = v₀ • (1 : Mat3) + v₂ • H := by simp only [P2, hPVeq]; abel
    calc V' = Pinv * (P * V - v₁ • P2) := by rw [h1]
      _ = (Pinv * P) * V - v₁ • ((Pinv * P) * P) := by
            rw [mul_sub, ← mul_assoc, Matrix.mul_smul, ← hP2_eq, ← mul_assoc]
      _ = V - v₁ • P := by rw [hPinvP, one_mul, one_mul]
  have hquad'_TH : U'ᴴ * U' + V'ᴴ * V' ∈ hermitianSlice T := by
    have hPh : Pᴴ = P := diagonal_conjTranspose_ofReal p
    have hV'hV' : V'ᴴ * V' = Vᴴ * V - star v₁ • (P * V) - v₁ • (P * V)ᴴ +
        (star v₁ * v₁) • P2 := by
      simp only [hV'eq, conjTranspose_sub, conjTranspose_smul, hPh, sub_mul, mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP2_eq, conjTranspose_mul,
        mul_comm v₁ (star v₁)]; abel
    have hU'hU' : U'ᴴ * U' = Uᴴ * U - star u₀ • U - u₀ • Uᴴ + (star u₀ * u₀) • (1 : Mat3) := by
      simp only [hU'eq, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, sub_mul, mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, mul_one,
        mul_comm u₀ (star u₀)]; abel
    refine ⟨?_, by simp [conjTranspose_add, conjTranspose_mul]⟩
    rw [hU'hU', hV'hV', show (Uᴴ * U - star u₀ • U - u₀ • Uᴴ + (star u₀ * u₀) • (1 : Mat3)) +
        (Vᴴ * V - star v₁ • (P * V) - v₁ • (P * V)ᴴ + (star v₁ * v₁) • P2) =
        (Uᴴ * U + Vᴴ * V) - star u₀ • U - u₀ • Uᴴ - star v₁ • (P * V) - v₁ • (P * V)ᴴ +
        (star u₀ * u₀) • (1 : Mat3) + (star v₁ * v₁) • P2 by abel]
    exact T.add_mem (T.add_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.sub_mem hquad
      (T.smul_mem _ hU)) (T.smul_mem _ (hTadj U hU))) (T.smul_mem _ hPV))
      (T.smul_mem _ (hTadj _ hPV))) (T.smul_mem _ hI)) (T.smul_mem _ hP2)
  obtain ⟨r₀, r₁, r₂, hstar⟩ := hTH_span _ hquad'_TH
  have hV'sq : V'ᴴ * V' = (v₀ • (1 : Mat3) + v₂ • H)ᴴ * Pinv2 * (v₀ • (1 : Mat3) + v₂ • H) := by
    have hPinvh : Pinvᴴ = Pinv := diagonal_conjTranspose_ofReal (fun j ↦ (p j)⁻¹)
    simp only [V', conjTranspose_mul, hPinvh, mul_assoc, ← mul_assoc Pinv Pinv, hPinv2_eq]
  rw [hV'sq] at hstar
  obtain ⟨v, hv, ⟨μ, hμ⟩, ν, hν⟩ := exists_common_eigenvector_of_gram_relation hHh hp hstar
  change U' *ᵥ v = μ • v at hμ
  rw [show Pinv2 * (v₀ • (1 : Mat3) + v₂ • H) = Pinv * V' by
    simp only [V', ← mul_assoc, hPinv2_eq]] at hν
  exact ⟨v, hv,
    ⟨μ + u₀, by
      rw [show U = U' + u₀ • (1 : Mat3) by rw [hU'eq]; abel,
        add_mulVec, hμ, smul_mulVec, one_mulVec, add_smul]⟩,
    ⟨ν + v₁, by
      have hPinv_eq : (diagonal fun j ↦ ((p j)⁻¹ : ℂ)) = Pinv := by
        congr 1; funext j; exact (Complex.ofReal_inv (p j)).symm
      rw [show (diagonal fun j ↦ ((p j)⁻¹ : ℂ)) * V = Pinv * V' + v₁ • (1 : Mat3) by
            rw [hPinv_eq, hV'eq, mul_sub, Matrix.mul_smul, hPinvP]; abel,
        add_mulVec, hν, smul_mulVec, one_mulVec, add_smul]⟩⟩

end Kraus

end
