/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Channel.Entanglement.GeneralCoherence
import QICLean.Channel.Entanglement.LocalTensorCopies
import QICLean.Spectral.Projection.TwoForms
import QICLean.Channel.Entanglement.CoherenceAmplification

/-! # Trace-norm coherence for arbitrary local filters

For locally factorized completely positive maps admitting a reverse-block
certificate, arbitrary positive-semidefinite local filters satisfy the sharp
all-copy trace-norm coherence bound. No invertibility, normalization, or
nonzero-population hypothesis is needed.

The proof follows the spectral split, four positive block matrices, rescaling,
and tensor-power amplification argument of Lemma 5 of arXiv:2611.34921v1.
The singular two-form split handles arbitrary local maps, not only the
strictly-positive pullbacks used in that source.

The principal declaration is `QuantumInfo.psdFilter_traceNorm_coherence_le`.
Its fourth-power version is `QuantumInfo.psdFilter_traceNorm_coherence_pow_four_le`.
The stronger factor form `QuantumInfo.traceNorm_coherence_pow_four_le_of_smul`
allows arbitrary square factors instead of positive square roots.
-/

open Matrix Finset
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

/-- The trace-norm block estimate specialized to a single positive matrix. -/
theorem Matrix.rectangularTraceNorm_sandwich_le_sqrt_of_posSemidef
    {β : Type*} [Fintype β] [DecidableEq β]
    {R : Matrix β β ℂ} (hR : R.PosSemidef) (A B : Matrix β β ℂ) :
    rectangularTraceNorm (A * R * Bᴴ) ≤
      Real.sqrt ((A * R * Aᴴ).trace.re * (B * R * Bᴴ).trace.re) := by
  have hblk : (Matrix.fromBlocks R R R R).PosSemidef := by
    convert hR.submatrix (Sum.elim id id) using 1
    ext p q
    cases p <;> cases q <;> rfl
  exact Matrix.rectangularTraceNorm_sandwich_le_sqrt_of_fromBlocks_posSemidef hblk A B


private theorem trace_filter_split_re {n : Type*} [Fintype n]
    (X R A B C D : Matrix n n ℂ) (hR : R = A + B + C + D)
    (hC : (X * C * Xᴴ).trace = 0) (hD : (X * D * Xᴴ).trace = 0) :
    (X * R * Xᴴ).trace.re = (X * A * Xᴴ).trace.re + (X * B * Xᴴ).trace.re := by
  rw [hR]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, hC, hD, add_zero, Complex.add_re]

private theorem traceNorm_four_branch_bound {n : Type*} [Fintype n] [DecidableEq n]
    (X Y R A B C D : Matrix n n ℂ) (hR : R = A + B + C + D)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hC : (Matrix.fromBlocks B C D A).PosSemidef)
    (hD : (Matrix.fromBlocks B D C A).PosSemidef)
    {p00 p01 p10 p11 : ℝ}
    (h00 : (X * A * Xᴴ).trace.re ≤ p00) (h01 : (Y * A * Yᴴ).trace.re ≤ p01)
    (h10 : (X * B * Xᴴ).trace.re ≤ p10) (h11 : (Y * B * Yᴴ).trace.re ≤ p11) :
    Matrix.rectangularTraceNorm (X * R * Yᴴ) ≤
      Real.sqrt (p00 * p01) + Real.sqrt (p10 * p11) + 2 * Real.sqrt (p01 * p10) := by
  have hnonneg (M F : Matrix n n ℂ) (hM : M.PosSemidef) : 0 ≤ (F * M * Fᴴ).trace.re :=
    (Complex.nonneg_iff.mp (hM.mul_mul_conjTranspose_same F).trace_nonneg).1
  have h1 := (Matrix.rectangularTraceNorm_sandwich_le_sqrt_of_posSemidef hA X Y).trans
    (Real.sqrt_le_sqrt (mul_le_mul h00 h01 (hnonneg A Y hA) ((hnonneg A X hA).trans h00)))
  have h2 := (Matrix.rectangularTraceNorm_sandwich_le_sqrt_of_posSemidef hB X Y).trans
    (Real.sqrt_le_sqrt (mul_le_mul h10 h11 (hnonneg B Y hB) ((hnonneg B X hB).trans h10)))
  have hCross : Real.sqrt ((X * B * Xᴴ).trace.re * (Y * A * Yᴴ).trace.re) ≤
      Real.sqrt (p01 * p10) := by
    rw [mul_comm p01 p10]
    exact Real.sqrt_le_sqrt (mul_le_mul h10 h01 (hnonneg A Y hA) ((hnonneg B X hB).trans h10))
  have h3 := (Matrix.rectangularTraceNorm_sandwich_le_sqrt_of_fromBlocks_posSemidef hC X Y).trans
    hCross
  have h4 := (Matrix.rectangularTraceNorm_sandwich_le_sqrt_of_fromBlocks_posSemidef hD X Y).trans
    hCross
  rw [hR, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
    Matrix.add_mul, Matrix.add_mul, Matrix.add_mul]
  calc
    _ ≤ Matrix.rectangularTraceNorm (X * A * Yᴴ) + Matrix.rectangularTraceNorm (X * B * Yᴴ) +
        Matrix.rectangularTraceNorm (X * C * Yᴴ) + Matrix.rectangularTraceNorm (X * D * Yᴴ) := by
      have ha := Matrix.rectangularTraceNorm_add_le (X * A * Yᴴ) (X * B * Yᴴ)
      have hb := Matrix.rectangularTraceNorm_add_le (X * A * Yᴴ + X * B * Yᴴ) (X * C * Yᴴ)
      have hc := Matrix.rectangularTraceNorm_add_le
        (X * A * Yᴴ + X * B * Yᴴ + X * C * Yᴴ) (X * D * Yᴴ)
      linarith only [ha, hb, hc]
    _ ≤ _ := by linarith only [h1, h2, h3, h4]

private theorem localTensorCopies_reverse_block
    {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    {L : Matrix A A ℂ →ₗ[ℂ] Matrix A' A' ℂ} {M : Matrix B B ℂ →ₗ[ℂ] Matrix B' B' ℂ}
    {C S : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (A' × B') (A' × B') ℂ}
    (hC : ∀ X Y, C (X ⊗ₖ Y) = L X ⊗ₖ M Y)
    (hadd : IsKrausCP (C + S)) (hsub : IsKrausCP (C - S))
    (hcop : IsCompletelyCopositiveMap S)
    {u : A × B → ℂ} (hu : C (vecMulVec u (star u)) = S (vecMulVec u (star u)))
    (N : ℕ) {v w : (Fin N → A) × (Fin N → B) → ℂ}
    (hvw : v + w = QuantumInfo.bipartiteVecCopies N u) :
    let C_N := QuantumInfo.localTensorCopies N L M
    (fromBlocks (C_N (vecMulVec w (star w))) (C_N (vecMulVec v (star w)))
      (C_N (vecMulVec w (star v))) (C_N (vecMulVec v (star v)))).PosSemidef := by
  intro C_N
  let eIn := Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => A) (fun _ => B)
  let eOut := Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => A') (fun _ => B')
  let v' : (Fin N → A × B) → ℂ := fun x => v (eIn x)
  let w' : (Fin N → A × B) → ℂ := fun x => w (eIn x)
  have hvw' : v' + w' = fun x => ∏ i : Fin N, u (x i) := by
    funext x
    have hx := congrFun hvw (eIn x)
    simpa [v', w', QuantumInfo.bipartiteVecCopies, eIn] using hx
  have hre : ∀ (p q : (Fin N → A) × (Fin N → B) → ℂ),
      C_N (Matrix.vecMulVec p (star q)) =
        (Matrix.piTensorMap (fun _ : Fin N => C)
          (Matrix.vecMulVec (fun x => p (eIn x)) (star (fun x => q (eIn x))))).submatrix
          eOut.symm eOut.symm := by
    intro p q
    rw [QuantumInfo.localTensorCopies_eq_piTensorMap_reindex N L M C hC]
    rfl
  have hrev := (piTensorMap_const_reverseBlock_posSemidef N hadd hsub hcop hu hvw').submatrix
    (Sum.map eOut.symm eOut.symm)
  rw [Matrix.fromBlocks_submatrix_sumMap] at hrev
  change (Matrix.fromBlocks (C_N (Matrix.vecMulVec w (star w)))
    (C_N (Matrix.vecMulVec v (star w))) (C_N (Matrix.vecMulVec w (star v)))
    (C_N (Matrix.vecMulVec v (star v)))).PosSemidef
  rw [hre w w, hre v w, hre w v, hre v v]
  exact hrev

private theorem traceNorm_four_term_of_split
    {A B A' B' : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (L_N : Matrix A A ℂ →ₗ[ℂ] Matrix A' A' ℂ)
    (M_N : Matrix B B ℂ →ₗ[ℂ] Matrix B' B' ℂ)
    (C_N : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (A' × B') (A' × B') ℂ)
    (hLN_cp : IsKrausCP L_N) (hMN_cp : IsKrausCP M_N) (hCN_cp : IsKrausCP C_N)
    (u_N : A × B → ℂ) (R_N : Matrix (A' × B') (A' × B') ℂ)
    (hR_N_eq : R_N = C_N (vecMulVec u_N (star u_N)))
    (hpull : ∀ (a : Matrix A' A' ℂ) (b : Matrix B' B' ℂ) (x y : A × B → ℂ),
      ((a ⊗ₖ b) * C_N (vecMulVec x (star y)) * (a ⊗ₖ b)ᴴ).trace =
        star y ⬝ᵥ (traceAdjointMap L_N (aᴴ * a) ⊗ₖ traceAdjointMap M_N (bᴴ * b)) *ᵥ x)
    (hrev : ∀ (v w : A × B → ℂ), v + w = u_N →
      (fromBlocks (C_N (vecMulVec w (star w))) (C_N (vecMulVec v (star w)))
        (C_N (vecMulVec w (star v))) (C_N (vecMulVec v (star v)))).PosSemidef)
    (a₀ a₁ : Matrix A' A' ℂ) (b₀ b₁ : Matrix B' B' ℂ) :
    let p00 := ((a₀ ⊗ₖ b₀) * R_N * (a₀ ⊗ₖ b₀)ᴴ).trace.re
    let p01 := ((a₀ ⊗ₖ b₁) * R_N * (a₀ ⊗ₖ b₁)ᴴ).trace.re
    let p10 := ((a₁ ⊗ₖ b₀) * R_N * (a₁ ⊗ₖ b₀)ᴴ).trace.re
    let p11 := ((a₁ ⊗ₖ b₁) * R_N * (a₁ ⊗ₖ b₁)ᴴ).trace.re
    rectangularTraceNorm ((a₀ ⊗ₖ b₀) * R_N * (a₁ ⊗ₖ b₁)ᴴ) ≤
      Real.sqrt (p00 * p01) + Real.sqrt (p10 * p11) + 2 * Real.sqrt (p01 * p10) := by
  intro p00 p01 p10 p11
  let E₀ : Matrix A A ℂ :=
    Matrix.traceAdjointMap L_N ((a₀ᴴ * a₀))
  let E₁ : Matrix A A ℂ :=
    Matrix.traceAdjointMap L_N ((a₁ᴴ * a₁))
  let F₀ : Matrix B B ℂ :=
    Matrix.traceAdjointMap M_N ((b₀ᴴ * b₀))
  let F₁ : Matrix B B ℂ :=
    Matrix.traceAdjointMap M_N ((b₁ᴴ * b₁))
  have hE₀ : E₀.PosSemidef :=
    hLN_cp.traceAdjointMap_isKrausCP.map_posSemidef (Matrix.posSemidef_conjTranspose_mul_self a₀)
  have hE₁ : E₁.PosSemidef :=
    hLN_cp.traceAdjointMap_isKrausCP.map_posSemidef (Matrix.posSemidef_conjTranspose_mul_self a₁)
  have hF₀ : F₀.PosSemidef :=
    hMN_cp.traceAdjointMap_isKrausCP.map_posSemidef (Matrix.posSemidef_conjTranspose_mul_self b₀)
  have hF₁ : F₁.PosSemidef :=
    hMN_cp.traceAdjointMap_isKrausCP.map_posSemidef (Matrix.posSemidef_conjTranspose_mul_self b₁)
  obtain ⟨v, w, hvw, hcross, hdiff⟩ :=
    Matrix.exists_twoForms_bipartite_split hE₀ hE₁ u_N ![F₀, F₁]
      (fun j => by fin_cases j <;> assumption)
  let R_vv := C_N (Matrix.vecMulVec v (star v))
  let R_ww := C_N (Matrix.vecMulVec w (star w))
  let R_wv := C_N (Matrix.vecMulVec w (star v))
  let R_vw := C_N (Matrix.vecMulVec v (star w))
  have hsplit : R_N = R_vv + R_ww + R_wv + R_vw := by
    rw [hR_N_eq, ← hvw]
    have houter :
        Matrix.vecMulVec (v + w) (star (v + w)) =
          Matrix.vecMulVec v (star v) + Matrix.vecMulVec w (star w) +
            Matrix.vecMulVec w (star v) + Matrix.vecMulVec v (star w) := by
      ext i j
      simp only [Matrix.vecMulVec_apply, Pi.add_apply, Pi.star_apply, star_add, Matrix.add_apply]
      ring
    rw [houter]
    simp only [map_add, R_vv, R_ww, R_wv, R_vw]
  let x00 := Matrix.kronecker a₀ b₀
  let x01 := Matrix.kronecker a₀ b₁
  let x10 := Matrix.kronecker a₁ b₀
  let x11 := Matrix.kronecker a₁ b₁
  let a00 := ((x00 * R_vv * x00ᴴ).trace).re
  let a01 := ((x01 * R_vv * x01ᴴ).trace).re
  let a10 := ((x10 * R_vv * x10ᴴ).trace).re
  let a11 := ((x11 * R_vv * x11ᴴ).trace).re
  let b00 := ((x00 * R_ww * x00ᴴ).trace).re
  let b01 := ((x01 * R_ww * x01ᴴ).trace).re
  let b10 := ((x10 * R_ww * x10ᴴ).trace).re
  let b11 := ((x11 * R_ww * x11ᴴ).trace).re
  have hRvv_psd : R_vv.PosSemidef := hCN_cp.map_posSemidef (Matrix.posSemidef_vecMulVec_self_star v)
  have hRww_psd : R_ww.PosSemidef := hCN_cp.map_posSemidef (Matrix.posSemidef_vecMulVec_self_star w)
  have ha10_nn : 0 ≤ a10 :=
    (Complex.nonneg_iff.mp ((hRvv_psd.mul_mul_conjTranspose_same x10).trace_nonneg)).1
  have ha11_nn : 0 ≤ a11 :=
    (Complex.nonneg_iff.mp ((hRvv_psd.mul_mul_conjTranspose_same x11).trace_nonneg)).1
  have hb00_nn : 0 ≤ b00 :=
    (Complex.nonneg_iff.mp ((hRww_psd.mul_mul_conjTranspose_same x00).trace_nonneg)).1
  have hb01_nn : 0 ≤ b01 :=
    (Complex.nonneg_iff.mp ((hRww_psd.mul_mul_conjTranspose_same x01).trace_nonneg)).1
  have hp00_eq : p00 = a00 + b00 := by
    have hcwv : (x00 * R_wv * x00ᴴ).trace = 0 := by
      change ((a₀ ⊗ₖ b₀) * C_N (Matrix.vecMulVec w (star v)) *
        (a₀ ⊗ₖ b₀)ᴴ).trace = 0
      rw [hpull]
      exact (hcross 0).2.2.1
    have hcvw : (x00 * R_vw * x00ᴴ).trace = 0 := by
      change ((a₀ ⊗ₖ b₀) * C_N (Matrix.vecMulVec v (star w)) *
        (a₀ ⊗ₖ b₀)ᴴ).trace = 0
      rw [hpull]
      exact (hcross 0).1
    exact trace_filter_split_re x00 R_N R_vv R_ww R_wv R_vw hsplit hcwv hcvw
  have hp01_eq : p01 = a01 + b01 := by
    have hcwv : (x01 * R_wv * x01ᴴ).trace = 0 := by
      change ((a₀ ⊗ₖ b₁) * C_N (Matrix.vecMulVec w (star v)) *
        (a₀ ⊗ₖ b₁)ᴴ).trace = 0
      rw [hpull]
      exact (hcross 1).2.2.1
    have hcvw : (x01 * R_vw * x01ᴴ).trace = 0 := by
      change ((a₀ ⊗ₖ b₁) * C_N (Matrix.vecMulVec v (star w)) *
        (a₀ ⊗ₖ b₁)ᴴ).trace = 0
      rw [hpull]
      exact (hcross 1).1
    exact trace_filter_split_re x01 R_N R_vv R_ww R_wv R_vw hsplit hcwv hcvw
  have hp10_eq : p10 = a10 + b10 := by
    have hcwv : (x10 * R_wv * x10ᴴ).trace = 0 := by
      change ((a₁ ⊗ₖ b₀) * C_N (Matrix.vecMulVec w (star v)) *
        (a₁ ⊗ₖ b₀)ᴴ).trace = 0
      rw [hpull]
      exact (hcross 0).2.2.2
    have hcvw : (x10 * R_vw * x10ᴴ).trace = 0 := by
      change ((a₁ ⊗ₖ b₀) * C_N (Matrix.vecMulVec v (star w)) *
        (a₁ ⊗ₖ b₀)ᴴ).trace = 0
      rw [hpull]
      exact (hcross 0).2.1
    exact trace_filter_split_re x10 R_N R_vv R_ww R_wv R_vw hsplit hcwv hcvw
  have hp11_eq : p11 = a11 + b11 := by
    have hcwv : (x11 * R_wv * x11ᴴ).trace = 0 := by
      change ((a₁ ⊗ₖ b₁) * C_N (Matrix.vecMulVec w (star v)) *
        (a₁ ⊗ₖ b₁)ᴴ).trace = 0
      rw [hpull]
      exact (hcross 1).2.2.2
    have hcvw : (x11 * R_vw * x11ᴴ).trace = 0 := by
      change ((a₁ ⊗ₖ b₁) * C_N (Matrix.vecMulVec v (star w)) *
        (a₁ ⊗ₖ b₁)ᴴ).trace = 0
      rw [hpull]
      exact (hcross 1).2.1
    exact trace_filter_split_re x11 R_N R_vv R_ww R_wv R_vw hsplit hcwv hcvw
  have ha11_le_a01 : a11 ≤ a01 := by
    have h := (Complex.nonneg_iff.mp (hdiff 1).1).1
    have hsub_eq : (E₀ - E₁) ⊗ₖ F₁ = E₀ ⊗ₖ F₁ - E₁ ⊗ₖ F₁ := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp [Matrix.kroneckerMap_apply, sub_mul]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hsub_eq, Matrix.sub_mulVec,
      dotProduct_sub, Complex.sub_re] at h
    have ha01' : (star v ⬝ᵥ (E₀ ⊗ₖ F₁) *ᵥ v).re = a01 :=
      (congrArg Complex.re (hpull a₀ b₁ v v)).symm
    have ha11' : (star v ⬝ᵥ (E₁ ⊗ₖ F₁) *ᵥ v).re = a11 :=
      (congrArg Complex.re (hpull a₁ b₁ v v)).symm
    exact sub_nonneg.mp (by simpa only [ha01', ha11'] using h)
  have hb00_le_b10 : b00 ≤ b10 := by
    have h := (Complex.nonneg_iff.mp (hdiff 0).2).1
    have hsub_eq : (E₁ - E₀) ⊗ₖ F₀ = E₁ ⊗ₖ F₀ - E₀ ⊗ₖ F₀ := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp [Matrix.kroneckerMap_apply, sub_mul]
    simp only [Matrix.cons_val_zero, hsub_eq, Matrix.sub_mulVec,
      dotProduct_sub, Complex.sub_re] at h
    have hb00' : (star w ⬝ᵥ (E₀ ⊗ₖ F₀) *ᵥ w).re = b00 :=
      (congrArg Complex.re (hpull a₀ b₀ w w)).symm
    have hb10' : (star w ⬝ᵥ (E₁ ⊗ₖ F₀) *ᵥ w).re = b10 :=
      (congrArg Complex.re (hpull a₁ b₀ w w)).symm
    exact sub_nonneg.mp (by simpa only [hb10', hb00'] using h)
  have hBlockWV : (Matrix.fromBlocks R_ww R_wv R_vw R_vv).PosSemidef := by
    have hblk_in :
        (Matrix.fromBlocks
          (Matrix.vecMulVec w (star w)) (Matrix.vecMulVec w (star v))
          (Matrix.vecMulVec v (star w)) (Matrix.vecMulVec v (star v))).PosSemidef := by
      convert Matrix.posSemidef_vecMulVec_self_star (Sum.elim w v) using 1
      ext p q
      cases p <;> cases q <;> simp [Matrix.vecMulVec_apply]
    exact hCN_cp.fromBlocks_posSemidef hblk_in
  have hBlockVW : (Matrix.fromBlocks R_ww R_vw R_wv R_vv).PosSemidef :=
    hrev v w hvw
  have ha00_le : a00 ≤ p00 := by linarith only [hp00_eq, hb00_nn]
  have ha11_le : a11 ≤ p01 := by linarith only [hp01_eq, ha11_le_a01, hb01_nn]
  have hb00_le : b00 ≤ p10 := by linarith only [hp10_eq, hb00_le_b10, ha10_nn]
  have hb11_le : b11 ≤ p11 := by linarith only [hp11_eq, ha11_nn]
  exact traceNorm_four_branch_bound x00 x11 R_N R_vv R_ww R_wv R_vw
    hsplit hRvv_psd hRww_psd hBlockWV hBlockVW ha00_le ha11_le hb00_le hb11_le

/-- Four-term coherence bound on every tensor power, for arbitrary local factors.
No nonsingularity or nonzero-population assumption is required. -/
theorem QuantumInfo.traceNorm_coherence_four_term_le
    {A_in B_in A_out B_out : Type}
    [Fintype A_in] [DecidableEq A_in] [Fintype B_in] [DecidableEq B_in]
    [Fintype A_out] [DecidableEq A_out] [Fintype B_out] [DecidableEq B_out]
    {L : Matrix A_in A_in ℂ →ₗ[ℂ] Matrix A_out A_out ℂ}
    {M : Matrix B_in B_in ℂ →ₗ[ℂ] Matrix B_out B_out ℂ}
    {C S : Matrix (A_in × B_in) (A_in × B_in) ℂ →ₗ[ℂ]
      Matrix (A_out × B_out) (A_out × B_out) ℂ}
    (hL : IsKrausCP L) (hM : IsKrausCP M)
    (hC : ∀ X Y, C (X ⊗ₖ Y) = L X ⊗ₖ M Y)
    (hadd : IsKrausCP (C + S)) (hsub : IsKrausCP (C - S))
    (hcop : IsCompletelyCopositiveMap S)
    {u : A_in × B_in → ℂ}
    (hu : C (Matrix.vecMulVec u (star u)) = S (Matrix.vecMulVec u (star u)))
    (N : ℕ)
    (a₀ a₁ : Matrix (Fin N → A_out) (Fin N → A_out) ℂ)
    (b₀ b₁ : Matrix (Fin N → B_out) (Fin N → B_out) ℂ) :
    let R_N := QuantumInfo.bipartiteCopies N (C (Matrix.vecMulVec u (star u)))
    let p00 := ((Matrix.kronecker a₀ b₀) * R_N * (Matrix.kronecker a₀ b₀)ᴴ).trace.re
    let p01 := ((Matrix.kronecker a₀ b₁) * R_N * (Matrix.kronecker a₀ b₁)ᴴ).trace.re
    let p10 := ((Matrix.kronecker a₁ b₀) * R_N * (Matrix.kronecker a₁ b₀)ᴴ).trace.re
    let p11 := ((Matrix.kronecker a₁ b₁) * R_N * (Matrix.kronecker a₁ b₁)ᴴ).trace.re
    Matrix.rectangularTraceNorm ((a₀ ⊗ₖ b₀) * R_N * (a₁ ⊗ₖ b₁)ᴴ) ≤
      Real.sqrt (p00 * p01) + Real.sqrt (p10 * p11) + 2 * Real.sqrt (p01 * p10) := by
  intro R_N p00 p01 p10 p11
  let L_N := Matrix.piTensorMap (fun _ : Fin N => L)
  let M_N := Matrix.piTensorMap (fun _ : Fin N => M)
  let C_N := QuantumInfo.localTensorCopies N L M
  let u_N := QuantumInfo.bipartiteVecCopies N u
  have hCN_cp : IsKrausCP C_N := QuantumInfo.isKrausCP_localTensorCopies N hL hM
  have hLN_cp : IsKrausCP L_N := Matrix.isKrausCP_piTensorMap (fun _ => hL)
  have hMN_cp : IsKrausCP M_N := Matrix.isKrausCP_piTensorMap (fun _ => hM)
  have hR_N_eq : R_N = C_N (Matrix.vecMulVec u_N (star u_N)) :=
    (QuantumInfo.localTensorCopies_vecMulVec_eq_bipartiteCopies N L M C hC u).symm
  have hpull : ∀ (a : Matrix (Fin N → A_out) (Fin N → A_out) ℂ)
      (b : Matrix (Fin N → B_out) (Fin N → B_out) ℂ)
      (x y : (Fin N → A_in) × (Fin N → B_in) → ℂ),
      ((a ⊗ₖ b) * C_N (Matrix.vecMulVec x (star y)) * (a ⊗ₖ b)ᴴ).trace =
        star y ⬝ᵥ (Matrix.traceAdjointMap L_N (aᴴ * a) ⊗ₖ
          Matrix.traceAdjointMap M_N (bᴴ * b)) *ᵥ x := by
    intro a b x y
    rw [Matrix.trace_mul_cycle, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, QuantumInfo.trace_kronecker_mul_localTensorCopies,
      Matrix.trace_mul_comm, Matrix.trace_vecMulVec_mul]
  exact traceNorm_four_term_of_split L_N M_N C_N hLN_cp hMN_cp hCN_cp u_N R_N hR_N_eq hpull
    (fun _ _ hvw ↦ localTensorCopies_reverse_block hC hadd hsub hcop hu N hvw) a₀ a₁ b₀ b₁

/-- Sharp arbitrary-filter coherence inequality on every tensor power.
The proof amplifies the four-term estimate, without excluding zero populations. -/
theorem QuantumInfo.traceNorm_coherence_pow_four_le
    {A_in B_in A_out B_out : Type}
    [Fintype A_in] [DecidableEq A_in] [Fintype B_in] [DecidableEq B_in]
    [Fintype A_out] [DecidableEq A_out] [Fintype B_out] [DecidableEq B_out]
    {L : Matrix A_in A_in ℂ →ₗ[ℂ] Matrix A_out A_out ℂ}
    {M : Matrix B_in B_in ℂ →ₗ[ℂ] Matrix B_out B_out ℂ}
    {C S : Matrix (A_in × B_in) (A_in × B_in) ℂ →ₗ[ℂ] Matrix (A_out × B_out) (A_out × B_out) ℂ}
    (hL : IsKrausCP L) (hM : IsKrausCP M)
    (hC : ∀ X Y, C (X ⊗ₖ Y) = L X ⊗ₖ M Y)
    (hadd : IsKrausCP (C + S)) (hsub : IsKrausCP (C - S))
    (hcop : IsCompletelyCopositiveMap S)
    {u : A_in × B_in → ℂ}
    (hu : C (Matrix.vecMulVec u (star u)) = S (Matrix.vecMulVec u (star u)))
    (N : ℕ)
    (a₀ a₁ : Matrix (Fin N → A_out) (Fin N → A_out) ℂ)
    (b₀ b₁ : Matrix (Fin N → B_out) (Fin N → B_out) ℂ) :
    let R_N := QuantumInfo.bipartiteCopies N (C (Matrix.vecMulVec u (star u)))
    let p00 := ((Matrix.kronecker a₀ b₀) * R_N * (Matrix.kronecker a₀ b₀)ᴴ).trace.re
    let p01 := ((Matrix.kronecker a₀ b₁) * R_N * (Matrix.kronecker a₀ b₁)ᴴ).trace.re
    let p10 := ((Matrix.kronecker a₁ b₀) * R_N * (Matrix.kronecker a₁ b₀)ᴴ).trace.re
    let p11 := ((Matrix.kronecker a₁ b₁) * R_N * (Matrix.kronecker a₁ b₁)ᴴ).trace.re
    Matrix.rectangularTraceNorm ((a₀ ⊗ₖ b₀) * R_N * (a₁ ⊗ₖ b₁)ᴴ) ^ 4 ≤
      p00 * p01 * p10 * p11 := by
  intro R_N p00 p01 p10 p11
  have hR : (C (Matrix.vecMulVec u (star u))).PosSemidef := by
    have hp := (hadd.map_posSemidef (Matrix.posSemidef_vecMulVec_self_star u)).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    convert hp using 1
    rw [LinearMap.add_apply, ← hu]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Complex.real_smul]
    norm_num
    ring
  have hRN : R_N.PosSemidef := QuantumInfo.bipartiteCopies_posSemidef N hR
  exact QuantumInfo.traceNorm_pow_four_le_of_four_term_on_copies _ hR
    (fun n a₀ a₁ b₀ b₁ =>
      QuantumInfo.traceNorm_coherence_four_term_le hL hM hC hadd hsub hcop hu
        n a₀ a₁ b₀ b₁)
    N a₀ a₁ b₀ b₁
    (Matrix.rectangularTraceNorm_sandwich_le_sqrt_of_posSemidef hRN
      (a₀ ⊗ₖ b₀) (a₁ ⊗ₖ b₁))

/-- The sharp bound is homogeneous in the input state, including the zero multiple. -/
theorem QuantumInfo.traceNorm_coherence_pow_four_le_of_smul
    {A_in B_in A_out B_out : Type}
    [Fintype A_in] [DecidableEq A_in] [Fintype B_in] [DecidableEq B_in]
    [Fintype A_out] [DecidableEq A_out] [Fintype B_out] [DecidableEq B_out]
    {L : Matrix A_in A_in ℂ →ₗ[ℂ] Matrix A_out A_out ℂ}
    {M : Matrix B_in B_in ℂ →ₗ[ℂ] Matrix B_out B_out ℂ}
    {C S : Matrix (A_in × B_in) (A_in × B_in) ℂ →ₗ[ℂ] Matrix (A_out × B_out) (A_out × B_out) ℂ}
    (hL : IsKrausCP L) (hM : IsKrausCP M)
    (hC : ∀ X Y, C (X ⊗ₖ Y) = L X ⊗ₖ M Y)
    (hadd : IsKrausCP (C + S)) (hsub : IsKrausCP (C - S))
    (hcop : IsCompletelyCopositiveMap S)
    {u : A_in × B_in → ℂ}
    (hu : C (Matrix.vecMulVec u (star u)) = S (Matrix.vecMulVec u (star u)))
    {c : ℝ} (hc : 0 ≤ c)
    {ρ : Matrix (A_out × B_out) (A_out × B_out) ℂ}
    (hρ : ρ = (c : ℂ) • C (Matrix.vecMulVec u (star u)))
    (N : ℕ)
    (a₀ a₁ : Matrix (Fin N → A_out) (Fin N → A_out) ℂ)
    (b₀ b₁ : Matrix (Fin N → B_out) (Fin N → B_out) ℂ) :
    let R_N := QuantumInfo.bipartiteCopies N ρ
    let p00 := ((Matrix.kronecker a₀ b₀) * R_N * (Matrix.kronecker a₀ b₀)ᴴ).trace.re
    let p01 := ((Matrix.kronecker a₀ b₁) * R_N * (Matrix.kronecker a₀ b₁)ᴴ).trace.re
    let p10 := ((Matrix.kronecker a₁ b₀) * R_N * (Matrix.kronecker a₁ b₀)ᴴ).trace.re
    let p11 := ((Matrix.kronecker a₁ b₁) * R_N * (Matrix.kronecker a₁ b₁)ᴴ).trace.re
    Matrix.rectangularTraceNorm ((a₀ ⊗ₖ b₀) * R_N * (a₁ ⊗ₖ b₁)ᴴ) ^ 4 ≤
      p00 * p01 * p10 * p11 := by
  intro R_N p00 p01 p10 p11
  have hbase := QuantumInfo.traceNorm_coherence_pow_four_le hL hM hC hadd hsub hcop hu
    N a₀ a₁ b₀ b₁
  dsimp only at hbase
  let Q := QuantumInfo.bipartiteCopies N (C (Matrix.vecMulVec u (star u)))
  have hρN : R_N = ((c ^ N : ℝ) : ℂ) • Q := by
    simp only [R_N, hρ, QuantumInfo.bipartiteCopies_smul, Complex.ofReal_pow, Q]
  have hk : Matrix.rectangularTraceNorm ((a₀ ⊗ₖ b₀) * R_N * (a₁ ⊗ₖ b₁)ᴴ) =
      c ^ N * Matrix.rectangularTraceNorm ((a₀ ⊗ₖ b₀) * Q * (a₁ ⊗ₖ b₁)ᴴ) := by
    rw [hρN, Matrix.mul_smul, Matrix.smul_mul, Matrix.rectangularTraceNorm_smul,
      Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hc N)]
  have hp : ∀ x : Matrix ((Fin N → A_out) × (Fin N → B_out))
      ((Fin N → A_out) × (Fin N → B_out)) ℂ,
      (x * R_N * xᴴ).trace.re = c ^ N * (x * Q * xᴴ).trace.re := by
    intro x
    rw [hρN, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
  rw [hk, mul_pow]
  dsimp only [p00, p01, p10, p11]
  rw [hp, hp, hp, hp]
  convert mul_le_mul_of_nonneg_left hbase (pow_nonneg (pow_nonneg hc N) 4) using 1
  ring

open scoped Classical in
private theorem trace_sqrt_sandwich {β : Type*} [Fintype β]
    {D : Matrix β β ℂ} (hD : D.PosSemidef) (R : Matrix β β ℂ) :
    (CFC.sqrt D * R * (CFC.sqrt D)ᴴ).trace = (D * R).trace := by
  classical
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)).isHermitian.eq,
    Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self D hD.nonneg]
/-- Arbitrary PSD-filter version of the sharp coherence bound, for any nonnegative
multiple of the locally generated state. This includes normalized states and zero filters. -/
theorem QuantumInfo.psdFilter_traceNorm_coherence_pow_four_le
    {A_in B_in A_out B_out : Type}
    [Fintype A_in] [DecidableEq A_in] [Fintype B_in] [DecidableEq B_in]
    [Fintype A_out] [DecidableEq A_out] [Fintype B_out] [DecidableEq B_out]
    {L : Matrix A_in A_in ℂ →ₗ[ℂ] Matrix A_out A_out ℂ}
    {M : Matrix B_in B_in ℂ →ₗ[ℂ] Matrix B_out B_out ℂ}
    {C S : Matrix (A_in × B_in) (A_in × B_in) ℂ →ₗ[ℂ] Matrix (A_out × B_out) (A_out × B_out) ℂ}
    (hL : IsKrausCP L) (hM : IsKrausCP M)
    (hC : ∀ X Y, C (X ⊗ₖ Y) = L X ⊗ₖ M Y)
    (hadd : IsKrausCP (C + S)) (hsub : IsKrausCP (C - S))
    (hcop : IsCompletelyCopositiveMap S)
    {u : A_in × B_in → ℂ}
    (hu : C (Matrix.vecMulVec u (star u)) = S (Matrix.vecMulVec u (star u)))
    {c : ℝ} (hc : 0 ≤ c)
    {ρ : Matrix (A_out × B_out) (A_out × B_out) ℂ}
    (hρ : ρ = (c : ℂ) • C (Matrix.vecMulVec u (star u)))
    (N : ℕ)
    {X₀ X₁ : Matrix (Fin N → A_out) (Fin N → A_out) ℂ}
    {Y₀ Y₁ : Matrix (Fin N → B_out) (Fin N → B_out) ℂ}
    (hX₀ : X₀.PosSemidef) (hX₁ : X₁.PosSemidef)
    (hY₀ : Y₀.PosSemidef) (hY₁ : Y₁.PosSemidef) :
    let R_N := QuantumInfo.bipartiteCopies N ρ
    let p00 := ((X₀ ⊗ₖ Y₀) * R_N).trace.re
    let p01 := ((X₀ ⊗ₖ Y₁) * R_N).trace.re
    let p10 := ((X₁ ⊗ₖ Y₀) * R_N).trace.re
    let p11 := ((X₁ ⊗ₖ Y₁) * R_N).trace.re
    Matrix.rectangularTraceNorm (CFC.sqrt (X₀ ⊗ₖ Y₀) * R_N * CFC.sqrt (X₁ ⊗ₖ Y₁)) ^ 4 ≤
      p00 * p01 * p10 * p11 := by
  intro R_N p00 p01 p10 p11
  have h := QuantumInfo.traceNorm_coherence_pow_four_le_of_smul
    hL hM hC hadd hsub hcop hu hc hρ N
    (CFC.sqrt X₀) (CFC.sqrt X₁) (CFC.sqrt Y₀) (CFC.sqrt Y₁)
  dsimp only [Matrix.kronecker] at h
  rw [← Matrix.sqrt_kronecker hX₀ hY₀,
    ← Matrix.sqrt_kronecker hX₀ hY₁,
    ← Matrix.sqrt_kronecker hX₁ hY₀,
    ← Matrix.sqrt_kronecker hX₁ hY₁,
    trace_sqrt_sandwich (hX₀.kronecker hY₀),
    trace_sqrt_sandwich (hX₀.kronecker hY₁),
    trace_sqrt_sandwich (hX₁.kronecker hY₀),
    trace_sqrt_sandwich (hX₁.kronecker hY₁),
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (X₁ ⊗ₖ Y₁))).isHermitian.eq] at h
  exact h

/-- The full PSD-filter trace-norm coherence inequality in fourth-root form.
The nested real square roots are the nonnegative fourth root of the population product. -/
theorem QuantumInfo.psdFilter_traceNorm_coherence_le
    {A_in B_in A_out B_out : Type}
    [Fintype A_in] [DecidableEq A_in] [Fintype B_in] [DecidableEq B_in]
    [Fintype A_out] [DecidableEq A_out] [Fintype B_out] [DecidableEq B_out]
    {L : Matrix A_in A_in ℂ →ₗ[ℂ] Matrix A_out A_out ℂ}
    {M : Matrix B_in B_in ℂ →ₗ[ℂ] Matrix B_out B_out ℂ}
    {C S : Matrix (A_in × B_in) (A_in × B_in) ℂ →ₗ[ℂ] Matrix (A_out × B_out) (A_out × B_out) ℂ}
    (hL : IsKrausCP L) (hM : IsKrausCP M)
    (hC : ∀ X Y, C (X ⊗ₖ Y) = L X ⊗ₖ M Y)
    (hadd : IsKrausCP (C + S)) (hsub : IsKrausCP (C - S))
    (hcop : IsCompletelyCopositiveMap S)
    {u : A_in × B_in → ℂ}
    (hu : C (Matrix.vecMulVec u (star u)) = S (Matrix.vecMulVec u (star u)))
    {c : ℝ} (hc : 0 ≤ c)
    {ρ : Matrix (A_out × B_out) (A_out × B_out) ℂ}
    (hρ : ρ = (c : ℂ) • C (Matrix.vecMulVec u (star u)))
    (N : ℕ)
    {X₀ X₁ : Matrix (Fin N → A_out) (Fin N → A_out) ℂ}
    {Y₀ Y₁ : Matrix (Fin N → B_out) (Fin N → B_out) ℂ}
    (hX₀ : X₀.PosSemidef) (hX₁ : X₁.PosSemidef)
    (hY₀ : Y₀.PosSemidef) (hY₁ : Y₁.PosSemidef) :
    let R_N := QuantumInfo.bipartiteCopies N ρ
    let p00 := ((X₀ ⊗ₖ Y₀) * R_N).trace.re
    let p01 := ((X₀ ⊗ₖ Y₁) * R_N).trace.re
    let p10 := ((X₁ ⊗ₖ Y₀) * R_N).trace.re
    let p11 := ((X₁ ⊗ₖ Y₁) * R_N).trace.re
    Matrix.rectangularTraceNorm (CFC.sqrt (X₀ ⊗ₖ Y₀) * R_N * CFC.sqrt (X₁ ⊗ₖ Y₁)) ≤
      Real.sqrt (Real.sqrt (p00 * p01 * p10 * p11)) := by
  intro R_N p00 p01 p10 p11
  have h := QuantumInfo.psdFilter_traceNorm_coherence_pow_four_le
    hL hM hC hadd hsub hcop hu hc hρ N hX₀ hX₁ hY₀ hY₁
  dsimp only at h
  have hp : 0 ≤ p00 * p01 * p10 * p11 :=
    le_trans (pow_nonneg (Matrix.rectangularTraceNorm_nonneg _) 4) h
  apply (Real.le_sqrt (Matrix.rectangularTraceNorm_nonneg _) (Real.sqrt_nonneg _)).mpr
  apply (Real.le_sqrt (sq_nonneg _) hp).mpr
  simpa only [← pow_mul] using h
