/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.BipartiteCopies
import QICLean.Channel.Entanglement.GeneralCoherence
import QICLean.Channel.Entanglement.LocalTensorCopies
import QICLean.Spectral.Projection.TwoForms
import QICLean.Channel.Entanglement.CoherenceAmplification
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.TraceNormAbs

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

@[expose] public section

open Matrix Finset
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

/-- The trace-norm block estimate specialized to a single positive matrix. -/
theorem Matrix.traceNorm_sandwich_le_sqrt_of_posSemidef
    {β : Type*} [Fintype β] [DecidableEq β]
    {R : Matrix β β ℂ} (hR : R.PosSemidef) (A B : Matrix β β ℂ) :
    traceNorm (A * R * Bᴴ) ≤
      Real.sqrt ((A * R * Aᴴ).trace.re * (B * R * Bᴴ).trace.re) := by
  have hblk : (Matrix.fromBlocks R R R R).PosSemidef := by
    convert hR.submatrix (Sum.elim id id) using 1
    ext p q
    cases p <;> cases q <;> rfl
  exact Matrix.traceNorm_sandwich_le_sqrt_of_fromBlocks_posSemidef hblk A B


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
    Matrix.traceNorm (X * R * Yᴴ) ≤
      Real.sqrt (p00 * p01) + Real.sqrt (p10 * p11) + 2 * Real.sqrt (p01 * p10) := by
  have hnonneg (M F : Matrix n n ℂ) (hM : M.PosSemidef) : 0 ≤ (F * M * Fᴴ).trace.re :=
    (Complex.nonneg_iff.mp (hM.mul_mul_conjTranspose_same F).trace_nonneg).1
  have h1 := (Matrix.traceNorm_sandwich_le_sqrt_of_posSemidef hA X Y).trans
    (Real.sqrt_le_sqrt (mul_le_mul h00 h01 (hnonneg A Y hA) ((hnonneg A X hA).trans h00)))
  have h2 := (Matrix.traceNorm_sandwich_le_sqrt_of_posSemidef hB X Y).trans
    (Real.sqrt_le_sqrt (mul_le_mul h10 h11 (hnonneg B Y hB) ((hnonneg B X hB).trans h10)))
  have hCross : Real.sqrt ((X * B * Xᴴ).trace.re * (Y * A * Yᴴ).trace.re) ≤
      Real.sqrt (p01 * p10) := by
    rw [mul_comm p01 p10]
    exact Real.sqrt_le_sqrt (mul_le_mul h10 h01 (hnonneg A Y hA) ((hnonneg B X hB).trans h10))
  have h3 := (Matrix.traceNorm_sandwich_le_sqrt_of_fromBlocks_posSemidef hC X Y).trans
    hCross
  have h4 := (Matrix.traceNorm_sandwich_le_sqrt_of_fromBlocks_posSemidef hD X Y).trans
    hCross
  rw [hR, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
    Matrix.add_mul, Matrix.add_mul, Matrix.add_mul]
  calc
    _ ≤ Matrix.traceNorm (X * A * Yᴴ) + Matrix.traceNorm (X * B * Yᴴ) +
        Matrix.traceNorm (X * C * Yᴴ) + Matrix.traceNorm (X * D * Yᴴ) := by
      have ha := Matrix.traceNorm_add_le (X * A * Yᴴ) (X * B * Yᴴ)
      have hb := Matrix.traceNorm_add_le (X * A * Yᴴ + X * B * Yᴴ) (X * C * Yᴴ)
      have hc := Matrix.traceNorm_add_le
        (X * A * Yᴴ + X * B * Yᴴ + X * C * Yᴴ) (X * D * Yᴴ)
      linarith only [ha, hb, hc]
    _ ≤ _ := by linarith only [h1, h2, h3, h4]

private theorem localTensorCopies_reverse_block
    {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Finite A'] [Finite B']
    {L : Matrix A A ℂ →ₗ[ℂ] Matrix A' A' ℂ} {M : Matrix B B ℂ →ₗ[ℂ] Matrix B' B' ℂ}
    {C S : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (A' × B') (A' × B') ℂ}
    (hC : ∀ X Y, C (X ⊗ₖ Y) = L X ⊗ₖ M Y)
    (hadd : IsCPMap (C + S)) (hsub : IsCPMap (C - S))
    (hcop : IsCompletelyCopositiveMap S)
    {u : A × B → ℂ} (hu : C (vecMulVec u (star u)) = S (vecMulVec u (star u)))
    (N : ℕ) {v w : (Fin N → A) × (Fin N → B) → ℂ}
    (hvw : v + w = QuantumInfo.bipartiteVecCopies N u) :
    let C_N := QuantumInfo.localTensorCopies N L M
    (fromBlocks (C_N (vecMulVec w (star w))) (C_N (vecMulVec v (star w)))
      (C_N (vecMulVec w (star v))) (C_N (vecMulVec v (star v)))).PosSemidef := by
  classical
  let := Fintype.ofFinite A'
  let := Fintype.ofFinite B'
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
    {A B A' B' : Type*} [Fintype A] [Fintype B]
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (L_N : Matrix A A ℂ →ₗ[ℂ] Matrix A' A' ℂ)
    (M_N : Matrix B B ℂ →ₗ[ℂ] Matrix B' B' ℂ)
    (C_N : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (A' × B') (A' × B') ℂ)
    (hLN_cp : IsCPMap L_N) (hMN_cp : IsCPMap M_N) (hCN_cp : IsCPMap C_N)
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
    traceNorm ((a₀ ⊗ₖ b₀) * R_N * (a₁ ⊗ₖ b₁)ᴴ) ≤
      Real.sqrt (p00 * p01) + Real.sqrt (p10 * p11) + 2 * Real.sqrt (p01 * p10) := by
  intro p00 p01 p10 p11
  have hE (a : Matrix A' A' ℂ) : (traceAdjointMap L_N (aᴴ * a)).PosSemidef :=
    hLN_cp.traceAdjointMap.map_posSemidef (Matrix.posSemidef_conjTranspose_mul_self a)
  have hF (b : Matrix B' B' ℂ) : (traceAdjointMap M_N (bᴴ * b)).PosSemidef :=
    hMN_cp.traceAdjointMap.map_posSemidef (Matrix.posSemidef_conjTranspose_mul_self b)
  obtain ⟨v, w, hvw, hcross, hdiff⟩ :=
    Matrix.exists_twoForms_bipartite_split (hE a₀) (hE a₁) u_N
      (fun j : Fin 2 ↦ traceAdjointMap M_N ((![b₀, b₁] j)ᴴ * ![b₀, b₁] j)) (fun _ ↦ hF _)
  let R (x y : A × B → ℂ) := C_N (vecMulVec x (star y))
  -- The population of the filter `X` in the branch `x`.
  let q (X : Matrix (A' × B') (A' × B') ℂ) (x : A × B → ℂ) : ℝ := (X * R x x * Xᴴ).trace.re
  have hR (x : A × B → ℂ) : (R x x).PosSemidef :=
    hCN_cp.map_posSemidef (Matrix.posSemidef_vecMulVec_self_star x)
  have hq (X : Matrix (A' × B') (A' × B') ℂ) (x : A × B → ℂ) : 0 ≤ q X x :=
    (Complex.nonneg_iff.mp ((hR x).mul_mul_conjTranspose_same X).trace_nonneg).1
  have hsplit : R_N = R v v + R w w + R w v + R v w := by
    rw [hR_N_eq, ← hvw, star_add, Matrix.add_vecMulVec, Matrix.vecMulVec_add, Matrix.vecMulVec_add]
    simp only [map_add, R]
    abel
  have hsum {X : Matrix (A' × B') (A' × B') ℂ} (hwv : (X * R w v * Xᴴ).trace = 0)
      (hvw : (X * R v w * Xᴴ).trace = 0) : (X * R_N * Xᴴ).trace.re = q X v + q X w :=
    trace_filter_split_re X R_N _ _ _ _ hsplit hwv hvw
  have hp00 : p00 = q (a₀ ⊗ₖ b₀) v + q (a₀ ⊗ₖ b₀) w :=
    hsum ((hpull ..).trans (hcross 0).2.2.1) ((hpull ..).trans (hcross 0).1)
  have hp01 : p01 = q (a₀ ⊗ₖ b₁) v + q (a₀ ⊗ₖ b₁) w :=
    hsum ((hpull ..).trans (hcross 1).2.2.1) ((hpull ..).trans (hcross 1).1)
  have hp10 : p10 = q (a₁ ⊗ₖ b₀) v + q (a₁ ⊗ₖ b₀) w :=
    hsum ((hpull ..).trans (hcross 0).2.2.2) ((hpull ..).trans (hcross 0).2.1)
  have hp11 : p11 = q (a₁ ⊗ₖ b₁) v + q (a₁ ⊗ₖ b₁) w :=
    hsum ((hpull ..).trans (hcross 1).2.2.2) ((hpull ..).trans (hcross 1).2.1)
  have hle {a a' : Matrix A' A' ℂ} {b : Matrix B' B' ℂ} {x : A × B → ℂ}
      (h : 0 ≤ star x ⬝ᵥ ((traceAdjointMap L_N (aᴴ * a) - traceAdjointMap L_N (a'ᴴ * a')) ⊗ₖ
        traceAdjointMap M_N (bᴴ * b)) *ᵥ x) : q (a' ⊗ₖ b) x ≤ q (a ⊗ₖ b) x := by
    have hsub (E E' : Matrix A A ℂ) (F : Matrix B B ℂ) : (E - E') ⊗ₖ F = E ⊗ₖ F - E' ⊗ₖ F := by
      ext
      simp [Matrix.kroneckerMap_apply, sub_mul]
    rw [hsub, Matrix.sub_mulVec, dotProduct_sub, ← hpull, ← hpull] at h
    simpa only [Complex.sub_re, sub_nonneg] using (Complex.nonneg_iff.mp h).1
  have h1 : q (a₁ ⊗ₖ b₁) v ≤ q (a₀ ⊗ₖ b₁) v := hle (hdiff 1).1
  have h0 : q (a₀ ⊗ₖ b₀) w ≤ q (a₁ ⊗ₖ b₀) w := hle (hdiff 0).2
  have hblock : (fromBlocks (R w w) (R w v) (R v w) (R v v)).PosSemidef := by
    refine hCN_cp.fromBlocks_posSemidef ?_
    convert Matrix.posSemidef_vecMulVec_self_star (Sum.elim w v) using 1
    ext p q
    cases p <;> cases q <;> simp [Matrix.vecMulVec_apply]
  exact traceNorm_four_branch_bound _ _ R_N _ _ _ _ hsplit (hR v) (hR w) hblock (hrev v w hvw)
    (hp00.symm ▸ le_add_of_nonneg_right (hq _ w))
    (hp01.symm ▸ h1.trans (le_add_of_nonneg_right (hq _ w)))
    (hp10.symm ▸ h0.trans (le_add_of_nonneg_left (hq _ v)))
    (hp11.symm ▸ le_add_of_nonneg_left (hq _ v))

open scoped Classical in
private theorem trace_sqrt_sandwich {β : Type*} [Fintype β]
    {D : Matrix β β ℂ} (hD : D.PosSemidef) (R : Matrix β β ℂ) :
    (CFC.sqrt D * R * (CFC.sqrt D)ᴴ).trace = (D * R).trace := by
  classical
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)).isHermitian.eq,
    Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self D hD.nonneg]

section ReverseBlockCertificate

/-! The hypotheses shared by the bounds below: a locally factorized completely positive map
`C = L ⊗ M` with a single-copy reverse-block certificate `S` at `u`. -/

variable {A_in B_in A_out B_out : Type}
  [Fintype A_in] [Fintype B_in]
  [Fintype A_out] [DecidableEq A_out] [Fintype B_out] [DecidableEq B_out]
  {L : Matrix A_in A_in ℂ →ₗ[ℂ] Matrix A_out A_out ℂ}
  {M : Matrix B_in B_in ℂ →ₗ[ℂ] Matrix B_out B_out ℂ}
  {C S : Matrix (A_in × B_in) (A_in × B_in) ℂ →ₗ[ℂ] Matrix (A_out × B_out) (A_out × B_out) ℂ}
  (hL : IsCPMap L) (hM : IsCPMap M)
  (hC : ∀ X Y, C (X ⊗ₖ Y) = L X ⊗ₖ M Y)
  (hadd : IsCPMap (C + S)) (hsub : IsCPMap (C - S))
  (hcop : IsCompletelyCopositiveMap S)
  {u : A_in × B_in → ℂ}
  (hu : C (Matrix.vecMulVec u (star u)) = S (Matrix.vecMulVec u (star u)))

include hL hM hC hadd hsub hcop hu

/-- Four-term coherence bound on every tensor power, for arbitrary local factors.
No nonsingularity or nonzero-population assumption is required. -/
theorem QuantumInfo.traceNorm_coherence_four_term_le
    (N : ℕ)
    (a₀ a₁ : Matrix (Fin N → A_out) (Fin N → A_out) ℂ)
    (b₀ b₁ : Matrix (Fin N → B_out) (Fin N → B_out) ℂ) :
    let R_N := QuantumInfo.bipartiteCopies N (C (Matrix.vecMulVec u (star u)))
    let p00 := ((Matrix.kronecker a₀ b₀) * R_N * (Matrix.kronecker a₀ b₀)ᴴ).trace.re
    let p01 := ((Matrix.kronecker a₀ b₁) * R_N * (Matrix.kronecker a₀ b₁)ᴴ).trace.re
    let p10 := ((Matrix.kronecker a₁ b₀) * R_N * (Matrix.kronecker a₁ b₀)ᴴ).trace.re
    let p11 := ((Matrix.kronecker a₁ b₁) * R_N * (Matrix.kronecker a₁ b₁)ᴴ).trace.re
    Matrix.traceNorm ((a₀ ⊗ₖ b₀) * R_N * (a₁ ⊗ₖ b₁)ᴴ) ≤
      Real.sqrt (p00 * p01) + Real.sqrt (p10 * p11) + 2 * Real.sqrt (p01 * p10) := by
  classical
  intro R_N p00 p01 p10 p11
  let L_N := Matrix.piTensorMap (fun _ : Fin N => L)
  let M_N := Matrix.piTensorMap (fun _ : Fin N => M)
  let C_N := QuantumInfo.localTensorCopies N L M
  let u_N := QuantumInfo.bipartiteVecCopies N u
  have hCN_cp : IsCPMap C_N := QuantumInfo.isCPMap_localTensorCopies N hL hM
  have hLN_cp : IsCPMap L_N := Matrix.isCPMap_piTensorMap (fun _ => hL)
  have hMN_cp : IsCPMap M_N := Matrix.isCPMap_piTensorMap (fun _ => hM)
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
    (N : ℕ)
    (a₀ a₁ : Matrix (Fin N → A_out) (Fin N → A_out) ℂ)
    (b₀ b₁ : Matrix (Fin N → B_out) (Fin N → B_out) ℂ) :
    let R_N := QuantumInfo.bipartiteCopies N (C (Matrix.vecMulVec u (star u)))
    let p00 := ((Matrix.kronecker a₀ b₀) * R_N * (Matrix.kronecker a₀ b₀)ᴴ).trace.re
    let p01 := ((Matrix.kronecker a₀ b₁) * R_N * (Matrix.kronecker a₀ b₁)ᴴ).trace.re
    let p10 := ((Matrix.kronecker a₁ b₀) * R_N * (Matrix.kronecker a₁ b₀)ᴴ).trace.re
    let p11 := ((Matrix.kronecker a₁ b₁) * R_N * (Matrix.kronecker a₁ b₁)ᴴ).trace.re
    Matrix.traceNorm ((a₀ ⊗ₖ b₀) * R_N * (a₁ ⊗ₖ b₁)ᴴ) ^ 4 ≤
      p00 * p01 * p10 * p11 := by
  classical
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
    (Matrix.traceNorm_sandwich_le_sqrt_of_posSemidef hRN
      (a₀ ⊗ₖ b₀) (a₁ ⊗ₖ b₁))

/-- The sharp bound is homogeneous in the input state, including the zero multiple. -/
theorem QuantumInfo.traceNorm_coherence_pow_four_le_of_smul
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
    Matrix.traceNorm ((a₀ ⊗ₖ b₀) * R_N * (a₁ ⊗ₖ b₁)ᴴ) ^ 4 ≤
      p00 * p01 * p10 * p11 := by
  classical
  intro R_N p00 p01 p10 p11
  have hbase := QuantumInfo.traceNorm_coherence_pow_four_le hL hM hC hadd hsub hcop hu
    N a₀ a₁ b₀ b₁
  dsimp only at hbase
  let Q := QuantumInfo.bipartiteCopies N (C (Matrix.vecMulVec u (star u)))
  have hρN : R_N = ((c ^ N : ℝ) : ℂ) • Q := by
    simp only [R_N, hρ, QuantumInfo.bipartiteCopies_smul, Complex.ofReal_pow, Q]
  have hk : Matrix.traceNorm ((a₀ ⊗ₖ b₀) * R_N * (a₁ ⊗ₖ b₁)ᴴ) =
      c ^ N * Matrix.traceNorm ((a₀ ⊗ₖ b₀) * Q * (a₁ ⊗ₖ b₁)ᴴ) := by
    rw [hρN, Matrix.mul_smul, Matrix.smul_mul, Matrix.traceNorm_smul,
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

/-- Arbitrary PSD-filter version of the sharp coherence bound, for any nonnegative
multiple of the locally generated state. This includes normalized states and zero filters. -/
theorem QuantumInfo.psdFilter_traceNorm_coherence_pow_four_le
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
    Matrix.traceNorm (CFC.sqrt (X₀ ⊗ₖ Y₀) * R_N * CFC.sqrt (X₁ ⊗ₖ Y₁)) ^ 4 ≤
      p00 * p01 * p10 * p11 := by
  intro R_N p00 p01 p10 p11
  have h := QuantumInfo.traceNorm_coherence_pow_four_le_of_smul
    hL hM hC hadd hsub hcop hu hc hρ N
    (CFC.sqrt X₀) (CFC.sqrt X₁) (CFC.sqrt Y₀) (CFC.sqrt Y₁)
  dsimp only [Matrix.kronecker] at h
  rw [← hX₀.sqrt_kronecker hY₀,
    ← hX₀.sqrt_kronecker hY₁,
    ← hX₁.sqrt_kronecker hY₀,
    ← hX₁.sqrt_kronecker hY₁,
    trace_sqrt_sandwich (hX₀.kronecker hY₀),
    trace_sqrt_sandwich (hX₀.kronecker hY₁),
    trace_sqrt_sandwich (hX₁.kronecker hY₀),
    trace_sqrt_sandwich (hX₁.kronecker hY₁),
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (X₁ ⊗ₖ Y₁))).isHermitian.eq] at h
  exact h

/-- The full PSD-filter trace-norm coherence inequality in fourth-root form.
The nested real square roots are the nonnegative fourth root of the population product. -/
theorem QuantumInfo.psdFilter_traceNorm_coherence_le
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
    Matrix.traceNorm (CFC.sqrt (X₀ ⊗ₖ Y₀) * R_N * CFC.sqrt (X₁ ⊗ₖ Y₁)) ≤
      Real.sqrt (Real.sqrt (p00 * p01 * p10 * p11)) := by
  intro R_N p00 p01 p10 p11
  have h := QuantumInfo.psdFilter_traceNorm_coherence_pow_four_le
    hL hM hC hadd hsub hcop hu hc hρ N hX₀ hX₁ hY₀ hY₁
  dsimp only at h
  have hp : 0 ≤ p00 * p01 * p10 * p11 :=
    le_trans (pow_nonneg (Matrix.traceNorm_nonneg _) 4) h
  apply (Real.le_sqrt (Matrix.traceNorm_nonneg _) (Real.sqrt_nonneg _)).mpr
  apply (Real.le_sqrt (sq_nonneg _) hp).mpr
  simpa only [← pow_mul] using h

end ReverseBlockCertificate
