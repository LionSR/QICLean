/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.Repeater.ReturnedArms
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Exact pair return with arbitrary Schmidt weights

Allow an arbitrary normalized full-rank coefficient matrix for the
returned bridge pair. The two terminal operators in the exact
output equation may also be changed, as long as the determinants
of their square extensions are preserved. This allows simultaneous
invertible filters on the input and output loan registers. The bound on
total squared Hilbert--Schmidt mass applies to the original operators
and allows an arbitrary postselected subset of the records.
-/

@[expose] public section

noncomputable section

namespace Matrix.Relay

open scoped Matrix ComplexOrder MatrixOrder

variable {D : ℕ}

/-- Geometric mean of the singular values versus arithmetic mean,
without fractional powers. -/
theorem volume_trace (A : Matrix (Fin D) (Fin D) ℂ) :
    (D : ℝ) ^ D * volume A ≤ (traceNorm A ^ 2) ^ D := by
  let T := CFC.sqrt (Aᴴ * A)
  have ht : T.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hd := Complex.nonneg_iff.mp ht.det_nonneg
  have he : T * T = Aᴴ * A :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg
  have hv : T.det.re ^ 2 = Complex.normSq A.det := by
    have hm := congrArg (fun M : Matrix (Fin D) (Fin D) ℂ ↦ M.det.re) he
    rw [det_mul, det_mul, det_conjTranspose, Complex.star_def, mul_comm _ A.det,
      Complex.mul_conj, Complex.ofReal_re, Complex.mul_re, ← hd.2, zero_mul, sub_zero] at hm
    exact (sq _).trans hm
  have h := pow_le_pow_left₀ (mul_nonneg (by positivity) hd.1)
    ht.pow_card_mul_det_re_le_trace_re_pow 2
  rw [mul_pow, hv, pow_right_comm T.trace.re] at h
  rw [volume, ← mul_assoc, ← sq, traceNorm_eq_re_trace_sqrt_gram]
  exact h

/-- A trace-norm deficit is also an upper bound on the weight
of an exact, postselected success. -/
theorem probability_le (hD : 0 < D) {A : Matrix (Fin D) (Fin D) ℂ}
    {p b : ℝ} (hb : 0 ≤ b) (ha : 0 < mass A)
    (hv : (p * mass A) ^ D ≤ volume A)
    (hs : traceNorm A ^ 2 ≤ b * D * mass A) : p ≤ b := by
  have hd : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  apply le_of_mul_le_mul_right _ ha
  apply le_of_mul_le_mul_left _ hd
  apply le_of_pow_le_pow_left₀ hD.ne' (by positivity)
  rw [mul_pow, ← mul_assoc (D : ℝ) b, mul_comm (D : ℝ) b]
  exact (mul_le_mul_of_nonneg_left hv (pow_pos hd _).le).trans
    ((volume_trace A).trans (pow_le_pow_left₀ (sq_nonneg _) hs _))

end Matrix.Relay

namespace QuantumInfo.Repeater.Borrowed

open Matrix Finset Bridge Matrix.Relay
open scoped Matrix Kronecker

variable {U V H K G F Z J : Type} {N r : ℕ}
  {X Y L R : Type}

/-- Coefficients of the desired pure state. Terminal labels and
borrowed arms are matched, with a separate pure state on the bridge. -/
def wave [DecidableEq (Row Z H K G)] (P : Matrix F F ℂ)
    (y : Output Z H K G F) : ℂ :=
  if (view.symm y).2.1 = (view.symm y).2.2 then
    P (view.symm y).1.1 (view.symm y).1.2 else 0

/-- The projector on a terminal pair and the returned registers. -/
def projector [Fintype Z] [Fintype H] [Fintype K] [Fintype G]
    [DecidableEq (Row Z H K G)] (P : Matrix F F ℂ) :
    Matrix (Output Z H K G F) (Output Z H K G F) ℂ :=
  (Fintype.card (Row Z H K G) : ℂ)⁻¹ • vecMulVec (wave P) (star (wave P))

section Rigidity

variable [Fintype U] [Fintype V] [Fintype H] [Fintype K] [Fintype G]
  [Fintype F] [Fintype Z] [Fintype J] [DecidableEq G] [DecidableEq K]
  [DecidableEq H] [DecidableEq (Row Z H K G)]
  (p : Fin N ≃ Row Z H K G) (q : Fin N ≃ (V × G) × H) (s : Fin N ≃ (U × G) × K)
  {P : Matrix F F ℂ} {t : ℝ}
  (T : J → Matrix ((Z × K) × G) (V × G) ℂ)
  (S : J → Matrix ((Z × H) × G) (U × G) ℂ)
  (W : J → F → F → Matrix (V × H) (U × K) ℂ)

include p q s in
omit [DecidableEq K] [DecidableEq H] [DecidableEq G] in
private theorem wave_scalar (hN : 0 < N) (hp : ∑ i, ∑ j, Complex.normSq (P i j) = 1)
    (h : Kraus.map (fun x ↦ branch (T x) (S x) (W x)) (density start) = (t : ℂ) • projector P) :
    ∃ z : J → ℂ,
      (∀ x i j a b, (branch (T x) (S x) (W x) *ᵥ packet start)
          (view ((i,j), a, b)) = z x * (if a = b then P i j else 0)) ∧
      ∑ x, Complex.normSq (z x) = (Fintype.card (V × U × G) : ℝ) * t / N := by
  let M := fun x ↦ branch (T x) (S x) (W x)
  let y : Output Z H K G F → ℂ := wave P
  have hy : ∃ a, y a ≠ 0 := by
    obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero (hp.trans_ne one_ne_zero)
    obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero hi
    let a := p ⟨0, hN⟩
    exact ⟨view ((i,j),a,a), by simpa [y, wave] using mt Complex.normSq_eq_zero.mpr hj⟩
  have hc : Fintype.card (Row Z H K G) = N :=
    (Fintype.card_congr p).symm.trans (Fintype.card_fin _)
  have hi : Fintype.card (V × U × G) ≠ 0 := by
    intro he
    have hb := (balance q s).1
    rw [he, Nat.cast_zero, mul_zero, eq_comm, sq_eq_zero_iff, Nat.cast_eq_zero] at hb
    exact hN.ne' hb
  have hk : Kraus.mapLM M (vecMulVec (packet start) (star (packet start))) =
      (((Fintype.card (V × U × G) : ℝ) * t / N : ℝ) : ℂ) • vecMulVec y (star y) := by
    change Kraus.mapLM M (density start) = (t : ℂ) • projector P at h
    rw [density, map_smul, projector, hc] at h
    rw [← smul_inv_smul₀ (Nat.cast_ne_zero.mpr hi : (Fintype.card (V × U × G) : ℂ) ≠ 0)
      (Kraus.mapLM M _), h, smul_smul, smul_smul, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast, div_eq_mul_inv,
      mul_assoc]
  have hh (a b : Output Z H K G F) :
      ∑ x, (M x *ᵥ packet start) a * star ((M x *ᵥ packet start) b) =
      (((Fintype.card (V × U × G) : ℝ) * t / N : ℝ) : ℂ) * (y a * star (y b)) := by
    have he := congrArg (fun L ↦ L a b) hk
    simpa only [Kraus.mapLM_apply, Kraus.map, mul_vecMulVec_mul_conjTranspose,
      Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul] using he
  obtain ⟨z, hz, hs⟩ := Terminal.scalar_of_correlations _ y hy hh
  refine ⟨z, ?_, hs⟩
  intro x i j a b
  simpa only [M, y, wave, Equiv.symm_apply_apply] using hz x (view ((i,j),a,b))

private theorem square_scalar (hN : 0 < N) (hp : ∑ i, ∑ j, Complex.normSq (P i j) = 1)
    (h : Kraus.map (fun x ↦ branch (T x) (S x) (W x)) (density start) = (t : ℂ) • projector P) :
    ∃ z : J → ℂ,
      (∀ x i j, receiver p q (T x) * interior q s (W x) i j * sender p s (S x) =
        (z x * P i j) • 1) ∧
      ∑ x, Complex.normSq (z x) = (Fintype.card (V × U × G) : ℝ) * t / N := by
  obtain ⟨z, hz, hsum⟩ := wave_scalar p q s T S W hN hp h
  refine ⟨z, ?_, hsum⟩
  intro x i j
  rw [product]
  ext a b
  rw [submatrix_apply, ← bent (T x) (S x) (W x), hz]
  simp [p.injective.eq_iff, Matrix.one_apply, mul_ite]

variable [Finite X] [Finite Y] [Finite L] [Finite R]

/-- A postselected exact recovery with probability `t` supplies an
interior operator of length at most `r` with normalized determinant
at least `t`. The total mass bound refers to unfiltered branches. -/
theorem witness (e : Fin N ≃ X × Y) (f : Fin N ≃ L × R) (hN : 0 < N)
    (hp : ∑ i, ∑ j, Complex.normSq (P i j) = 1) (hP : P.rank = Fintype.card F)
    (hr : ∀ x, (acrossBond e f (interior q s (W x))).rank ≤ r * Fintype.card F)
    (ht : ∑ x, frobeniusNormSq (branch (T x) (S x) (W x)) ≤ Fintype.card (Input V U G))
    (ht₀ : 0 < t)
    (T' : J → Matrix ((Z × K) × G) (V × G) ℂ)
    (S' : J → Matrix ((Z × H) × G) (U × G) ℂ)
    (ha : ∀ x, (receiver p q (T' x)).det = (receiver p q (T x)).det)
    (hc : ∀ x, (sender p s (S' x)).det = (sender p s (S x)).det)
    (h : Kraus.map (fun x ↦ branch (T' x) (S' x) (W x)) (density start) = (t : ℂ) • projector P) :
    ∃ M, Length e f r M ∧ 0 < mass M ∧ (t * mass M) ^ N ≤ volume M := by
  obtain ⟨z, he, hz⟩ := square_scalar p q s T' S' W hN hp h
  let A := fun i : J × F × F ↦ receiver p q (T i.1)
  let C := fun i : J × F × F ↦ sender p s (S i.1)
  let B := fun i : J × F × F ↦ interior q s (W i.1) i.2.1 i.2.2
  let w := fun i : J × F × F ↦ z i.1 * P i.2.1 i.2.2
  have hv (i) : (A i).det * (B i).det * (C i).det = w i ^ N := by
    unfold A B C w
    rw [← ha, ← hc, ← det_mul, ← det_mul, he, det_smul, det_one, Fintype.card_fin, mul_one]
  let I := (Fintype.card (V × U × G) : ℝ)
  have hw : ∑ i, Complex.normSq (w i) = I * t / N := by
    simp only [w, Fintype.sum_prod_type, Complex.normSq_mul, ← Finset.mul_sum, hp, mul_one]
    exact hz
  obtain ⟨hb, hi⟩ := balance q s
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hn' : I ≠ 0 := by
    intro hh
    rw [show (Fintype.card (V × U × G) : ℝ) = 0 from hh, mul_zero] at hb
    exact pow_ne_zero 2 hn hb.symm
  have hm : t * ∑ i, mass (A i) * mass (B i) * mass (C i) ≤
      (N : ℝ) ^ 3 * ∑ i, Complex.normSq (w i) := by
    rw [hw, Fintype.sum_prod_type]
    have hi' (x : J) :
        ∑ i : F × F, mass (A (x,i)) * mass (B (x,i)) * mass (C (x,i)) =
          (Fintype.card H * Fintype.card K * Fintype.card G : ℝ) *
            frobeniusNormSq (branch (T x) (S x) (W x)) := by
      rw [Fintype.sum_prod_type, ← accounting p q s]
      simp only [A, B, C, Finset.mul_sum, Finset.sum_mul]
    simp_rw [hi']
    rw [← Finset.mul_sum, pow_succ (N : ℝ) 2, mul_assoc (N ^ 2 : ℝ),
      mul_div_cancel₀ _ hn, ← hb]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ht (by positivity)) ht₀.le)
    rw [hi]
    unfold I
    exact le_of_eq (by ring)
  obtain ⟨i, hw', hM⟩ := Relay.exists_volume hN A B C w hv
    (hw.trans_ne (div_ne_zero (mul_ne_zero hn' ht₀.ne') hn)) ht₀.le hm
  exact ⟨B i, length_of_return e f hP (hr i.1) (he i.1) hw', hM⟩

end Rigidity

section Filters

/-- Action of two terminal filters on the joint state, leaving
the two relays intact. -/
def filtered {A B X : Type} [Fintype A] [Fintype B] [Fintype X] [DecidableEq X]
    (P : Matrix A A ℂ) (Q : Matrix B B ℂ)
    (σ : Matrix ((A × B) × X) ((A × B) × X) ℂ) : Matrix ((A × B) × X) ((A × B) × X) ℂ :=
  let L := (P ⊗ₖ Q) ⊗ₖ (1 : Matrix X X ℂ)
  L * σ * Lᴴ

private def adjust {A B : Type} [Fintype A] [Fintype B] (a : A ≃ B)
    (P P' : Matrix B B ℂ) (T : Matrix B A ℂ) : Matrix B A ℂ :=
  P' * T * P.submatrix a a

private theorem adjust_det {A B X : Type} [Fintype A] [Fintype B] [Finite X]
    [DecidableEq X] (a : A ≃ B) (f : Fin N ≃ B × X) (g : Fin N ≃ A × X)
    (P P' : Matrix B B ℂ) [DecidableEq B] (h : P' * P = 1) (T : Matrix B A ℂ) :
    ((adjust a P P' T ⊗ₖ (1 : Matrix X X ℂ)).submatrix f g).det =
      ((T ⊗ₖ (1 : Matrix X X ℂ)).submatrix f g).det := by
  classical
  let _ := Fintype.ofFinite X
  let R := P.submatrix a a
  let I := (1 : Matrix X X ℂ)
  have he : (adjust a P P' T ⊗ₖ I).submatrix f g =
      (P' ⊗ₖ I).submatrix f f * (T ⊗ₖ I).submatrix f g * (R ⊗ₖ I).submatrix g g := by
    rw [submatrix_mul_equiv, submatrix_mul_equiv, ← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [I, Matrix.one_mul]
    rfl
  have ht : P'.det * P.det = 1 := by rw [← det_mul, h, det_one]
  rw [he, det_mul, det_mul, det_submatrix_equiv_self, det_submatrix_equiv_self g,
    det_kronecker, det_kronecker R]
  simp only [I, R, det_one, det_submatrix_equiv_self, one_pow, mul_one]
  rw [mul_right_comm, ← mul_pow, ht, one_pow, one_mul]

variable [Fintype U] [Fintype V] [Fintype H] [Fintype K] [Fintype G]
  [Fintype F] [Fintype Z] [Fintype J]
  [DecidableEq G] [DecidableEq K] [DecidableEq H] [DecidableEq F] [DecidableEq Z]
  [DecidableEq U] [DecidableEq V]
  (a : V × G ≃ (Z × K) × G) (b : U × G ≃ (Z × H) × G)
  {P P' : Matrix ((Z × K) × G) ((Z × K) × G) ℂ}
  {Q Q' : Matrix ((Z × H) × G) ((Z × H) × G) ℂ}
  (hP : P' * P = 1) (hQ : Q' * Q = 1)
  (T : J → Matrix ((Z × K) × G) (V × G) ℂ)
  (S : J → Matrix ((Z × H) × G) (U × G) ℂ)
  (W : J → F → F → Matrix (V × H) (U × K) ℂ)

include hP hQ in
private theorem strip {σ : Matrix (Input V U G) (Input V U G) ℂ}
    {τ : Matrix (Output Z H K G F) (Output Z H K G F) ℂ}
    (h : Kraus.map (fun x ↦ branch (T x) (S x) (W x))
      (filtered (P.submatrix a a) (Q.submatrix b b) σ) = filtered P Q τ) :
    Kraus.map (fun x ↦ branch (adjust a P P' (T x)) (adjust b Q Q' (S x)) (W x)) σ = τ := by
  let R := ((P.submatrix a a) ⊗ₖ (Q.submatrix b b)) ⊗ₖ (1 : Matrix (V × U) (V × U) ℂ)
  let L := (P ⊗ₖ Q) ⊗ₖ (1 : Matrix ((H × K) × (F × F)) ((H × K) × (F × F)) ℂ)
  let D := (P' ⊗ₖ Q') ⊗ₖ (1 : Matrix ((H × K) × (F × F)) ((H × K) × (F × F)) ℂ)
  let _ : DecidableEq ((Z × K) × G) := inferInstance
  let _ : DecidableEq ((Z × H) × G) := inferInstance
  let _ : DecidableEq ((H × K) × F × F) := inferInstance
  have hi : D * L = 1 := by
    simp only [D, L, ← mul_kronecker_mul, hP, hQ, Matrix.one_mul, one_kronecker_one]
  let M := fun x ↦ branch (T x) (S x) (W x)
  have he : (fun x ↦ branch (adjust a P P' (T x)) (adjust b Q Q' (S x)) (W x)) =
      fun x ↦ D * M x * R := by
    funext x
    simp only [M, branch, adjust, D, R, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hm : Kraus.map (fun x ↦ D * M x * R) σ = D * Kraus.map M (R * σ * Rᴴ) * Dᴴ := by
    simp only [Kraus.map, Matrix.mul_sum, Matrix.sum_mul, conjTranspose_mul, Matrix.mul_assoc]
  change Kraus.map M (R * σ * Rᴴ) = L * τ * Lᴴ at h
  rw [he, hm, h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hi, Matrix.one_mul,
    Matrix.mul_assoc, ← conjTranspose_mul, hi, conjTranspose_one, Matrix.mul_one]

variable [Finite X] [Finite Y] [Finite L] [Finite R]

include hP hQ in
/-- Simultaneous invertible filtering of the two terminal spaces
preserves the normalized determinant witness, including for an
arbitrary full-rank bridge output. -/
theorem filtered_witness {t : ℝ} (p : Fin N ≃ Row Z H K G) (q : Fin N ≃ (V × G) × H)
    (s : Fin N ≃ (U × G) × K) (e : Fin N ≃ X × Y) (f : Fin N ≃ L × R) (hN : 0 < N)
    {B : Matrix F F ℂ} (hp : ∑ i, ∑ j, Complex.normSq (B i j) = 1)
    (hB : B.rank = Fintype.card F)
    (hr : ∀ x, (acrossBond e f (interior q s (W x))).rank ≤ r * Fintype.card F)
    (ht : ∑ x, frobeniusNormSq (branch (T x) (S x) (W x)) ≤ Fintype.card (Input V U G))
    (ht₀ : 0 < t)
    (h : Kraus.map (fun x ↦ branch (T x) (S x) (W x))
      (filtered (P.submatrix a a) (Q.submatrix b b) (density start)) =
        (t : ℂ) • filtered P Q (projector B)) :
    ∃ M, Length e f r M ∧ 0 < mass M ∧ (t * mass M) ^ N ≤ volume M := by
  have hs : (t : ℂ) • filtered P Q (projector B) = filtered P Q ((t : ℂ) • projector B) := by
    simp only [filtered, Matrix.mul_smul, Matrix.smul_mul]
  rw [hs] at h
  have he := strip a b hP hQ T S W h
  refine witness p q s T S W e f hN hp hB hr ht ht₀ _ _
    (fun x ↦ adjust_det a p q P P' hP (T x)) (fun x ↦ ?_) he
  let g := p.trans flip
  have hd := adjust_det b g s Q Q' hQ (S x)
  rw [← det_transpose, ← det_transpose ((S x ⊗ₖ (1 : Matrix K K ℂ)).submatrix g s)] at hd
  exact hd

end Filters

end QuantumInfo.Repeater.Borrowed
