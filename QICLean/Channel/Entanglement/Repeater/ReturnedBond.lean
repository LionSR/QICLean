/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.Repeater.Fidelity
public import QICLean.Algebra.PartialTrace
public import QICLean.Spectral.Eigenvalue.KyFanNorm
public import QICLean.Analysis.Projection.PosSemidefSupport
public import QICLean.Analysis.TraceInequality.ProductApproximation
import QICLean.Algebra.Matrix.MatrixRankBaseChange
import QICLean.Channel.Schmidt.Rank
import QICLean.Analysis.Norm.MatrixL2Contraction
import QICLean.Analysis.TraceNorm.WeightedRectangular
import QICLean.Analysis.TraceNorm.RectangularTraceNorm

/-!
# Returning a borrowed maximally entangled bond

A rank budget multiplied by the size of an extra identity cannot
reduce the relative squared error of a matrix approximation. Apply
this to the matrix whose rows and columns are the two relay sites.
It controls the trace norm after contracting the returned pair,
even when the return is imperfect.
-/

@[expose] public section

noncomputable section

namespace Matrix

open Finset ProductIsometry
open scoped Matrix Kronecker

open scoped ComplexOrder

section Weighted

private theorem weighted_top {a w : ℕ → ℝ} {N r : ℕ} {f : ℝ}
    (ha : Antitone a) (hp : ∀ i, 0 ≤ a i) (hf : 0 ≤ f)
    (hw : ∀ i, 0 ≤ w i) (hle : ∀ i, w i ≤ f)
    (hs : ∑ i ∈ range N, w i ≤ r * f) :
    ∑ i ∈ range N, a i * w i ≤ f * ∑ i ∈ range r, a i := by
  have hstep (i : ℕ) :
      a i * w i ≤ a r * w i + if i < r then f * (a i - a r) else 0 := by
    split
    · rename_i h
      nlinarith only [mul_le_mul_of_nonneg_right (hle i) (sub_nonneg.mpr (ha h.le))]
    rename_i h
    rw [add_zero]
    exact mul_le_mul_of_nonneg_right (ha (le_of_not_gt h)) (hw i)
  refine (sum_le_sum (fun i _ ↦ hstep i)).trans ?_
  rw [sum_add_distrib, ← sum_filter, ← Finset.mul_sum]
  have hh : ((range N).filter fun i ↦ i < r) ⊆ range r :=
    fun _ hi ↦ mem_range.mpr (mem_filter.mp hi).2
  have h := sum_le_sum_of_subset_of_nonneg (f := fun i ↦ f * (a i - a r)) hh
    (fun i hi _ ↦ mul_nonneg hf (sub_nonneg.mpr (ha (mem_range.mp hi).le)))
  refine (add_le_add (mul_le_mul_of_nonneg_left hs (hp _)) h).trans_eq ?_
  rw [← Finset.mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  ring

variable {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

/-- Ky Fan's bound for a positive test with operator norm at most
`f` and trace at most `r * f`. -/
theorem PosSemidef.scaled_test_le (h : A.PosSemidef) {Q : Matrix n n ℂ} {r f : ℕ}
    (hQ : Q.PosSemidef) (hu : ((f : ℂ) • (1 : Matrix n n ℂ) - Q).PosSemidef)
    (ht : Q.trace.re ≤ (r : ℝ) * f) :
    (Q * A).trace.re ≤ (f : ℝ) * h.isHermitian.kyFanNorm r := by
  let U := (h.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  let P := star U * Q * U
  have hp : P.PosSemidef := hQ.conjTranspose_mul_mul_same U
  have hm : ((f : ℂ) • (1 : Matrix n n ℂ) - P).PosSemidef := by
    have hU : Uᴴ * U = 1 := h.isHermitian.eigenvectorUnitary.property.1
    have hb := hu.conjTranspose_mul_mul_same U
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hU] at hb
    exact hb
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let w (i : ℕ) := if hi : i < Fintype.card n then
    (P (e ⟨i, hi⟩) (e ⟨i, hi⟩)).re else 0
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    unfold w
    split
    · exact (Complex.nonneg_iff.mp hp.diag_nonneg).1
    exact le_rfl
  have hle : ∀ i, w i ≤ (f : ℝ) := by
    intro i
    unfold w
    split
    · rename_i hi
      have hh := (Complex.nonneg_iff.mp (hm.diag_nonneg (i := e ⟨i, hi⟩))).1
      simpa only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
        mul_one, Complex.sub_re, Complex.natCast_re, sub_nonneg] using hh
    exact Nat.cast_nonneg _
  have hw_sum : ∑ i ∈ range (Fintype.card n), w i ≤ (r : ℝ) * f := by
    rw [Finset.sum_range w]
    simp only [w, Fin.is_lt, dite_true, Fin.eta]
    rw [e.sum_comp (fun i ↦ (P i i).re), ← Complex.re_sum]
    change P.trace.re ≤ _
    rw [show P.trace = Q.trace from h.isHermitian.conjEigenvectorUnitary_trace Q]
    exact ht
  have b := weighted_top h.descEigenvalue_antitone h.descEigenvalue_nonneg
    (Nat.cast_nonneg f) hw hle hw_sum
  apply le_trans _ b
  rw [h.isHermitian.trace_mul_re_eq_sum_eigenbasis,
    ← e.sum_comp (fun i ↦ (P i i).re * h.isHermitian.eigenvalues i),
    Finset.sum_range (fun i ↦ h.isHermitian.descEigenvalue i * w i)]
  refine le_of_eq (sum_congr rfl fun i _ ↦ ?_)
  have hg : h.isHermitian.eigenvalues (e i) = h.isHermitian.eigenvalues₀ i := by
    simp [IsHermitian.eigenvalues, e]
  simp only [hg, w, IsHermitian.descEigenvalue, Fin.is_lt, dite_true, Fin.eta, mul_comm]

variable {F : Type} [Fintype F] [DecidableEq F]

/-- Evaluating a rank-`r |F|` projection on a repeated Gram matrix
is bounded by `|F|` times the optimal rank-`r` evaluation. -/
theorem PosSemidef.trace_mul_repeat_le (h : A.PosSemidef) {r : ℕ}
    {P : Matrix (n × F) (n × F) ℂ} (hh : P.IsHermitian) (hi : P * P = P)
    (hr : P.rank ≤ r * Fintype.card F) :
    (P * (A ⊗ₖ (1 : Matrix F F ℂ))).trace.re ≤
      Fintype.card F * h.isHermitian.kyFanNorm r := by
  rw [← trace_partialTraceRight_mul]
  have hp : P.PosSemidef := by
    simpa only [hh.eq, hi] using posSemidef_conjTranspose_mul_self P
  have hc : (1 - P).PosSemidef := by
    have he : (1 - P)ᴴ * (1 - P) = 1 - P := by
      rw [conjTranspose_sub, conjTranspose_one, hh.eq, Matrix.sub_mul, one_mul,
        Matrix.mul_sub, mul_one, hi, sub_self, sub_zero]
    have hn := posSemidef_conjTranspose_mul_self (1 - P)
    rwa [he] at hn
  apply h.scaled_test_le hp.partialTraceRight
  · have he : (1 - P).partialTraceRight = (1 : Matrix (n × F) (n × F) ℂ).partialTraceRight -
        P.partialTraceRight := map_sub partialTraceRightLM 1 P
    rw [← partialTraceRight_one, ← he]
    exact hc.partialTraceRight
  rw [trace_partialTraceRight, ← hh.rank_eq_trace_re_of_idem hi]
  exact_mod_cast hr

end Weighted


section Repetition

variable {m n F : Type} [Fintype m] [Fintype n] [Fintype F] [DecidableEq F] {r : ℕ}

omit [Fintype F] [DecidableEq F] in
private theorem captured (A : Matrix m n ℂ)
    {P : Matrix m m ℂ} (hh : P.IsHermitian) (hi : P * P = P) :
    frobeniusNormSq (P * A) = (P * (A * Aᴴ)).trace.re ∧
    ((P * A)ᴴ * A).trace = (P * (A * Aᴴ)).trace := by
  rw [frobenius_gram, conjTranspose_mul, hh.eq]
  have he : Aᴴ * P * (P * A) = Aᴴ * P * A := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Aᴴ, hi]
  rw [he, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  exact ⟨rfl, rfl⟩

/-- The largest squared Hilbert--Schmidt overlap per squared norm
with a matrix of rank at most `r` grows by at most `|F|` on tensoring
the target with an identity and multiplying the rank budget by `|F|`. -/
theorem repeated_overlap {A : Matrix m n ℂ} {b : ℝ}
    (hb₀ : 0 ≤ b) (h : ∀ B : Matrix m n ℂ, B.rank ≤ r →
      ‖(Bᴴ * A).trace‖ ^ 2 ≤ b * frobeniusNormSq B)
    {T : Matrix (m × F) (n × F) ℂ} (ht : T.rank ≤ r * Fintype.card F) :
    ‖(Tᴴ * (A ⊗ₖ (1 : Matrix F F ℂ))).trace‖ ^ 2 ≤
      Fintype.card F * b * frobeniusNormSq T := by
  classical
  have ha := posSemidef_self_mul_conjTranspose A
  have hb : ha.isHermitian.kyFanNorm r ≤ b := by
    obtain ⟨P, hh, hi, hr, he⟩ := ha.isHermitian.exists_isProj_trace_eq_kyFanNorm r
    have hpr : P.rank ≤ r := by
      have hc : (P.rank : ℝ) ≤ r := by
        rw [hh.rank_eq_trace_re_of_idem hi, hr]
        exact min_le_left _ _
      exact_mod_cast hc
    have he' := h (P * A) ((rank_mul_le_left P A).trans hpr)
    obtain ⟨hx, hy⟩ := captured A hh hi
    rw [hy, hx, he] at he'
    have hn := pow_le_pow_left₀ (ha.kyFanNorm_nonneg r)
      (he.symm.trans_le (Complex.re_le_norm _)) 2
    by_contra! hlt
    have ha₀ := hb₀.trans_lt hlt
    exact (not_lt_of_ge (hn.trans he')) (by rw [sq]; exact mul_lt_mul_of_pos_right hlt ha₀)
  let P := (isHermitian_mul_conjTranspose_self T).supportProj
  have hh : P.IsHermitian := (isHermitian_mul_conjTranspose_self T).supportProj_isHermitian
  have hi : P * P = P := (isHermitian_mul_conjTranspose_self T).supportProj_idem
  have hr : P.rank ≤ r * Fintype.card F := by
    rw [show P.rank = (T * Tᴴ).rank from
      (isHermitian_mul_conjTranspose_self T).supportProj_rank]
    exact (rank_mul_le_left _ _).trans ht
  have hp : Tᴴ * P = Tᴴ := by
    have he : P * T = T := supportProj_mul_conjTranspose_mul_self T
    simpa only [conjTranspose_mul, hh.eq] using congrArg conjTranspose he
  let B := A ⊗ₖ (1 : Matrix F F ℂ)
  have hc := norm_trace_conjTranspose_mul_sq_le_frobeniusNormSq T (P * B)
  rw [← Matrix.mul_assoc, hp, (captured B hh hi).1] at hc
  have he : B * Bᴴ = (A * Aᴴ) ⊗ₖ (1 : Matrix F F ℂ) := by
    simp only [B, conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, one_mul]
  rw [he] at hc
  refine hc.trans ?_
  rw [mul_comm _ (frobeniusNormSq T)]
  exact mul_le_mul_of_nonneg_left ((ha.trace_mul_repeat_le hh hi hr).trans
    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))) (frobeniusNormSq_nonneg _)

end Repetition

end Matrix

namespace QuantumInfo.Repeater.Bridge

open Matrix Finset ProductIsometry
open scoped Matrix Kronecker

variable {D r : ℕ} {X Y L R F : Type}
  (e : Fin D ≃ X × Y) (f : Fin D ≃ L × R)

/-- Regard one operator as a matrix whose two indices label the
complete input and output of the respective relay. -/
def across (M : Matrix (Fin D) (Fin D) ℂ) : Matrix (L × X) (R × Y) ℂ :=
  of fun a b ↦ M (f.symm (a.1, b.1)) (e.symm (a.2, b.2))

/-- Retain both halves of the borrowed bond as open output legs.
The new row and column each contain the half at their own relay. -/
def acrossBond (W : F → F → Matrix (Fin D) (Fin D) ℂ) : Matrix ((L × X) × F) ((R × Y) × F) ℂ :=
  of fun a b ↦ across e f (W a.2 b.2) a.1 b.1

variable [Fintype F]

private theorem of_rank [Finite R] [Finite Y] {B : Matrix (L × X) (R × Y) ℂ} (h : B.rank ≤ r) :
    ∃ M, Length e f r M ∧ across e f M = B := by
  obtain ⟨P, Q, rfl⟩ := exists_mul_eq_of_rank_le _ h
  let A (i : Fin r) : Matrix L X ℂ := of fun l x ↦ P (l, x) i
  let C (i : Fin r) : Matrix R Y ℂ := of fun k y ↦ Q i (k, y)
  refine ⟨_, ⟨A, C, rfl⟩, ?_⟩
  ext a b
  simp only [across, of_apply, submatrix_apply, Equiv.apply_symm_apply, Matrix.sum_apply,
    kroneckerMap_apply, Matrix.mul_apply, A, C]

section Reshape

variable [Fintype X] [Fintype Y] [Fintype L] [Fintype R]

private theorem across_inner (M U : Matrix (Fin D) (Fin D) ℂ) :
    ((across e f M)ᴴ * across e f U).trace = (Mᴴ * U).trace := by
  let p : (R × Y) × (L × X) ≃ Fin D × Fin D :=
    (Equiv.prodProdProdComm R Y L X).trans
      ((Equiv.prodComm R L |>.trans f.symm).prodCongr (Equiv.prodComm Y X |>.trans e.symm))
  let a (i : Fin D × Fin D) := star (M i.1 i.2) * U i.1 i.2
  have h := p.sum_comp a
  rw [Fintype.sum_prod_type a, Fintype.sum_prod_type, sum_comm (s := univ (α := Fin D))] at h
  exact h

private theorem across_bond_inner (W T : F → F → Matrix (Fin D) (Fin D) ℂ) :
    ((acrossBond e f W)ᴴ * acrossBond e f T).trace =
      ∑ i, ∑ j, ((W i j)ᴴ * T i j).trace := by
  let a (x : (R × Y) × (L × X)) (p : F × F) :=
    star (across e f (W p.2 p.1) x.2 x.1) * across e f (T p.2 p.1) x.2 x.1
  let g := Equiv.prodProdProdComm (R × Y) F (L × X) F
  have h := g.sum_comp (fun i ↦ a i.1 i.2)
  rw [Fintype.sum_prod_type (fun i : ((R × Y) × (L × X)) × (F × F) ↦ a i.1 i.2),
    sum_comm (s := univ (α := (R × Y) × (L × X)))] at h
  simp_rw [← across_inner e f]
  rw [sum_comm]
  simp only [Fintype.sum_prod_type] at h
  simp only [Matrix.trace, Fintype.sum_prod_type, diag_apply, Matrix.mul_apply]
  exact h

private theorem across_bond_pair [DecidableEq F] (W : F → F → Matrix (Fin D) (Fin D) ℂ)
    (U : Matrix (Fin D) (Fin D) ℂ) :
    ((acrossBond e f W)ᴴ * (across e f U ⊗ₖ (1 : Matrix F F ℂ))).trace =
      ((∑ i, W i i)ᴴ * U).trace := by
  let T (i j : F) : Matrix (Fin D) (Fin D) ℂ := if i = j then U else 0
  have he : across e f U ⊗ₖ (1 : Matrix F F ℂ) = acrossBond e f T := by
    ext x y
    by_cases h : x.2 = y.2 <;> simp [acrossBond, across, T, h, Matrix.one_apply]
  rw [he, across_bond_inner, conjTranspose_sum, Matrix.sum_mul, trace_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp [T]
  intro j _ hj
  simp [T, Ne.symm hj]

end Reshape

variable [Finite X] [Finite Y] [Finite L] [Finite R]

/-- If a branch returns a full-Schmidt-rank pure bond exactly,
the rank budget for that bond cancels. Its spectrum is immaterial. -/
theorem length_of_return {A C : Matrix (Fin D) (Fin D) ℂ}
    {P : Matrix F F ℂ} (hp : P.rank = Fintype.card F)
    {W : F → F → Matrix (Fin D) (Fin D) ℂ}
    (h : (acrossBond e f W).rank ≤ r * Fintype.card F)
    {z : ℂ} (he : ∀ i j, A * W i j * C = (z * P i j) • 1)
    {i j : F} (hz : z * P i j ≠ 0) : Length e f r (W i j) := by
  have hd : A.det * (W i j).det * C.det ≠ 0 := by
    rw [← det_mul, ← det_mul, he, det_smul, det_one, mul_one]
    exact pow_ne_zero _ hz
  have ha : IsUnit A := (isUnit_iff_isUnit_det _).mpr <| isUnit_iff_ne_zero.mpr fun h₀ ↦
    hd (by rw [h₀, zero_mul, zero_mul])
  have hc : IsUnit C := (isUnit_iff_isUnit_det _).mpr <| isUnit_iff_ne_zero.mpr fun h₀ ↦
    hd (by rw [h₀, mul_zero])
  have hs (u v : F) : P i j • W u v = P u v • W i j := by
    apply ha.mul_left_cancel
    apply hc.mul_right_cancel
    rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, he, he,
      smul_smul, smul_smul]
    congr 1
    ring
  have hr : P i j • acrossBond e f W = across e f (W i j) ⊗ₖ P := by
    ext x y
    have hm := congrArg (fun M : Matrix (Fin D) (Fin D) ℂ ↦
      M (f.symm (x.1.1, y.1.1)) (e.symm (x.1.2, y.1.2))) (hs x.2 y.2)
    simpa only [acrossBond, across, of_apply, kroneckerMap_apply, Matrix.smul_apply,
      smul_eq_mul, mul_comm] using hm
  have hn : P i j ≠ 0 := fun h₀ ↦ hz (by rw [h₀, mul_zero])
  rw [← rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hn),
    hr, rank_kronecker, hp] at h
  let _ : Nonempty F := ⟨i⟩
  have hx := Nat.le_of_mul_le_mul_right h Fintype.card_pos
  obtain ⟨M, hm, heq⟩ := of_rank e f hx
  have hw : M = W i j := by
    ext a b
    have he' := congrArg (fun B ↦ B ((f a).1, (e b).1) ((f a).2, (e b).2)) heq
    simpa only [across, of_apply, Prod.mk.eta, Equiv.symm_apply_apply] using he'
  rwa [← hw]

/-- Any trace norm estimate at length `r` holds at length `r |F|`
before contracting a borrowed pair of dimension `|F|`. The right
side charges the entire operator, including the part orthogonal
to a successful return of the pair. -/
theorem trace_returned {b : ℝ} (hb : 0 ≤ b)
    (bound : ∀ M, Length e f r M → traceNorm M ^ 2 ≤ b * Relay.mass M)
    {W : F → F → Matrix (Fin D) (Fin D) ℂ} (h : (acrossBond e f W).rank ≤ r * Fintype.card F) :
    traceNorm (∑ i, W i i) ^ 2 ≤
      Fintype.card F * b * ∑ i, ∑ j, Relay.mass (W i j) := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite R
  obtain ⟨U, hu, he⟩ := exists_mem_unitaryGroup_trace_conjTranspose_mul_eq (∑ i, W i i)
  have hc : U.IsIsometry := hu.1
  have ht := repeated_overlap (A := across e f U) hb (r := r) ?_ h
  · rw [across_bond_pair, he, Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg _),
      frobenius_gram, across_bond_inner, Complex.re_sum] at ht
    simpa only [Complex.re_sum, Relay.mass] using ht
  intro B hB
  obtain ⟨M, hm, rfl⟩ := of_rank e f hB
  rw [across_inner, frobenius_gram, across_inner]
  have hs := norm_trace_conjTranspose_mul_le_traceNorm M U (IsIsometry.l2_opNorm_le_one hc)
  exact (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans (bound _ hm)


open Relay

open scoped Matrix.Norms.Frobenius in
private theorem diagonal_mass (W : F → F → Matrix (Fin D) (Fin D) ℂ) :
    mass (∑ i, W i i) ≤ Fintype.card F * ∑ i, ∑ j, mass (W i j) := by
  have hn (A : Matrix (Fin D) (Fin D) ℂ) : mass A = ‖A‖ ^ 2 :=
    (frobenius_gram A).symm
  have hs := sum_mul_sq_le_sq_mul_sq univ (fun _ : F ↦ (1 : ℝ)) (fun i ↦ ‖W i i‖)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at hs
  rw [hn]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (hs.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine sum_le_sum fun i _ ↦ ?_
  rw [← hn]
  exact single_le_sum (f := fun j ↦ mass (W i j)) (fun _ _ ↦ mass_nonneg _) (mem_univ i)

/-- A borrowed and returned identity bond does not change the
overlap coefficient. This estimate precedes any normalization of
the input pairs, the output pairs or the Kraus operators. -/
theorem returned_overlap {J : Type} [Fintype J] {b : ℝ} (hb : 0 ≤ b)
    (bound : ∀ M, Length e f r M → traceNorm M ^ 2 ≤ b * mass M)
    (A C : J → Matrix (Fin D) (Fin D) ℂ)
    (W : J → F → F → Matrix (Fin D) (Fin D) ℂ)
    (h : ∀ j, (acrossBond e f (W j)).rank ≤ r * Fintype.card F) :
    (∑ j, Complex.normSq (A j * (∑ i, W j i i) * C j).trace) ^ 3 ≤
      (Fintype.card F : ℝ) ^ 3 * b *
        (∑ j, mass (A j) * (∑ i, ∑ k, mass (W j i k)) * mass (C j)) *
        (∑ j, ∑ i, ∑ k, mass (A j * W j i k * C j)) ^ 2 := by
  rw [Finset.mul_sum]
  apply sum_cube (fun _ ↦ Complex.normSq_nonneg _)
  · intro j
    have ht : 0 ≤ ∑ i, ∑ k, mass (W j i k) :=
      sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ mass_nonneg _
    exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mass_nonneg _) ht) (mass_nonneg _))
  · intro j
    exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ mass_nonneg _
  intro j
  let B := ∑ i, W j i i
  have hm : mass (A j * B * C j) ≤
      Fintype.card F * ∑ i, ∑ k, mass (A j * W j i k * C j) := by
    simpa only [B, Matrix.mul_sum, Matrix.sum_mul] using
      diagonal_mass (fun i k ↦ A j * W j i k * C j)
  have hs := trace_returned e f hb bound (h j)
  apply (overlap (A j) B (C j)).trans
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (mass_nonneg (A j))) (mass_nonneg (C j))
  have h₂ := pow_le_pow_left₀ (mass_nonneg _) hm 2
  refine (mul_le_mul h₁ h₂ (sq_nonneg _) ?_).trans_eq ?_
  · exact (mul_nonneg (mul_nonneg (mass_nonneg _) (sq_nonneg _)) (mass_nonneg _)).trans h₁
  ring

end QuantumInfo.Repeater.Bridge
