/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.OnsiteProduct
public import QICLean.ManyBody.Sites.RegionIndependence
public import QICLean.Algebra.Kronecker.MaximallyEntangled
import QICLean.Analysis.Norm.SwapExpansion
import QICLean.Analysis.Norm.MatrixKroneckerContraction
import QICLean.Analysis.Norm.MatrixL2Contraction
import QICLean.Algebra.Combinatorics.FinSum
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.ManyBody.Sites.RegionUnion
import QICLean.ManyBody.Sites.Placement.Basic

/-!
# Sharpness of dimension bounds by exchanging two regions

The swap between disjoint regions of equal Hilbert-space dimension
`d` has ordered product norm `d`. The trace pairing gives a lower bound
of `d` even in the presence of arbitrary spectator sites. For two
single sites the on-site cost is also exactly `d`, by the Weyl expansion.
-/

@[expose] public section

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace ManyBody

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {X : Ω → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]

local notation "Op" => Matrix (Config X) (Config X) ℂ

variable {P Q : Finset Ω} {d : ℕ} (hd : Disjoint P Q)
    (e : RegionConfig X P ≃ Fin d) (f : RegionConfig X Q ≃ Fin d)

private noncomputable def embed (K : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : Op :=
  placePair hd (K.submatrix (e.prodCongr f) (e.prodCongr f))

private theorem embed_mul (K L : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    embed hd e f (K * L) = embed hd e f K * embed hd e f L := by
  rw [embed, embed, embed, ← placePair_mul, submatrix_mul_equiv]

private theorem embed_product (U V : Matrix (Fin d) (Fin d) ℂ) :
    embed hd e f (U ⊗ₖ V) = place P (U.submatrix e e) * place Q (V.submatrix f f) := by
  rw [← placePair_kronecker hd, embed]
  congr 1

private theorem embed_trace (K : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    (embed hd e f K).trace = (Fintype.card (ComplConfig X (P ∪ Q)) : ℂ) * K.trace := by
  rw [embed, placePair, trace_place, trace_submatrix_equiv, trace_submatrix_equiv]

omit [∀ x, Fintype (X x)] in
private theorem embed_one :
    embed hd e f 1 = 1 := by
  rw [embed, placePair, submatrix_one_equiv, submatrix_one_equiv, place_one]

private theorem embed_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (g : n ≃ Fin d) {U : Matrix (Fin d) (Fin d) ℂ} (hu : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    U.submatrix g g ∈ Matrix.unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hu, submatrix_one_equiv]

/-- Exchange two equally large systems in the specified coordinates,
acting as identity on the rest. -/
noncomputable def regionSwap : Op :=
  placePair hd ((swapMatrix d).submatrix (e.prodCongr f) (e.prodCongr f))

theorem regionSwap_supported :
    regionSwap hd e f ∈ supportedOperators X (P ∪ Q) :=
  place_mem_supportedOperators _

theorem regionSwap_sq : regionSwap hd e f * regionSwap hd e f = 1 := by
  change embed hd e f (swapMatrix d) * embed hd e f (swapMatrix d) = _
  rw [← embed_mul, swapMatrix_mul_self, embed_one]

omit [∀ x, Fintype (X x)] in
theorem regionSwap_isHermitian : (regionSwap hd e f).IsHermitian := by
  rw [IsHermitian, regionSwap, placePair, ← place_conjTranspose, conjTranspose_submatrix,
    conjTranspose_submatrix, swapMatrix_conjTranspose]

theorem regionSwap_mem_unitaryGroup :
    regionSwap hd e f ∈ Matrix.unitaryGroup (Config X) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, (regionSwap_isHermitian hd e f).eq,
    regionSwap_sq]

variable [NeZero d]

/-- An explicit regional decomposition into `d²` products of unitaries. -/
theorem regionSwap_expansion :
    ∃ L R : Fin d × Fin d → Op,
      (∀ p, L p ∈ supportedOperators X P) ∧
      (∀ p, L p ∈ Matrix.unitaryGroup (Config X) ℂ) ∧
      (∀ p, R p ∈ supportedOperators X Q) ∧
      (∀ p, R p ∈ Matrix.unitaryGroup (Config X) ℂ) ∧
      regionSwap hd e f = ∑ p, (d : ℂ)⁻¹ • (L p * R p) := by
  let U (p : Fin d × Fin d) := weylUnitary d p.1 p.2
  have hu (p) : U p ∈ Matrix.unitaryGroup (Fin d) ℂ := weylUnitary_mem_unitaryGroup _ _ _
  refine ⟨fun p ↦ place P ((U p).submatrix e e), fun p ↦ place Q ((U p)ᴴ.submatrix f f),
    fun _ ↦ place_mem_supportedOperators _, fun p ↦ place_mem_unitaryGroup (embed_unitary e (hu p)),
    fun _ ↦ place_mem_supportedOperators _,
    fun p ↦ place_mem_unitaryGroup (embed_unitary f (Unitary.star_mem (hu p))), ?_⟩
  rw [regionSwap, swapMatrix_eq_sum_weyl, placePair, submatrix_sum, submatrix_sum, place_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  exact (place_smul _ _).trans (congrArg (fun A : Op ↦ (d : ℂ)⁻¹ • A)
    (embed_product hd e f (U p) (U p)ᴴ))

variable [∀ x, Nonempty (X x)]

omit [NeZero d] in
private theorem recover_block {D : Finset Ω} (g : RegionConfig X D ≃ Fin d)
    {U : Matrix (Config X) (Config X) ℂ} (hU : U ∈ supportedOperators X D) :
    ∃ K : Matrix (Fin d) (Fin d) ℂ, ‖K‖ ≤ ‖U‖ ∧ U = place D (K.submatrix g g) := by
  obtain ⟨L, rfl⟩ := exists_eq_place_of_mem_supportedOperators hU
  refine ⟨L.submatrix g.symm g.symm, ?_, ?_⟩
  · rw [norm_place]
    exact norm_submatrix_equiv_le _ _
  · rw [submatrix_submatrix]
    simp

/-- The normalized trace against the swap is bounded by one on
products of contractions and attains `d` on the swap itself. -/
theorem regionSwap_dual :
    ∃ F : Op →ₗ[ℂ] ℂ, ‖F (regionSwap hd e f)‖ = d ∧
      ∀ U ∈ supportedOperators X P, ∀ V ∈ supportedOperators X Q,
        ‖F (U * V)‖ ≤ ‖U‖ * ‖V‖ := by
  let m := (Fintype.card (ComplConfig X (P ∪ Q)) : ℂ)
  have hm : m ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  let F : Op →ₗ[ℂ] ℂ :=
    (m * d)⁻¹ • (traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ (regionSwap hd e f))
  refine ⟨F, ?_, fun U hU V hV ↦ ?_⟩
  · have he : F (regionSwap hd e f) = d := by
      change (m * d)⁻¹ * (embed hd e f (swapMatrix d) * embed hd e f (swapMatrix d)).trace = _
      rw [← embed_mul, swapMatrix_mul_self, embed_trace, trace_one, Fintype.card_prod,
        Fintype.card_fin, Nat.cast_mul]
      change (m * d)⁻¹ * (m * (d * d)) = _
      field_simp
    rw [he, Complex.norm_natCast]
  · obtain ⟨A, ha, rfl⟩ := recover_block e hU
    obtain ⟨B, hb, rfl⟩ := recover_block f hV
    have ht : F (place P (A.submatrix e e) * place Q (B.submatrix f f)) =
        (d : ℂ)⁻¹ * (A * B).trace := by
      rw [← embed_product hd]
      change (m * d)⁻¹ * (embed hd e f (swapMatrix d) * embed hd e f (A ⊗ₖ B)).trace = _
      rw [← embed_mul, embed_trace, trace_swapMatrix_mul_kronecker]
      change (m * d)⁻¹ * (m * (A * B).trace) = _
      field_simp
    rw [ht, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d)))]
    have h := norm_trace_le_card_mul_norm (A * B)
    rw [Fintype.card_fin] at h
    exact h.trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul ha hb (norm_nonneg _) (norm_nonneg _))) (by positivity))

/-- Even allowing arbitrary spectators, linear scaling in the dimension
of one half is necessary for every product expansion. -/
theorem regionSwap_cost_ge {c : ℝ} (hc : HasOnsiteCost (P ∪ Q) (regionSwap hd e f) c) :
    (d : ℝ) ≤ c := by
  obtain ⟨F, he, hf⟩ := regionSwap_dual hd e f
  rw [← he]
  exact hc.norm_map_le_of_product F fun U hU hu V hV hv ↦
    (hf _ hU _ hV).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (IsIsometry.l2_opNorm_le_one (mem_unitaryGroup_iff'.mp hv))).trans
      (IsIsometry.l2_opNorm_le_one (mem_unitaryGroup_iff'.mp hu)))

private theorem sum_cost (d : ℕ) [NeZero d] :
    (∑ _p : Fin d × Fin d, ‖(d : ℂ)⁻¹‖) = (d : ℝ) := by
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, norm_inv, Complex.norm_natCast]
  rw [mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d)), mul_one]

/-- The ordered product norm of a swap is exactly the dimension
of one side, without any covering assumption. -/
theorem orderedProductNorm_regionSwap : orderedProductNorm P Q (regionSwap hd e f) = d := by
  obtain ⟨L, R, hL, hl, hR, hr, he⟩ := regionSwap_expansion hd e f
  let A (p) := (d : ℂ)⁻¹ • L p
  have hA (p) : A p ∈ supportedOperators X P := SMulMemClass.smul_mem _ (hL p)
  have ht : regionSwap hd e f = ∑ p, A p * R p := by
    rw [he]
    exact sum_congr rfl fun p _ ↦ (Matrix.smul_mul _ _ _).symm
  apply le_antisymm
  · refine (orderedProductNorm_le_of_decomp univ A R (fun p _ ↦ hA p)
      (fun p _ ↦ hR p) ht).trans ?_
    rw [← sum_cost d]
    refine sum_le_sum fun p _ ↦ ?_
    rw [show A p = (d : ℂ)⁻¹ • L p from rfl, norm_smul]
    exact (mul_le_of_le_one_right (by positivity)
      (IsIsometry.l2_opNorm_le_one (mem_unitaryGroup_iff'.mp (hr p)))).trans
      (mul_le_of_le_one_right (norm_nonneg _)
        (IsIsometry.l2_opNorm_le_one (mem_unitaryGroup_iff'.mp (hl p))))
  · have hn : (orderedDecompSet P Q (regionSwap hd e f)).Nonempty := by
      let g := (Fintype.equivFin (Fin d × Fin d)).symm
      exact ⟨_, _, fun i ↦ A (g i), fun i ↦ R (g i), fun _ ↦ hA _, fun _ ↦ hR _,
        ht.trans (g.sum_comp fun p ↦ A p * R p).symm, rfl⟩
    obtain ⟨F, hf, hb⟩ := regionSwap_dual hd e f
    rw [← hf]
    refine le_csInf hn ?_
    rintro _ ⟨_, B, C, hB, hC, heq, rfl⟩
    rw [heq, map_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ hb _ (hB i) _ (hC i))

/-- **Exact cost on two sites.** The lower bound already holds for
Hermitian unitaries supported on a pair of sites. -/
theorem regionSwap_cost_iff {x y : Ω} (h : Disjoint ({x} : Finset Ω) {y})
    (g : RegionConfig X {x} ≃ Fin d) (j : RegionConfig X {y} ≃ Fin d) (c : ℝ) :
    HasOnsiteCost ({x} ∪ {y}) (regionSwap h g j) c ↔ (d : ℝ) ≤ c := by
  refine ⟨regionSwap_cost_ge h g j, fun hc ↦ ?_⟩
  obtain ⟨L, R, hL, hl, hR, hr, he⟩ := regionSwap_expansion h g j
  rw [he]
  refine HasOnsiteCost.mono ?_ ((sum_cost d).le.trans hc)
  refine HasOnsiteCost.sum univ fun p _ ↦ ?_
  have ha := (HasOnsiteCost.of_singleton (hL p)).mono
    (IsIsometry.l2_opNorm_le_one (mem_unitaryGroup_iff'.mp (hl p)))
  have hb := (HasOnsiteCost.of_singleton (hR p)).mono
    (IsIsometry.l2_opNorm_le_one (mem_unitaryGroup_iff'.mp (hr p)))
  simpa only [mul_one] using (ha.mul hb).smul (d : ℂ)⁻¹

end ManyBody
