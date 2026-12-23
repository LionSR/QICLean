/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Positive.NPositivityChainStrict
public import QICLean.Kraus.Wielandt.ConfusabilityBilinearFlag
public import QICLean.Kraus.Wielandt.ConfusabilityGramScalarRigidity

/-!
# Gram-span rigidity at \((6, 3)\), sharp \(D = 6\) compression ceiling, and full-span lemma

For complex matrix subspaces and finite Kraus families \(K = (K_i)_{i \in \iota}\) (without trace
preservation), this file combines the scalar and non-scalar \(M_3(\mathbb{C})\) rigidity theorems
to prove the \((6, 3)\) Gram-span lower bound, the sharp \(D = 6\) projection-compression ceiling,
and the general-\(D\) full-span compression lemma. Two results hold in every dimension and are used
for \(D = 6\) and \(D = 8\): the compression of a right kernel of constant rank to a space of
injective column matrices, and the existence of an orthogonal pair \(A_0^\dagger A_1 = 0\) in a
matrix space whose Gram span is not larger than the space itself.

1. **Gram-span lower bound at \((6, 3)\):** every subspace
   \(K_P \subseteq M_{6 \times 3}(\mathbb{C})\) of dimension at least \(3\) whose nonzero elements
   all have rank \(3\) satisfies
   \(\dim_{\mathbb{C}} \operatorname{span}_{\mathbb{C}}\{A^\dagger B : A, B \in K_P\} \ge 4\).
2. **Sharp \(D = 6\) projection-compression ceiling:** by trace duality against \(S(K) \cap
   \operatorname{ran}(C \mapsto Q C Q)\), every rank-\(3\) orthogonal projection \(P\) with
   \(\dim_{\mathbb{C}} K_P \ge 3\) and constant rank \(3\) on \(K_P \setminus \{0\}\) satisfies
   \(\dim_{\mathbb{C}}\{Q Z Q : Z \in S(K)^\perp\} \le 5\).
3. **Full span at \(D = 6\):** \(\dim_{\mathbb{C}} K_P \ge 3\) and
   \(\dim_{\mathbb{C}}(Q S(K)^\perp Q) \ge 5\) force full span
   \(K_P \cdot \operatorname{ran}(Q) = \mathbb{C}^6\).

The use of these results for zero-error capacities is described in
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.exists_basisColMatrix_rightKernel`
* `Kraus.exists_orthogonal_pair_of_gramSpan_le_finrank`
* `Kraus.four_le_finrank_gramSpan_of_eq_six_three`
* `Kraus.finrank_range_projCompress_le_five_of_eq_six_of_three_le_rightKernel`
* `Kraus.span_rightKernel_eq_top_of_eq_six_of_five_le_projCompress`

## References

* R. Duan, *Super-Activation of Zero-Error Capacity of Noisy Quantum Channels*,
  arXiv:0906.2527, Lemma 1.
* T. S. Cubitt, J. Chen, A. W. Harrow, *Superactivation of the asymptotic zero-error classical
  capacity of a quantum channel*, arXiv:0906.2547.
* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators
open Matrix

namespace Kraus

local notation "Mat3" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Mat6" => Matrix (Fin 6) (Fin 6) ℂ

/-! ### Shared rank, projection, and basis-column matrix lemmas -/

open scoped ComplexOrder in
/-- A complex vector whose Hermitian self-pairing vanishes is zero. -/
lemma eq_zero_of_dotProduct_star_self_zero {n : ℕ} {v : Fin n → ℂ}
    (h : dotProduct (star v) v = 0) : v = 0 :=
  dotProduct_star_self_eq_zero.mp h

/-- The \(D \times k\) matrix whose columns are the vectors of a basis of a \(k\)-dimensional
subspace \(S \subseteq \mathbb{C}^D\). -/
def basisColMatrix {D k : ℕ} {S : Submodule ℂ (Fin D → ℂ)}
    (b : Module.Basis (Fin k) ℂ S) : Matrix (Fin D) (Fin k) ℂ :=
  Matrix.of fun i j ↦ (b j).val i

/-- Action, injectivity, and column range of `basisColMatrix b`. -/
lemma basisColMatrix_spec {D k : ℕ} {S : Submodule ℂ (Fin D → ℂ)}
    (b : Module.Basis (Fin k) ℂ S) :
    (∀ c : Fin k → ℂ, basisColMatrix b *ᵥ c = ∑ j : Fin k, c j • (b j).val) ∧
    Function.Injective (basisColMatrix b).mulVecLin ∧
    LinearMap.range (basisColMatrix b).mulVecLin = S := by
  have hmv : ∀ c : Fin k → ℂ, basisColMatrix b *ᵥ c = ∑ j : Fin k, c j • (b j).val := fun c ↦ by
    funext i; simp only [mulVec, dotProduct, basisColMatrix, of_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  have hinj : Function.Injective (basisColMatrix b).mulVecLin :=
    (injective_iff_map_eq_zero _).mpr fun c hc ↦ by
      funext j; exact Fintype.linearIndependent_iff.mp b.linearIndependent c (Subtype.ext (by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ← hmv c,
          ZeroMemClass.coe_zero] using (show basisColMatrix b *ᵥ c = 0 from hc))) j
  refine ⟨hmv, hinj, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rintro _ ⟨c, rfl⟩; rw [mulVecLin_apply, hmv]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (b j).property
  · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin,
      Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- If \(A Q = A\) and \(A\) annihilates a basis-column matrix of \(\operatorname{ran}(Q)\), then
\(A = 0\). -/
lemma eq_zero_of_mul_basisColMatrix_eq_zero {D k : ℕ} {Q A : Matrix (Fin D) (Fin D) ℂ}
    (hAQ : A * Q = A) (b : Module.Basis (Fin k) ℂ (LinearMap.range Q.mulVecLin))
    (hAV : A * basisColMatrix b = 0) : A = 0 := by
  have hVran := (basisColMatrix_spec b).2.2
  exact Matrix.ext fun i j ↦ by
    have hcol : Q.col j ∈ LinearMap.range Q.mulVecLin := ⟨Pi.single j 1, by ext a; simp⟩
    obtain ⟨c, hc⟩ := hVran.symm ▸ hcol
    have h1 : (A * Q) i j = (A *ᵥ Q.col j) i := by
      simp only [Matrix.mul_apply, mulVec, dotProduct, col_apply]
    rw [← hAQ, h1, ← hc, mulVecLin_apply, mulVec_mulVec, hAV, zero_mulVec]; rfl

/-- If \(A P = 0\) and \(\operatorname{rank}(A) = \operatorname{rank}(1 - P)\), then multiplying
\(A\) on the right by a basis-column matrix of \(\operatorname{ran}(1 - P)\) yields rank \(k\). -/
lemma rank_mul_basisColMatrix_of_mul_proj_zero {D k : ℕ} {P A : Matrix (Fin D) (Fin D) ℂ}
    (hAP : A * P = 0) (hArank : A.rank = (1 - P).rank)
    (b : Module.Basis (Fin k) ℂ (LinearMap.range (1 - P).mulVecLin)) :
    (A * basisColMatrix b).rank = k := by
  obtain ⟨_, hVinj, hVran⟩ := basisColMatrix_spec b
  have hinj : Function.Injective (A * basisColMatrix b).mulVecLin :=
    (injective_iff_map_eq_zero _).mpr fun c hc ↦ hVinj (by
      rw [map_zero]
      exact inj_on_range_of_mul_proj_zero_rank hAP hArank (basisColMatrix b *ᵥ c)
        (hVran.le ⟨c, rfl⟩) (by rw [mulVec_mulVec]; exact hc))
  have hrn := LinearMap.finrank_range_add_finrank_ker (A * basisColMatrix b).mulVecLin
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, Module.finrank_pi,
    Fintype.card_fin, Matrix.finrank_range_mulVecLin] at hrn
  exact hrn

/-- Compressing a supported matrix to a basis spanning the projection range preserves rank. -/
theorem rank_basis_compression_of_proj_supported {D k : ℕ} {Q Y : Matrix (Fin D) (Fin D) ℂ}
    {VQ : Matrix (Fin D) (Fin k) ℂ}
    (hQidem : Q * Q = Q) (hVQ_ran : LinearMap.range VQ.mulVecLin = LinearMap.range Q.mulVecLin)
    (hQYQ : Q * Y * Q = Y) : (VQᴴ * Y * VQ).rank = Y.rank := by
  have hYQ_ran : LinearMap.range (Y * VQ).mulVecLin = LinearMap.range Y.mulVecLin := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨c, rfl⟩; exact ⟨VQ *ᵥ c, by simp [mulVec_mulVec]⟩
    · rintro _ ⟨v, rfl⟩
      obtain ⟨c, hc⟩ : Q *ᵥ v ∈ LinearMap.range VQ.mulVecLin := hVQ_ran.symm ▸ ⟨v, rfl⟩
      refine ⟨c, ?_⟩
      change (Y * VQ) *ᵥ c = Y *ᵥ v
      rw [← mulVec_mulVec, show VQ *ᵥ c = Q *ᵥ v from hc, mulVec_mulVec,
        show Y * Q = Y by rw [← hQYQ, Matrix.mul_assoc, hQidem]]
  have hVQh_inj : ∀ z ∈ LinearMap.range (Y * VQ).mulVecLin, VQᴴ *ᵥ z = 0 → z = 0 := by
    intro z hz h0
    have hzQ : z ∈ LinearMap.range Q.mulVecLin := by
      rw [hYQ_ran] at hz; obtain ⟨v, rfl⟩ := hz
      exact ⟨Y *ᵥ v, by
        change Q *ᵥ (Y *ᵥ v) = Y *ᵥ v
        rw [mulVec_mulVec, show Q * Y = Y by
          rw [← hQYQ, ← Matrix.mul_assoc Q (Q * Y), ← Matrix.mul_assoc Q Q, hQidem]]⟩
    obtain ⟨c, hc⟩ : z ∈ LinearMap.range VQ.mulVecLin := hVQ_ran.symm ▸ hzQ
    refine eq_zero_of_dotProduct_star_self_zero ?_
    rw [← hc, mulVecLin_apply, star_mulVec, ← dotProduct_mulVec,
      show VQᴴ *ᵥ (VQ *ᵥ c) = 0 by rw [show VQ *ᵥ c = z from hc]; exact h0, dotProduct_zero]
  have hker_zero :
      LinearMap.ker (VQᴴ.mulVecLin.domRestrict (LinearMap.range (Y * VQ).mulVecLin)) = ⊥ := by
    rw [eq_bot_iff]; rintro ⟨z, hz⟩ h0; rw [Submodule.mem_bot]
    exact Subtype.ext (hVQh_inj z hz h0)
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (VQᴴ.mulVecLin.domRestrict (LinearMap.range (Y * VQ).mulVecLin))
  have hran_eq : LinearMap.range (VQᴴ.mulVecLin.domRestrict
      (LinearMap.range (Y * VQ).mulVecLin)) = LinearMap.range (VQᴴ * Y * VQ).mulVecLin := by
    ext u; constructor
    · rintro ⟨⟨_, ⟨c, rfl⟩⟩, rfl⟩; exact ⟨c, by simp [mulVec_mulVec, Matrix.mul_assoc]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨⟨(Y * VQ) *ᵥ c, ⟨c, rfl⟩⟩, by simp [mulVec_mulVec, Matrix.mul_assoc]⟩
  rw [hran_eq, hker_zero, finrank_bot, add_zero, hYQ_ran] at hrn
  simpa only [Matrix.finrank_range_mulVecLin] using hrn

/-- **Compression of a right kernel to an injective column matrix.** Let \(P\) be an orthogonal
projection whose complement \(Q = 1 - P\) has rank \(k\), and suppose that every nonzero \(A\) in
the right kernel \(K_P = \{A \in S_1(K) : A P = 0\}\) has rank at least \(k\). For a matrix
\(V \in M_{D \times k}(\mathbb{C})\) whose columns form a basis of \(\operatorname{ran}(Q)\), the
space \(K_P V\) has the dimension of \(K_P\), all its nonzero matrices have rank \(k\), and its Gram
span lies in \(V^\dagger (S(K) \cap Q M_D(\mathbb{C}) Q) V\); in particular a lower bound on the
rank of the nonzero matrices of \(S(K)\) holds for the Gram span as well. -/
theorem exists_basisColMatrix_rightKernel {D k r : ℕ} {ι : Type*}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) {P : Matrix (Fin D) (Fin D) ℂ}
    (hPh : Pᴴ = P) (hPidem : P * P = P) (hQk : (1 - P).rank = k)
    (hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → k ≤ A.rank)
    (hSrank : ∀ X ∈ confusabilitySpan K, X ≠ 0 → r ≤ X.rank) :
    ∃ V : Matrix (Fin D) (Fin k) ℂ,
      let KP := wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P)
      let KV := KP.map (mulRightLinearMap (Fin D) ℂ V)
      let T := gramSpan KV
      LinearMap.range V.mulVecLin = LinearMap.range (1 - P).mulVecLin ∧
      Module.finrank ℂ KV = Module.finrank ℂ KP ∧
      (∀ A ∈ KV, A ≠ 0 → A.rank = k) ∧
      T ≤ (confusabilitySpan K ⊓ LinearMap.range (rectTwoSidedMul (1 - P) (1 - P))).map
        (rectTwoSidedMul Vᴴ V) ∧
      ∀ X ∈ T, X ≠ 0 → r ≤ X.rank := by
  set Q := 1 - P
  let b := Module.finBasisOfFinrankEq ℂ (LinearMap.range Q.mulVecLin)
    ((Matrix.finrank_range_mulVecLin Q).trans hQk)
  let V := basisColMatrix b
  have hVran : LinearMap.range V.mulVecLin = LinearMap.range Q.mulVecLin :=
    (basisColMatrix_spec b).2.2
  refine ⟨V, ?_⟩
  intro KP KV T
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQidem : Q * Q = Q := by simp [Q, Matrix.mul_sub, Matrix.sub_mul, hPidem]
  have hKPQ : ∀ A ∈ KP, A * Q = A := fun A hA ↦ by
    simp [Q, Matrix.mul_sub, show A * P = 0 from hA.2]
  have hT_le : T ≤ (confusabilitySpan K ⊓ LinearMap.range (rectTwoSidedMul Q Q)).map
      (rectTwoSidedMul Vᴴ V) := by
    rw [Submodule.span_le]
    rintro _ ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, rfl⟩
    have hQAh : Q * Aᴴ = Aᴴ := by
      simpa [conjTranspose_mul, hQh] using congrArg conjTranspose (hKPQ A hA)
    refine ⟨Aᴴ * B, ⟨conjTranspose_mul_mem_confusabilitySpan K hA.1 hB.1, Aᴴ * B, by
      change Q * (Aᴴ * B) * Q = Aᴴ * B; rw [← mul_assoc, hQAh, mul_assoc, hKPQ B hB]⟩, ?_⟩
    change Vᴴ * (Aᴴ * B) * V = (A * V)ᴴ * (B * V); simp [conjTranspose_mul, Matrix.mul_assoc]
  refine ⟨hVran, ?_, ?_, hT_le, fun X hXT hXne ↦ ?_⟩
  · have hker : (KP ⊓ LinearMap.ker (mulRightLinearMap (Fin D) ℂ V) : Submodule ℂ _) = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun A hA ↦
        eq_zero_of_mul_basisColMatrix_eq_zero (hKPQ A hA.1) b hA.2
    have := finrank_map_add_inf_ker KP (mulRightLinearMap (Fin D) ℂ V)
    rwa [hker, finrank_bot, add_zero] at this
  · rintro _ ⟨A, hA, rfl⟩ hne
    have hAne : A ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hle := rank_mul_le_right A Q
    rw [hKPQ A hA] at hle
    exact rank_mul_basisColMatrix_of_mul_proj_zero hA.2
      (le_antisymm hle (hQk.trans_le (hKPrank A hA.1 hA.2 hAne))) b
  · obtain ⟨Y, ⟨hYS, Z, hZY⟩, rfl⟩ := hT_le hXT
    have hQYQ : Q * Y * Q = Y := by
      rw [← show Q * Z * Q = Y from hZY, ← Matrix.mul_assoc Q (Q * Z), ← Matrix.mul_assoc Q Q,
        hQidem, Matrix.mul_assoc, hQidem]
    change r ≤ (Vᴴ * Y * V).rank
    rw [rank_basis_compression_of_proj_supported hQidem hVran hQYQ]
    exact hSrank Y hYS fun h0 ↦ hXne (by simp [h0])

/-! ### General orthogonal-pair extraction -/

/-- **General orthogonal-pair extraction.** For any complex matrix subspace
\(K \subseteq M_{m \times n}(\mathbb{C})\) with \(\dim_{\mathbb{C}} K \ge 2\) whose Gram span
\(T = \operatorname{span}_{\mathbb{C}}\{A^\dagger B : A, B \in K\}\) satisfies
\(\dim_{\mathbb{C}} T \le \dim_{\mathbb{C}} K\), there exist nonzero \(A_0, A_1 \in K\) with
\(A_0^\dagger A_1 = 0\). -/
theorem exists_orthogonal_pair_of_gramSpan_le_finrank {m n : ℕ}
    {Ksub : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)}
    (hdim : 2 ≤ Module.finrank ℂ Ksub)
    (hgram : Module.finrank ℂ (gramSpan Ksub) ≤
        Module.finrank ℂ Ksub) :
    ∃ A₀ ∈ Ksub, ∃ A₁ ∈ Ksub, A₀ ≠ 0 ∧ A₁ ≠ 0 ∧ A₀ᴴ * A₁ = 0 := by
  set T : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) := gramSpan Ksub
  let bK := Module.finBasis ℂ Ksub
  let i0 : Fin (Module.finrank ℂ Ksub) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank ℂ Ksub) := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by
    have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
  let X := (bK i0).val; let Y := (bK i1).val
  have hXne : X ≠ 0 := fun h0 ↦ bK.ne_zero i0 (Subtype.ext h0)
  let φX : Ksub →ₗ[ℂ] T :=
    { toFun := fun Z ↦ ⟨Xᴴ * Z.val,
        Submodule.subset_span ⟨X, (bK i0).property, Z.val, Z.property, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (Matrix.mul_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (Matrix.mul_smul _ _ _) }
  let φY : Ksub →ₗ[ℂ] T :=
    { toFun := fun Z ↦ ⟨Yᴴ * Z.val,
        Submodule.subset_span ⟨Y, (bK i1).property, Z.val, Z.property, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (Matrix.mul_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (Matrix.mul_smul _ _ _) }
  by_cases hker : LinearMap.ker φX = ⊥
  · have hinjX := LinearMap.ker_eq_bot.mp hker
    have hsurjX : Function.Surjective φX := LinearMap.range_eq_top.mp
      (Submodule.eq_top_of_finrank_eq (by
        have h1 := Submodule.finrank_le (LinearMap.range φX)
        rw [LinearMap.finrank_range_of_inj hinjX] at h1 ⊢; omega))
    let eX : Ksub ≃ₗ[ℂ] T := LinearEquiv.ofBijective φX ⟨hinjX, hsurjX⟩
    have : Nontrivial Ksub := (Module.finrank_pos_iff (R := ℂ)).mp (by omega)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (eX.symm.toLinearMap.comp φY)
    obtain ⟨⟨Z, hZ⟩, hZeig⟩ := hμ.exists_hasEigenvector
    have hYZ : Yᴴ * Z = μ • (Xᴴ * Z) := by
      have h1 := congrArg eX hZeig.apply_eq_smul
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eX.apply_symm_apply, eX.map_smul]
        at h1
      exact congrArg Subtype.val h1
    let A₀ := Y - star μ • X
    have hA₀ne : A₀ ≠ 0 := fun h0 ↦ by
      have hsub : bK i1 - star μ • bK i0 = 0 := Subtype.ext h0
      have hr := congrArg (fun x ↦ bK.repr x i1) hsub
      simp only [map_sub, LinearEquiv.map_smul, map_zero, Finsupp.coe_sub, Finsupp.coe_smul,
        Finsupp.coe_zero, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, bK.repr_self,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01.symm, mul_zero, sub_zero] at hr
      exact one_ne_zero hr
    refine ⟨A₀, Ksub.sub_mem (bK i1).property (Ksub.smul_mem _ (bK i0).property), Z, hZ, hA₀ne,
      fun h0 ↦ hZeig.2 (Subtype.ext h0), ?_⟩
    rw [conjTranspose_sub, conjTranspose_smul, star_star, Matrix.sub_mul, Matrix.smul_mul,
      hYZ, sub_self]
  · obtain ⟨⟨Z, hZ⟩, hXZ, hZne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    exact ⟨X, (bK i0).property, Z, hZ, hXne, fun h0 ↦ hZne (Subtype.ext h0),
      congrArg Subtype.val hXZ⟩

/-! ### Gram-span lower bound at \((6, 3)\) -/

private lemma exists_orthogonal_pair_in_gram_slice
    {Ksub : Submodule ℂ (Matrix (Fin 6) (Fin 3) ℂ)}
    (hdim : 3 ≤ Module.finrank ℂ Ksub)
    (hgram : Module.finrank ℂ (gramSpan Ksub) ≤ 3) :
    ∃ K₃ ≤ Ksub, Module.finrank ℂ K₃ = 3 ∧
      ∃ A₁ ∈ K₃, ∃ A₂ ∈ K₃, A₁ ≠ 0 ∧ A₂ ≠ 0 ∧ A₁ᴴ * A₂ = 0 := by
  let T : Submodule ℂ Mat3 := gramSpan Ksub
  have hT3 : Module.finrank ℂ T ≤ 3 := hgram
  let bK := Module.finBasis ℂ Ksub
  let emb : Fin 3 → Fin (Module.finrank ℂ Ksub) := fun j ↦ ⟨j.val, by omega⟩
  have hK3_li : LinearIndependent ℂ (fun j : Fin 3 ↦ (bK (emb j)).val) :=
    (bK.linearIndependent.comp emb
      (fun _ _ h ↦ Fin.ext (by simpa [emb] using congrArg Fin.val h))).map'
      Ksub.subtype (Submodule.ker_subtype Ksub)
  let K3 : Submodule ℂ (Matrix (Fin 6) (Fin 3) ℂ) :=
    Submodule.span ℂ (Set.range fun j : Fin 3 ↦ (bK (emb j)).val)
  have hK3_le : K3 ≤ Ksub := Submodule.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    exact (bK (emb j)).property)
  have hK3_dim : Module.finrank ℂ K3 = 3 := by rw [finrank_span_eq_card hK3_li, Fintype.card_fin]
  have hT_le : gramSpan K3 ≤ T :=
    Submodule.span_mono fun _ ⟨A, hA, B, hB, hX⟩ ↦ ⟨A, hK3_le hA, B, hK3_le hB, hX⟩
  have hex_orth := exists_orthogonal_pair_of_gramSpan_le_finrank (Ksub := K3) (by omega)
    ((Submodule.finrank_mono hT_le).trans (hT3.trans_eq hK3_dim.symm))
  exact ⟨K3, hK3_le, hK3_dim, hex_orth⟩

/-- **Gram-span lower bound at \((6, 3)\).**
For any complex subspace \(K_P \subseteq M_{6 \times 3}(\mathbb{C})\) of dimension at least \(3\)
whose nonzero elements all have rank \(3\), the Gram span
\(\operatorname{span}_{\mathbb{C}}\{A^\dagger B : A, B \in K_P\} \subseteq M_3(\mathbb{C})\) has
dimension at least \(4\). -/
theorem four_le_finrank_gramSpan_of_eq_six_three
    {Ksub : Submodule ℂ (Matrix (Fin 6) (Fin 3) ℂ)}
    (hdim : 3 ≤ Module.finrank ℂ Ksub) (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 3) :
    4 ≤ Module.finrank ℂ (gramSpan Ksub) := by
  by_contra hlt
  set T : Submodule ℂ Mat3 := gramSpan Ksub
  have hT3 : Module.finrank ℂ T ≤ 3 := by omega
  have hTadj : ∀ X ∈ T, Xᴴ ∈ T := fun _ ↦ conjTranspose_mem_gramSpan
  have hinj_A : ∀ A ∈ Ksub, A ≠ 0 → Function.Injective A.mulVecLin := fun A hA hAne ↦ by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin, Matrix.finrank_range_mulVecLin,
      hrank A hA hAne] at hrn
    omega
  obtain ⟨K3, hK3_le, hK3_dim, hex_orth⟩ := exists_orthogonal_pair_in_gram_slice hdim hT3
  obtain ⟨A₁, hA₁3, A₂, hA₂3, hA₁ne, hA₂ne, hA₁₂⟩ := hex_orth
  obtain ⟨M, Minv, p, Ublk, hMinvM, hMMinv, hp_pos, hC₁₁, hC₁₂, hC₂₂, _,
    hUblk_Ublkh, hpart, hUblk_eq⟩ := exists_simulDiag_of_orthogonal_fullRank_pair (n := 3)
      (hinj_A A₁ (hK3_le hA₁3) hA₁ne) (hinj_A A₂ (hK3_le hA₂3) hA₂ne) hA₁₂
  let C₁ := A₁ * M; let C₂ := A₂ * M
  change C₁ᴴ * C₁ = 1 at hC₁₁
  change C₁ᴴ * C₂ = 0 at hC₁₂
  have hli12 : LinearIndependent ℂ ![A₁, A₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    have hval : c 0 • A₁ + c 1 • A₂ = 0 := by simpa [Fin.sum_univ_two] using hc
    have h1 : C₁ᴴ * ((c 0 • A₁ + c 1 • A₂) * M) = 0 := by
      rw [hval, Matrix.zero_mul, Matrix.mul_zero]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_smul, show C₁ᴴ * (A₁ * M) = 1 from hC₁₁, show C₁ᴴ * (A₂ * M) = 0 from hC₁₂,
      smul_zero, add_zero] at h1
    have hc0 : c 0 = 0 := by simpa using congrFun (congrFun h1 0) 0
    rw [hc0, zero_smul, zero_add] at hval
    have hc1 : c 1 = 0 := (smul_eq_zero.mp hval).resolve_right hA₂ne
    fin_cases j <;> assumption
  obtain ⟨A₃, hA₃3, hA₃not⟩ :
      ∃ A₃ ∈ K3, A₃ ∉ Submodule.span ℂ ({A₁, A₂} : Set (Matrix (Fin 6) (Fin 3) ℂ)) := by
    by_contra hall; push Not at hall
    have h2 : Module.finrank ℂ
        (Submodule.span ℂ ({A₁, A₂} : Set (Matrix (Fin 6) (Fin 3) ℂ))) = 2 := by
      rw [show ({A₁, A₂} : Set _) = Set.range ![A₁, A₂] by ext x; simp [or_comm],
        finrank_span_eq_card hli12, Fintype.card_fin]
    have := Submodule.finrank_mono (show K3 ≤ _ from hall); omega
  have hli123 : ∀ c₁ c₂ : ℂ, A₃ - c₁ • A₁ - c₂ • A₂ ≠ 0 := fun c₁ c₂ h0 ↦ hA₃not <| by
    have hEq : A₃ = c₁ • A₁ + c₂ • A₂ := by
      have := eq_of_sub_eq_zero h0; rw [sub_eq_iff_eq_add] at this; rw [this, add_comm]
    rw [hEq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
  let P : Mat3 := diagonal fun j ↦ (p j : ℂ)
  let Pinv : Mat3 := diagonal fun j ↦ ((p j)⁻¹ : ℂ)
  let P2 : Mat3 := diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)
  change C₂ᴴ * C₂ = P2 at hC₂₂
  change Ublk * Ublkᴴ = C₁ * C₁ᴴ + (C₂ * Pinv) * (C₂ * Pinv)ᴴ at hpart
  have hPinv_eq : Pinv = diagonal fun j ↦ (((p j)⁻¹ : ℝ) : ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [Pinv, hij]
  have hPinvP : Pinv * P = 1 := by
    rw [hPinv_eq]; exact diagonal_inv_mul_ofReal fun j ↦ (hp_pos j).ne'
  have hP2_eq : P * P = P2 := by
    rw [diagonal_mul_diagonal_ofReal]; congr 1; funext j; simp [sq]
  have hPinv_h : Pinvᴴ = Pinv := by
    rw [hPinv_eq]; exact diagonal_conjTranspose_ofReal fun j ↦ (p j)⁻¹
  let C₃ := A₃ * M
  let U : Mat3 := C₁ᴴ * C₃; let V : Mat3 := Pinv * (C₂ᴴ * C₃)
  have hC₃₃ : C₃ᴴ * C₃ = Uᴴ * U + Vᴴ * V := by
    calc C₃ᴴ * C₃ = C₃ᴴ * (Ublk * Ublkᴴ) * C₃ := by rw [hUblk_Ublkh, Matrix.mul_one]
      _ = C₃ᴴ * C₁ * (C₁ᴴ * C₃) + C₃ᴴ * (C₂ * Pinv) * ((C₂ * Pinv)ᴴ * C₃) := by
            rw [hpart, Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * U + Vᴴ * V := by
            simp only [U, V, conjTranspose_mul, conjTranspose_conjTranspose, hPinv_h,
              Matrix.mul_assoc]
  have hno_UV : ∀ v : Fin 3 → ℂ, v ≠ 0 →
      ¬ ((∃ μ : ℂ, U *ᵥ v = μ • v) ∧ (∃ ν : ℂ, (Pinv * V) *ᵥ v = ν • v)) :=
    fun v hv ⟨⟨μ, hμ⟩, ⟨ν, hν⟩⟩ ↦ by
      let y : Fin 6 → ℂ := (C₃ - μ • C₁ - ν • C₂) *ᵥ v
      have hy1 : C₁ᴴ *ᵥ y = 0 := by
        simp only [y, sub_mulVec, smul_mulVec, mulVec_sub, mulVec_smul, mulVec_mulVec, hC₁₁,
          hC₁₂, zero_mulVec, smul_zero, sub_zero, one_mulVec]
        exact sub_eq_zero.mpr hμ
      have hy2 : (C₂ * Pinv)ᴴ *ᵥ y = 0 := by
        have hC21 : C₂ᴴ * C₁ = 0 := by simpa [conjTranspose_mul] using congrArg conjTranspose hC₁₂
        have hPVv : V *ᵥ v = ν • (P *ᵥ v) := by
          simpa [mulVec_mulVec, ← mul_assoc, mul_eq_one_comm.mp hPinvP, mulVec_smul] using
            congrArg (P *ᵥ ·) hν
        have h1 : (C₂ * Pinv)ᴴ * C₃ = V := by
          simp only [V, conjTranspose_mul, hPinv_h, Matrix.mul_assoc]
        have h2 : (C₂ * Pinv)ᴴ * C₁ = 0 := by
          rw [conjTranspose_mul, Matrix.mul_assoc, hC21, mul_zero]
        have h3 : (C₂ * Pinv)ᴴ * C₂ = P := by
          rw [conjTranspose_mul, hPinv_h, Matrix.mul_assoc, hC₂₂, ← hP2_eq, ← mul_assoc,
            hPinvP, one_mul]
        simp only [y, sub_mulVec, smul_mulVec, mulVec_sub, mulVec_smul, mulVec_mulVec, h1, h2, h3,
          zero_mulVec, smul_zero, sub_zero]
        exact sub_eq_zero.mpr hPVv
      have hUhy : Ublkᴴ *ᵥ y = 0 := by
        ext a; by_cases ha : a.val < 3
        · have h := congrFun hy1 ⟨a.val, ha⟩
          simp only [mulVec, dotProduct, conjTranspose_apply, Pi.zero_apply] at h ⊢
          simpa only [hUblk_eq, ha, ↓reduceDIte] using h
        · have h := congrFun hy2 ⟨a.val - 3, by omega⟩
          simp only [mulVec, dotProduct, conjTranspose_apply, Pi.zero_apply] at h ⊢
          simpa only [hUblk_eq, ha, ↓reduceDIte] using h
      have hy0 : y = 0 := by simpa [mulVec_mulVec, hUblk_Ublkh] using congrArg (Ublk *ᵥ ·) hUhy
      have hMv : M *ᵥ v ≠ 0 := fun h0 ↦ hv (by
        simpa [mulVec_mulVec, hMinvM] using congrArg (Minv *ᵥ ·) h0)
      have hcomb_v : (A₃ - μ • A₁ - ν • A₂) *ᵥ (M *ᵥ v) = 0 := by
        rw [mulVec_mulVec, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul]
        exact hy0
      exact hMv (hinj_A _ (hK3_le (K3.sub_mem (K3.sub_mem hA₃3 (K3.smul_mem _ hA₁3))
        (K3.smul_mem _ hA₂3))) (hli123 μ ν) (by rw [mulVecLin_apply, hcomb_v, map_zero]))
  let eM : Mat3 ≃ₗ[ℂ] Mat3 :=
    { toFun := fun X ↦ Mᴴ * X * M
      invFun := fun X ↦ Minvᴴ * X * Minv
      left_inv := fun X ↦ by
        calc Minvᴴ * (Mᴴ * X * M) * Minv = (M * Minv)ᴴ * X * (M * Minv) := by
              simp only [conjTranspose_mul, mul_assoc]
          _ = X := by rw [hMMinv, conjTranspose_one, one_mul, mul_one]
      right_inv := fun X ↦ by
        calc Mᴴ * (Minvᴴ * X * Minv) * M = (Minv * M)ᴴ * X * (Minv * M) := by
              simp only [conjTranspose_mul, mul_assoc]
          _ = X := by rw [hMinvM, conjTranspose_one, one_mul, mul_one]
      map_add' := fun _ _ ↦ by simp [mul_add, add_mul]
      map_smul' := fun _ _ ↦ by simp }
  let T' : Submodule ℂ Mat3 := T.map eM.toLinearMap
  have hT'3 : Module.finrank ℂ T' ≤ 3 := by rwa [LinearEquiv.finrank_map_eq]
  have hT'adj : ∀ X ∈ T', Xᴴ ∈ T' := by
    rintro _ ⟨X, hX, rfl⟩; exact ⟨Xᴴ, hTadj X hX, by simp [eM, conjTranspose_mul, mul_assoc]⟩
  have hmemT' : ∀ {A B : Matrix (Fin 6) (Fin 3) ℂ}, A ∈ Ksub → B ∈ Ksub →
      (A * M)ᴴ * (B * M) ∈ T' := fun {A B} hA hB ↦
    ⟨Aᴴ * B, Submodule.subset_span ⟨A, hA, B, hB, rfl⟩,
      by simp [eM, conjTranspose_mul, Matrix.mul_assoc]⟩
  have hI_T' : (1 : Mat3) ∈ T' := hC₁₁ ▸ hmemT' (hK3_le hA₁3) (hK3_le hA₁3)
  have hP2_T' : P2 ∈ T' := hC₂₂ ▸ hmemT' (hK3_le hA₂3) (hK3_le hA₂3)
  have hU_T' : U ∈ T' := hmemT' (hK3_le hA₁3) (hK3_le hA₃3)
  have hPV_T' : P * V ∈ T' := by
    rw [show P * V = C₂ᴴ * C₃ by simp only [V, ← mul_assoc, mul_eq_one_comm.mp hPinvP, one_mul]]
    exact hmemT' (hK3_le hA₂3) (hK3_le hA₃3)
  have hquad_T' : Uᴴ * U + Vᴴ * V ∈ T' := hC₃₃ ▸ hmemT' (hK3_le hA₃3) (hK3_le hA₃3)
  by_cases hnon : ∃ i j : Fin 3, p i ≠ p j
  · obtain ⟨v, hv, hUv, hVv⟩ := exists_common_eigenvector_of_nonscalar_gramSpan_le_three
      hT'3 hT'adj hp_pos hnon hI_T' hP2_T' hU_T' hPV_T' hquad_T'
    exact hno_UV v hv ⟨hUv, hVv⟩
  · push Not at hnon
    have hP_smul : P = (p 0 : ℂ) • (1 : Mat3) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [P, hnon i 0]
      · simp [P, hij]
    have hPinv_smul : Pinv = ((p 0)⁻¹ : ℂ) • (1 : Mat3) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Pinv, hnon i 0]
      · simp [Pinv, hij]
    have hp0ne : (p 0 : ℂ) ≠ 0 := by exact_mod_cast (hp_pos 0).ne'
    have hV_T' : V ∈ T' := by
      rw [hP_smul, Matrix.smul_mul, one_mul] at hPV_T'
      have hsm := T'.smul_mem ((p 0 : ℂ)⁻¹) hPV_T'
      rwa [smul_smul, inv_mul_cancel₀ hp0ne, one_smul] at hsm
    obtain ⟨v, hv, hUv, ⟨ν, hVv⟩⟩ :=
      exists_common_eigenvector_of_scalar_gramSpan_le_three hT'3 hT'adj hI_T' hU_T' hV_T' hquad_T'
    exact hno_UV v hv ⟨hUv, ⟨((p 0)⁻¹ : ℂ) * ν, by
      rw [hPinv_smul, Matrix.smul_mul, one_mul, smul_mulVec, hVv, smul_smul]⟩⟩

/-! ### Sharp \(D = 6\) projection-compression ceiling and general-\(D\) full-span lemma -/

/-- **Sharp \(D = 6\) projection-compression ceiling (without trace preservation).**
For a rank-\(3\) orthogonal projection \(P \in M_6(\mathbb{C})\) with complement \(Q = 1 - P\), if
every nonzero matrix in \(K_P = \{A \in S_1(K) : A P = 0\}\) has rank \(3\) and
\(\dim_{\mathbb{C}} K_P \ge 3\), then
\(\dim_{\mathbb{C}}\{Q Z Q : Z \in S(K)^\perp\} \le 5\). -/
theorem finrank_range_projCompress_le_five_of_eq_six_of_three_le_rightKernel {ι : Type*}
    (K : ι → Mat6)
    {P : Mat6} (hPh : Pᴴ = P) (hPidem : P * P = P) (hP3 : P.rank = 3)
    (hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → A.rank = (1 - P).rank)
    (hKP3 : 3 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6)) :
    Module.finrank ℂ
      (((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)).map
        (rectTwoSidedMul (1 - P) (1 - P))) ≤ 5 := by
  set Q : Mat6 := 1 - P
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQ3 : Q.rank = 3 := by rw [rank_one_sub_idem hPidem, hP3]
  obtain ⟨V, -, hdim, hrank, hgram_le, -⟩ := exists_basisColMatrix_rightKernel (r := 0) K hPh
    hPidem hQ3 (fun A hA hAP hAne ↦ ((hKPrank A hA hAP hAne).trans hQ3).ge)
    fun _ _ _ ↦ Nat.zero_le _
  have hSQ4 := (four_le_finrank_gramSpan_of_eq_six_three (hKP3.trans_eq hdim.symm) hrank).trans
    ((Submodule.finrank_mono hgram_le).trans (Submodule.finrank_map_le _ _))
  have hsum := finrank_projCompress_add_finrank_confusabilitySpan_inf K hQh
  rw [hQ3] at hsum
  change 4 ≤ Module.finrank ℂ
    (confusabilitySpan K ⊓ LinearMap.range (rectTwoSidedMul Q Q) : Submodule ℂ Mat6) at hSQ4
  omega

/-- **Full-span forcing at \(D = 6\) (without trace preservation).** For a rank-\(3\) orthogonal
projection \(P \in M_6(\mathbb{C})\) with complement \(Q = 1 - P\) and right kernel
\(K_P = \{A \in S_1(K) : A P = 0\}\), if every nonzero \(A \in K_P\) has rank \(3\),
\(\dim_{\mathbb{C}} K_P \ge 3\), and \(\dim_{\mathbb{C}}(Q S(K)^\perp Q) \ge 5\), then
\(K_P \cdot \operatorname{ran}(Q) = \mathbb{C}^6\). -/
theorem span_rightKernel_eq_top_of_eq_six_of_five_le_projCompress {ι : Type*}
    (K : ι → Mat6)
    {P : Mat6} (hPh : Pᴴ = P) (hPidem : P * P = P) (hP3 : P.rank = 3)
    (hKPrank : ∀ A ∈ wordSpan K 1, A * P = 0 → A ≠ 0 → A.rank = (1 - P).rank)
    (hKP3 : 3 ≤ Module.finrank ℂ
      (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6))
    (hQ5 : 5 ≤ Module.finrank ℂ
      (((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)).map
        (rectTwoSidedMul (1 - P) (1 - P)))) :
    Submodule.span ℂ {w : Fin 6 → ℂ |
      ∃ A ∈ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6),
      ∃ v ∈ LinearMap.range (1 - P).mulVecLin, w = A *ᵥ v} = ⊤ := by
  set E := Submodule.span ℂ {w : Fin 6 → ℂ |
    ∃ A ∈ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) : Submodule ℂ Mat6),
    ∃ v ∈ LinearMap.range (1 - P).mulVecLin, w = A *ᵥ v}
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [Module.finrank_pi, Fintype.card_fin]
  have hle : Module.finrank ℂ E ≤ 6 := by
    have := Submodule.finrank_le E; rwa [Module.finrank_pi, Fintype.card_fin] at this
  by_contra hne
  have hlt : Module.finrank ℂ E <
      2 * Module.finrank ℂ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ P) :
        Submodule ℂ Mat6) := by omega
  have hq4 := finrank_range_projCompress_le_of_span_lt_two_mul K hPh hPidem
    (fun A hA hAP hAne ↦ (hKPrank A hA hAP hAne).ge) hlt
  rw [rank_one_sub_idem hPidem, hP3] at hq4; omega

end Kraus

end
