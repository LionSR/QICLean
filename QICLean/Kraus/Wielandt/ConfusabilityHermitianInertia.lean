/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityExactStructure

/-!
# General-\(D\) Hermitian inertia \(\ge (2, 2)\) and rank-\(4\) \((2, 2)\) witness at \(D = 6\)

Develops the spectral-inertia consequences of positivity improvement (without trace preservation):
1. **General-\(D\) Hermitian inertia lower bound \((2, 2)\):** for any positivity-improving finite
   Kraus family \(K\) on \(M_D(\mathbb{C})\), every nonzero Hermitian matrix \(Z \in S(K)^\perp\)
   has at least two strictly positive and at least two strictly negative eigenvalues.
2. **Kraus spectral bijections from a rank-\(4\) \((2, 2)\) Hermitian witness:** at
   \(D = 6, \operatorname{krausRank}(K) = 12\) with \(S_1(K)\) avoiding rank \(\le 2\), any
   rank-\(4\) Hermitian \(H \in S(K)^\perp\) of inertia \((2, 2)\) yields bijections
   \(A \mapsto A|_{E_\pm} : S_1(K) \xrightarrow{\sim} \operatorname{Hom}_{\mathbb{C}}(E_\pm,
   \mathbb{C}^6)\) on its \(2\)-dimensional positive and negative eigenspaces \(E_+, E_-\).
3. **Existence of a rank-\(4\) \((2, 2)\) Hermitian witness at \(D = 6, r \ge 12\):** under
   \(C_0(E_K) > 0\), the exact structural lock produces an explicit rank-\(4\) Hermitian
   \(H \in S(K)^\perp\) of exact inertia \((2, 2)\) together with its spectral bijections.

**Scope restriction (general dimension \(D \ge 6\)):** exhibits the rank-\(4\) \((2, 2)\)
Hermitian witness and spectral bijections on the remaining \(D = 6, r = 12\) frontier; see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## References
* R. Duan, arXiv:0906.2527, Lemma 1; T. S. Cubitt, J. Chen, A. W. Harrow, arXiv:0906.2547;
  M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, arXiv:0909.5347, Theorem 2 (lines 736--771).
-/

noncomputable section

open scoped Matrix ComplexOrder
open Matrix

namespace Kraus

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "Mat6" => Matrix (Fin 6) (Fin 6) ℂ

/-! ### Local spectral and orthogonal-projection helpers -/

private lemma rank_one_sub_idem_hi {P : Mat6} (hPidem : P * P = P) : (1 - P).rank = 6 - P.rank := by
  have hrange : LinearMap.range (1 - P).mulVecLin = LinearMap.ker P.mulVecLin := by
    ext v; exact ⟨by rintro ⟨w, rfl⟩; simp [mulVec_sub, mulVec_mulVec, hPidem],
      fun hv ↦ ⟨v, by simp [show P *ᵥ v = 0 from hv]⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  change Module.finrank ℂ (LinearMap.range (1 - P).mulVecLin) =
    6 - Module.finrank ℂ (LinearMap.range P.mulVecLin); rw [hrange]; omega

private lemma finrank_orth_add_confSpan_hi {ι : Type*} (K : ι → Mat6) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) +
      Module.finrank ℂ (confusabilitySpan K) = 36 := by
  have h1 := LinearMap.BilinForm.finrank_orthogonal
    (Matrix.traceBilinForm_nondegenerate (n := Fin 6)) (confusabilitySpan K)
  have h2 : Module.finrank ℂ Mat6 = 36 := by rw [Module.finrank_matrix]; simp
  have h3 := Submodule.finrank_le (confusabilitySpan K); omega

private lemma proj_mul_eq_self_of_col_mem_range_hi {P Z : Mat6} (hPidem : P * P = P)
    (hcol : ∀ j, Z.col j ∈ LinearMap.range P.mulVecLin) : P * Z = Z := by
  ext i j; obtain ⟨v, hv⟩ := hcol j
  exact congrFun (show P *ᵥ Z.col j = Z.col j by
    rw [← hv, mulVecLin_apply, mulVec_mulVec, hPidem]) i

private lemma conjTranspose_mem_orth_confSpan_hi {ι : Type*} (K : ι → Mat6)
    {Z : Mat6} (hZ : Z ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)) :
    Zᴴ ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K) := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hZ ⊢; intro X hX
  have h0 : (Xᴴ * Z).trace = 0 := hZ Xᴴ (conjTranspose_mem_confusabilitySpan K hX)
  rw [Matrix.traceBilinForm_apply, show (X * Zᴴ).trace = star ((Xᴴ * Z).trace) by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, trace_mul_comm],
    h0, star_zero]

private lemma conjTranspose_mul_mem_confSpan_hi {ι : Type*} (K : ι → Mat6) {A B : Mat6}
    (hA : A ∈ wordSpan K 1) (hB : B ∈ wordSpan K 1) : Aᴴ * B ∈ confusabilitySpan K := by
  rw [wordSpan_one] at hA hB
  induction hA using Submodule.span_induction with
  | mem _ hx => obtain ⟨i, rfl⟩ := hx; induction hB using Submodule.span_induction with
      | mem _ hy => obtain ⟨j, rfl⟩ := hy; exact Submodule.subset_span ⟨(i, j), rfl⟩
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [Matrix.mul_add]; exact Submodule.add_mem _ h1 h2
      | smul _ _ _ h1 => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ h1
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [conjTranspose_add, Matrix.add_mul]; exact Submodule.add_mem _ h1 h2
  | smul _ _ _ h1 => rw [conjTranspose_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ h1

private lemma dotProduct_star_self_eq_hi {n : ℕ} (v : Fin n → ℂ) :
    dotProduct (star v) v = ((∑ i : Fin n, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma eq_zero_of_dotProduct_star_self_zero_hi {n : ℕ} {v : Fin n → ℂ}
    (h : dotProduct (star v) v = 0) : v = 0 := by
  rw [dotProduct_star_self_eq_hi] at h
  have hR : ∑ i : Fin n, ‖v i‖ ^ 2 = 0 := by exact_mod_cast h
  funext i
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hR i (Finset.mem_univ i)))

private lemma not_posSemidef_of_orth_confSpan_hi {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {Z : Mat} (hZne : Z ≠ 0) (hZpsd : Z.PosSemidef)
    (hZorth : ∀ X ∈ confusabilitySpan K, (X * Z).trace = 0) : False := by
  have hPD : (mapLM K Z).PosDef := hPI Z hZpsd hZne
  have htr0 : (mapLM K Z).trace = 0 := by
    have hsum : mapLM K Z = ∑ i : ι, K i * Z * (K i)ᴴ := rfl
    rw [hsum, trace_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [trace_mul_comm (K i * Z) (K i)ᴴ, ← mul_assoc]
    exact hZorth ((K i)ᴴ * K i) (Submodule.subset_span ⟨(i, i), rfl⟩)
  have hneD : Nonempty (Fin D) := by
    by_contra h; rw [not_nonempty_iff] at h
    exact hZne (Matrix.ext fun i _ ↦ IsEmpty.elim h i)
  have hdiag_pos : ∀ r : Fin D, 0 < ((mapLM K Z) r r).re := fun r ↦ by
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hPD).2 (x := Pi.single r (1 : ℂ))
      (fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0 r))
    have hval : star (Pi.single r (1 : ℂ)) ⬝ᵥ (mapLM K Z) *ᵥ Pi.single r (1 : ℂ) =
        (mapLM K Z) r r := by
      rw [mulVec_single_one, show star (Pi.single r (1 : ℂ) : Fin D → ℂ) = Pi.single r 1 by
        ext i; by_cases hi : i = r <;> simp [hi], single_dotProduct, one_mul]; rfl
    rw [hval] at hpos; exact (Complex.pos_iff.mp hpos).1
  have htr_pos : 0 < ((mapLM K Z).trace).re := by
    change 0 < (∑ r : Fin D, (mapLM K Z) r r).re
    rw [Complex.re_sum]
    exact Finset.sum_pos (fun r _ ↦ hdiag_pos r) Finset.univ_nonempty
  rw [htr0, Complex.zero_re] at htr_pos; exact lt_irrefl 0 htr_pos

private lemma rank_eq_card_eigenvalues_ne_zero_hi {H : Mat6} (hH : H.IsHermitian) :
    H.rank = (Finset.univ.filter fun r : Fin 6 ↦ hH.eigenvalues r ≠ 0).card := by
  let U : Mat6 := hH.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  let Dmat : Mat6 := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hspec : H = U * Dmat * Uᴴ := by
    simpa only [U, Dmat, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hH.spectral_theorem
  have hU_inj : Function.Injective U.mulVecLin := fun x y hxy ↦ by
    have := congrArg (Uᴴ *ᵥ ·) (show U *ᵥ x = U *ᵥ y from hxy)
    simpa [mulVec_mulVec, hUhU] using this
  have hUh_surj : Function.Surjective Uᴴ.mulVecLin := fun y ↦
    ⟨U *ᵥ y, by change Uᴴ *ᵥ (U *ᵥ y) = y; rw [mulVec_mulVec, hUhU, one_mulVec]⟩
  have hHrank : H.rank = Dmat.rank := by
    conv_lhs => rw [hspec]
    have hran : LinearMap.range (U * Dmat * Uᴴ).mulVecLin =
        (LinearMap.range Dmat.mulVecLin).map U.mulVecLin := by
      ext y; constructor
      · rintro ⟨v, rfl⟩; exact ⟨Dmat *ᵥ (Uᴴ *ᵥ v), ⟨Uᴴ *ᵥ v, rfl⟩, by
          simp [mulVec_mulVec, mul_assoc]⟩
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩; obtain ⟨v, hv⟩ := hUh_surj w
        exact ⟨v, by change (U * Dmat * Uᴴ) *ᵥ v = U *ᵥ (Dmat *ᵥ w)
                     rw [mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, show Uᴴ *ᵥ v = w from hv]⟩
    change Module.finrank ℂ (LinearMap.range (U * Dmat * Uᴴ).mulVecLin) = _
    rw [hran, show (LinearMap.range Dmat.mulVecLin).map U.mulVecLin =
          LinearMap.range (U.mulVecLin.domRestrict (LinearMap.range Dmat.mulVecLin)) by
            ext y; simp,
        LinearMap.finrank_range_of_inj fun _ _ h ↦ Subtype.ext (hU_inj h)]; rfl
  set Snz := Finset.univ.filter fun r : Fin 6 ↦ hH.eigenvalues r ≠ 0
  have hDran : LinearMap.range Dmat.mulVecLin =
      Submodule.span ℂ (Set.range fun r : ↥Snz ↦ (Pi.single r.1 (1 : ℂ) : Fin 6 → ℂ)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      have hdecomp : Dmat *ᵥ v =
          ∑ r ∈ Snz, ((hH.eigenvalues r : ℂ) * v r) • (Pi.single r (1 : ℂ) : Fin 6 → ℂ) := by
        funext i
        simp only [Dmat, mulVec_diagonal, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hi : hH.eigenvalues i = 0
        · rw [hi, Complex.ofReal_zero, zero_mul, Finset.sum_eq_zero]
          intro r hr; have hne : i ≠ r := fun h ↦ (Finset.mem_filter.mp hr).2 (h ▸ hi)
          simp [Pi.single_eq_of_ne hne]
        · have himem : i ∈ Snz := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          rw [Finset.sum_eq_single i (fun r _ hne ↦ by simp [Pi.single_eq_of_ne hne.symm])
            (fun h ↦ absurd himem h)]
          simp
      rw [mulVecLin_apply, hdecomp]
      refine Submodule.sum_mem _ fun r hr ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨⟨r, hr⟩, rfl⟩
      have hne : (hH.eigenvalues r : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp hr).2
      refine ⟨(hH.eigenvalues r : ℂ)⁻¹ • Pi.single r (1 : ℂ), ?_⟩
      funext i; by_cases hi : i = r
      · subst hi
        simp only [Dmat, mulVecLin_apply, mulVec_diagonal, Function.comp_apply,
          RCLike.ofReal_eq_complex_ofReal, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          mul_one, mul_inv_cancel₀ hne]
      · simp [Dmat, Pi.single_eq_of_ne hi]
  have hli : LinearIndependent ℂ (fun r : ↥Snz ↦ (Pi.single r.1 (1 : ℂ) : Fin 6 → ℂ)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc ⟨r, hr⟩
    have h0 := congrFun hc r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    rw [Finset.sum_eq_single ⟨r, hr⟩
      (fun s _ hne ↦ by simp [Pi.single_eq_of_ne (fun h ↦ hne (Subtype.ext h.symm))])
      (fun h ↦ absurd (Finset.mem_univ _) h)] at h0
    simpa using h0
  rw [hHrank]; change Module.finrank ℂ (LinearMap.range Dmat.mulVecLin) = Snz.card
  rw [hDran, finrank_span_eq_card hli, Fintype.card_coe]

/-! ### General-\(D\) Hermitian inertia \(\ge (2, 2)\) -/

/-- **General-\(D\) Hermitian inertia lower bound \((2, 2)\) in \(S(K)^\perp\) (without trace
preservation).** If \(E_K\) is positivity-improving on \(M_D(\mathbb{C})\), every nonzero
Hermitian matrix \(Z \in S(K)^\perp\) has at least two strictly positive eigenvalues and at
least two strictly negative eigenvalues. -/
theorem two_le_pos_neg_eigenvalues_of_isHermitian_mem_orthogonal_confusabilitySpan
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {Z : Mat} (hZ : Z.IsHermitian) (hZne : Z ≠ 0)
    (hZorth : ∀ X ∈ confusabilitySpan K, (X * Z).trace = 0) :
    2 ≤ (Finset.univ.filter fun r : Fin D ↦ 0 < hZ.eigenvalues r).card ∧
      2 ≤ (Finset.univ.filter fun r : Fin D ↦ hZ.eigenvalues r < 0).card := by
  obtain ⟨hpos1, hneg1⟩ :=
    card_pos_eigenvalues_ne_one_of_orth_confusabilitySpan_of_isPositivityImproving K hPI hZ hZorth
  have hneg_pos : 1 ≤ (Finset.univ.filter fun r : Fin D ↦ hZ.eigenvalues r < 0).card := by
    by_contra h0
    have hempty : (Finset.univ.filter fun r : Fin D ↦ hZ.eigenvalues r < 0) = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    have hnn : ∀ r : Fin D, 0 ≤ hZ.eigenvalues r := fun r ↦ by
      by_contra hlt; push Not at hlt
      exact Finset.notMem_empty r (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlt⟩)
    exact not_posSemidef_of_orth_confSpan_hi K hPI hZne
      (hZ.posSemidef_iff_eigenvalues_nonneg.mpr hnn) hZorth
  have hpos_pos : 1 ≤ (Finset.univ.filter fun r : Fin D ↦ 0 < hZ.eigenvalues r).card := by
    by_contra h0
    have hempty : (Finset.univ.filter fun r : Fin D ↦ 0 < hZ.eigenvalues r) = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    have hnp : ∀ r : Fin D, hZ.eigenvalues r ≤ 0 := fun r ↦ by
      by_contra hgt; push Not at hgt
      exact Finset.notMem_empty r (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ r, hgt⟩)
    have hneg_psd : (-Z).PosSemidef := by
      have hspec : Z = (hZ.eigenvectorUnitary : Mat) *
          Matrix.diagonal (RCLike.ofReal ∘ hZ.eigenvalues) * (hZ.eigenvectorUnitary : Mat)ᴴ := by
        simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hZ.spectral_theorem
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hZ.neg, fun v ↦ ?_⟩
      let w : Fin D → ℂ := (hZ.eigenvectorUnitary : Mat)ᴴ *ᵥ v
      have hcalc : star v ⬝ᵥ (-Z) *ᵥ v =
          ((∑ r : Fin D, (-hZ.eigenvalues r) * ‖w r‖ ^ 2 : ℝ) : ℂ) := by
        rw [neg_mulVec, dotProduct_neg]
        conv_lhs => rw [hspec]
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
          show star v ᵥ* (hZ.eigenvectorUnitary : Mat) = star w by
            rw [star_mulVec, conjTranspose_conjTranspose]]
        simp only [mulVec_diagonal, dotProduct, Pi.star_apply, Function.comp_apply,
          RCLike.ofReal_eq_complex_ofReal, Complex.star_def, Complex.ofReal_sum,
          Complex.ofReal_mul, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib, neg_inj]
        exact Finset.sum_congr rfl fun r _ ↦ by
          rw [mul_left_comm, mul_comm (starRingEnd ℂ (w r)), Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
      rw [hcalc, Complex.zero_le_real]
      exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (neg_nonneg.mpr (hnp r)) (sq_nonneg _)
    exact not_posSemidef_of_orth_confSpan_hi K hPI (neg_ne_zero.mpr hZne) hneg_psd
      (fun X hX ↦ by rw [Matrix.mul_neg, trace_neg, hZorth X hX, neg_zero])
  exact ⟨by omega, by omega⟩

/-! ### Kraus spectral bijections from a rank-\(4\) \((2, 2)\) Hermitian witness -/

/-- **Kraus spectral bijections on the positive and negative eigenspaces of a rank-\(4\)
\((2, 2)\) Hermitian element of \(S(K)^\perp\) (without trace preservation).** At
\(D = 6, \operatorname{krausRank}(K) = 12\) with \(S_1(K)\) avoiding rank \(\le 2\), any
rank-\(4\) Hermitian \(H \in S(K)^\perp\) with two positive and two negative eigenvalues yields
bijections \(A \mapsto A|_{E_\pm} : S_1(K) \xrightarrow{\sim}
\operatorname{Hom}_{\mathbb{C}}(E_\pm, \mathbb{C}^6)\). -/
theorem bijective_domRestrict_eigenSubspace_of_rank_four_inertia_two_two {ι : Type*}
    (K : ι → Mat6) (hr12 : krausRank K = 12)
    (hno2 : ∀ A ∈ wordSpan K 1, A ≠ 0 → 3 ≤ A.rank)
    {H : Mat6} (hH : H.IsHermitian)
    (hHW : H ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K))
    (hH4 : H.rank = 4)
    (hpos2 : (Finset.univ.filter fun r : Fin 6 ↦ 0 < hH.eigenvalues r).card = 2)
    (hneg2 : (Finset.univ.filter fun r : Fin 6 ↦ hH.eigenvalues r < 0).card = 2) :
    let Epos : Submodule ℂ (Fin 6 → ℂ) :=
      Submodule.span ℂ {v | ∃ r : Fin 6, 0 < hH.eigenvalues r ∧
        v = (hH.eigenvectorUnitary : Mat6).col r}
    let Eneg : Submodule ℂ (Fin 6 → ℂ) :=
      Submodule.span ℂ {v | ∃ r : Fin 6, hH.eigenvalues r < 0 ∧
        v = (hH.eigenvectorUnitary : Mat6).col r}
    Module.finrank ℂ Epos = 2 ∧ Module.finrank ℂ Eneg = 2 ∧
      Function.Bijective (fun A : wordSpan K 1 ↦ A.1.mulVecLin.domRestrict Epos) ∧
      Function.Bijective (fun A : wordSpan K 1 ↦ A.1.mulVecLin.domRestrict Eneg) := by
  intro Epos Eneg
  let U : Mat6 := hH.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hU_inj : Function.Injective U.mulVecLin := fun a b hab ↦ by
    have := congrArg (Uᴴ *ᵥ ·) (show U *ᵥ a = U *ᵥ b from hab)
    simpa [mulVec_mulVec, hUhU] using this
  have hcol_li : LinearIndependent ℂ (fun r : Fin 6 ↦ U.col r) := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have hUvec : U *ᵥ a = 0 := by
      funext i; have h0 := congrFun ha i
      simpa [mulVec, dotProduct, Finset.sum_apply, col_apply, mul_comm] using h0
    have ha0 : a = 0 := hU_inj (by rw [LinearMap.map_zero]; exact hUvec)
    intro r; exact congrFun ha0 r
  have hfin_span : ∀ S : Finset (Fin 6),
      Module.finrank ℂ (Submodule.span ℂ {v : Fin 6 → ℂ | ∃ r ∈ S, v = U.col r}) = S.card :=
    fun S ↦ by
      have hset : ({v : Fin 6 → ℂ | ∃ r ∈ S, v = U.col r} : Set (Fin 6 → ℂ)) =
          Set.range (fun r : ↥S ↦ U.col r.1) := by ext v; simp [eq_comm]
      have hliS : LinearIndependent ℂ (fun r : ↥S ↦ U.col r.1) :=
        hcol_li.comp Subtype.val Subtype.val_injective
      rw [hset, finrank_span_eq_card hliS, Fintype.card_coe]
  have hEpos2 : Module.finrank ℂ Epos = 2 := by
    have heq : Epos = Submodule.span ℂ
        {v : Fin 6 → ℂ | ∃ r ∈ Finset.univ.filter (fun r : Fin 6 ↦ 0 < hH.eigenvalues r),
          v = U.col r} := by
      change Submodule.span ℂ _ = Submodule.span ℂ _; congr 1; ext v
      simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    rw [heq, hfin_span, hpos2]
  have hEneg2 : Module.finrank ℂ Eneg = 2 := by
    have heq : Eneg = Submodule.span ℂ
        {v : Fin 6 → ℂ | ∃ r ∈ Finset.univ.filter (fun r : Fin 6 ↦ hH.eigenvalues r < 0),
          v = U.col r} := by
      change Submodule.span ℂ _ = Submodule.span ℂ _; congr 1; ext v
      simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    rw [heq, hfin_span, hneg2]
  have htr_id : ∀ A ∈ wordSpan K 1,
      ∑ r : Fin 6, hH.eigenvalues r * (∑ a : Fin 6, ‖(A *ᵥ U.col r) a‖ ^ 2) = 0 := fun A hA ↦ by
    have htr0 : (Aᴴ * A * H).trace = 0 :=
      (LinearMap.BilinForm.mem_orthogonal_iff).mp hHW (Aᴴ * A)
        (conjTranspose_mul_mem_confSpan_hi K hA hA)
    have hspec : H = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
      simpa only [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hH.spectral_theorem
    have hcyc : (Aᴴ * A * H).trace =
        ((A * U)ᴴ * (A * U) * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)).trace := by
      conv_lhs => rw [hspec]
      rw [← mul_assoc (Aᴴ * A), trace_mul_comm _ Uᴴ, conjTranspose_mul]
      simp only [mul_assoc]
    rw [hcyc] at htr0
    have hC : ((A * U)ᴴ * (A * U) * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)).trace =
        ((∑ r : Fin 6, hH.eigenvalues r * (∑ a : Fin 6, ‖(A *ᵥ U.col r) a‖ ^ 2) : ℝ) : ℂ) := by
      simp only [trace, diag, mul_diagonal, Complex.ofReal_sum, Complex.ofReal_mul,
        Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_comm (hH.eigenvalues r : ℂ)]; congr 1
      have hdiag : ((A * U)ᴴ * (A * U)) r r = dotProduct (star (A *ᵥ U.col r)) (A *ᵥ U.col r) := by
        simp only [mul_apply, conjTranspose_apply, dotProduct, Pi.star_apply, mulVec, col_apply]
      rw [hdiag, dotProduct_star_self_eq_hi, Complex.ofReal_sum]
    rw [hC] at htr0; exact_mod_cast htr0
  have hbij_of_van : ∀ (S : Submodule ℂ (Fin 6 → ℂ)) (hS2 : Module.finrank ℂ S = 2),
      (∀ A ∈ wordSpan K 1, A.mulVecLin.domRestrict S = 0 →
        ∀ r : Fin 6, hH.eigenvalues r ≠ 0 → A *ᵥ U.col r = 0) →
      Function.Bijective (fun A : wordSpan K 1 ↦ A.1.mulVecLin.domRestrict S) :=
    fun S hS2 hkill ↦ by
      let res : wordSpan K 1 →ₗ[ℂ] (S →ₗ[ℂ] (Fin 6 → ℂ)) :=
        { toFun := fun A ↦ A.1.mulVecLin.domRestrict S
          map_add' := fun _ _ ↦ LinearMap.ext fun v ↦ by simp
          map_smul' := fun _ _ ↦ LinearMap.ext fun v ↦ by simp }
      have hinj : Function.Injective res := (injective_iff_map_eq_zero _).mpr fun ⟨A, hA⟩ h0 ↦
        Subtype.ext <| by
          dsimp only; by_contra hAne
          have hall : ∀ r : Fin 6, hH.eigenvalues r ≠ 0 → A *ᵥ U.col r = 0 := hkill A hA h0
          set Snz := Finset.univ.filter fun r : Fin 6 ↦ hH.eigenvalues r ≠ 0
          have hle : Submodule.span ℂ {v : Fin 6 → ℂ | ∃ r ∈ Snz, v = U.col r} ≤
              LinearMap.ker A.mulVecLin := by
            rw [Submodule.span_le]; rintro _ ⟨r, hr, rfl⟩
            exact hall r (Finset.mem_filter.mp hr).2
          have hker4 : 4 ≤ Module.finrank ℂ (LinearMap.ker A.mulVecLin) := by
            have := Submodule.finrank_mono hle
            rw [hfin_span Snz, ← rank_eq_card_eigenvalues_ne_zero_hi hH, hH4] at this; exact this
          have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
          rw [Module.finrank_pi, Fintype.card_fin] at hrn
          have := hno2 A hA hAne; change A.rank + _ = 6 at hrn; omega
      have hfin : Module.finrank ℂ (wordSpan K 1) = Module.finrank ℂ (S →ₗ[ℂ] (Fin 6 → ℂ)) := by
        rw [Module.finrank_linearMap ℂ ℂ S (Fin 6 → ℂ), hS2, Module.finrank_pi, Fintype.card_fin]
        exact hr12
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  refine ⟨hEpos2, hEneg2, ?_, ?_⟩
  · refine hbij_of_van Epos hEpos2 fun A hA h0 r hr ↦ ?_
    have hkill_pos : ∀ s : Fin 6, 0 < hH.eigenvalues s → A *ᵥ U.col s = 0 := fun s hs ↦
      LinearMap.congr_fun h0 ⟨U.col s, Submodule.subset_span ⟨s, hs, rfl⟩⟩
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · have hsum_nn : ∑ s : Fin 6, (-hH.eigenvalues s) * (∑ a : Fin 6, ‖(A *ᵥ U.col s) a‖ ^ 2) =
          0 := by
        have h := htr_id A hA; simp only [neg_mul, Finset.sum_neg_distrib, neg_eq_zero]; exact h
      have hterm_nn : ∀ s ∈ (Finset.univ : Finset (Fin 6)),
          0 ≤ (-hH.eigenvalues s) * (∑ a : Fin 6, ‖(A *ᵥ U.col s) a‖ ^ 2) := fun s _ ↦ by
        rcases lt_trichotomy (hH.eigenvalues s) 0 with h1 | h1 | h1
        · exact mul_nonneg (neg_nonneg.mpr (le_of_lt h1)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        · simp [h1]
        · simp [hkill_pos s h1]
      have hzr := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_nn r (Finset.mem_univ r)
      have hsq0 : ∑ a : Fin 6, ‖(A *ᵥ U.col r) a‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hzr).resolve_left (neg_ne_zero.mpr (ne_of_lt hlt))
      funext a
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq0 a (Finset.mem_univ a)))
    · exact hkill_pos r hgt
  · refine hbij_of_van Eneg hEneg2 fun A hA h0 r hr ↦ ?_
    have hkill_neg : ∀ s : Fin 6, hH.eigenvalues s < 0 → A *ᵥ U.col s = 0 := fun s hs ↦
      LinearMap.congr_fun h0 ⟨U.col s, Submodule.subset_span ⟨s, hs, rfl⟩⟩
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · exact hkill_neg r hlt
    · have hterm_nn : ∀ s ∈ (Finset.univ : Finset (Fin 6)),
          0 ≤ hH.eigenvalues s * (∑ a : Fin 6, ‖(A *ᵥ U.col s) a‖ ^ 2) := fun s _ ↦ by
        rcases lt_trichotomy (hH.eigenvalues s) 0 with h1 | h1 | h1
        · simp [hkill_neg s h1]
        · simp [h1]
        · exact mul_nonneg (le_of_lt h1) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hzr := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp (htr_id A hA) r (Finset.mem_univ r)
      have hsq0 : ∑ a : Fin 6, ‖(A *ᵥ U.col r) a‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hzr).resolve_left (ne_of_gt hgt)
      funext a
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq0 a (Finset.mem_univ a)))

/-! ### Existence of a rank-\(4\) \((2, 2)\) Hermitian witness at \(D = 6, r \ge 12\) -/

/-- **Rank-\(4\) Hermitian witness of exact inertia \((2, 2)\) and Kraus spectral bijections at
\(D = 6, r \ge 12\) (without trace preservation).** Under \(C_0(E_K) > 0\) at
\(D = 6, \operatorname{krausRank}(K) \ge 12\), there exists a nonzero Hermitian matrix
\(H \in S(K)^\perp\) of rank \(4\) with exactly two positive and two negative eigenvalues,
whose \(2\)-dimensional positive and negative eigenspaces \(E_+, E_-\) yield bijections
\(A \mapsto A|_{E_\pm} : S_1(K) \xrightarrow{\sim}
\operatorname{Hom}_{\mathbb{C}}(E_\pm, \mathbb{C}^6)\). -/
theorem exists_rank_four_hermitian_inertia_two_two_of_succShot_eq_six_of_twelve_le_krausRank
    {ι : Type*} [Fintype ι] (K : ι → Mat6) (hPI : IsPositivityImproving (mapLM K))
    (hr : 12 ≤ krausRank K) (hcap : HasRegularizedZeroErrorCapacity (mapLM K)) :
    ∃ (H : Mat6) (hH : H.IsHermitian),
      H ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K) ∧
      H ≠ 0 ∧ H.rank = 4 ∧
      (Finset.univ.filter fun r : Fin 6 ↦ 0 < hH.eigenvalues r).card = 2 ∧
      (Finset.univ.filter fun r : Fin 6 ↦ hH.eigenvalues r < 0).card = 2 ∧
      let Epos : Submodule ℂ (Fin 6 → ℂ) :=
        Submodule.span ℂ {v | ∃ r : Fin 6, 0 < hH.eigenvalues r ∧
          v = (hH.eigenvectorUnitary : Mat6).col r}
      let Eneg : Submodule ℂ (Fin 6 → ℂ) :=
        Submodule.span ℂ {v | ∃ r : Fin 6, hH.eigenvalues r < 0 ∧
          v = (hH.eigenvectorUnitary : Mat6).col r}
      Module.finrank ℂ Epos = 2 ∧ Module.finrank ℂ Eneg = 2 ∧
      Function.Bijective (fun A : wordSpan K 1 ↦ A.1.mulVecLin.domRestrict Epos) ∧
      Function.Bijective (fun A : wordSpan K 1 ↦ A.1.mulVecLin.domRestrict Eneg) := by
  set W := (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K)
  have hW11 : 11 ≤ Module.finrank ℂ W := by
    by_contra h
    have hadd := finrank_orth_add_confSpan_hi K
    exact not_hasRegularizedZeroErrorCapacity_of_le_nine_of_codim_le_ten (by omega) K hPI
      (by change Module.finrank ℂ W + _ = 36 at hadd; omega) hcap
  have hex3 : ∃ Z₀ ∈ W, Z₀.rank = 3 := by
    by_contra hall; push Not at hall
    have := finrank_le_mul_sub_of_forall_rank_gt (m := 6) (n := 6) (r := 3) W fun Z hZ hne ↦ by
      have := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
        ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ)
      have := hall Z hZ; omega
    omega
  obtain ⟨Z₀, hZ₀, hZ₀3⟩ := hex3
  obtain ⟨B, hB, hBne, hBZ₀, _⟩ :=
    exists_mem_wordSpan_one_mul_eq_zero_of_rank_eq_three K hPI hZ₀ hZ₀3
  obtain ⟨P, hPh, hPidem, _, hPrange⟩ := exists_orthProj_onto_submodule (LinearMap.ker B.mulVecLin)
  obtain ⟨P', hP'h, hP'idem, _, hP'range⟩ :=
    exists_orthProj_onto_submodule (LinearMap.range B.mulVecLin)
  obtain ⟨hr12, hno2, _, _, hB3, _, _, hU'3, _, _, hW₀_eq, hdisj, _, _, _, _⟩ :=
    exactStruct_of_succShot_eq_six_of_twelve_le_krausRank K hPI hr hcap
      hZ₀ hZ₀3 hB hBne hBZ₀ hPh hPidem hPrange hP'h hP'idem hP'range
  set Q : Mat6 := 1 - P
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQidem : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hPidem]
  have hP3 : P.rank = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    change B.rank + _ = 6 at hrn; change Module.finrank ℂ (LinearMap.range P.mulVecLin) = 3
    rw [hPrange]; omega
  have hQ3 : Q.rank = 3 := by rw [rank_one_sub_idem_hi hPidem, hP3]
  set W₀ := (LinearMap.ker ((rectTwoSidedMul Q Q).domRestrict W)).map W.subtype
  set U' := W₀.map (LinearMap.mulLeft ℂ Q)
  set KB : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B)
  set KBadj : Submodule ℂ Mat6 := W ⊓ LinearMap.ker (LinearMap.mulRight ℂ Bᴴ)
  obtain ⟨_, hU'_le, hU'_rank, _, _, _, _⟩ :=
    finrank_orthogonal_confusabilitySpan_eq_projCompress_filtration K hPI hB hPh hPidem hPrange
  have hexM : ∃ M ∈ U', M ≠ 0 ∧ M.rank ≤ 2 := by
    by_contra hall; push Not at hall
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := Q) (B := P) (t := 2) (U := U')
      hU'_le hall
    rw [hQ3, hP3] at h; omega
  obtain ⟨M, hMU', hMne, hMle2⟩ := hexM
  have hMeq2 : M.rank = 2 := le_antisymm hMle2 (hU'_rank M hMU' hMne)
  obtain ⟨Z₁, hZ₁W₀, hQZ₁⟩ := hMU'
  have hZ₁sup : Z₁ ∈ KB ⊔ KBadj := hW₀_eq ▸ hZ₁W₀
  obtain ⟨Za, hZa, Zb, hZb, hZab⟩ := Submodule.mem_sup.mp hZ₁sup
  have hPZ_of_BZ : ∀ Z : Mat6, B * Z = 0 → P * Z = Z := fun Z hBZ ↦
    proj_mul_eq_self_of_col_mem_range_hi hPidem fun j ↦ by
      rw [hPrange]; change B *ᵥ Z.col j = 0
      rw [← mulVec_single_one Z j, mulVec_mulVec, hBZ, zero_mulVec]
  have hQZa : Q * Za = 0 := by simp [Q, sub_mul, hPZ_of_BZ Za hZa.2]
  have hQZb : Q * Zb = M := by
    rw [← hQZ₁]; change Q * Zb = Q * Z₁; rw [← hZab, mul_add, hQZa, zero_add]
  let Z : Mat6 := Zbᴴ
  have hZKB : Z ∈ KB := ⟨conjTranspose_mem_orth_confSpan_hi K hZb.1, by
    change B * Zbᴴ = 0
    simpa [conjTranspose_mul] using congrArg conjTranspose (show Zb * Bᴴ = 0 from hZb.2)⟩
  have hZne : Z ≠ 0 := fun h0 ↦ hMne (by
    have hZb0 : Zb = 0 := by simpa [Z] using congrArg conjTranspose h0
    rw [← hQZb, hZb0, mul_zero])
  have hPZ : P * Z = Z := hPZ_of_BZ Z hZKB.2
  have hZhP : Zᴴ * P = Zᴴ := by simpa [conjTranspose_mul, hPh] using congrArg conjTranspose hPZ
  have hPZQ_eq : P * Z * Q = Mᴴ := by rw [hPZ, ← hQZb, conjTranspose_mul, hQh]
  have hPZQ2 : (P * Z * Q).rank = 2 := by rw [hPZQ_eq, rank_conjTranspose, hMeq2]
  let gQ := (P * Z * Q).mulVecLin.domRestrict (LinearMap.range Q.mulVecLin)
  have hgQ_ran : LinearMap.range gQ = LinearMap.range (P * Z * Q).mulVecLin := by
    ext y; exact ⟨by rintro ⟨⟨v, _⟩, rfl⟩; exact ⟨v, rfl⟩,
      by rintro ⟨v, rfl⟩; exact ⟨⟨Q *ᵥ v, ⟨v, rfl⟩⟩, by
        change (P * Z * Q) *ᵥ (Q *ᵥ v) = (P * Z * Q) *ᵥ v
        rw [mulVec_mulVec, mul_assoc (P * Z), hQidem]⟩⟩
  have hgQ_ker_ne : LinearMap.ker gQ ≠ ⊥ := fun h0 ↦ by
    have hrn := LinearMap.finrank_range_add_finrank_ker gQ
    rw [hgQ_ran, h0, finrank_bot, add_zero] at hrn
    change (P * Z * Q).rank = Q.rank at hrn; omega
  obtain ⟨⟨w₀, hw₀Q⟩, hw₀ker, hw₀ne_sub⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hgQ_ker_ne
  have hw₀ne : w₀ ≠ 0 := fun h0 ↦ hw₀ne_sub (Subtype.ext h0)
  have hQw₀ : Q *ᵥ w₀ = w₀ := by
    obtain ⟨t, ht⟩ := hw₀Q; rw [← ht, mulVecLin_apply, mulVec_mulVec, hQidem]
  have hPw₀ : P *ᵥ w₀ = 0 := by
    have : (1 - P) *ᵥ w₀ = w₀ := hQw₀; rw [sub_mulVec, one_mulVec, sub_eq_self] at this; exact this
  have hPZQ_w₀ : (P * Z * Q) *ᵥ w₀ = 0 := hw₀ker
  let gP := (P * Z * Q)ᴴ.mulVecLin.domRestrict (LinearMap.range P.mulVecLin)
  have hPZQh_P : (P * Z * Q)ᴴ * P = (P * Z * Q)ᴴ := by
    simp [conjTranspose_mul, hPh, hQh, mul_assoc, hPidem]
  have hgP_ran : LinearMap.range gP = LinearMap.range (P * Z * Q)ᴴ.mulVecLin := by
    ext y; exact ⟨by rintro ⟨⟨v, _⟩, rfl⟩; exact ⟨v, rfl⟩,
      by rintro ⟨v, rfl⟩; exact ⟨⟨P *ᵥ v, ⟨v, rfl⟩⟩, by
        change (P * Z * Q)ᴴ *ᵥ (P *ᵥ v) = (P * Z * Q)ᴴ *ᵥ v
        rw [mulVec_mulVec, hPZQh_P]⟩⟩
  have hgP_ker_ne : LinearMap.ker gP ≠ ⊥ := fun h0 ↦ by
    have hrn := LinearMap.finrank_range_add_finrank_ker gP
    rw [hgP_ran, h0, finrank_bot, add_zero] at hrn
    change (P * Z * Q)ᴴ.rank = P.rank at hrn; rw [rank_conjTranspose, hPZQ2, hP3] at hrn; omega
  obtain ⟨⟨v₀, hv₀P⟩, hv₀ker, hv₀ne_sub⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hgP_ker_ne
  have hv₀ne : v₀ ≠ 0 := fun h0 ↦ hv₀ne_sub (Subtype.ext h0)
  have hPv₀ : P *ᵥ v₀ = v₀ := by
    obtain ⟨t, ht⟩ := hv₀P; rw [← ht, mulVecLin_apply, mulVec_mulVec, hPidem]
  have hPZQh_v₀ : (P * Z * Q)ᴴ *ᵥ v₀ = 0 := hv₀ker
  let c : ℂ := dotProduct (star v₀) ((P * Z * P) *ᵥ v₀)
  let lam : ℂ := if c = 0 then 1 else Complex.I * star c
  have hlam_ne : lam ≠ 0 := by
    dsimp only [lam]; split_ifs with hc
    · exact one_ne_zero
    · exact mul_ne_zero Complex.I_ne_zero (star_ne_zero.mpr hc)
  have hlam_re : (lam * c).re = 0 := by
    dsimp only [lam]; split_ifs with hc
    · simp [hc]
    · rw [mul_assoc, Complex.star_def, mul_comm (starRingEnd ℂ c) c, Complex.mul_conj]
      simp [Complex.mul_re]
  let H : Mat6 := lam • Z + star lam • Zᴴ
  have hH : H.IsHermitian := by
    change (lam • Z + star lam • Zᴴ)ᴴ = lam • Z + star lam • Zᴴ
    simp [conjTranspose_add, conjTranspose_smul, add_comm]
  have hHW : H ∈ W := W.add_mem (W.smul_mem lam hZKB.1)
    (W.smul_mem (star lam) (conjTranspose_mem_orth_confSpan_hi K hZKB.1))
  have hHne : H ≠ 0 := fun h0 ↦ by
    have heq : lam • Z = -(star lam • Zᴴ) := eq_neg_of_add_eq_zero_left h0
    have hmem_inf : lam • Z ∈ KB ⊓ KBadj := ⟨KB.smul_mem lam hZKB, by
      rw [heq]; refine KBadj.neg_mem (KBadj.smul_mem (star lam)
        ⟨conjTranspose_mem_orth_confSpan_hi K hZKB.1, ?_⟩)
      change Zᴴ * Bᴴ = 0; rw [← conjTranspose_mul, show B * Z = 0 from hZKB.2, conjTranspose_zero]⟩
    rw [hdisj, Submodule.mem_bot] at hmem_inf
    exact hZne ((smul_eq_zero.mp hmem_inf).resolve_left hlam_ne)
  have hHw₀ : H *ᵥ w₀ = 0 := by
    have hZw₀ : Z *ᵥ w₀ = 0 := by rw [← hPZ, ← hQw₀, mulVec_mulVec]; exact hPZQ_w₀
    have hZhw₀ : Zᴴ *ᵥ w₀ = 0 := by rw [← hZhP, ← mulVec_mulVec, hPw₀, mulVec_zero]
    simp [H, add_mulVec, smul_mulVec, hZw₀, hZhw₀]
  let y : Fin 6 → ℂ := H *ᵥ v₀
  have hZh_v₀ : Zᴴ *ᵥ v₀ = (P * Z * P)ᴴ *ᵥ v₀ := by
    have hsplit : Zᴴ = (P * Z * P)ᴴ + (P * Z * Q)ᴴ := by
      have : Z = P * Z * P + P * Z * Q := by
        rw [← mul_add, show P + Q = 1 by simp [Q], mul_one, hPZ]
      conv_lhs => rw [this]; rw [conjTranspose_add]
    rw [hsplit, add_mulVec, hPZQh_v₀, add_zero]
  have hZv₀ : Z *ᵥ v₀ = (P * Z * P) *ᵥ v₀ := calc
    Z *ᵥ v₀ = (P * Z) *ᵥ (P *ᵥ v₀) := by rw [hPZ, hPv₀]
    _ = (P * Z * P) *ᵥ v₀ := mulVec_mulVec v₀ (P * Z) P
  have hy_eq : y = lam • ((P * Z * P) *ᵥ v₀) + star lam • ((P * Z * P)ᴴ *ᵥ v₀) := by
    simp [y, H, add_mulVec, smul_mulVec, hZv₀, hZh_v₀]
  have hyP : y ∈ LinearMap.range P.mulVecLin := by
    rw [hy_eq]; refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · exact ⟨(Z * P) *ᵥ v₀, by simp [mulVec_mulVec, mul_assoc]⟩
    · refine ⟨(Zᴴ * P) *ᵥ v₀, ?_⟩
      simp [conjTranspose_mul, hPh, mulVec_mulVec, mul_assoc]
  have hy_orth : dotProduct (star v₀) y = 0 := by
    have hstar_c : dotProduct (star v₀) ((P * Z * P)ᴴ *ᵥ v₀) = star c := by
      simp only [c, dotProduct, mulVec, Pi.star_apply, conjTranspose_apply, star_sum, star_mul',
        star_star, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hy_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hstar_c]
    have hsum : lam * c + star lam * star c = lam * c + star (lam * c) := by
      rw [star_mul, mul_comm (star c)]
    rw [hsum, Complex.star_def, Complex.add_conj, hlam_re]; simp
  let ℓv : LinearMap.range P.mulVecLin →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ dotProduct (star v₀) x.1
      map_add' := fun _ _ ↦ dotProduct_add _ _ _
      map_smul' := fun _ _ ↦ by simp [dotProduct_smul] }
  set Vsub : Submodule ℂ (Fin 6 → ℂ) := (LinearMap.ker ℓv).map (LinearMap.range P.mulVecLin).subtype
  have hVsub2 : Module.finrank ℂ Vsub = 2 := by
    rw [Submodule.finrank_map_subtype_eq]
    have hrn := LinearMap.finrank_range_add_finrank_ker ℓv
    have hℓne : ℓv ⟨v₀, hv₀P⟩ ≠ 0 := fun h0 ↦ hv₀ne (eq_zero_of_dotProduct_star_self_zero_hi h0)
    have htop : LinearMap.range ℓv = ⊤ := eq_top_iff.mpr fun a _ ↦
      ⟨(a * (ℓv ⟨v₀, hv₀P⟩)⁻¹) • ⟨v₀, hv₀P⟩, by
        rw [LinearMap.map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hℓne, mul_one]⟩
    rw [htop, finrank_top, Module.finrank_self] at hrn
    change 1 + _ = P.rank at hrn; omega
  have hS_eq_V : LinearMap.range (P * Z * Q).mulVecLin = Vsub :=
    Submodule.eq_of_le_of_finrank_eq (by
      rintro _ ⟨t, rfl⟩
      refine ⟨⟨(P * Z * Q) *ᵥ t, ⟨(Z * Q) *ᵥ t, by simp [mulVec_mulVec, mul_assoc]⟩⟩, ?_, rfl⟩
      change dotProduct (star v₀) ((P * Z * Q) *ᵥ t) = 0
      rw [dotProduct_mulVec, show star v₀ ᵥ* (P * Z * Q) = star ((P * Z * Q)ᴴ *ᵥ v₀) by
            rw [star_mulVec, conjTranspose_conjTranspose], hPZQh_v₀, star_zero, zero_dotProduct])
      (by rw [hVsub2]; exact hPZQ2)
  obtain ⟨u₁, hu₁⟩ : y ∈ LinearMap.range (P * Z * Q).mulVecLin :=
    hS_eq_V.symm ▸ ⟨⟨y, hyP⟩, hy_orth, rfl⟩
  let u : Fin 6 → ℂ := (-lam⁻¹) • (Q *ᵥ u₁)
  have hPu : P *ᵥ u = 0 := by
    have hPQ : P * Q = 0 := by simp [Q, mul_sub, hPidem]
    change P *ᵥ ((-lam⁻¹) • (Q *ᵥ u₁)) = 0
    rw [mulVec_smul, mulVec_mulVec, hPQ, zero_mulVec, smul_zero]
  have hHu : H *ᵥ u = -y := by
    have hZu : Z *ᵥ u = (-lam⁻¹) • y := by
      change Z *ᵥ ((-lam⁻¹) • (Q *ᵥ u₁)) = (-lam⁻¹) • y
      rw [mulVec_smul, ← hPZ, mulVec_mulVec, show (P * Z * Q) *ᵥ u₁ = y from hu₁]
    have hZhu : Zᴴ *ᵥ u = 0 := by rw [← hZhP, ← mulVec_mulVec, hPu, mulVec_zero]
    rw [show H *ᵥ u = lam • (Z *ᵥ u) + star lam • (Zᴴ *ᵥ u) by simp [H, add_mulVec, smul_mulVec],
      hZu, hZhu, smul_zero, add_zero, smul_smul, mul_neg, mul_inv_cancel₀ hlam_ne, neg_one_smul]
  have hHvu : H *ᵥ (v₀ + u) = 0 := by
    rw [mulVec_add, show H *ᵥ v₀ = y from rfl, hHu, add_neg_cancel]
  have hli_ker : LinearIndependent ℂ ![w₀, v₀ + u] := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have hsum : a 0 • w₀ + a 1 • (v₀ + u) = 0 := by simpa [Fin.sum_univ_two] using ha
    have hPsum := congrArg (P *ᵥ ·) hsum
    rw [mulVec_add, mulVec_smul, mulVec_smul, hPw₀, mulVec_add, hPv₀, hPu, add_zero, smul_zero,
      zero_add, mulVec_zero] at hPsum
    have ha1 : a 1 = 0 := (smul_eq_zero.mp hPsum).resolve_right hv₀ne
    have ha0 : a 0 = 0 := (smul_eq_zero.mp (by simpa [ha1] using hsum)).resolve_right hw₀ne
    intro i; fin_cases i <;> assumption
  have hker_ge2 : 2 ≤ Module.finrank ℂ (LinearMap.ker H.mulVecLin) := by
    have hle : Submodule.span ℂ (Set.range ![w₀, v₀ + u]) ≤ LinearMap.ker H.mulVecLin := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
      · exact hHw₀
      · exact hHvu
    have := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hli_ker, Fintype.card_fin] at this; exact this
  have hH_le4 : H.rank ≤ 4 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn; change H.rank + _ = 6 at hrn; omega
  obtain ⟨hpos_ge2, hneg_ge2⟩ :=
    two_le_pos_neg_eigenvalues_of_isHermitian_mem_orthogonal_confusabilitySpan K hPI hH hHne
      ((LinearMap.BilinForm.mem_orthogonal_iff).mp hHW)
  have hrank_sum : H.rank = (Finset.univ.filter fun r : Fin 6 ↦ 0 < hH.eigenvalues r).card +
      (Finset.univ.filter fun r : Fin 6 ↦ hH.eigenvalues r < 0).card := by
    rw [rank_eq_card_eigenvalues_ne_zero_hi hH, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)]
    congr 1; ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [or_comm, ← ne_iff_lt_or_gt]
  have hH4 : H.rank = 4 := by omega
  have hpos2 : (Finset.univ.filter fun r : Fin 6 ↦ 0 < hH.eigenvalues r).card = 2 := by omega
  have hneg2 : (Finset.univ.filter fun r : Fin 6 ↦ hH.eigenvalues r < 0).card = 2 := by omega
  obtain ⟨hEpos2, hEneg2, hbijPos, hbijNeg⟩ :=
    bijective_domRestrict_eigenSubspace_of_rank_four_inertia_two_two
      K hr12 hno2 hH hHW hH4 hpos2 hneg2
  exact ⟨H, hH, hHW, hHne, hH4, hpos2, hneg2, hEpos2, hEneg2, hbijPos, hbijNeg⟩

end Kraus

end
