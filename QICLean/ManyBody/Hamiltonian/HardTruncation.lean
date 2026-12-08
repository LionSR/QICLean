/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import QICLean.Spectral.Eigenvalue.GroundEnergyBounds
import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
import QICLean.Spectral.LowEnergy.RelativeLowEnergyCloseness
import QICLean.Spectral.LowEnergy.WeightedLowRestriction
import QICLean.Analysis.Order.WeylMonotonicity
import QICLean.ManyBody.Dynamics.BoundedDegreeImaginaryTime
import QICLean.ManyBody.Hamiltonian.DisjointRegionalGround
import QICLean.ManyBody.Sites.Cut

/-!
# Hard truncation of a region of an interaction of bounded support and degree

Let `Φ` be an interaction whose terms are positive, `hᵢ ≥ 0`, each supported on at most `k`
sites, such that at every site the norms of the terms whose support contains the site sum to at
most `g` (with `g k > 0`). For a region `Λ`, the terms supported in `Λ` form `H_in`, the terms
supported outside `Λ` form `H_out`, and the terms crossing the cut at `Λ` form `Y`, with total
norm `b = ∑_{i ∈ crossingTerms T Λ} ‖hᵢ‖`, so that `H = H_in + H_out + Y` is the Hamiltonian of
`Φ`. Let `e_in`, `e_out` be the minimum eigenvalues of `H_in`, `H_out`. Clipping `H_in` at
`e_in + t` gives the hard truncation `F = min(H_in, e_in + t) + H_out + Y`; both `H` and `F`
are centered at `e_in + e_out`.

For `η > 0` and `t ≥ η + 3 b + 1`, the restrictions of `H - F` to the spectral spaces of `H`
and of `F` below `E + η`, where `E` is the ground energy of the centered `H`, have norm at most
`ξ = 4 g k (b + 1) exp(-(t - η - 3 b - 1) / (2 g k))`. The ordered eigenvalues below that
window shift by at most `ξ`, the ground energy by at most `ξ`, and the low spectral spaces are
close in both directions after an enlargement of the window. The ground space may be
degenerate.

The proof uses a common unit vector attaining both regional minima (the regions `Λ` and its
complement are disjoint), the norm-weighted conjugation bound
`‖e^{s(H_in - c)} Y e^{-s(H_in - c)}‖ ≤ 2 b` for `s = 1 / (2 g k)`, and the weighted restriction
estimate for the clipping error.

**Local fix (cutoff, constants and window count):** the cutoff is the sufficient
`t ≥ η + 3 b + 1` in place of the printed `t > η`, the decay rate is `1 / (2 g k)` with the
displayed prefactor in place of the printed constants, and the enlargement of the window
includes the ceiling window count and the ground shift. For an interval `Λ` of a
nearest-neighbour chain with contraction terms, `b ≤ 2` and the cutoff is `η + 7`. See
`docs/paper-gaps/alvv16_hard_truncation_windows.tex`.

Moved from TNLean, `TNLean/Lattice/HardTruncation.lean` at commit `e41c3b63`, restated for an
interaction on a system of sites with nonempty basis types and norm-weighted degree
`∑_{i : v ∈ T i} ‖hᵢ‖ ≤ g`; the crossing terms are `crossingTerms T Λ`, and the hypotheses
`0 < k`, `0 < g` are combined into `0 < g k`.

## Main results

* `ManyBody.Interaction.exists_region_hard_truncation_spectral_comparison`

## References

* Arad, Kuwahara and Landau, arXiv:1406.3898, Definition `def:Ht`, `low70.tex`,
  lines 684–697, and Theorem `thm:lowspec`, lines 719–748.
* Arad, Landau, Vazirani and Vidick, arXiv:1602.08828v2, Definition 4.3, Proposition 4.4 and
  Lemma 4.5, `local_alg_arxiv_v2.tex`, lines 873–968.
-/

open Matrix
open scoped BigOperators InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Interaction

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {ι : Type*} [Fintype ι] {T : ι → Finset V}

private theorem residual_coefficient_le {κ b E η t : ℝ} (hκ : 0 < κ) (hb : 0 ≤ b)
    (hE : E ≤ b) :
    (Real.exp (-(1 / (2 * κ)) * (t - (η + 3 * b + 1)) - 1) / (1 / (2 * κ))) *
        ((2 * b) / ((η + 3 * b + 1) - (E + η) - 2 * b)) ≤
      4 * κ * (b + 1) * Real.exp (-(t - (η + 3 * b + 1)) / (2 * κ)) := by
  have hd : 1 ≤ (η + 3 * b + 1) - (E + η) - 2 * b := by linarith
  have hq : (2 * b) / ((η + 3 * b + 1) - (E + η) - 2 * b) ≤ 2 * (b + 1) := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith
  have hexp : -(1 / (2 * κ)) * (t - (η + 3 * b + 1)) - 1 =
      -(t - (η + 3 * b + 1)) / (2 * κ) + (-1) := by
    field_simp
    ring
  have h1 : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hX : 0 < Real.exp (-(t - (η + 3 * b + 1)) / (2 * κ)) := Real.exp_pos _
  calc
    _ ≤ (Real.exp (-(1 / (2 * κ)) * (t - (η + 3 * b + 1)) - 1) / (1 / (2 * κ))) *
        (2 * (b + 1)) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = 4 * κ * (b + 1) * Real.exp (-(t - (η + 3 * b + 1)) / (2 * κ)) *
        Real.exp (-1) := by
      rw [hexp, Real.exp_add]
      field_simp
      ring
    _ ≤ 4 * κ * (b + 1) * Real.exp (-(t - (η + 3 * b + 1)) / (2 * κ)) * 1 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := mul_one _

omit [Fintype V] in
/-- The terms crossing the cut at `Λ` are those supported neither in `Λ` nor outside it. -/
private theorem crossingTerms_eq_filter (Λ : Finset V) :
    crossingTerms T Λ = Finset.univ.filter fun i ↦ ¬T i ⊆ Λ ∧ ¬Disjoint (T i) Λ := by
  classical
  ext i
  simp only [crossingTerms, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.not_subset, Finset.not_disjoint_iff]
  exact ⟨fun ⟨⟨v, hv, hvΛ⟩, ⟨w, hw, hwΛ⟩⟩ ↦ ⟨⟨w, hw, hwΛ⟩, ⟨v, hv, hvΛ⟩⟩,
    fun ⟨⟨w, hw, hwΛ⟩, ⟨v, hv, hvΛ⟩⟩ ↦ ⟨⟨v, hv, hvΛ⟩, ⟨w, hw, hwΛ⟩⟩⟩

/-- The restricted errors of a regional hard truncation. AKL14, arXiv:1406.3898, `def:Ht`,
lines 684–697, and `thm:lowspec`, lines 719–748, as Proposition 4.4(1) of ALVV,
arXiv:1602.08828v2, lines 894–921, within the module's local fix. -/
private theorem exists_region_hard_truncation_residuals (Φ : Interaction X T) {k : ℕ} {g : ℝ}
    (hgk : 0 < g * k) (hpos : ∀ i, 0 ≤ Φ.term i) (hk : ∀ i, (T i).card ≤ k)
    (hg : ∀ v, ∑ i : ι with v ∈ T i, ‖Φ.term i‖ ≤ g) (Λ : Finset V) :
    let Hin := ∑ i ∈ Finset.univ.filter (fun i ↦ T i ⊆ Λ), Φ.term i
    let Hout := ∑ i ∈ Finset.univ.filter (fun i ↦ ¬T i ⊆ Λ ∧ Disjoint (T i) Λ), Φ.term i
    let Y := ∑ i ∈ crossingTerms T Λ, Φ.term i
    let b : ℝ := ∑ i ∈ crossingTerms T Λ, ‖Φ.term i‖
    let κ : ℝ := g * k
    ∃ (ein eout : ℝ) (x z : Config X → ℂ) (E : ℝ),
      star x ⬝ᵥ x = 1 ∧ Hin *ᵥ x = (ein : ℂ) • x ∧ Hout *ᵥ x = (eout : ℂ) • x ∧
      (Hin - (ein : ℂ) • 1).PosSemidef ∧ (Hout - (eout : ℂ) • 1).PosSemidef ∧
      0 ≤ ein ∧ 0 ≤ eout ∧
      let H := Φ.hamiltonian - ((ein + eout : ℝ) : ℂ) • 1
      star z ⬝ᵥ z = 1 ∧ H *ᵥ z = (E : ℂ) • z ∧
      (H - (E : ℂ) • 1).PosSemidef ∧ 0 ≤ E ∧ E ≤ b ∧
      ∀ η t : ℝ, 0 < η → η + 3 * b + 1 ≤ t →
        let F := energyTruncation Hin (ein + t) + Hout + Y - ((ein + eout : ℝ) : ℂ) • 1
        ∃ (hH : H.IsHermitian) (hF : F.IsHermitian) (E' : ℝ) (z' : Config X → ℂ),
          F ≤ H ∧ star z' ⬝ᵥ z' = 1 ∧ F *ᵥ z' = (E' : ℂ) • z' ∧
          (F - (E' : ℂ) • (1 : Matrix (Config X) (Config X) ℂ)).PosSemidef ∧
          0 ≤ E' ∧ E' ≤ b ∧
          let ξ : ℝ := (4 : ℝ) * κ * (b + (1 : ℝ)) *
            Real.exp (-(t - (η + (3 : ℝ) * b + (1 : ℝ))) / ((2 : ℝ) * κ))
          ‖((toEuclideanCLM (n := Config X) (𝕜 := ℂ)) H -
              (toEuclideanCLM (n := Config X) (𝕜 := ℂ)) F).domRestrict
            (Submodule.spectralSpanLE
              ((isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis
                finrank_euclideanSpace) hH.eigenvalues₀ (E + η))‖ ≤ ξ ∧
          ‖((toEuclideanCLM (n := Config X) (𝕜 := ℂ)) H -
              (toEuclideanCLM (n := Config X) (𝕜 := ℂ)) F).domRestrict
            (Submodule.spectralSpanLE
              ((isSymmetric_toEuclideanLin_iff.mpr hF).eigenvectorBasis
                finrank_euclideanSpace) hF.eigenvalues₀ (E + η))‖ ≤ ξ := by
  intro Hin Hout Y b κ
  classical
  let Iin := Finset.univ.filter fun i ↦ T i ⊆ Λ
  let Iout := Finset.univ.filter fun i ↦ ¬T i ⊆ Λ ∧ Disjoint (T i) Λ
  have sum_supported_of_subset (s : Finset ι) (R : Finset V) (hR : ∀ i ∈ s, T i ⊆ R) :
      ∑ i ∈ s, Φ.term i ∈ supportedOperators X R :=
    sum_mem fun i hi ↦ supportedOperators_mono (hR i hi) (Φ.mem i)
  let A : Fin 2 → Matrix (Config X) (Config X) ℂ := ![Hin, Hout]
  let R : Fin 2 → Finset V := ![Λ, Λᶜ]
  have hR : Pairwise fun i j ↦ Disjoint (R i) (R j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [R, disjoint_compl_right, disjoint_compl_left]
  have hsA (j : Fin 2) : A j ∈ supportedOperators X (R j) := by
    fin_cases j
    · exact sum_supported_of_subset Iin Λ fun i hi ↦ (Finset.mem_filter.mp hi).2
    · refine sum_supported_of_subset Iout Λᶜ fun i hi ↦ ?_
      exact Finset.subset_compl_iff_disjoint_right.mpr (Finset.mem_filter.mp hi).2.2
  have hA (j : Fin 2) : (A j).PosSemidef := by
    fin_cases j
    · exact posSemidef_sum Iin fun i _ ↦ Matrix.nonneg_iff_posSemidef.mp (hpos i)
    · exact posSemidef_sum Iout fun i _ ↦ Matrix.nonneg_iff_posSemidef.mp (hpos i)
  have hY : Y.PosSemidef :=
    posSemidef_sum (crossingTerms T Λ) fun i _ ↦ Matrix.nonneg_iff_posSemidef.mp (hpos i)
  have hYb : Y ≤ (b : ℂ) • (1 : Matrix (Config X) (Config X) ℂ) := by
    have hterm (i : ι) : Φ.term i ≤ (‖Φ.term i‖ : ℝ) • (1 : Matrix (Config X) (Config X) ℂ) := by
      simpa only [Algebra.algebraMap_eq_smul_one] using
        (CStarAlgebra.norm_le_iff_le_algebraMap (Φ.term i) (norm_nonneg _) (hpos i)).mp le_rfl
    have hsumle : Y ≤ ∑ i ∈ crossingTerms T Λ,
        (‖Φ.term i‖ : ℝ) • (1 : Matrix (Config X) (Config X) ℂ) :=
      Finset.sum_le_sum fun i _ ↦ hterm i
    simpa only [← Finset.sum_smul, Complex.coe_smul] using hsumle
  have hsum : Φ.hamiltonian = (∑ j, A j) + Y := by
    rw [Fin.sum_univ_two]
    change ∑ i, Φ.term i = Hin + Hout + Y
    simp only [Hin, Hout, Y, crossingTerms_eq_filter]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ T i ⊆ Λ),
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun i ↦ ¬T i ⊆ Λ)
        (fun i ↦ Disjoint (T i) Λ), Finset.filter_filter, Finset.filter_filter, add_assoc]
  obtain ⟨e, x, hx, hxe_univ, he_univ⟩ := exists_common_unit_ground_of_disjoint_family
    Finset.univ R A (fun j _ ↦ (hA j).isHermitian)
    (fun i _ j _ hij ↦ hR hij) (fun j _ ↦ hsA j)
  have hxe (j : Fin 2) : A j *ᵥ x = (e j : ℂ) • x := hxe_univ j (Finset.mem_univ j)
  have he (j : Fin 2) : (A j - (e j : ℂ) • 1).PosSemidef := he_univ j (Finset.mem_univ j)
  have he_le (j : Fin 2) : (e j : ℂ) • (1 : Matrix (Config X) (Config X) ℂ) ≤ A j :=
    Matrix.le_iff.mpr (he j)
  let K (t : ℝ) (U : Finset (Fin 2)) :=
    ∑ j, ((if j ∈ U then cfc (fun r : ℝ ↦ min r (e j + t)) (A j) else A j) -
      (e j : ℂ) • (1 : Matrix (Config X) (Config X) ℂ))
  let B (t : ℝ) (U : Finset (Fin 2)) := K t U + Y
  have hclip (t : ℝ) (ht0 : 0 ≤ t) (U : Finset (Fin 2)) :
      (K t U).PosSemidef ∧
        ∃ (E : ℝ) (z : Config X → ℂ),
          star z ⬝ᵥ z = 1 ∧ B t U *ᵥ z = (E : ℂ) • z ∧
          (B t U - (E : ℂ) • (1 : Matrix (Config X) (Config X) ℂ)).PosSemidef ∧
          0 ≤ E ∧ E ≤ b := by
    obtain ⟨hKpos, hKzero⟩ := centered_partially_clipped_sum_posSemidef_and_mulVec_eq_zero
      A e t U (fun j ↦ (hA j).isHermitian) he_le x hxe ht0
    obtain ⟨E, z, hz, hzunit, hElow⟩ :=
      exists_unit_eigenvector_minEigenvalue (hKpos.add hY).isHermitian
    have hEb := groundEnergy_bounds_of_positive_boundary_and_zero_test
      (K t U) Y b E hKpos hY hYb x z hKzero hx hz hzunit hElow
    exact ⟨hKpos, E, z, hzunit, hz, hElow, hEb.1, hEb.2⟩
  let H := Φ.hamiltonian - ((e 0 + e 1 : ℝ) : ℂ) • 1
  have hcenter (t : ℝ) : B t ∅ = H := by
    simp only [B, K, H, Finset.notMem_empty, ite_false, Finset.sum_sub_distrib, hsum,
      Fin.sum_univ_two]
    push_cast
    rw [add_smul]
    abel
  obtain ⟨hX0, E, z, hz, hHz, hE, hE0, hEJ⟩ := hclip 0 le_rfl ∅
  have hHpos : H.PosSemidef := by
    rw [← hcenter 0]
    exact hX0.add hY
  have hHz' : H *ᵥ z = (E : ℂ) • z := by
    rw [← hcenter 0]
    exact hHz
  have hE' : (H - (E : ℂ) • 1).PosSemidef := by
    rw [← hcenter 0]
    exact hE
  refine ⟨e 0, e 1, x, z, E, hx, hxe 0, hxe 1, he 0, he 1,
    (hA 0).nonneg_of_normalized_eigenvector (e 0) x (hxe 0) hx,
    (hA 1).nonneg_of_normalized_eigenvector (e 1) x (hxe 1) hx,
    hz, hHz', hE', hE0, hEJ, ?_⟩
  intro η t hη ht F
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have ht0 : 0 ≤ t := by linarith
  have hmiddle : B t {0} = F := by
    simp only [B, K, Fin.sum_univ_two, Finset.mem_singleton, Fin.isValue, ite_true,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false]
    dsimp only [F, energyTruncation]
    push_cast
    rw [add_smul]
    simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one]
    abel
  have hdiff : H - F = Hin - energyTruncation Hin (e 0 + t) := by
    dsimp only [H, F]
    rw [hsum, Fin.sum_univ_two]
    change Hin + Hout + Y - _ - (energyTruncation Hin (e 0 + t) + Hout + Y - _) = _
    abel
  have hFH : F ≤ H := Matrix.le_iff.mpr (by
    rw [hdiff]
    exact Matrix.le_iff.mp ((hA 0).isHermitian.energyTruncation_le (e 0 + t)))
  obtain ⟨hX1, E', z', hz', hFz₀, hE'₀, hE'0, hE'J⟩ := hclip t ht0 {0}
  have hFz' : F *ᵥ z' = (E' : ℂ) • z' := by
    rw [← hmiddle]
    exact hFz₀
  have hE'' : (F - (E' : ℂ) • 1).PosSemidef := by
    rw [← hmiddle]
    exact hE'₀
  have hFpos : F.PosSemidef := by
    rw [← hmiddle]
    exact hX1.add hY
  let hH := hHpos.isHermitian
  let hF := hFpos.isHermitian
  refine ⟨hH, hF, E', z', hFH, hz', hFz', hE'', hE'0, hE'J, ?_⟩
  have hκ : 0 < κ := hgk
  have hg0 : 0 ≤ g := by
    by_contra h
    exact absurd hgk (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h)
      (Nat.cast_nonneg k)))
  let s : ℝ := 1 / (2 * κ)
  have hs0 : 0 < s := by positivity
  have hsκ : 2 * (g * k) * s ≤ 1 := by
    change 2 * κ * (1 / (2 * κ)) ≤ 1
    rw [mul_one_div_cancel (by positivity)]
  let u : ℝ := η + 3 * b + 1
  have hconj : ‖NormedSpace.exp (s • (A 0 - (e 0 + u) • (1 : Matrix (Config X)
      (Config X) ℂ))) * Y * NormedSpace.exp (-(s • (A 0 - (e 0 + u) •
        (1 : Matrix (Config X) (Config X) ℂ))))‖ ≤ 2 * b := by
    have hgin (v : V) : ∑ i ∈ Iin with v ∈ T i, ‖Φ.term i‖ ≤ g :=
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ (Finset.subset_univ _))
        (fun i _ _ ↦ norm_nonneg _)).trans (hg v)
    have hc := norm_exp_conjugation_shift_sum_le_weighted Φ Iin (crossingTerms T Λ)
      hpos hk hgin hg0 ((e 0 + u : ℝ) : ℂ) hs0.le hsκ
    simp only [Complex.coe_smul] at hc
    exact hc
  have hgap : 2 * b < u - (E + η) := by simp only [u]; linarith
  have hres (M : Matrix (Config X) (Config X) ℂ) (hM : M.IsHermitian)
      (U : Finset (Fin 2)) (hBM : B t U = M) :
      ‖((toEuclideanCLM (n := Config X) (𝕜 := ℂ)) H -
          (toEuclideanCLM (n := Config X) (𝕜 := ℂ)) F).domRestrict
        (Submodule.spectralSpanLE hM.eigenvectorBasis hM.eigenvalues (E + η))‖ ≤
          4 * κ * (b + 1) * Real.exp (-(t - (η + 3 * b + 1)) / (2 * κ)) := by
    have hEigen (v : Config X) : (toEuclideanCLM (n := Config X) (𝕜 := ℂ)) (B t U)
        (hM.eigenvectorBasis v) = (hM.eigenvalues v : ℂ) • hM.eigenvectorBasis v := by
      rw [hBM]
      exact hM.toEuclideanCLM_eigenvectorBasis v
    have hsingle := Matrix.norm_partially_clipped_truncation_low_le A
      (fun j ↦ (hA j).isHermitian)
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact commute_of_mem_supportedOperators_of_disjoint (hsA 0) (hsA 1) (hR hij)
        · exact commute_of_mem_supportedOperators_of_disjoint (hsA 1) (hsA 0) (hR hij)
        · exact absurd rfl hij)
      e (fun j ↦ Matrix.le_iff.mpr (he j)) U 0 Y u (E + η) s t (2 * b) hs0
      (by simp only [u]; linarith) ht hM.eigenvectorBasis hM.eigenvalues hEigen hconj hgap
    rw [← map_sub, hdiff]
    exact hsingle.trans (residual_coefficient_le hκ hb0 hEJ)
  constructor
  · rw [← hH.spectralSpanLE_eigenvectorBasis_eq (E + η)]
    exact hres H hH ∅ (hcenter t)
  · rw [← hF.spectralSpanLE_eigenvectorBasis_eq (E + η)]
    exact hres F hF {0} hmiddle

set_option maxRecDepth 2048 in
-- The low-energy restriction and spectral comparison unfold a nested spatial cut.
/-- **Hard truncation of a region.** Let the terms of `Φ` be positive, each supported on at most
`k` sites, such that at every site the norms of the terms whose support contains the site sum to
at most `g`, with `g k > 0`. For a region `Λ`, let `H_in`, `H_out` and `Y` be the sums of the
terms supported in `Λ`, supported outside `Λ`, and crossing the cut at `Λ`, and
`b = ∑_{i ∈ crossingTerms T Λ} ‖hᵢ‖` the total norm of the crossing terms. There are the minimum
eigenvalues `e_in, e_out ≥ 0` of `H_in` and `H_out` and one unit vector attaining both. Put
`H = Φ.hamiltonian - (e_in + e_out)`, with ground energy `E ∈ [0, b]`. For `η > 0` and
`t ≥ η + 3 b + 1`, the hard truncation `F = min(H_in, e_in + t) + H_out + Y - (e_in + e_out)`
satisfies `F ≤ H`, has ground energy `E' ∈ [0, b]`, and, with
`ξ = 4 g k (b + 1) exp(-(t - η - 3 b - 1) / (2 g k))`:
the restrictions of `H - F` to the spectral spaces of `H` and of `F` below `E + η` have norm at
most `ξ`; every eigenvalue `λᵢ(F) ≤ E + η`, numbered in decreasing order, satisfies
`λᵢ(F) ≤ λᵢ(H) ≤ λᵢ(F) + ξ`; `E' ≤ E ≤ E' + ξ`; and for every `δ > 0`, with
`η' = η + ξ + 2 ξ √(⌈η / (2ξ)⌉ / δ)`, the spectral space of `F` below `E' + η'` is `δ`-close to
that of `H` below `E + η`, and the spectral space of `H` below `E + η'` is `δ`-close to that of
`F` below `E' + η`.
AKL14, arXiv:1406.3898, `def:Ht`, lines 684–697, and `thm:lowspec`, lines 719–748; ALVV,
arXiv:1602.08828v2, Definition 4.3, Proposition 4.4 and Lemma 4.5, lines 873–968; within the
module's local fix. -/
theorem exists_region_hard_truncation_spectral_comparison (Φ : Interaction X T) {k : ℕ} {g : ℝ}
    (hgk : 0 < g * k) (hpos : ∀ i, 0 ≤ Φ.term i) (hk : ∀ i, (T i).card ≤ k)
    (hg : ∀ v, ∑ i : ι with v ∈ T i, ‖Φ.term i‖ ≤ g) (Λ : Finset V) :
    let Hin := ∑ i ∈ Finset.univ.filter (fun i ↦ T i ⊆ Λ), Φ.term i
    let Hout := ∑ i ∈ Finset.univ.filter (fun i ↦ ¬T i ⊆ Λ ∧ Disjoint (T i) Λ), Φ.term i
    let Y := ∑ i ∈ crossingTerms T Λ, Φ.term i
    let b : ℝ := ∑ i ∈ crossingTerms T Λ, ‖Φ.term i‖
    let κ : ℝ := g * k
    ∃ (ein eout : ℝ) (x z : Config X → ℂ) (E : ℝ),
      star x ⬝ᵥ x = 1 ∧ Hin *ᵥ x = (ein : ℂ) • x ∧ Hout *ᵥ x = (eout : ℂ) • x ∧
      (Hin - (ein : ℂ) • 1).PosSemidef ∧ (Hout - (eout : ℂ) • 1).PosSemidef ∧
      0 ≤ ein ∧ 0 ≤ eout ∧
      let H := Φ.hamiltonian - ((ein + eout : ℝ) : ℂ) • 1
      star z ⬝ᵥ z = 1 ∧ H *ᵥ z = (E : ℂ) • z ∧
      (H - (E : ℂ) • 1).PosSemidef ∧ 0 ≤ E ∧ E ≤ b ∧
      ∀ η t : ℝ, 0 < η → η + 3 * b + 1 ≤ t →
        let F := energyTruncation Hin (ein + t) + Hout + Y - ((ein + eout : ℝ) : ℂ) • 1
        ∃ (hH : H.IsHermitian) (hF : F.IsHermitian) (E' : ℝ) (z' : Config X → ℂ),
          F ≤ H ∧ star z' ⬝ᵥ z' = 1 ∧ F *ᵥ z' = (E' : ℂ) • z' ∧
          (F - (E' : ℂ) • (1 : Matrix (Config X) (Config X) ℂ)).PosSemidef ∧
          0 ≤ E' ∧ E' ≤ b ∧
          let ξ : ℝ := (4 : ℝ) * κ * (b + (1 : ℝ)) *
            Real.exp (-(t - (η + (3 : ℝ) * b + (1 : ℝ))) / ((2 : ℝ) * κ))
          let bH := (isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis
            finrank_euclideanSpace
          let bF := (isSymmetric_toEuclideanLin_iff.mpr hF).eigenvectorBasis
            finrank_euclideanSpace
          ‖((toEuclideanCLM (n := Config X) (𝕜 := ℂ)) H -
              (toEuclideanCLM (n := Config X) (𝕜 := ℂ)) F).domRestrict
            (Submodule.spectralSpanLE bH hH.eigenvalues₀ (E + η))‖ ≤ ξ ∧
          ‖((toEuclideanCLM (n := Config X) (𝕜 := ℂ)) H -
              (toEuclideanCLM (n := Config X) (𝕜 := ℂ)) F).domRestrict
            (Submodule.spectralSpanLE bF hF.eigenvalues₀ (E + η))‖ ≤ ξ ∧
          (∀ i : Fin (Fintype.card (Config X)), hF.eigenvalues₀ i ≤ E + η →
            hF.eigenvalues₀ i ≤ hH.eigenvalues₀ i ∧
              hH.eigenvalues₀ i ≤ hF.eigenvalues₀ i + ξ) ∧
          E' ≤ E ∧ E ≤ E' + ξ ∧
          ∀ δ : ℝ, 0 < δ →
            let η' : ℝ := η + ξ + 2 * ξ * Real.sqrt ((⌈η / (2 * ξ)⌉₊ : ℝ) / δ)
            Submodule.IsCloseTo δ
              (Submodule.spectralSpanLE bF hF.eigenvalues₀ (E' + η'))
              (Submodule.spectralSpanLE bH hH.eigenvalues₀ (E + η)) ∧
            Submodule.IsCloseTo δ
              (Submodule.spectralSpanLE bH hH.eigenvalues₀ (E + η'))
              (Submodule.spectralSpanLE bF hF.eigenvalues₀ (E' + η)) := by
  intro Hin Hout Y b κ
  obtain ⟨ein, eout, x, z, E, hx, hxin, hxout, hein, heout, hein0, heout0,
      hz, hHz, hElow, hE0, hEb, hclip⟩ :=
    exists_region_hard_truncation_residuals Φ hgk hpos hk hg Λ
  refine ⟨ein, eout, x, z, E, hx, hxin, hxout, hein, heout, hein0, heout0,
    hz, hHz, hElow, hE0, hEb, ?_⟩
  intro η t hη ht F
  obtain ⟨hH, hF, E', z', hFH, hz', hFz', hE'low, hE'0, hE'b, hresH, hresF⟩ :=
    hclip η t hη ht
  set ξ : ℝ := (4 : ℝ) * κ * (b + (1 : ℝ)) *
    Real.exp (-(t - (η + (3 : ℝ) * b + (1 : ℝ))) / ((2 : ℝ) * κ))
  have hminH : minEigenvalue hH = E := by
    simpa using hH.minEigenvalue_eq_add_of_centered_ground 0 E z hz
      (by simpa using hHz) (by simpa using hElow)
  have hminF : minEigenvalue hF = E' := by
    simpa using hF.minEigenvalue_eq_add_of_centered_ground 0 E' z' hz'
      (by simpa using hFz') (by simpa using hE'low)
  have hlastH := hH.eigenvalues₀_last_eq_minEigenvalue.trans hminH
  have hlastF := hF.eigenvalues₀_last_eq_minEigenvalue.trans hminF
  refine ⟨hH, hF, E', z', hFH, hz', hFz', hE'low, hE'0, hE'b, hresH, hresF,
    fun i hi ↦ ⟨hF.eigenvalues₀_mono hH hFH i,
      hH.eigenvalues₀_le_add_of_norm_domRestrict_low_le hF (E + η) ξ hresF i hi⟩, ?_⟩
  have hξ : 0 < ξ := by
    have hκ : 0 < κ := hgk
    have hb : 0 ≤ b := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
    positivity
  have hresult (δ : ℝ) (hδ : 0 < δ) := by
    have h := hH.groundEnergy_compare_and_isCloseTo_spectralSpanLE_of_norm_domRestrict_le
      hF hFH η ξ δ hη hξ hδ
    dsimp only at h
    rw [hlastH, hlastF] at h
    exact h hresH hresF
  obtain ⟨hgroundLower, hgroundUpper, -, -⟩ := hresult 1 zero_lt_one
  exact ⟨hgroundLower, hgroundUpper, fun δ hδ ↦ ⟨(hresult δ hδ).2.2.1, (hresult δ hδ).2.2.2⟩⟩

end ManyBody.Interaction
