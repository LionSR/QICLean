/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Filter.EnergyTruncation
public import QICLean.ManyBody.Sites.Cut
public import QICLean.Analysis.Order.LowEnergyPerturbation
public import QICLean.ManyBody.Dynamics.Interaction
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import QICLean.Spectral.Eigenvalue.GroundEnergyBounds
import QICLean.Spectral.LowEnergy.RelativeLowEnergyCloseness
import QICLean.Spectral.LowEnergy.WeightedLowRestriction
import QICLean.Analysis.Order.WeylMonotonicity
import QICLean.ManyBody.Dynamics.BoundedDegreeImaginaryTime
import QICLean.ManyBody.Sites.Placement.Basic
import QICLean.ManyBody.Sites.Product.ProductOperatorTrace
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Common ground vectors on disjoint regions

Operators supported on pairwise disjoint regions have a common unit vector attaining all their
minimum eigenvalues: on each region the projection onto a minimizing eigenvector of the regional
matrix has nonzero trace, the normalized trace is multiplicative on disjoint regions, so the product
of these projections is nonzero, and its columns are common eigenvectors. The
regional minima stay fixed while any subfamily is clipped: the centered partially clipped sums
are positive, annihilate the common vector, commute with every regional operator, dominate
their high-energy spectral projections, and obey explicit norm budgets after a bounded positive
connecting operator is added.

Moved from TNLean, `TNLean/Lattice/DisjointRegionalGround.lean` at commit `e41c3b63`, restated
on a system of sites with nonempty basis types (in place of `Fin q` at every site with
`0 < q`).

## Main results

* `ManyBody.exists_common_unit_ground_of_disjoint_family` — Hermitian operators on pairwise
  disjoint regions have a common unit vector attaining their minimum eigenvalues.
* `ManyBody.exists_disjoint_regional_clipping_structure` — one set of regional minima and one
  common vector for every clipping.
* `ManyBody.Interaction.exists_region_hard_truncation_spectral_comparison` — spectral comparison
  under hard truncation of a region (AKL14 `def:Ht`, `thm:lowspec`; ALVV Definition 4.3,
  Proposition 4.4, Lemma 4.5).

## References

* Arad, Landau, Vazirani and Vidick, arXiv:1602.08828v2, Definition 4.3 (`def:hard-trunc`),
  `local_alg_arxiv_v2.tex`, lines 873–886, Corollary `c:goodagsphardtrunc`, lines 979–1005,
  and Theorem `t:ais`, lines 1010–1024.
-/

@[expose] public section

open Matrix
open scoped BigOperators Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]

/-- Hermitian operators with pairwise disjoint supports have a common
unit vector attaining their minimum eigenvalues. ALVV, arXiv:1602.08828v2,
Corollary c:goodagsphardtrunc, lines 979–1005. -/
theorem exists_common_unit_ground_of_disjoint_family
    {ι : Type*}
    (s : Finset ι) (R : ι → Finset V)
    (A : ι → Matrix (Config X) (Config X) ℂ)
    (hA : ∀ i ∈ s, (A i).IsHermitian)
    (hdisj : (s : Set ι).Pairwise fun i j ↦ Disjoint (R i) (R j))
    (hsupp : ∀ i ∈ s, A i ∈ supportedOperators X (R i)) :
    ∃ (e : ι → ℝ) (x : Config X → ℂ),
      star x ⬝ᵥ x = 1 ∧
        (∀ i ∈ s, A i *ᵥ x = (e i : ℂ) • x) ∧
        ∀ i ∈ s, (A i - (e i : ℂ) • 1).PosSemidef := by
  classical
  -- on each region an operator of nonzero trace whose columns are ground vectors
  have hloc (i : ι) : ∃ (a : ℝ) (Q : Matrix (Config X) (Config X) ℂ), i ∈ s →
      Q ∈ supportedOperators X (R i) ∧ Q.trace ≠ 0 ∧ A i * Q = (a : ℂ) • Q ∧
        (A i - (a : ℂ) • 1).PosSemidef := by
    by_cases hi : i ∈ s
    swap
    · exact ⟨0, 0, fun h ↦ absurd h hi⟩
    obtain ⟨K, hK⟩ := exists_eq_place_of_mem_supportedOperators (hsupp i hi)
    obtain ⟨a, u, hu, hu1, hlow⟩ := exists_unit_eigenvector_minEigenvalue
      (H := K) (place_injective (R i) (by rw [place_conjTranspose, ← hK, (hA i hi).eq]))
    refine ⟨a, place (R i) (vecMulVec u (star u)), fun _ ↦ ⟨place_mem_supportedOperators _, ?_, ?_,
      ?_⟩⟩
    · rw [trace_place, trace_vecMulVec, dotProduct_comm, hu1, mul_one]
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    · rw [hK, ← place_mul, mul_vecMulVec, hu, smul_vecMulVec, place_smul]
    · rw [hK, ← place_one, ← place_smul, ← place_sub]
      exact posSemidef_place hlow
  choose e Q hQ using hloc
  -- the trace is multiplicative on disjoint regions, so the product of these operators is nonzero
  have hprod : ∀ t ⊆ s, ∃ P ∈ supportedOperators X (t.biUnion R), P.trace ≠ 0 ∧
      ∀ i ∈ t, A i * P = (e i : ℂ) • P := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨1, one_mem _, by
        rw [trace_one]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero, by simp⟩
    | @insert a t ha ih =>
      intro hts
      obtain ⟨has, hts⟩ := Finset.insert_subset_iff.mp hts
      obtain ⟨P, hP, hP0, hAP⟩ := ih hts
      obtain ⟨hQs, hQ0, hAQ, -⟩ := hQ a has
      have hd {i : ι} (hi : i ∈ t) : Disjoint (R a) (R i) :=
        hdisj has (hts hi) fun h ↦ ha (h ▸ hi)
      refine ⟨Q a * P, ?_, fun h ↦ ?_, fun i hi ↦ ?_⟩
      · rw [Finset.biUnion_insert]
        exact mul_mem (supportedOperators_mono Finset.subset_union_left hQs)
          (supportedOperators_mono Finset.subset_union_right hP)
      · have := trace_mul_mul_trace_one_of_disjoint
          ((Finset.disjoint_biUnion_right _ _ _).mpr fun i hi ↦ hd hi) hQs hP
        rw [h, zero_mul] at this
        exact mul_ne_zero hQ0 hP0 this.symm
      · rcases Finset.mem_insert.mp hi with rfl | hi
        · rw [← Matrix.mul_assoc, hAQ, Matrix.smul_mul]
        · rw [← Matrix.mul_assoc, (commute_of_mem_supportedOperators_of_disjoint
            (hsupp i (hts hi)) hQs (hd hi).symm).eq, Matrix.mul_assoc, hAP i hi, Matrix.mul_smul]
  obtain ⟨P, -, hP0, hAP⟩ := hprod s subset_rfl
  -- a normalized nonzero column of the product
  obtain ⟨σ, hσ⟩ : ∃ σ, P.col σ ≠ 0 := by
    by_contra! h
    exact hP0 (by rw [show P = 0 from Matrix.ext fun i j ↦ congrFun (h j) i, trace_zero])
  obtain ⟨c, hc⟩ : ∃ c : ℂ, star (c • P.col σ) ⬝ᵥ (c • P.col σ) = 1 := by
    have h0 : ‖WithLp.toLp 2 (P.col σ)‖ ≠ 0 := by simpa using hσ
    refine ⟨(‖WithLp.toLp 2 (P.col σ)‖⁻¹ : ℝ), ?_⟩
    have := inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ)
      (norm_smul_inv_norm (𝕜 := ℂ) (norm_ne_zero_iff.mp h0))
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
    simpa using this
  refine ⟨e, c • P.col σ, hc, fun i hi ↦ ?_, fun i hi ↦ (hQ i hi).2.2.2⟩
  rw [mulVec_smul, smul_comm, show A i *ᵥ P.col σ = (A i * P).col σ from rfl, hAP i hi]
  rfl

/-- **One set of regional minima for every clipping.** Let `A i` be supported on pairwise
disjoint regions `R i`, with `0 ≤ A i ≤ c i`, and let `0 ≤ Y ≤ C`. There are real numbers `e i`
and a unit vector `x` with `A i x = e i x` and `A i ≥ e i` for every `i` such that, for every
`t ≥ 0` and every set `T` of indices, `K = ∑ᵢ (Fᵢ - eᵢ)`, with `Fᵢ = min(A i, e i + t)` for
`i ∈ T` and `Fᵢ = A i` otherwise, satisfies: `K ≥ 0`, `K x = 0`, `K` commutes with every `A j`,
`u 1_{[e j + u, ∞)}(A j) ≤ K` for `0 ≤ u ≤ t`, `K + Y ≤ b` and `‖K + Y‖ ≤ b` with
`b = ∑_{i ∈ T} t + ∑_{i ∉ T} c i + C`, and `K + Y` has a unit eigenvector `z` at an eigenvalue
`E ∈ [0, C]` with `K + Y ≥ E`.
ALVV, arXiv:1602.08828v2, `def:hard-trunc`, lines 873–886, Corollary `c:goodagsphardtrunc`,
lines 979–1005, and Theorem `t:ais`, lines 1010–1024. -/
theorem exists_disjoint_regional_clipping_structure
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → Finset V)
    (A : ι → Matrix (Config X) (Config X) ℂ) (c : ι → ℕ)
    (hdisj : Pairwise fun i j ↦ Disjoint (R i) (R j))
    (hsupp : ∀ i, A i ∈ supportedOperators X (R i))
    (hpos : ∀ i, (A i).PosSemidef)
    (hcap : ∀ i, A i ≤ (c i : ℝ) • (1 : Matrix (Config X) (Config X) ℂ))
    (Y : Matrix (Config X) (Config X) ℂ) (C : ℕ)
    (hY : Y.PosSemidef) (hYC : Y ≤ (C : ℝ) • 1) :
    ∃ (e : ι → ℝ) (x : Config X → ℂ),
      star x ⬝ᵥ x = 1 ∧
      (∀ i, A i *ᵥ x = (e i : ℂ) • x) ∧
      (∀ i, (A i - (e i : ℂ) • 1).PosSemidef) ∧
      ∀ (t : ℝ), 0 ≤ t → ∀ T : Finset ι,
        let K := ∑ i, ((if i ∈ T then
          cfc (fun r : ℝ ↦ min r (e i + t)) (A i) else A i) -
            (e i : ℂ) • (1 : Matrix (Config X) (Config X) ℂ))
        K.PosSemidef ∧ K *ᵥ x = 0 ∧
        (∀ j, Commute K (A j)) ∧
        (∀ (j : ι) (u : ℝ), 0 ≤ u → u ≤ t →
          u • spectralProjectionGE (A j) (e j + u) ≤ K) ∧
        (K + Y ≤ ((∑ i, if i ∈ T then t else (c i : ℝ)) + (C : ℝ)) • 1) ∧
        (‖K + Y‖ ≤ (∑ i, if i ∈ T then t else (c i : ℝ)) + (C : ℝ)) ∧
        ∃ (E : ℝ) (z : Config X → ℂ),
          star z ⬝ᵥ z = 1 ∧ (K + Y) *ᵥ z = (E : ℂ) • z ∧
          (K + Y - (E : ℂ) • 1).PosSemidef ∧ 0 ≤ E ∧ E ≤ (C : ℝ) := by
  obtain ⟨e, x, hxunit, hx, helow⟩ := exists_common_unit_ground_of_disjoint_family
    Finset.univ R A (fun i _ ↦ (hpos i).isHermitian)
    (by intro i _ j _ hij; exact hdisj hij) (fun i _ ↦ hsupp i)
  have hxall (i : ι) : A i *ᵥ x = (e i : ℂ) • x := hx i (Finset.mem_univ i)
  have helowall (i : ι) : (A i - (e i : ℂ) • 1).PosSemidef :=
    helow i (Finset.mem_univ i)
  have he (i : ι) : (e i : ℂ) • (1 : Matrix (Config X) (Config X) ℂ) ≤ A i :=
    le_iff.mpr (helowall i)
  have hcomm : Pairwise fun i j ↦ Commute (A i) (A j) := by
    intro i j hij
    exact commute_of_mem_supportedOperators_of_disjoint (hsupp i) (hsupp j) (hdisj hij)
  refine ⟨e, x, hxunit, hxall, helowall, ?_⟩
  intro t ht T K
  obtain ⟨hXpos, hXzero⟩ :=
    centered_partially_clipped_sum_posSemidef_and_mulVec_eq_zero
      A e t T (fun i ↦ (hpos i).isHermitian) he x hxall ht
  obtain ⟨hTotalpos, hTotalcap, hTotalnorm⟩ :=
    centered_partially_clipped_sum_norm_le_budget A e c t T hpos he hcap
      (fun _ ↦ x) hxall (fun _ ↦ hxunit) ht Y C hY hYC
  obtain ⟨E, z, hz, hzunit, hElow⟩ := exists_unit_eigenvector_minEigenvalue hTotalpos.isHermitian
  have hEb := groundEnergy_bounds_of_positive_boundary_and_zero_test
    K Y (C : ℝ) E hXpos hY
    (by simpa only [Complex.coe_smul] using hYC) x z hXzero hxunit hz hzunit hElow
  refine ⟨hXpos, hXzero, ?_, ?_, hTotalcap, hTotalnorm,
    E, z, hzunit, hz, hElow, hEb.1, hEb.2⟩
  · exact fun j ↦ commute_centered_partially_clipped_sum A e t T hcomm j
  · exact fun j u hu hut ↦ spectralProjectionGE_le_centered_partially_clipped_sum
      A e t u T (fun i ↦ (hpos i).isHermitian) he hu hut j

section EnergyMerge

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix

/-- **Joining two disjoint regions.** For positive `A` and `B` supported on disjoint regions,
their least eigenvalues `e_A` and `e_B` are attained by one unit vector, and adding a positive
contraction `Y` gives a least eigenvalue `e_P` of `A + B + Y` with
`e_A + e_B ≤ e_P ≤ e_A + e_B + 1`. Hence estimates from below with error at most three for `A`
and `B` add to an estimate from below with error at most seven for `A + B + Y`.
Arad–Landau–Vazirani–Vidick, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1627–1632. -/
theorem exists_disjoint_regional_energy_merge {L q : ℕ}
    (hq : 0 < q) (S T : Finset (Fin L)) (hST : Disjoint S T)
    (A B Y : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (hAS : IsSupportedOn (X := fun _ ↦ Fin q) A S)
    (hBT : IsSupportedOn (X := fun _ ↦ Fin q) B T)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hY : Y.PosSemidef) (hY1 : Y ≤ 1) :
    ∃ (eA eB eP : ℝ) (x z : (Fin L → Fin q) → ℂ),
      star x ⬝ᵥ x = 1 ∧ A *ᵥ x = (eA : ℂ) • x ∧ B *ᵥ x = (eB : ℂ) • x ∧
      (A - (eA : ℂ) • 1).PosSemidef ∧ (B - (eB : ℂ) • 1).PosSemidef ∧
      star z ⬝ᵥ z = 1 ∧ (A + B + Y) *ᵥ z = (eP : ℂ) • z ∧
      (A + B + Y - (eP : ℂ) • 1).PosSemidef ∧
      eA + eB ≤ eP ∧ eP ≤ eA + eB + 1 ∧
      ∀ pA pB : ℝ, eA - 3 ≤ pA → pA ≤ eA → eB - 3 ≤ pB → pB ≤ eB →
        eP - 7 ≤ pA + pB ∧ pA + pB ≤ eP := by
  classical
  have hcap (D : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) (hD : D.PosSemidef) :
      D ≤ (⌈‖D‖⌉₊ : ℝ) • 1 := by
    simpa only [Algebra.algebraMap_eq_smul_one] using
      (CStarAlgebra.norm_le_iff_le_algebraMap D (by positivity) hD.nonneg).mp (Nat.le_ceil ‖D‖)
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨e, x, hx, hxe, he, hclip⟩ :=
    exists_disjoint_regional_clipping_structure (X := fun _ ↦ Fin q)
      ![S, T] ![A, B] ![⌈‖A‖⌉₊, ⌈‖B‖⌉₊]
      (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [disjoint_comm])
      (by intro i; fin_cases i <;> simpa using (by assumption))
      (by intro i; fin_cases i <;> simpa using (by assumption))
      (by
        intro i
        fin_cases i
        · exact hcap A hA
        · exact hcap B hB)
      Y 1 hY (by simpa using hY1)
  obtain ⟨_hX, _hxzero, _hcomm, _hhigh, _hcap, _hnorm, E, z, hz, hze, hE, hE0, hE1⟩ :=
    hclip 0 le_rfl ∅
  simp only [Finset.notMem_empty, ite_false, Fin.sum_univ_two, cons_val_zero,
    cons_val_one, Nat.cast_one] at hze hE hE1
  have hsplit : A - (e 0 : ℂ) • 1 + (B - (e 1 : ℂ) • 1) + Y =
      A + B + Y - ((e 0 + e 1 : ℝ) : ℂ) • 1 := by
    rw [Complex.ofReal_add, add_smul]
    abel
  refine ⟨e 0, e 1, E + e 0 + e 1, x, z, hx, hxe 0, hxe 1, he 0, he 1, hz,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsplit, sub_mulVec, smul_mulVec, one_mulVec] at hze
    simpa only [Complex.ofReal_add, add_smul, add_assoc] using (sub_eq_iff_eq_add.mp hze)
  · convert hE using 1
    simp only [Complex.ofReal_add, add_smul]
    abel
  · linarith only [hE0]
  · linarith only [hE1]
  · intro pA pB hpA hpAe hpB hpBe
    constructor <;> linarith only [hpA, hpAe, hpB, hpBe, hE0, hE1]

end EnergyMerge

section HardTruncation

open scoped InnerProductSpace

noncomputable section

namespace Interaction

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {ι : Type*} [Fintype ι] {T : ι → Finset V}

private theorem residual_coefficient_le {κ b E η t : ℝ} (hκ : 0 < κ) (hb : 0 ≤ b)
    (hE : E ≤ b) :
    (Real.exp (-(1 / (2 * κ)) * (t - (η + 3 * b + 1)) - 1) / (1 / (2 * κ))) *
        ((2 * b) / ((η + 3 * b + 1) - (E + η) - 2 * b)) ≤
      4 * κ * (b + 1) * Real.exp (-(t - (η + 3 * b + 1)) / (2 * κ)) := by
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
arXiv:1602.08828v2, lines 894–921, within the local fix below. -/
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
  have hclip (t : ℝ) (ht0 : 0 ≤ t) (U : Finset (Fin 2)) (M : Matrix (Config X) (Config X) ℂ)
      (hM : B t U = M) : M.IsHermitian ∧ ∃ (E : ℝ) (z : Config X → ℂ),
        star z ⬝ᵥ z = 1 ∧ M *ᵥ z = (E : ℂ) • z ∧ (M - (E : ℂ) • 1).PosSemidef ∧
          0 ≤ E ∧ E ≤ b := by
    subst hM
    obtain ⟨hKpos, hKzero⟩ := centered_partially_clipped_sum_posSemidef_and_mulVec_eq_zero
      A e t U (fun j ↦ (hA j).isHermitian) he_le x hxe ht0
    obtain ⟨E, z, hz, hzunit, hElow⟩ :=
      exists_unit_eigenvector_minEigenvalue (hKpos.add hY).isHermitian
    have hEb := groundEnergy_bounds_of_positive_boundary_and_zero_test
      (K t U) Y b E hKpos hY hYb x z hKzero hx hz hzunit hElow
    exact ⟨(hKpos.add hY).isHermitian, E, z, hzunit, hz, hElow, hEb.1, hEb.2⟩
  let H := Φ.hamiltonian - ((e 0 + e 1 : ℝ) : ℂ) • 1
  have hcenter (t : ℝ) : B t ∅ = H := by
    simp only [B, K, H, Finset.notMem_empty, ite_false, Finset.sum_sub_distrib, hsum,
      Fin.sum_univ_two]
    push_cast
    rw [add_smul]
    abel
  obtain ⟨hH, E, z, hz, hHz, hE, hE0, hEJ⟩ := hclip 0 le_rfl ∅ H (hcenter 0)
  refine ⟨e 0, e 1, x, z, E, hx, hxe 0, hxe 1, he 0, he 1,
    (hA 0).nonneg_of_normalized_eigenvector (e 0) x (hxe 0) hx,
    (hA 1).nonneg_of_normalized_eigenvector (e 1) x (hxe 1) hx,
    hz, hHz, hE, hE0, hEJ, ?_⟩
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
  obtain ⟨hF, E', z', hz', hFz', hE', hE'0, hE'J⟩ := hclip t ht0 {0} F hmiddle
  refine ⟨hH, hF, E', z', hFH, hz', hFz', hE', hE'0, hE'J, ?_⟩
  have hκ : 0 < κ := hgk
  have hg0 : 0 ≤ g := (pos_of_mul_pos_left hgk (Nat.cast_nonneg k)).le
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
    subst hBM
    have hsingle := Matrix.norm_partially_clipped_truncation_low_le A
      (fun j ↦ (hA j).isHermitian)
      (fun i j hij ↦ commute_of_mem_supportedOperators_of_disjoint (hsA i) (hsA j) (hR hij))
      e (fun j ↦ Matrix.le_iff.mpr (he j)) U 0 Y u (E + η) s t (2 * b) hs0
      (by simp only [u]; linarith) ht hM.eigenvectorBasis hM.eigenvalues
      hM.toEuclideanCLM_eigenvectorBasis hconj hgap
    rw [← map_sub, hdiff]
    exact hsingle.trans (residual_coefficient_le hκ hb0 hEJ)
  constructor
  · rw [← hH.spectralSpanLE_eigenvectorBasis_eq (E + η)]
    exact hres H hH ∅ (hcenter t)
  · rw [← hF.spectralSpanLE_eigenvectorBasis_eq (E + η)]
    exact hres F hF {0} hmiddle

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
arXiv:1602.08828v2, Definition 4.3, Proposition 4.4 and Lemma 4.5, lines 873–968.

**Local fix (cutoff, constants and window count):** the cutoff is the sufficient
`t ≥ η + 3 b + 1` in place of the printed `t > η`, the decay rate is `1 / (2 g k)` with the
displayed prefactor in place of the printed constants, and the enlargement of the window
includes the ceiling window count and the ground shift. For an interval `Λ` of a
nearest-neighbour chain with contraction terms, `b ≤ 2` and the cutoff is `η + 7`. See
`docs/paper-gaps/alvv16_hard_truncation_windows.tex`. -/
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
    positivity
  have hresult (δ : ℝ) (hδ : 0 < δ) := by
    have h := hH.groundEnergy_compare_and_isCloseTo_spectralSpanLE_of_norm_domRestrict_le
      hF hFH η ξ δ hη hξ hδ
    dsimp only at h
    rw [hlastH, hlastF] at h
    exact h hresH hresF
  obtain ⟨hgroundLower, hgroundUpper, -, -⟩ := hresult 1 zero_lt_one
  exact ⟨hgroundLower, hgroundUpper, fun δ hδ ↦ ⟨(hresult δ hδ).2.2.1, (hresult δ hδ).2.2.2⟩⟩

end Interaction

end

end HardTruncation

end ManyBody
