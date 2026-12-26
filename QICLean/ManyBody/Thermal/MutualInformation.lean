/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.Defs
public import QICLean.ManyBody.Sites.RegionState
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Entropy.Conditional.ConditionalEntropy
import QICLean.Entropy.MutualInformation.CorrelationBound
import QICLean.Entropy.StrongSubadditivity.UnnormalizedStrongSubadditivity
import QICLean.ManyBody.Entropy.MixedRegionEntropy
import QICLean.ManyBody.Entropy.RegionEntropy

/-!
# The mutual information of two regions in a mixed state

For a density matrix `ρ` of a finite system of sites, `I(A : B) = S(ρ_A) + S(ρ_B) - S(ρ_{A ∪ B})`.
It bounds every connected correlation between the regions, and removing a buffer `C` from the
second region costs at most `2 S(ρ_C)`. Hence a buffer across which half of the mutual information
is lost bounds the mutual information itself: a finite correlation length implies an area law.

## Main definitions and results

* `ManyBody.stateMutualInformation`: the mutual information of two regions.
* `ManyBody.norm_correlation_sq_le_stateMutualInformation`: the bound of correlations
  (arXiv:0704.3906, eq. `twopoint`).
* `ManyBody.stateMutualInformation_eq_zero_iff`: it vanishes exactly in a product state.
* `ManyBody.stateMutualInformation_union_le`: `I(A : B ∪ C) ≤ I(A : B) + 2 S(C)`.
* `ManyBody.stateMutualInformation_le_four_mul_entropy`,
  `ManyBody.stateMutualInformation_le_card_mul_log`: the area law from a correlation length
  (arXiv:0704.3906, eq. `expt2area`).
* `ManyBody.stateMutualInformation_eq_of_pure`,
  `ManyBody.tendsto_stateMutualInformation_atTop_of_regionEntropy`: pure states with divergent
  block entropy.

## References

* M. M. Wolf, F. Verstraete, M. B. Hastings, J. I. Cirac, *Area laws in quantum systems: mutual
  information and correlations*, arXiv:0704.3906.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
open ManyBody.GlobalMarkov

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- The mutual information `I(A : B) = S(ρ_A) + S(ρ_B) - S(ρ_{A ∪ B})` of two regions in the state
`ρ` (arXiv:0704.3906, eq. `MIdef`). The regions are disjoint in every use. -/
noncomputable def stateMutualInformation (ρ : Matrix (Config X) (Config X) ℂ)
    (hρ : ρ.IsHermitian) (A B : Finset V) : ℝ :=
  regionEntropyOf ρ hρ A + regionEntropyOf ρ hρ B - regionEntropyOf ρ hρ (A ∪ B)

variable {ρ : Matrix (Config X) (Config X) ℂ}

/-- The state of two disjoint regions as a matrix on the product of their configurations. -/
private noncomputable def pairMatrix (ρ : Matrix (Config X) (Config X) ℂ) {A B : Finset V}
    (hAB : Disjoint A B) :
    Matrix (RegionConfig X A × RegionConfig X B) (RegionConfig X A × RegionConfig X B) ℂ :=
  (regionMatrix ρ (A ∪ B)).submatrix (regionUnionEquiv (β := X) hAB).symm
    (regionUnionEquiv (β := X) hAB).symm

omit [∀ v, DecidableEq (X v)] in
private theorem pairMatrix_posSemidef (hρ : ρ.PosSemidef) {A B : Finset V}
    (hAB : Disjoint A B) : (pairMatrix ρ hAB).PosSemidef :=
  (regionMatrix_posSemidef X hρ (A ∪ B)).submatrix _

omit [∀ v, DecidableEq (X v)] in
private theorem trace_pairMatrix {A B : Finset V} (hAB : Disjoint A B) :
    (pairMatrix ρ hAB).trace = ρ.trace := by
  rw [pairMatrix, Matrix.trace_submatrix_equiv, trace_regionMatrix]

private theorem entropy_pairMatrix (hρ : ρ.PosSemidef) {A B : Finset V} (hAB : Disjoint A B) :
    vonNeumannEntropy (pairMatrix ρ hAB) (pairMatrix_posSemidef hρ hAB).isHermitian =
        regionEntropyOf ρ hρ.isHermitian (A ∪ B) ∧
      vonNeumannEntropy (Matrix.partialTraceRight (pairMatrix ρ hAB))
          (pairMatrix_posSemidef hρ hAB).partialTraceRight.isHermitian =
        regionEntropyOf ρ hρ.isHermitian A ∧
      vonNeumannEntropy (Matrix.partialTraceLeft (pairMatrix ρ hAB))
          (pairMatrix_posSemidef hρ hAB).partialTraceLeft.isHermitian =
        regionEntropyOf ρ hρ.isHermitian B :=
  ⟨vonNeumannEntropy_submatrix_equiv _ _ (regionMatrix_posSemidef X hρ (A ∪ B)).isHermitian,
    vonNeumannEntropy_congr (partialTraceRight_regionMatrix_union X ρ A B hAB) _ _,
    vonNeumannEntropy_congr (partialTraceLeft_regionMatrix_union X ρ A B hAB) _ _⟩

private theorem stateMutualInformation_eq_pairMatrix (hρ : ρ.PosSemidef) {A B : Finset V}
    (hAB : Disjoint A B) :
    stateMutualInformation ρ hρ.isHermitian A B =
      vonNeumannEntropy (Matrix.partialTraceRight (pairMatrix ρ hAB))
          (pairMatrix_posSemidef hρ hAB).partialTraceRight.isHermitian +
        vonNeumannEntropy (Matrix.partialTraceLeft (pairMatrix ρ hAB))
          (pairMatrix_posSemidef hρ hAB).partialTraceLeft.isHermitian -
        vonNeumannEntropy (pairMatrix ρ hAB) (pairMatrix_posSemidef hρ hAB).isHermitian := by
  obtain ⟨h1, h2, h3⟩ := entropy_pairMatrix hρ hAB
  rw [h1, h2, h3, stateMutualInformation]

/-- The entropy of the region of all sites is the entropy of the state. -/
theorem regionEntropyOf_univ (hρ : ρ.IsHermitian) :
    regionEntropyOf ρ hρ Finset.univ = vonNeumannEntropy ρ hρ := by
  have : IsEmpty {v : V // v ∉ (Finset.univ : Finset V)} :=
    ⟨fun v ↦ v.property (Finset.mem_univ v.val)⟩
  let e := (Equiv.prodUnique (RegionConfig X Finset.univ)
    (ComplConfig X Finset.univ)).symm.trans (cutEquiv X Finset.univ).symm
  have h : regionMatrix ρ Finset.univ = ρ.submatrix e e := by
    ext a b
    rw [regionMatrix_apply, Fintype.sum_unique]
    rfl
  exact (vonNeumannEntropy_congr h _ (hρ.submatrix e)).trans
    (vonNeumannEntropy_submatrix_equiv _ _ hρ)

/-- The mutual information is symmetric in the two regions. -/
theorem stateMutualInformation_comm (hρ : ρ.IsHermitian) (A B : Finset V) :
    stateMutualInformation ρ hρ A B = stateMutualInformation ρ hρ B A := by
  unfold stateMutualInformation
  rw [Finset.union_comm B A]
  ring

/-- The mutual information of disjoint regions is nonnegative. -/
theorem stateMutualInformation_nonneg (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) {A B : Finset V}
    (hAB : Disjoint A B) : 0 ≤ stateMutualInformation ρ hρ.isHermitian A B :=
  sub_nonneg.mpr (regionMatrix_vonNeumannEntropy_union_le X hρ hρ1 A B hAB)

/-- **The mutual information vanishes exactly in a product state** (arXiv:0704.3906, after eq.
`MIdef`): for disjoint regions, `I(A : B) = 0` if and only if `ρ_{A ∪ B} = ρ_A ⊗ ρ_B`. -/
theorem stateMutualInformation_eq_zero_iff (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) {A B : Finset V}
    (hAB : Disjoint A B) :
    stateMutualInformation ρ hρ.isHermitian A B = 0 ↔
      (regionMatrix ρ (A ∪ B)).submatrix (regionUnionEquiv (β := X) hAB).symm
          (regionUnionEquiv (β := X) hAB).symm = regionMatrix ρ A ⊗ₖ regionMatrix ρ B := by
  rw [stateMutualInformation_eq_pairMatrix hρ hAB,
    Matrix.mutualInformation_eq_zero_iff (pairMatrix_posSemidef hρ hAB)
      ((trace_pairMatrix hAB).trans hρ1),
    show Matrix.partialTraceRight (pairMatrix ρ hAB) = regionMatrix ρ A from
      partialTraceRight_regionMatrix_union X ρ A B hAB,
    show Matrix.partialTraceLeft (pairMatrix ρ hAB) = regionMatrix ρ B from
      partialTraceLeft_regionMatrix_union X ρ A B hAB, pairMatrix]

/-- **Correlations are bounded by the mutual information** (arXiv:0704.3906, eq. `twopoint`).
For disjoint regions `A, B` and matrices `M_A`, `M_B` on them, the connected correlation
`C = ⟨M_A M_B⟩ - ⟨M_A⟩ ⟨M_B⟩` satisfies `|C|² ≤ 2 ‖M_A‖² ‖M_B‖² I(A : B)`. -/
theorem norm_correlation_sq_le_stateMutualInformation (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    {A B : Finset V} (hAB : Disjoint A B) {MA MB : Matrix (Config X) (Config X) ℂ}
    (hA : MA ∈ supportedOperators X A) (hB : MB ∈ supportedOperators X B) :
    ‖(ρ * (MA * MB)).trace - (ρ * MA).trace * (ρ * MB).trace‖ ^ 2 ≤
      2 * ‖MA‖ ^ 2 * ‖MB‖ ^ 2 * stateMutualInformation ρ hρ.isHermitian A B := by
  obtain ⟨a, rfl⟩ := exists_eq_place_of_mem_supportedOperators hA
  obtain ⟨b, rfl⟩ := exists_eq_place_of_mem_supportedOperators hB
  have hne : Nonempty (Config X) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [Matrix.trace] at hρ1
  have hX : ∀ v, Nonempty (X v) := fun v ↦ hne.map fun x ↦ x v
  have h1 : (ρ * (place A a * place B b)).trace = (pairMatrix ρ hAB * (a ⊗ₖ b)).trace := by
    rw [← place_union_kronecker hAB, trace_mul_place,
      ← Matrix.trace_submatrix_equiv (regionUnionEquiv (β := X) hAB).symm,
      ← Matrix.submatrix_mul_equiv _ _ _ (regionUnionEquiv (β := X) hAB).symm]
    simp [pairMatrix]
  have h := Matrix.norm_correlation_sq_le_mutualInformation (pairMatrix_posSemidef hρ hAB)
    ((trace_pairMatrix hAB).trans hρ1) a b
  rw [← stateMutualInformation_eq_pairMatrix hρ hAB, ← h1,
    show Matrix.partialTraceRight (pairMatrix ρ hAB) = regionMatrix ρ A from
      partialTraceRight_regionMatrix_union X ρ A B hAB,
    show Matrix.partialTraceLeft (pairMatrix ρ hAB) = regionMatrix ρ B from
      partialTraceLeft_regionMatrix_union X ρ A B hAB, ← trace_mul_place, ← trace_mul_place] at h
  rwa [norm_place, norm_place]

/-- **Removing a buffer.** `I(A : B ∪ C) ≤ I(A : B) + 2 S(ρ_C)` for pairwise disjoint regions
(arXiv:0704.3906, before eq. `expt2area`). -/
theorem stateMutualInformation_union_le (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    {A B C : Finset V} (hAC : Disjoint A C) (hBC : Disjoint B C) :
    stateMutualInformation ρ hρ.isHermitian A (B ∪ C) ≤
      stateMutualInformation ρ hρ.isHermitian A B + 2 * regionEntropyOf ρ hρ.isHermitian C := by
  have h1 : regionEntropyOf ρ hρ.isHermitian (B ∪ C) ≤
      regionEntropyOf ρ hρ.isHermitian B + regionEntropyOf ρ hρ.isHermitian C :=
    regionMatrix_vonNeumannEntropy_union_le X hρ hρ1 B C hBC
  have hD : Disjoint C (A ∪ B) := Finset.disjoint_union_right.mpr ⟨hAC.symm, hBC.symm⟩
  obtain ⟨e1, e2, e3⟩ := entropy_pairMatrix hρ hD
  have h2 := Entropy.vonNeumannEntropy_partialTraceLeft_add_negMulLog_le _
    (pairMatrix_posSemidef hρ hD)
  rw [e1, e2, e3, trace_pairMatrix, hρ1, Complex.one_re, Real.negMulLog_one, add_zero] at h2
  unfold stateMutualInformation
  rw [← Finset.union_assoc, Finset.union_comm (A ∪ B) C]
  linarith

/-- **A correlation length implies an area law** (arXiv:0704.3906, eq. `expt2area`). If removing
the buffer `C` leaves at most half of the mutual information of `A` with its exterior `B ∪ C`, then
that mutual information is at most `4 S(ρ_C)`. -/
theorem stateMutualInformation_le_four_mul_entropy (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    {A B C : Finset V} (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hhalf : stateMutualInformation ρ hρ.isHermitian A B ≤
      stateMutualInformation ρ hρ.isHermitian A (B ∪ C) / 2) :
    stateMutualInformation ρ hρ.isHermitian A (B ∪ C) ≤
      4 * regionEntropyOf ρ hρ.isHermitian C := by
  linarith [stateMutualInformation_union_le hρ hρ1 hAC hBC]

/-- The entropy of a region of `k` sites of dimension at most `d` is at most `k log d`. -/
theorem regionEntropyOf_le_card_mul_log (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) {d : ℕ}
    (C : Finset V) (hd : ∀ v ∈ C, Fintype.card (X v) ≤ d) :
    regionEntropyOf ρ hρ.isHermitian C ≤ C.card * Real.log d := by
  have hR := regionMatrix_posSemidef X hρ C
  have htr : (regionMatrix ρ C).trace = 1 := by rw [trace_regionMatrix, hρ1]
  refine (Entropy.vonNeumannEntropy_le_log_card hR htr).trans ?_
  have hne : Nonempty (RegionConfig X C) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [Matrix.trace] at htr
  rw [← Real.log_pow]
  refine Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) ?_
  have h : Fintype.card (RegionConfig X C) ≤ d ^ C.card := by
    exact Fintype.card_pi.trans_le <| (Finset.prod_le_pow_card _ _ _
      fun v _ ↦ hd v.val v.property).trans_eq (by simp)
  exact_mod_cast h

/-- **The area law from a correlation length, counted by sites** (arXiv:0704.3906, eq.
`expt2area`, where `S_C` is at most `ξ_M |∂A|` in units of the logarithm of the dimension of a
site). If removing the buffer `C` leaves at most half of the mutual information, then
`I(A : B ∪ C) ≤ 4 |C| log d`, with `d` a bound on the dimensions of the sites of `C`. -/
theorem stateMutualInformation_le_card_mul_log (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    {A B C : Finset V} (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hhalf : stateMutualInformation ρ hρ.isHermitian A B ≤
      stateMutualInformation ρ hρ.isHermitian A (B ∪ C) / 2) {d : ℕ}
    (hd : ∀ v ∈ C, Fintype.card (X v) ≤ d) :
    stateMutualInformation ρ hρ.isHermitian A (B ∪ C) ≤ 4 * (C.card * Real.log d) := by
  linarith [stateMutualInformation_le_four_mul_entropy hρ hρ1 hAC hBC hhalf,
    regionEntropyOf_le_card_mul_log hρ hρ1 C hd]

/-! ### Pure states -/

/-- In a pure state the mutual information of a region `A` with the exterior `B` of a buffer `C` is
`I(A : B) = S(A) + S(A ∪ C) - S(C)`, because complementary regions have the same entropy
(arXiv:0704.3906, the paragraph on the block entropy at zero temperature). -/
theorem stateMutualInformation_eq_of_pure (Ω : EuclideanSpace ℂ (Config X)) {A B C : Finset V}
    (hC : (A ∪ B)ᶜ = C) (hB : (A ∪ C)ᶜ = B) :
    stateMutualInformation (Matrix.vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))
        (Matrix.posSemidef_vecMulVec_self_star _).isHermitian A B =
      regionEntropy Ω A + regionEntropy Ω (A ∪ C) - regionEntropy Ω C := by
  rw [← regionEntropy_compl X Ω (A ∪ C), hB, ← hC, regionEntropy_compl X Ω (A ∪ B)]
  rfl

/-- **A divergent block entropy gives divergent mutual information at every separation**
(arXiv:0704.3906, the paragraph on the block entropy at zero temperature). Take pure states `Ω_n` of
finite systems, and buffers `C_n` of at most `c` sites of dimension at most `d` between regions
`A_n` and their exteriors `B_n`. If `S(A_n)` tends to infinity, so does `I(A_n : B_n)`. -/
theorem tendsto_stateMutualInformation_atTop_of_regionEntropy {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] {X : ∀ n, V n → Type*}
    [∀ n v, Fintype (X n v)] [∀ n v, DecidableEq (X n v)]
    (Ω : ∀ n, EuclideanSpace ℂ (Config (X n))) (hΩ : ∀ n, ‖Ω n‖ = 1) {A B C : ∀ n, Finset (V n)}
    (hC : ∀ n, (A n ∪ B n)ᶜ = C n) (hB : ∀ n, (A n ∪ C n)ᶜ = B n)
    {c d : ℕ} (hc : ∀ n, (C n).card ≤ c)
    (hd : ∀ n, ∀ v ∈ C n, Fintype.card (X n v) ≤ d)
    (hS : Filter.Tendsto (fun n ↦ regionEntropy (Ω n) (A n)) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ stateMutualInformation
        (Matrix.vecMulVec (WithLp.ofLp (Ω n)) (star (WithLp.ofLp (Ω n))))
        (Matrix.posSemidef_vecMulVec_self_star _).isHermitian (A n) (B n))
      Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun n ↦ ?_) (Filter.tendsto_atTop_add_const_right _
    (-(c * Real.log d)) hS)
  have hρ1 : (Matrix.vecMulVec (WithLp.ofLp (Ω n)) (star (WithLp.ofLp (Ω n)))).trace = 1 := by
    rw [Matrix.trace_vecMulVec_self_star, hΩ n, Complex.ofReal_one, one_pow]
  have hSC : regionEntropy (Ω n) (C n) ≤ (C n).card * Real.log d :=
    regionEntropyOf_le_card_mul_log (Matrix.posSemidef_vecMulVec_self_star (WithLp.ofLp (Ω n)))
      hρ1 (C n) (hd n)
  have hcard : ((C n).card : ℝ) * Real.log d ≤ c * Real.log d :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc n) (Real.log_natCast_nonneg d)
  have h0 : 0 ≤ regionEntropy (Ω n) (A n ∪ C n) := by
    refine vonNeumannEntropy_nonneg_of_posSemidef_trace_one (regionState_posSemidef _ (Ω n)) ?_
    exact (trace_regionMatrix _ _ _).trans hρ1
  rw [stateMutualInformation_eq_of_pure (Ω n) (hC n) (hB n)]
  linarith

end ManyBody
