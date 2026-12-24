/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Stability.Defs
public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import QICLean.ManyBody.Dynamics.DecayFunction
import QICLean.ManyBody.Hamiltonian.Stability.RegionProjection
import QICLean.Spectral.Projection.ProjectionBounds
import QICLean.ManyBody.Dynamics.RapidDecay

/-!
# The local block decomposition

Local topological quantum order turns an operator that commutes with the ground projection, and has
rapidly decaying local parts about a site `u`, into a sum of local operators annihilated by the
ground projections of their balls, a small operator and a constant.

Let `P_q` be the ground projection of the ball of radius `q` about `u`, let `P₀ ≤ P_q` be the ground
projection of all sites, and let `A_q = ∑_{r ≤ q} Z_r - e` with a suitable constant `e`. Then
`‖A_q P_q‖` decays rapidly in `q`, and the terms of the decomposition are the differences
`(1 - P_q) A_q (1 - P_q) - (1 - P_{q-1}) A_{q-1} (1 - P_{q-1})`. This telescoping sum replaces the
double sum over the projections `P_{m-1} - P_m` of the source.

## Main results

* `ManyBody.Interaction.HasLocalTQO.exists_real_norm_compression_sub_le` — a local Hermitian
  operator is nearly a constant on the ground space.
* `ManyBody.Interaction.HasLocalTQO.norm_mul_regionGroundProjection_sq_le` — its norm on the ground
  space of a larger ball is controlled by its norm on the ground space of all sites.
* `ManyBody.Interaction.exists_telescoping_compressions` — the telescoping sum.
* `ManyBody.exists_local_block_decomposition` — the decomposition.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Corollary `cor:local_tqo`, Lemma `lemma:D_u` and the
  lemma after it. An adjustment of the radii in the source is recorded in
  `docs/paper-gaps/mz11_block_decomposition_radii.tex`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody

universe uV uX uk

section LocalTQO

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {T : ι → Finset V}
  {G : SimpleGraph V} {Φ : Interaction X T} {Δ : ℕ → ℝ} {M : ℕ}

namespace Interaction

/-- **A local Hermitian operator is nearly a constant on the ground space.** Michalakis and Zwolak,
arXiv:1109.1588, Definition `def:local_tqo`, compressed to the ground space of all sites. -/
theorem HasLocalTQO.exists_real_norm_compression_sub_le (h : Φ.HasLocalTQO G Δ M)
    (hΦ : ∀ i, (Φ.term i).PosSemidef) (hne : Φ.zeroSpace ≠ ⊥) {u : V} {r l : ℕ} (hr : r ≤ M)
    (hl : 1 ≤ l) (hlM : l ≤ M) {O : Matrix (Config X) (Config X) ℂ}
    (hO : O ∈ supportedOperators X (graphBall G u r)) (hOh : O.IsHermitian) :
    ∃ e : ℝ, |e| ≤ ‖O‖ + ‖O‖ * Δ l ∧
      ‖Φ.regionGroundProjection Finset.univ * (O - (e : ℂ) • 1) *
        Φ.regionGroundProjection Finset.univ‖ ≤ ‖O‖ * Δ l := by
  set P := Φ.regionGroundProjection (graphBall G u (r + l))
  set P₀ := Φ.regionGroundProjection Finset.univ
  have hP : IsStarProjection P := Φ.isStarProjection_regionGroundProjection _
  have hP₀ : IsStarProjection P₀ := Φ.isStarProjection_regionGroundProjection _
  have hle : P₀ * P = P₀ := regionGroundProjection_mul_of_superset hΦ (Finset.subset_univ _)
  have hle' : P * P₀ = P₀ := regionGroundProjection_mul_of_subset hΦ (Finset.subset_univ _)
  set c : ℂ := (P * O).trace / P.trace
  have hc : ((c.re : ℝ) : ℂ) = c := by
    refine Complex.conj_eq_iff_re.mp ?_
    have h1 : (starRingEnd ℂ) (P * O).trace = (P * O).trace := by
      rw [starRingEnd_apply, ← trace_conjTranspose, conjTranspose_mul, hOh.eq,
        show Pᴴ = P from hP.isSelfAdjoint.star_eq, trace_mul_comm]
    have h2 : (starRingEnd ℂ) P.trace = P.trace := by
      rw [starRingEnd_apply, ← trace_conjTranspose, show Pᴴ = P from hP.isSelfAdjoint.star_eq]
    rw [map_div₀, h1, h2]
  have hmain : ‖P * O * P - c • P‖ ≤ ‖O‖ * Δ l := h u r l hr hl hlM O hO
  have hcomp : P₀ * (O - (c.re : ℂ) • 1) * P₀ = P₀ * (P * O * P - c • P) * P₀ := by
    calc P₀ * (O - (c.re : ℂ) • 1) * P₀
        = P₀ * P * O * (P * P₀) - c • (P₀ * P * P₀) := by
          rw [hc, hle, hle']
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_smul,
          Matrix.smul_mul]
  have hsmall : ‖P₀ * (O - (c.re : ℂ) • 1) * P₀‖ ≤ ‖O‖ * Δ l := by
    rw [hcomp]
    exact ((norm_mul_projection_le _ hP₀).trans (norm_projection_mul_le _ hP₀)).trans hmain
  refine ⟨c.re, ?_, hsmall⟩
  have hN : ‖P₀‖ = 1 := by
    have h1 := CStarRing.norm_star_mul_self (x := P₀)
    rw [hP₀.isSelfAdjoint.star_eq, hP₀.isIdempotentElem.eq] at h1
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr (regionGroundProjection_univ_ne_zero hΦ hne))
      (by rw [← h1, one_mul])
  have h3 : ((c.re : ℝ) : ℂ) • P₀ = P₀ * O * P₀ - P₀ * (O - (c.re : ℂ) • 1) * P₀ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hP₀.isIdempotentElem.eq, sub_sub_cancel]
  have h4 := congrArg norm h3
  rw [norm_smul, hN, mul_one, Complex.norm_real, Real.norm_eq_abs] at h4
  rw [h4]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_mul_projection_le _ hP₀).trans (norm_projection_mul_le _ hP₀)) hsmall)

/-- **The norm on the ground space of a larger ball.** Michalakis and Zwolak, arXiv:1109.1588,
Corollary `cor:local_tqo`. -/
theorem HasLocalTQO.norm_mul_regionGroundProjection_sq_le (h : Φ.HasLocalTQO G Δ M)
    (hΦ : ∀ i, (Φ.term i).PosSemidef) (hne : Φ.zeroSpace ≠ ⊥) {u : V} {r l : ℕ} (hr : r ≤ M)
    (hl : 1 ≤ l) (hlM : l ≤ M) {O : Matrix (Config X) (Config X) ℂ}
    (hO : O ∈ supportedOperators X (graphBall G u r)) :
    ‖O * Φ.regionGroundProjection (graphBall G u (r + l))‖ ^ 2 ≤
      ‖O * Φ.regionGroundProjection Finset.univ‖ ^ 2 + 2 * (‖O‖ ^ 2 * Δ l) := by
  have h1 := h u r l hr hl hlM (Oᴴ * O) (mul_mem (star_mem hO) hO)
  rw [l2_opNorm_conjTranspose_mul_self, ← sq] at h1
  exact norm_mul_projection_sq_le_of_compression (Φ.isStarProjection_regionGroundProjection _)
    (Φ.isStarProjection_regionGroundProjection _) (regionGroundProjection_univ_ne_zero hΦ hne)
    (regionGroundProjection_mul_of_superset hΦ (Finset.subset_univ _)) h1

/-- **The telescoping sum of compressions.** Let `P_q` be the ground projection of the ball of
radius `q` about `u` and let `A_q` be Hermitian operators on these balls. The differences `W_q` of
consecutive compressions `(1 - P_q) A_q (1 - P_q)` are Hermitian operators on the balls, annihilate
`P_q`, and have norm at most `‖A_q - A_{q-1}‖ + 2 ‖A_{q-1} P_{q-1}‖`. This replaces the block
decomposition of Michalakis and Zwolak, arXiv:1109.1588, Lemma `lemma:D_u`. -/
theorem exists_telescoping_compressions (hΦ : ∀ i, (Φ.term i).PosSemidef) (G : SimpleGraph V)
    (u : V) (A : ℕ → Matrix (Config X) (Config X) ℂ) (hAh : ∀ q, (A q).IsHermitian)
    (hAs : ∀ q, A q ∈ supportedOperators X (graphBall G u q)) :
    ∃ W : ℕ → Matrix (Config X) (Config X) ℂ,
      (∀ q, W q ∈ supportedOperators X (graphBall G u q) ∧ (W q).IsHermitian ∧
        W q * Φ.regionGroundProjection (graphBall G u q) = 0) ∧
      ‖W 0‖ ≤ ‖A 0‖ ∧
      (∀ q, ‖W (q + 1)‖ ≤ ‖A (q + 1) - A q‖ +
        2 * ‖A q * Φ.regionGroundProjection (graphBall G u q)‖) ∧
      ∀ m, ∑ r ∈ Finset.range (m + 1), W r =
        (1 - Φ.regionGroundProjection (graphBall G u m)) * A m *
          (1 - Φ.regionGroundProjection (graphBall G u m)) := by
  set P : ℕ → Matrix (Config X) (Config X) ℂ := fun q ↦
    Φ.regionGroundProjection (graphBall G u q)
  have hP (q : ℕ) : IsStarProjection (P q) := Φ.isStarProjection_regionGroundProjection _
  have hPs (q : ℕ) : P q ∈ supportedOperators X (graphBall G u q) :=
    Φ.regionGroundProjection_mem_supportedOperators _
  have hPP {a b : ℕ} (hab : a ≤ b) : P a * P b = P b :=
    regionGroundProjection_mul_of_subset hΦ (graphBall_mono G u hab)
  set B : ℕ → Matrix (Config X) (Config X) ℂ := fun q ↦ (1 - P q) * A q * (1 - P q) with hB
  have hBh (q : ℕ) : (B q).IsHermitian := by
    have h1 := isHermitian_conjTranspose_mul_mul (1 - P q) (hAh q)
    rwa [show (1 - P q)ᴴ = 1 - P q from (hP q).one_sub.isSelfAdjoint.star_eq] at h1
  have hBs (q : ℕ) : B q ∈ supportedOperators X (graphBall G u q) :=
    mul_mem (mul_mem (sub_mem (one_mem _) (hPs q)) (hAs q)) (sub_mem (one_mem _) (hPs q))
  have hBP {a b : ℕ} (hab : a ≤ b) : B a * P b = 0 := by
    have h2 : (1 - P a) * P b = 0 := by rw [Matrix.sub_mul, hPP hab, Matrix.one_mul, sub_self]
    rw [hB, Matrix.mul_assoc, h2, Matrix.mul_zero]
  refine ⟨fun q ↦ Nat.casesOn q (B 0) fun k ↦ B (k + 1) - B k, fun q ↦ ?_, ?_, fun k ↦ ?_,
    fun m ↦ ?_⟩
  · cases q with
    | zero => exact ⟨hBs 0, hBh 0, hBP le_rfl⟩
    | succ k =>
      refine ⟨sub_mem (hBs _) (supportedOperators_mono (graphBall_mono G u (Nat.le_succ k))
        (hBs k)), (hBh _).sub (hBh _), ?_⟩
      change (B (k + 1) - B k) * P (k + 1) = 0
      rw [Matrix.sub_mul, hBP le_rfl, hBP (Nat.le_succ k), sub_zero]
  · exact (norm_mul_projection_le _ (hP 0).one_sub).trans
      (norm_projection_mul_le _ (hP 0).one_sub)
  · exact (hAh k).norm_compression_sub_compression_le (A (k + 1)) (hP k) (hP (k + 1))
      (hPP (Nat.le_succ k)) (regionGroundProjection_mul_of_superset hΦ
        (graphBall_mono G u (Nat.le_succ k)))
  · induction m with
    | zero => exact Finset.sum_range_one _
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      exact add_sub_cancel _ _

end Interaction

end LocalTQO

/-- **Local block decomposition.** Let `Δ` and `f ≥ 0` decay rapidly. There is a rate `w` of rapid
decay, depending on `Δ` and `f` only, such that the following holds for every interaction with
positive semidefinite terms, nonzero zero space and local topological quantum order `Δ` up to the
scale `M`. If the Hermitian operators `Z_r` are supported on the balls of radius `r` about `u`, with
`‖Z_r‖ ≤ J f(r)`, and their sum commutes with the ground projection, then `∑ Z_r = ∑_{r ≤ M} W_r + D
+ e` with Hermitian `W_r` on the balls of radius `r` that annihilate the ground projections of these
balls, `‖W_r‖ ≤ J w(r)` and `‖D‖ ≤ J w(M)`. If `Δ` and `f` decay like a stretched exponential, so
does `w`, with the same exponent. Michalakis and Zwolak, arXiv:1109.1588, Lemma `lemma:D_u` and the
lemma after it. -/
theorem exists_local_block_decomposition {Δ f : ℕ → ℝ} (hΔ : HasRapidDecay Δ)
    (hf : HasRapidDecay f) (hf0 : ∀ r, 0 ≤ f r) :
    ∃ w : ℕ → ℝ, HasRapidDecay w ∧ (∀ r, 0 ≤ w r) ∧
      (∀ α, 0 < α → α ≤ 1 → HasStretchedRate Δ α → HasStretchedRate f α → HasStretchedRate w α) ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), (∀ i, (Φ.term i).PosSemidef) →
        Φ.zeroSpace ≠ ⊥ → ∀ M : ℕ, Φ.HasLocalTQO G Δ M → ∀ (u : V) (N : ℕ) (J : ℝ), 0 ≤ J →
        ∀ Z : ℕ → Matrix (Config X) (Config X) ℂ,
        (∀ r, Z r ∈ supportedOperators X (graphBall G u r)) → (∀ r, (Z r).IsHermitian) →
        (∀ r, ‖Z r‖ ≤ J * f r) →
        Commute (∑ r ∈ Finset.range N, Z r) (Φ.regionGroundProjection Finset.univ) →
        ∃ (W : ℕ → Matrix (Config X) (Config X) ℂ) (D : Matrix (Config X) (Config X) ℂ) (e : ℝ),
          (∀ r ≤ M, W r ∈ supportedOperators X (graphBall G u r) ∧ (W r).IsHermitian ∧
            W r * Φ.regionGroundProjection (graphBall G u r) = 0 ∧ ‖W r‖ ≤ J * w r) ∧
          D.IsHermitian ∧ ‖D‖ ≤ J * w M ∧
          ∑ r ∈ Finset.range N, Z r =
            ∑ r ∈ Finset.range (M + 1), W r + D + (e : ℂ) • 1 := by
  obtain ⟨F, hF, hFa, hF0, hFs, hFr⟩ := hf.exists_antitone_tail hf0
  obtain ⟨E, hE, hEa, hE0, hE1, hΔE, hEr⟩ := hΔ.exists_antitone_majorant
  -- the rates: `κ` on the ground space, `β` on the ground spaces of the balls
  set K : ℝ := F 0 * (2 + E 0) with hK
  set κ : ℕ → ℝ := fun m ↦ F (m / 2) + F 0 * E (m - m / 2) with hκ
  set β : ℕ → ℝ := fun m ↦ κ m + 2 * F (m / 2) + K * √(2 * E (m - m / 2)) with hβ
  have hK0 : 0 ≤ K := mul_nonneg (hF0 0) (by linarith [hE0 0])
  have hκ0 (m : ℕ) : 0 ≤ κ m := add_nonneg (hF0 _) (mul_nonneg (hF0 _) (hE0 _))
  have hβ0 (m : ℕ) : 0 ≤ β m :=
    add_nonneg (add_nonneg (hκ0 m) (mul_nonneg zero_le_two (hF0 _)))
      (mul_nonneg hK0 (Real.sqrt_nonneg _))
  have hκa : Antitone κ := fun a b hab ↦ add_le_add (hFa (by omega))
    (mul_le_mul_of_nonneg_left (hEa (by omega)) (hF0 0))
  have hF2 : HasRapidDecay fun m ↦ F (m / 2) := hF.comp_of_le fun r ↦ by omega
  have hE2 : HasRapidDecay fun m ↦ E (m - m / 2) := hE.comp_of_le fun r ↦ by omega
  have hβr : HasRapidDecay β := ((hF2.add (hE2.const_mul _)).add (hF2.const_mul 2)).add
    ((hE2.const_mul 2).sqrt.const_mul K)
  have hKβ : K ≤ β 0 := by
    have h1 : (1 : ℝ) ≤ √(2 * E (0 - 0 / 2)) :=
      Real.one_le_sqrt.mpr (by simpa using by linarith [hE1])
    have h2 := mul_le_mul_of_nonneg_left h1 hK0
    have h3 := hκ0 0
    simp only [hβ]
    linarith [hF0 (0 / 2)]
  refine ⟨fun q ↦ f q + F q + 2 * β (q - 1) + 2 * β q,
    ((hf.add hF).add ((hβr.comp_of_le (φ := fun q ↦ q - 1) fun r ↦ by omega).const_mul 2)).add
      (hβr.const_mul 2), fun q ↦ ?_, fun α hα hα1 hΔα hfα ↦ ?_, ?_⟩
  · linarith [hf0 q, hF0 q, hβ0 (q - 1), hβ0 q]
  · have h1 := hFr α hα hα1 hfα
    have h2 := h1.comp_of_le hα hα1 (φ := fun m ↦ m / 2) fun r ↦ by omega
    have h3 := (hEr α hα hΔα).comp_of_le hα hα1 (φ := fun m ↦ m - m / 2) fun r ↦ by omega
    have h4 : HasStretchedRate β α := ((h2.add (h3.const_mul _)).add (h2.const_mul 2)).add
      ((h3.const_mul 2).sqrt.const_mul K)
    exact ((hfα.add h1).add ((h4.comp_of_le hα hα1 (φ := fun q ↦ q - 1)
      fun r ↦ by omega).const_mul 2)).add (h4.const_mul 2)
  intro V _ _ X _ _ ι _ T G Φ hΦ hne M hTQO u N J hJ Z hZs hZh hZn hcomm
  set P : ℕ → Matrix (Config X) (Config X) ℂ := fun q ↦ Φ.regionGroundProjection (graphBall G u q)
  set P₀ := Φ.regionGroundProjection Finset.univ
  have hP (q : ℕ) : IsStarProjection (P q) := Φ.isStarProjection_regionGroundProjection _
  have hP₀ : IsStarProjection P₀ := Φ.isStarProjection_regionGroundProjection _
  -- the partial sums, with the terms beyond `N` removed
  set Y : ℕ → Matrix (Config X) (Config X) ℂ := fun r ↦ if r < N then Z r else 0 with hY
  have hYs (r : ℕ) : Y r ∈ supportedOperators X (graphBall G u r) := by
    simp only [hY]; split_ifs; exacts [hZs r, zero_mem _]
  have hYh (r : ℕ) : (Y r).IsHermitian := by
    simp only [hY]; split_ifs; exacts [hZh r, isHermitian_zero]
  have hYn (r : ℕ) : ‖Y r‖ ≤ J * f r := by
    simp only [hY]; split_ifs; exacts [hZn r, by simpa using mul_nonneg hJ (hf0 r)]
  set S : ℕ → Matrix (Config X) (Config X) ℂ := fun j ↦ ∑ r ∈ Finset.range (j + 1), Y r with hS
  set S₀ := ∑ r ∈ Finset.range N, Z r
  have hIco (a b : ℕ) : ‖∑ r ∈ Finset.Ico a b, Y r‖ ≤ J * F a :=
    calc _ ≤ ∑ r ∈ Finset.Ico a b, J * f r := norm_sum_le_of_le _ fun r _ ↦ hYn r
      _ ≤ J * F a := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hFs a b) hJ
  have hdiff {a b : ℕ} (hab : a ≤ b) : ‖S b - S a‖ ≤ J * F a := by
    have h1 : S b - S a = ∑ r ∈ Finset.Ico (a + 1) (b + 1), Y r :=
      (Finset.sum_Ico_eq_sub _ (by omega)).symm
    rw [h1]
    exact (hIco _ _).trans (mul_le_mul_of_nonneg_left (hFa (Nat.le_succ a)) hJ)
  have hS₀ (j : ℕ) : S₀ = S (N + j) := by
    have h1 : S₀ = ∑ r ∈ Finset.range N, Y r :=
      Finset.sum_congr rfl fun r hr ↦ (ite_eq_left (Finset.mem_range.mp hr)).symm
    rw [h1]
    exact Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
      fun r _ hr ↦ ite_eq_right (by simpa using hr)
  have hS₀d (j : ℕ) : ‖S₀ - S j‖ ≤ J * F j := by rw [hS₀ j]; exact hdiff (by omega)
  have hSn (j : ℕ) : ‖S j‖ ≤ J * F 0 := by
    simpa only [← Finset.range_eq_Ico] using hIco 0 (j + 1)
  have hSh (j : ℕ) : (S j).IsHermitian :=
    (isSelfAdjoint_sum _ fun r _ ↦ (hYh r).isSelfAdjoint).isHermitian
  have hSs (j : ℕ) : S j ∈ supportedOperators X (graphBall G u j) :=
    sum_mem fun r hr ↦ supportedOperators_mono
      (graphBall_mono G u (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))) (hYs r)
  have hΔ' (l : ℕ) : Δ l ≤ E l := (le_abs_self _).trans (hΔE l)
  -- the constant
  obtain ⟨e, he, heP⟩ : ∃ e : ℝ, |e| ≤ J * F 0 * (1 + E 0) ∧
      ‖P₀ * (S (M / 2) - (e : ℂ) • 1) * P₀‖ ≤ J * (F 0 * E (M - M / 2)) := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · refine ⟨0, by simpa using by positivity [hF0 0, hE0 0], ?_⟩
      rw [Complex.ofReal_zero, zero_smul, sub_zero]
      refine ((norm_mul_projection_le _ hP₀).trans (norm_projection_mul_le _ hP₀)).trans
        ((hSn _).trans (mul_le_mul_of_nonneg_left ?_ hJ))
      exact le_mul_of_one_le_right (hF0 0) (by simpa using hE1)
    · obtain ⟨e, h1, h2⟩ := hTQO.exists_real_norm_compression_sub_le hΦ hne (u := u)
        (r := M / 2) (l := M - M / 2) (by omega) (by omega) (by omega) (hSs _) (hSh _)
      have h3 : ‖S (M / 2)‖ * Δ (M - M / 2) ≤ J * F 0 * E (M - M / 2) :=
        (mul_le_mul_of_nonneg_left (hΔ' _) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (hSn _) (hE0 _))
      refine ⟨e, h1.trans ?_, h2.trans (h3.trans_eq (mul_assoc _ _ _))⟩
      rw [mul_add, mul_one]
      exact add_le_add (hSn _) (h3.trans
        (mul_le_mul_of_nonneg_left (hEa (Nat.zero_le _)) (mul_nonneg hJ (hF0 0))))
  set A : ℕ → Matrix (Config X) (Config X) ℂ := fun j ↦ S j - (e : ℂ) • 1 with hA
  have heh : ((e : ℂ) • (1 : Matrix (Config X) (Config X) ℂ)).IsHermitian :=
    isHermitian_one.smul (Complex.conj_ofReal e)
  have hAh (j : ℕ) : (A j).IsHermitian := (hSh j).sub heh
  have hAs (j : ℕ) : A j ∈ supportedOperators X (graphBall G u j) :=
    sub_mem (hSs j) (SMulMemClass.smul_mem _ (one_mem _))
  have hAn (j : ℕ) : ‖A j‖ ≤ J * K := by
    have h1 : ‖(e : ℂ) • (1 : Matrix (Config X) (Config X) ℂ)‖ ≤ |e| := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg e) (IsStarProjection.one _).norm_le
    calc ‖A j‖ ≤ J * F 0 + J * F 0 * (1 + E 0) :=
          (norm_sub_le _ _).trans (add_le_add (hSn j) (h1.trans he))
      _ = J * K := by rw [hK]; ring
  -- the full sum on the ground space
  have hground : ‖(S₀ - (e : ℂ) • 1) * P₀‖ ≤ J * κ M := by
    have h1 : (S₀ - (e : ℂ) • 1) * P₀ = P₀ * (S₀ - (e : ℂ) • 1) * P₀ := by
      have h2 : Commute (S₀ - (e : ℂ) • 1) P₀ :=
        hcomm.sub_left ((Commute.one_left P₀).smul_left _)
      rw [← h2.eq, Matrix.mul_assoc, hP₀.isIdempotentElem.eq]
    have h3 : P₀ * (S₀ - (e : ℂ) • 1) * P₀ =
        P₀ * (S₀ - S (M / 2)) * P₀ + P₀ * (S (M / 2) - (e : ℂ) • 1) * P₀ := by noncomm_ring
    rw [h1, h3]
    refine (norm_add_le _ _).trans ?_
    rw [hκ, mul_add]
    exact add_le_add (((norm_mul_projection_le _ hP₀).trans
      (norm_projection_mul_le _ hP₀)).trans (hS₀d _)) heP
  have hAground (j : ℕ) : ‖A j * P₀‖ ≤ J * (κ M + F j) := by
    have h1 : A j * P₀ = (S₀ - (e : ℂ) • 1) * P₀ - (S₀ - S j) * P₀ := by
      simp only [hA]; noncomm_ring
    rw [h1, mul_add]
    exact (norm_sub_le _ _).trans (add_le_add hground
      ((norm_mul_projection_le _ hP₀).trans (hS₀d j)))
  -- the partial sums on the ground spaces of the balls
  have hAP (q : ℕ) (hq : q ≤ M) : ‖A q * P q‖ ≤ J * β q := by
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · exact (norm_mul_projection_le _ (hP 0)).trans
        ((hAn 0).trans (mul_le_mul_of_nonneg_left hKβ hJ))
    set j := q / 2
    have hball : ‖A j * P q‖ ≤ J * (κ q + F j) + J * K * √(2 * E (q - j)) := by
      have h1 := hTQO.norm_mul_regionGroundProjection_sq_le hΦ hne (u := u) (r := j)
        (l := q - j) (by omega) (by omega) (by omega) (hAs j)
      rw [show j + (q - j) = q by omega] at h1
      have h2 : ‖A j * P₀‖ ≤ J * (κ q + F j) := (hAground j).trans
        (mul_le_mul_of_nonneg_left (add_le_add_left (hκa hq) _) hJ)
      have h3 : ‖A j‖ ^ 2 * Δ (q - j) ≤ (J * K) ^ 2 * E (q - j) :=
        (mul_le_mul_of_nonneg_left (hΔ' _) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hAn j) 2) (hE0 _))
      have h4 : 0 ≤ J * (κ q + F j) := (norm_nonneg _).trans h2
      have h5 : 0 ≤ J * K * √(2 * E (q - j)) :=
        mul_nonneg (mul_nonneg hJ hK0) (Real.sqrt_nonneg _)
      have h6 : (J * K * √(2 * E (q - j))) ^ 2 = 2 * ((J * K) ^ 2 * E (q - j)) := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two (hE0 _))]; ring
      refine le_of_sq_le_sq ?_ (add_nonneg h4 h5)
      have h7 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith [mul_nonneg h4 h5]
    have h8 : A q * P q = A j * P q + (S q - S j) * P q := by
      simp only [hA]; noncomm_ring
    rw [h8]
    calc _ ≤ (J * (κ q + F j) + J * K * √(2 * E (q - j))) + J * F j :=
          (norm_add_le _ _).trans (add_le_add hball
            ((norm_mul_projection_le _ (hP q)).trans (hdiff (by omega))))
      _ = J * β q := by simp only [hβ]; ring
  -- the telescoping sum of compressions
  obtain ⟨W, hW, hW0, hWn, hWsum⟩ := Interaction.exists_telescoping_compressions hΦ G u A hAh hAs
  refine ⟨W, S₀ - (e : ℂ) • 1 - ∑ r ∈ Finset.range (M + 1), W r, e, fun q hq ↦
    ⟨(hW q).1, (hW q).2.1, (hW q).2.2, ?_⟩, ?_, ?_, by abel⟩
  · cases q with
    | zero =>
      refine (hW0.trans (hAn 0)).trans (mul_le_mul_of_nonneg_left ?_ hJ)
      have := hf0 0; have := hF0 0; have := hβ0 0; have := hβ0 (0 - 1); linarith
    | succ k =>
      have h1 : A (k + 1) - A k = Y (k + 1) := by
        simp only [hA, hS]
        rw [Finset.sum_range_succ _ (k + 1)]
        abel
      have h2 := hWn k
      rw [h1] at h2
      have h3 := hYn (k + 1)
      have h4 := hAP k (by omega)
      have h5 := mul_nonneg hJ (hF0 (k + 1))
      have h6 := mul_nonneg hJ (hβ0 (k + 1))
      change ‖W (k + 1)‖ ≤ J * (f (k + 1) + F (k + 1) + 2 * β k + 2 * β (k + 1))
      refine h2.trans ?_
      linarith
  · rw [hS₀ 0]
    exact ((hSh _).sub heh).sub (isSelfAdjoint_sum _ fun r _ ↦ (hW r).2.1.isSelfAdjoint).isHermitian
  · have h1 : S₀ - (e : ℂ) • 1 - ∑ r ∈ Finset.range (M + 1), W r =
        (S₀ - S M) + (A M - (1 - P M) * A M * (1 - P M)) := by
      rw [hWsum]; simp only [hA]; abel
    have h2 := (hAh M).norm_sub_compression_le (hP M)
    have h3 := hAP M le_rfl
    have h4 := hS₀d M
    have h5 := mul_nonneg hJ (hf0 M)
    have h6 := mul_nonneg hJ (hβ0 (M - 1))
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    linarith

end ManyBody
