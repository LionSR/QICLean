/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Stability.Defs
public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import QICLean.ManyBody.Dynamics.DyadicShell
import QICLean.ManyBody.Hamiltonian.Stability.RegionProjection
import QICLean.Spectral.Projection.ProjectionBounds
import QICLean.ManyBody.Dynamics.RapidDecay
import QICLean.ManyBody.Dynamics.CutPropagatorSupport

/-!
# The local block decomposition

Local topological quantum order turns an operator `Y` that commutes with the ground projection, and
is quasi-local about a site `u`, into a sum of local operators annihilated by the ground projections
of their balls, a small operator and a constant.

Let `P_q` be the ground projection of the ball of radius `q` about `u`, let `P₀ ≤ P_q` be the ground
projection of all sites, and let `A_q = E_q(Y) - e` with the region expectation `E_q` onto the ball
and a suitable constant `e`. Then `‖A_q P_q‖` is bounded by the localization error of `Y` and the
square root of the error of the topological order, both at the radius `q / 2`. For `q` in the
sequence of the powers of two, the terms of the decomposition are the differences of consecutive
compressions `(1 - P_q) A_q (1 - P_q)`. This telescoping sum replaces the double sum over the
projections `P_{m-1} - P_m` of the source. The radii that are powers of two avoid the loss of one
power of the radius in the sums over the terms.

## Main results

* `ManyBody.Interaction.HasLocalTQO.exists_real_norm_compression_sub_le` — a local Hermitian
  operator is nearly a constant on the ground space.
* `ManyBody.Interaction.HasLocalTQO.norm_mul_regionGroundProjection_sq_le` — its norm on the ground
  space of a larger ball is controlled by its norm on the ground space of all sites.
* `ManyBody.Interaction.exists_telescoping_compressions` — the telescoping sum.
* `ManyBody.blockRate`, `ManyBody.exists_local_block_decomposition` — the decomposition.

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
arXiv:1109.1588, Definition `def:local_tqo`, compressed to the ground space of all sites, for
symmetric operators. -/
theorem HasSymmetricLocalTQO.exists_real_norm_compression_sub_le
    {𝒮 : Set ((v : V) → Matrix (X v) (X v) ℂ)} (h : Φ.HasSymmetricLocalTQO 𝒮 G Δ M)
    (hΦ : ∀ i, (Φ.term i).PosSemidef) (hne : Φ.zeroSpace ≠ ⊥) {u : V} {r l : ℕ} (hr : r ≤ M)
    (hl : 1 ≤ l) (hlM : l ≤ M) {O : Matrix (Config X) (Config X) ℂ}
    (hO : O ∈ supportedOperators X (graphBall G u r)) (hOh : O.IsHermitian)
    (hOs : ∀ w ∈ 𝒮, Commute (piKronecker w) O) :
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
  have hmain : ‖P * O * P - c • P‖ ≤ ‖O‖ * Δ l := h u r l hr hl hlM O hO hOs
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

/-- **A local Hermitian operator is nearly a constant on the ground space.** Michalakis and Zwolak,
arXiv:1109.1588, Definition `def:local_tqo`, compressed to the ground space of all sites. -/
theorem HasLocalTQO.exists_real_norm_compression_sub_le (h : Φ.HasLocalTQO G Δ M)
    (hΦ : ∀ i, (Φ.term i).PosSemidef) (hne : Φ.zeroSpace ≠ ⊥) {u : V} {r l : ℕ} (hr : r ≤ M)
    (hl : 1 ≤ l) (hlM : l ≤ M) {O : Matrix (Config X) (Config X) ℂ}
    (hO : O ∈ supportedOperators X (graphBall G u r)) (hOh : O.IsHermitian) :
    ∃ e : ℝ, |e| ≤ ‖O‖ + ‖O‖ * Δ l ∧
      ‖Φ.regionGroundProjection Finset.univ * (O - (e : ℂ) • 1) *
        Φ.regionGroundProjection Finset.univ‖ ≤ ‖O‖ * Δ l :=
  (h.hasSymmetricLocalTQO ∅).exists_real_norm_compression_sub_le hΦ hne hr hl hlM hO hOh (by simp)

/-- **The norm on the ground space of a larger ball.** Michalakis and Zwolak, arXiv:1109.1588,
Corollary `cor:local_tqo`, for symmetric operators. -/
theorem HasSymmetricLocalTQO.norm_mul_regionGroundProjection_sq_le
    {𝒮 : Set ((v : V) → Matrix (X v) (X v) ℂ)} (h : Φ.HasSymmetricLocalTQO 𝒮 G Δ M)
    (hΦ : ∀ i, (Φ.term i).PosSemidef) (hne : Φ.zeroSpace ≠ ⊥) {u : V} {r l : ℕ} (hr : r ≤ M)
    (hl : 1 ≤ l) (hlM : l ≤ M) {O : Matrix (Config X) (Config X) ℂ}
    (hO : O ∈ supportedOperators X (graphBall G u r))
    (hOs : ∀ w ∈ 𝒮, Commute (piKronecker w) (Oᴴ * O)) :
    ‖O * Φ.regionGroundProjection (graphBall G u (r + l))‖ ^ 2 ≤
      ‖O * Φ.regionGroundProjection Finset.univ‖ ^ 2 + 2 * (‖O‖ ^ 2 * Δ l) := by
  have h1 := h u r l hr hl hlM (Oᴴ * O) (mul_mem (star_mem hO) hO) hOs
  rw [l2_opNorm_conjTranspose_mul_self, ← sq] at h1
  exact norm_mul_projection_sq_le_of_compression (Φ.isStarProjection_regionGroundProjection _)
    (Φ.isStarProjection_regionGroundProjection _) (regionGroundProjection_univ_ne_zero hΦ hne)
    (regionGroundProjection_mul_of_superset hΦ (Finset.subset_univ _)) h1

/-- **The norm on the ground space of a larger ball.** Michalakis and Zwolak, arXiv:1109.1588,
Corollary `cor:local_tqo`. -/
theorem HasLocalTQO.norm_mul_regionGroundProjection_sq_le (h : Φ.HasLocalTQO G Δ M)
    (hΦ : ∀ i, (Φ.term i).PosSemidef) (hne : Φ.zeroSpace ≠ ⊥) {u : V} {r l : ℕ} (hr : r ≤ M)
    (hl : 1 ≤ l) (hlM : l ≤ M) {O : Matrix (Config X) (Config X) ℂ}
    (hO : O ∈ supportedOperators X (graphBall G u r)) :
    ‖O * Φ.regionGroundProjection (graphBall G u (r + l))‖ ^ 2 ≤
      ‖O * Φ.regionGroundProjection Finset.univ‖ ^ 2 + 2 * (‖O‖ ^ 2 * Δ l) :=
  (h.hasSymmetricLocalTQO ∅).norm_mul_regionGroundProjection_sq_le hΦ hne hr hl hlM hO (by simp)

/-- The preceding bound without squares: if `‖O‖ ≤ K` and the error of the topological order at the
distance `l` is at most `ε`, the norm on the ground space of the larger ball exceeds the norm on the
ground space by at most `K √(2 ε)`. -/
theorem HasSymmetricLocalTQO.norm_mul_regionGroundProjection_le
    {𝒮 : Set ((v : V) → Matrix (X v) (X v) ℂ)} (h : Φ.HasSymmetricLocalTQO 𝒮 G Δ M)
    (hΦ : ∀ i, (Φ.term i).PosSemidef) (hne : Φ.zeroSpace ≠ ⊥) {u : V} {r l : ℕ} (hr : r ≤ M)
    (hl : 1 ≤ l) (hlM : l ≤ M) {O : Matrix (Config X) (Config X) ℂ}
    (hO : O ∈ supportedOperators X (graphBall G u r))
    (hOs : ∀ w ∈ 𝒮, Commute (piKronecker w) (Oᴴ * O)) {K a ε : ℝ} (hK : ‖O‖ ≤ K)
    (ha : ‖O * Φ.regionGroundProjection Finset.univ‖ ≤ a) (hε0 : 0 ≤ ε) (hε : Δ l ≤ ε) :
    ‖O * Φ.regionGroundProjection (graphBall G u (r + l))‖ ≤ a + K * √(2 * ε) := by
  have h1 := h.norm_mul_regionGroundProjection_sq_le hΦ hne (u := u) hr hl hlM hO hOs
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
  have h3 : ‖O‖ ^ 2 * Δ l ≤ K ^ 2 * ε :=
    (mul_le_mul_of_nonneg_left hε (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hK 2) hε0)
  have h4 : 0 ≤ a := (norm_nonneg _).trans ha
  have h5 : 0 ≤ K * √(2 * ε) := mul_nonneg hK0 (Real.sqrt_nonneg _)
  have h6 : (K * √(2 * ε)) ^ 2 = 2 * (K ^ 2 * ε) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two hε0)]; ring
  refine le_of_sq_le_sq ?_ (add_nonneg h4 h5)
  have h7 := pow_le_pow_left₀ (norm_nonneg _) ha 2
  nlinarith [mul_nonneg h4 h5]

/-- The bound `HasLocalTQO.norm_mul_regionGroundProjection_sq_le` without squares: if `‖O‖ ≤ K` and
the error of the topological order at the distance `l` is at most `ε`, the norm on the ground space
of the larger ball exceeds the norm on the ground space by at most `K √(2 ε)`. -/
theorem HasLocalTQO.norm_mul_regionGroundProjection_le (h : Φ.HasLocalTQO G Δ M)
    (hΦ : ∀ i, (Φ.term i).PosSemidef) (hne : Φ.zeroSpace ≠ ⊥) {u : V} {r l : ℕ} (hr : r ≤ M)
    (hl : 1 ≤ l) (hlM : l ≤ M) {O : Matrix (Config X) (Config X) ℂ}
    (hO : O ∈ supportedOperators X (graphBall G u r)) {K a ε : ℝ} (hK : ‖O‖ ≤ K)
    (ha : ‖O * Φ.regionGroundProjection Finset.univ‖ ≤ a) (hε0 : 0 ≤ ε) (hε : Δ l ≤ ε) :
    ‖O * Φ.regionGroundProjection (graphBall G u (r + l))‖ ≤ a + K * √(2 * ε) :=
  (h.hasSymmetricLocalTQO ∅).norm_mul_regionGroundProjection_le hΦ hne hr hl hlM hO (by simp) hK ha
    hε0 hε

/-- **The telescoping sum of compressions.** Let `P_r` be the ground projection of the ball of
radius `r` about `u`, let `A_r` be Hermitian operators on these balls, and let `ρ q ≤ q` be a
nondecreasing sequence of radii. The differences `W_q` of consecutive compressions
`(1 - P_{ρ q}) A_{ρ q} (1 - P_{ρ q})` are Hermitian operators on the balls of radius `q`, annihilate
`P_q`, and have norm at most `‖A_{ρ q} - A_{ρ (q-1)}‖ + 2 ‖A_{ρ (q-1)} P_{ρ (q-1)}‖`. They vanish if
the radius does not change. This replaces the block decomposition of Michalakis and Zwolak,
arXiv:1109.1588, Lemma `lemma:D_u`. -/
theorem exists_telescoping_compressions (hΦ : ∀ i, (Φ.term i).PosSemidef) (G : SimpleGraph V)
    (u : V) (A : ℕ → Matrix (Config X) (Config X) ℂ) (hAh : ∀ r, (A r).IsHermitian)
    (hAs : ∀ r, A r ∈ supportedOperators X (graphBall G u r)) {ρ : ℕ → ℕ} (hρ : Monotone ρ)
    (hρle : ∀ q, ρ q ≤ q) :
    ∃ W : ℕ → Matrix (Config X) (Config X) ℂ,
      (∀ q, W q ∈ supportedOperators X (graphBall G u q) ∧ (W q).IsHermitian ∧
        W q * Φ.regionGroundProjection (graphBall G u q) = 0) ∧
      ‖W 0‖ ≤ ‖A 0‖ ∧ (∀ q, ρ (q + 1) = ρ q → W (q + 1) = 0) ∧
      (∀ q, ‖W (q + 1)‖ ≤ ‖A (ρ (q + 1)) - A (ρ q)‖ +
        2 * ‖A (ρ q) * Φ.regionGroundProjection (graphBall G u (ρ q))‖) ∧
      ∀ m, ∑ r ∈ Finset.range (m + 1), W r =
        (1 - Φ.regionGroundProjection (graphBall G u (ρ m))) * A (ρ m) *
          (1 - Φ.regionGroundProjection (graphBall G u (ρ m))) := by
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
  have hBq (a q : ℕ) (h : ρ a ≤ q) : B (ρ a) ∈ supportedOperators X (graphBall G u q) :=
    supportedOperators_mono (graphBall_mono G u h) (hBs _)
  refine ⟨fun q ↦ Nat.casesOn q (B (ρ 0)) fun k ↦ B (ρ (k + 1)) - B (ρ k), fun q ↦ ?_, ?_,
    fun k hk ↦ ?_, fun k ↦ ?_, fun m ↦ ?_⟩
  · cases q with
    | zero => exact ⟨hBq 0 0 (hρle 0), hBh _, hBP (hρle 0)⟩
    | succ k =>
      have h1 : ρ k ≤ k + 1 := (hρle k).trans (Nat.le_succ k)
      refine ⟨sub_mem (hBq _ _ (hρle _)) (hBq _ _ h1), (hBh _).sub (hBh _), ?_⟩
      change (B (ρ (k + 1)) - B (ρ k)) * P (k + 1) = 0
      rw [Matrix.sub_mul, hBP (hρle _), hBP h1, sub_zero]
  · have h0 : ρ 0 = 0 := Nat.le_zero.mp (hρle 0)
    change ‖B (ρ 0)‖ ≤ _
    rw [h0]
    exact (norm_mul_projection_le _ (hP 0).one_sub).trans
      (norm_projection_mul_le _ (hP 0).one_sub)
  · change B (ρ (k + 1)) - B (ρ k) = 0
    rw [hk, sub_self]
  · have h1 := hρ (Nat.le_succ k)
    exact (hAh _).norm_compression_sub_compression_le (A (ρ (k + 1))) (hP _) (hP _) (hPP h1)
      (regionGroundProjection_mul_of_superset hΦ (graphBall_mono G u h1))
  · induction m with
    | zero => exact Finset.sum_range_one _
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      exact add_sub_cancel _ _

end Interaction

end LocalTQO

/-- The rate of the local block decomposition: `g(r / 2)` and `√E(r / 2)` up to constants, where `g`
is the localization error of the operator and `E` is the error of the local topological quantum
order. -/
noncomputable def blockRate (E g : ℕ → ℝ) (r : ℕ) : ℝ :=
  5 * g (r / 2) + g 0 * E (r / 2) + g 0 * (2 + E 0) * √(2 * E (r / 2))

section BlockRate

variable {E g : ℕ → ℝ}

theorem blockRate_nonneg (hE0 : ∀ r, 0 ≤ E r) (hg0 : ∀ r, 0 ≤ g r) (r : ℕ) :
    0 ≤ blockRate E g r := by
  have h1 := hE0 0; have h2 := hE0 (r / 2); have h3 := hg0 0; have h4 := hg0 (r / 2)
  unfold blockRate
  positivity

theorem antitone_blockRate (hEa : Antitone E) (hE0 : ∀ r, 0 ≤ E r) (hga : Antitone g)
    (hg0 : ∀ r, 0 ≤ g r) : Antitone (blockRate E g) := fun a b hab ↦ by
  have h1 := hga (Nat.div_le_div_right (c := 2) hab)
  have h2 := hEa (Nat.div_le_div_right (c := 2) hab)
  have h3 := hg0 0
  have h4 := hE0 0
  unfold blockRate
  gcongr

/-- The rate decays with the exponent of `g` and half the exponent of `E`. -/
theorem HasPowerDecay.blockRate {p : ℝ} (hp : 0 ≤ p) (hE : HasPowerDecay E (2 * p))
    (hg : HasPowerDecay g p) : HasPowerDecay (blockRate E g) p := by
  have h1 : HasPowerDecay (fun r ↦ g (r / 2)) p :=
    hg.comp_of_le (φ := fun r ↦ r / 2) (K := 2) hp fun r ↦ by omega
  have h2 : HasPowerDecay (fun r ↦ E (r / 2)) (2 * p) :=
    hE.comp_of_le (φ := fun r ↦ r / 2) (K := 2) (by positivity) fun r ↦ by omega
  have h3 := (h2.const_mul 2).sqrt
  rw [mul_div_cancel_left₀ _ two_ne_zero] at h3
  exact ((h1.const_mul 5).add ((h2.of_le (by linarith)).const_mul _)).add (h3.const_mul _)

theorem HasRapidDecay.blockRate (hE : HasRapidDecay E) (hg : HasRapidDecay g) :
    HasRapidDecay (blockRate E g) :=
  ((hg.half.const_mul 5).add (hE.half.const_mul _)).add ((hE.half.const_mul 2).sqrt.const_mul _)

theorem HasStretchedRate.blockRate {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hE : HasStretchedRate E α)
    (hg : HasStretchedRate g α) : HasStretchedRate (blockRate E g) α := by
  have h1 := hg.comp_of_le hα hα1 (φ := fun r ↦ r / 2) fun r ↦ by omega
  have h2 := hE.comp_of_le hα hα1 (φ := fun r ↦ r / 2) fun r ↦ by omega
  exact ((h1.const_mul 5).add (h2.const_mul _)).add ((h2.const_mul 2).sqrt.const_mul _)

end BlockRate

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {T : ι → Finset V}
  {𝒮 : Set ((v : V) → Matrix (X v) (X v) ℂ)}

/-- The constant of the decomposition, from the topological order at the scale `M / 2`. -/
private theorem exists_real_norm_compression_sub_le_mul {Δ E : ℕ → ℝ} (hΔE : ∀ r, Δ r ≤ E r)
    (hEa : Antitone E) (hE0 : ∀ r, 0 ≤ E r) (hE1 : 1 ≤ E 0) {G : SimpleGraph V}
    {Φ : Interaction X T} (hΦ : ∀ i, (Φ.term i).PosSemidef) (hne : Φ.zeroSpace ≠ ⊥) {M : ℕ}
    (hTQO : Φ.HasSymmetricLocalTQO 𝒮 G Δ M) (u : V) {K : ℝ} (hK : 0 ≤ K)
    {S : Matrix (Config X) (Config X) ℂ} (hSs : S ∈ supportedOperators X (graphBall G u (M / 2)))
    (hSh : S.IsHermitian) (hSc : ∀ w ∈ 𝒮, Commute (piKronecker w) S) (hSn : ‖S‖ ≤ K) :
    ∃ e : ℝ, |e| ≤ K * (1 + E 0) ∧ ‖Φ.regionGroundProjection Finset.univ * (S - (e : ℂ) • 1) *
      Φ.regionGroundProjection Finset.univ‖ ≤ K * E (M / 2) := by
  have hP₀ := Φ.isStarProjection_regionGroundProjection Finset.univ
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have h0 := hE0 0
    refine ⟨0, by simpa using by positivity, ?_⟩
    rw [Complex.ofReal_zero, zero_smul, sub_zero]
    exact ((norm_mul_projection_le _ hP₀).trans (norm_projection_mul_le _ hP₀)).trans
      (hSn.trans (le_mul_of_one_le_right hK (by simpa using hE1)))
  · obtain ⟨e, h1, h2⟩ := hTQO.exists_real_norm_compression_sub_le hΦ hne (u := u)
      (r := M / 2) (l := M - M / 2) (by omega) (by omega) (by omega) hSs hSh hSc
    have h3 : ‖S‖ * Δ (M - M / 2) ≤ K * E (M / 2) :=
      (mul_le_mul_of_nonneg_left ((hΔE _).trans (hEa (by omega))) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hSn (hE0 _))
    refine ⟨e, h1.trans ?_, h2.trans h3⟩
    rw [mul_add, mul_one]
    exact add_le_add hSn (h3.trans (mul_le_mul_of_nonneg_left (hEa (Nat.zero_le _)) hK))

/-- The local approximations of a quasi-local operator on two balls. -/
private theorem norm_regionExpectation_sub_le_of_antitone {G : SimpleGraph V} {u : V} {J : ℝ}
    (hJ : 0 ≤ J) {g : ℕ → ℝ} (hga : Antitone g) {Y : Matrix (Config X) (Config X) ℂ}
    (hY : ∀ r : ℕ, ‖Y - regionExpectation (graphBall G u r) Y‖ ≤ J * g r) {a b : ℕ} (hab : a ≤ b) :
    ‖regionExpectation (graphBall G u b) Y - regionExpectation (graphBall G u a) Y‖ ≤
      J * (2 * g a) := by
  have h1 := norm_sub_le (Y - regionExpectation (graphBall G u a) Y)
    (Y - regionExpectation (graphBall G u b) Y)
  rw [sub_sub_sub_cancel_left] at h1
  have h2 := mul_le_mul_of_nonneg_left (hga hab) hJ
  linarith [hY a, hY b]

/-- **The local approximations on the ground spaces of the balls.** Let `Y` be as in the block
decomposition. For a suitable constant `e`, the operators `E_q(Y) - e` on the balls `B_q(u)` have
norm at most `J w(0)`, and their norm on the ground spaces of these balls is at most
`J (w(q) - g(q))`, where `w = blockRate E g`. -/
private theorem exists_real_norm_mul_regionGroundProjection_le {Δ E g : ℕ → ℝ}
    (hΔE : ∀ r, Δ r ≤ E r) (hEa : Antitone E) (hE0 : ∀ r, 0 ≤ E r) (hE1 : 1 ≤ E 0)
    (hga : Antitone g) (hg0 : ∀ r, 0 ≤ g r) (G : SimpleGraph V) (Φ : Interaction X T)
    (hΦ : ∀ i, (Φ.term i).PosSemidef) (hne : Φ.zeroSpace ≠ ⊥) {M : ℕ}
    (h𝒮 : ∀ w ∈ 𝒮, ∀ v, w v ∈ unitaryGroup (X v) ℂ) (hTQO : Φ.HasSymmetricLocalTQO 𝒮 G Δ M)
    (u : V) {J : ℝ} (hJ : 0 ≤ J)
    {Y : Matrix (Config X) (Config X) ℂ} (hYh : Y.IsHermitian)
    (hYs : ∀ w ∈ 𝒮, Commute (piKronecker w) Y)
    (hcomm : Commute Y (Φ.regionGroundProjection Finset.univ)) (hYn : ‖Y‖ ≤ J * g 0)
    (hY : ∀ r : ℕ, ‖Y - regionExpectation (graphBall G u r) Y‖ ≤ J * g r) :
    ∃ e : ℝ, (∀ q, ‖regionExpectation (graphBall G u q) Y - (e : ℂ) • 1‖ ≤ J * blockRate E g 0) ∧
      ∀ q ≤ M, ‖(regionExpectation (graphBall G u q) Y - (e : ℂ) • 1) *
        Φ.regionGroundProjection (graphBall G u q)‖ + J * g q ≤ J * blockRate E g q := by
  set w := blockRate E g with hw
  have hw0 := blockRate_nonneg hE0 hg0
  -- the constant
  set K : ℝ := g 0 * (2 + E 0) with hK
  have hK0 : 0 ≤ K := mul_nonneg (hg0 0) (by linarith [hE0 0])
  have hKw : K + g 0 ≤ w 0 := by
    have h1 : (1 : ℝ) ≤ √(2 * E 0) := Real.one_le_sqrt.mpr (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 hK0
    have h3 := mul_nonneg (hg0 0) (hE0 0)
    have h4 := hg0 0
    simp only [hw, blockRate, ← hK, Nat.zero_div]
    linarith
  set P : ℕ → Matrix (Config X) (Config X) ℂ := fun q ↦ Φ.regionGroundProjection (graphBall G u q)
  set P₀ := Φ.regionGroundProjection Finset.univ
  have hP (q : ℕ) : IsStarProjection (P q) := Φ.isStarProjection_regionGroundProjection _
  have hP₀ : IsStarProjection P₀ := Φ.isStarProjection_regionGroundProjection _
  -- the local approximations
  set S : ℕ → Matrix (Config X) (Config X) ℂ := fun j ↦ regionExpectation (graphBall G u j) Y
  have hdiff {a b : ℕ} (hab : a ≤ b) : ‖S b - S a‖ ≤ J * (2 * g a) :=
    norm_regionExpectation_sub_le_of_antitone hJ hga hY hab
  have hSn (j : ℕ) : ‖S j‖ ≤ J * g 0 := (norm_regionExpectation_le _).trans hYn
  have hSh (j : ℕ) : (S j).IsHermitian := isHermitian_regionExpectation hYh
  have hSs (j : ℕ) : S j ∈ supportedOperators X (graphBall G u j) :=
    regionExpectation_mem_supportedOperators _ _
  have hSc (j : ℕ) (w) (hw : w ∈ 𝒮) : Commute (piKronecker w) (S j) :=
    commute_regionExpectation_of_commute_piKronecker (h𝒮 w hw) (hYs w hw)
  -- the constant `e`
  obtain ⟨e, he, heP⟩ := exists_real_norm_compression_sub_le_mul hΔE hEa hE0 hE1 hΦ hne hTQO u
    (mul_nonneg hJ (hg0 0)) (hSs (M / 2)) (hSh _) (hSc _) (hSn _)
  rw [mul_assoc J] at heP
  set A : ℕ → Matrix (Config X) (Config X) ℂ := fun j ↦ S j - (e : ℂ) • 1 with hA
  have heh : ((e : ℂ) • (1 : Matrix (Config X) (Config X) ℂ)).IsHermitian :=
    isHermitian_one.smul (Complex.conj_ofReal e)
  have hAh (j : ℕ) : (A j).IsHermitian := (hSh j).sub heh
  have hAs (j : ℕ) : A j ∈ supportedOperators X (graphBall G u j) :=
    sub_mem (hSs j) (SMulMemClass.smul_mem _ (one_mem _))
  have hAc (j : ℕ) (w) (hw : w ∈ 𝒮) : Commute (piKronecker w) ((A j)ᴴ * A j) := by
    have h : Commute (piKronecker w) (A j) :=
      (hSc j w hw).sub_right ((Commute.one_right _).smul_right _)
    rw [(hAh j).eq]
    exact h.mul_right h
  have hAn (j : ℕ) : ‖A j‖ ≤ J * K := by
    have h1 : ‖(e : ℂ) • (1 : Matrix (Config X) (Config X) ℂ)‖ ≤ |e| := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg e) (IsStarProjection.one _).norm_le
    calc ‖A j‖ ≤ J * g 0 + J * g 0 * (1 + E 0) :=
          (norm_sub_le _ _).trans (add_le_add (hSn j) (h1.trans he))
      _ = J * K := by rw [hK]; ring
  -- the whole operator on the ground space
  have hground : ‖(Y - (e : ℂ) • 1) * P₀‖ ≤ J * (g (M / 2) + g 0 * E (M / 2)) := by
    have h1 : (Y - (e : ℂ) • 1) * P₀ = P₀ * (Y - (e : ℂ) • 1) * P₀ := by
      have h2 : Commute (Y - (e : ℂ) • 1) P₀ :=
        hcomm.sub_left ((Commute.one_left P₀).smul_left _)
      rw [← h2.eq, Matrix.mul_assoc, hP₀.isIdempotentElem.eq]
    have h3 : P₀ * (Y - (e : ℂ) • 1) * P₀ =
        P₀ * (Y - S (M / 2)) * P₀ + P₀ * (S (M / 2) - (e : ℂ) • 1) * P₀ := by noncomm_ring
    rw [h1, h3, mul_add]
    exact (norm_add_le _ _).trans (add_le_add (((norm_mul_projection_le _ hP₀).trans
      (norm_projection_mul_le _ hP₀)).trans (hY _)) heP)
  -- the local approximations on the ground spaces of the balls
  have hAP (q : ℕ) (hq : q ≤ M) : ‖A q * P q‖ + J * g q ≤ J * w q := by
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · have h1 := (norm_mul_projection_le (A 0) (hP 0)).trans (hAn 0)
      have h3 := mul_le_mul_of_nonneg_left hKw hJ
      linarith
    set j := q / 2 with hj
    have hgj : g (M / 2) ≤ g j := hga (Nat.div_le_div_right hq)
    have hEj : E (M / 2) ≤ E j := hEa (Nat.div_le_div_right hq)
    have hAground : ‖A j * P₀‖ ≤ J * (2 * g j + g 0 * E j) := by
      have h1 : A j * P₀ = (Y - (e : ℂ) • 1) * P₀ - (Y - S j) * P₀ := by
        simp only [hA]; noncomm_ring
      have h2 := (norm_sub_le ((Y - (e : ℂ) • 1) * P₀) ((Y - S j) * P₀)).trans
        (add_le_add hground ((norm_mul_projection_le _ hP₀).trans (hY j)))
      rw [h1]
      refine h2.trans ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hJ
      linarith [mul_le_mul_of_nonneg_left hEj (hg0 0)]
    have hball : ‖A j * P q‖ ≤ J * (2 * g j + g 0 * E j) + J * K * √(2 * E j) := by
      have h1 := hTQO.norm_mul_regionGroundProjection_le hΦ hne (u := u) (r := j)
        (l := q - j) (by omega) (by omega) (by omega) (hAs j) (hAc j) (hAn j) hAground (hE0 j)
        ((hΔE _).trans (hEa (by omega)))
      rwa [show j + (q - j) = q by omega] at h1
    have h8 : A q * P q = A j * P q + (S q - S j) * P q := by
      simp only [hA]; noncomm_ring
    have h9 := (norm_add_le (A j * P q) ((S q - S j) * P q)).trans (add_le_add hball
      ((norm_mul_projection_le _ (hP q)).trans (hdiff (Nat.div_le_self q 2))))
    have h10 := mul_le_mul_of_nonneg_left (hga (Nat.div_le_self q 2)) hJ
    rw [h8]
    calc _ ≤ (J * (2 * g j + g 0 * E j) + J * K * √(2 * E j) + J * (2 * g j)) + J * g j :=
          add_le_add h9 h10
      _ = J * w q := by simp only [hw, blockRate, ← hK, ← hj]; ring
  exact ⟨e, fun q ↦ (hAn q).trans (mul_le_mul_of_nonneg_left (by linarith [hg0 0]) hJ), hAP⟩

/-- **Local block decomposition.** Let `E` and `g` be nonnegative and nonincreasing, with `E 0 ≥ 1`.
Consider an interaction with positive semidefinite terms, nonzero zero space and local topological
quantum order for operators with the on-site unitary symmetries `𝒮`, with an error `Δ ≤ E` up to the
scale `M`. Let `Y` be a Hermitian operator with these symmetries that
commutes with the ground projection, has norm at most `J g(0)`, and is localized on the balls
`B_r(u)` up to `J g(r)`. Then `Y = ∑_{r ≤ M} W_r + D + e` with Hermitian `W_r` on the balls of
radius `r` that annihilate the ground projections of these balls. Only the terms whose radius is
zero or a power of two are different from zero. With the function `w = blockRate E g`, the norm of
`W_r` is at most `2 J w(r / 2)`, and `‖D‖ ≤ 2 J w(M / 2)`. Michalakis and Zwolak, arXiv:1109.1588,
Lemma `lemma:D_u` and the lemma after it. -/
theorem exists_local_block_decomposition {Δ E g : ℕ → ℝ} (hΔE : ∀ r, Δ r ≤ E r) (hEa : Antitone E)
    (hE0 : ∀ r, 0 ≤ E r) (hE1 : 1 ≤ E 0) (hga : Antitone g) (hg0 : ∀ r, 0 ≤ g r)
    (G : SimpleGraph V) (Φ : Interaction X T) (hΦ : ∀ i, (Φ.term i).PosSemidef)
    (hne : Φ.zeroSpace ≠ ⊥) {M : ℕ} (h𝒮 : ∀ w ∈ 𝒮, ∀ v, w v ∈ unitaryGroup (X v) ℂ)
    (hTQO : Φ.HasSymmetricLocalTQO 𝒮 G Δ M) (u : V) {J : ℝ} (hJ : 0 ≤ J)
    {Y : Matrix (Config X) (Config X) ℂ} (hYh : Y.IsHermitian)
    (hYs : ∀ w ∈ 𝒮, Commute (piKronecker w) Y)
    (hcomm : Commute Y (Φ.regionGroundProjection Finset.univ)) (hYn : ‖Y‖ ≤ J * g 0)
    (hY : ∀ r : ℕ, ‖Y - regionExpectation (graphBall G u r) Y‖ ≤ J * g r) :
    ∃ (W : ℕ → Matrix (Config X) (Config X) ℂ) (D : Matrix (Config X) (Config X) ℂ) (e : ℝ),
      (∀ r ≤ M, W r ∈ supportedOperators X (graphBall G u r) ∧ (W r).IsHermitian ∧
        W r * Φ.regionGroundProjection (graphBall G u r) = 0 ∧
        ‖W r‖ ≤ J * dyadicWeight (blockRate E g) r) ∧
      D.IsHermitian ∧ ‖D‖ ≤ J * (2 * blockRate E g (M / 2)) ∧
      Y = ∑ r ∈ Finset.range (M + 1), W r + D + (e : ℂ) • 1 := by
  set w := blockRate E g
  have hw0 := blockRate_nonneg hE0 hg0
  have hwa := antitone_blockRate hEa hE0 hga hg0
  obtain ⟨e, hAn, hAP⟩ := exists_real_norm_mul_regionGroundProjection_le hΔE hEa hE0 hE1 hga hg0 G Φ
    hΦ hne h𝒮 hTQO u hJ hYh hYs hcomm hYn hY
  set P : ℕ → Matrix (Config X) (Config X) ℂ := fun q ↦ Φ.regionGroundProjection (graphBall G u q)
  have hP (q : ℕ) : IsStarProjection (P q) := Φ.isStarProjection_regionGroundProjection _
  set S : ℕ → Matrix (Config X) (Config X) ℂ := fun j ↦ regionExpectation (graphBall G u j) Y
  set A : ℕ → Matrix (Config X) (Config X) ℂ := fun j ↦ S j - (e : ℂ) • 1 with hA
  have hdiff {a b : ℕ} (hab : a ≤ b) : ‖A b - A a‖ ≤ J * (2 * g a) := by
    rw [hA, sub_sub_sub_cancel_right]
    exact norm_regionExpectation_sub_le_of_antitone hJ hga hY hab
  have heh : ((e : ℂ) • (1 : Matrix (Config X) (Config X) ℂ)).IsHermitian :=
    isHermitian_one.smul (Complex.conj_ofReal e)
  have hAh (j : ℕ) : (A j).IsHermitian := (isHermitian_regionExpectation hYh).sub heh
  have hAs (j : ℕ) : A j ∈ supportedOperators X (graphBall G u j) :=
    sub_mem (regionExpectation_mem_supportedOperators _ _)
      (SMulMemClass.smul_mem _ (one_mem _))
  -- the telescoping sum of compressions
  obtain ⟨W, hW, hW0, hWz, hWn, hWsum⟩ := Interaction.exists_telescoping_compressions hΦ G u A hAh
    hAs monotone_dyadicFloor dyadicFloor_le
  refine ⟨W, Y - (e : ℂ) • 1 - ∑ r ∈ Finset.range (M + 1), W r, e, fun q hq ↦
    ⟨(hW q).1, (hW q).2.1, (hW q).2.2, ?_⟩, ?_, ?_, by abel⟩
  · cases q with
    | zero =>
      refine (hW0.trans (hAn 0)).trans (mul_le_mul_of_nonneg_left ?_ hJ)
      simp only [dyadicWeight, dyadicFloor_zero, Nat.zero_div, ite_true]
      linarith [hw0 0]
    | succ k =>
      by_cases hk : dyadicFloor (k + 1) = k + 1
      · have h2 := (hWn k).trans (add_le_add_left (hdiff (monotone_dyadicFloor k.le_succ)) _)
        have h3 := hAP _ ((dyadicFloor_le k).trans (by omega))
        have h4 := mul_le_mul_of_nonneg_left (hwa (succ_div_two_le_dyadicFloor k)) hJ
        rw [dyadicWeight, ite_eq_left hk]
        linarith
      · rw [hWz k (dyadicFloor_succ_eq hk), norm_zero]
        exact mul_nonneg hJ (dyadicWeight_nonneg hw0 _)
  · exact (hYh.sub heh).sub (isSelfAdjoint_sum _ fun r _ ↦ (hW r).2.1.isSelfAdjoint).isHermitian
  · set q := dyadicFloor M
    have h1 : Y - (e : ℂ) • 1 - ∑ r ∈ Finset.range (M + 1), W r =
        (Y - S q) + (A q - (1 - P q) * A q * (1 - P q)) := by
      rw [hWsum]; simp only [hA]; abel
    have h2 := (hAh q).norm_sub_compression_le (hP q)
    have h3 := hAP q (dyadicFloor_le M)
    have h4 := hY q
    have h5 := mul_nonneg hJ (hg0 q)
    have h6 := mul_le_mul_of_nonneg_left
      (hwa ((Nat.div_le_div_right M.le_succ).trans (succ_div_two_le_dyadicFloor M))) hJ
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    linarith

end ManyBody
