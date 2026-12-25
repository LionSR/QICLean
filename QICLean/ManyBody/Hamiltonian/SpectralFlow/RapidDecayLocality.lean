/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.SpectralFlow.Generator
public import QICLean.ManyBody.Sites.RegionExpectation
public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Dynamics.InteractionOperations
public import QICLean.ManyBody.Sites.GraphBall
import QICLean.Spectral.Filter.KernelLocality
import QICLean.Spectral.Filter.FilterLocality
import QICLean.ManyBody.Dynamics.DecayPropagationLocalization
import QICLean.ManyBody.Hamiltonian.SpectralFlow.DecayLocality
import QICLean.ManyBody.Dynamics.DecayFunction.Neighborhoods
import QICLean.ManyBody.Dynamics.DecayFunction.Perturbation
import QICLean.ManyBody.Dynamics.DecayFunction.RapidDecay
import QICLean.ManyBody.Dynamics.DecayFunction.Stretched
import QICLean.ManyBody.Dynamics.RapidDecay
import QICLean.ManyBody.Dynamics.SiteWeights
import QICLean.ManyBody.Hamiltonian.SpectralFlow.Locality
import QICLean.Analysis.FilterFunction.FlowKernelDecay
import QICLean.Analysis.Real.StretchedExponentialSummability
import Mathlib.Analysis.PSeries

/-!
# Locality of time averages for perturbations of rapid decay

Let `H` be the Hamiltonian of a uniformly local interaction with a perturbation on balls. The
propagation bound with a power of the distance has the error `e^{v|t|} l^{-q}`, which is useful only
for times of order `log l`, whereas the averages of the spectral flow need times of order a power of
`l`. The terms of radius above a cutoff `R` are therefore removed. The remaining interaction has a
propagation bound with the error `e^{v|t| - l / (R + 1)}` and a velocity `v` that does not depend on
`R`. The removed terms change the evolution of an operator on `S` by at most `|S|` times a power of
`1 + |t|` and the tail `φ(R)` of the norms of the perturbation at one site. Hence the average
against a kernel with stretched-exponential decay is localized on the neighbourhood of radius `l`
up to `e^{-c (l / (R + 1))^β} + φ(R)`. For rapid decay the cutoff `R = √l` suffices.

## Main results

* `ManyBody.exists_norm_heisenbergAverage_sub_le_of_tail` — a general kernel, with the error in
  terms of the tails of the perturbation.
* `ManyBody.exists_norm_heisenbergAverage_sub_le_of_hasRapidDecay` — a general kernel.
* `ManyBody.exists_norm_spectralFlowGenerator_sub_le_of_hasRapidDecay` — the generator of the
  spectral flow and the spectral filter.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Lemma `lemma:global`.
-/

public section

open Matrix MeasureTheory SpectralFilter
open scoped Matrix.Norms.L2Operator

namespace ManyBody

universe uV uX uk

/-- **Locality of time averages, from the tails of the perturbation.** Let `Φ` be uniformly local
and let `Ψ` have terms on the balls `B_r(u)` of norm at most `f r`. Let `φ(R)` bound the tails of
`∑_r (r + 1)^{kg + 1} f(r)`, where `φ(R) ≤ B (R + 1)^{-a}` with `a > 2 (kg + 1)`. For a kernel `k`
with `|k t| ≤ C₀ e^{-c₀ |t|^β}`, the average of the evolution of an operator `A` on `S` under the
two interactions together is localized on the neighbourhood of radius `l` of `S` up to
`C ‖A‖ (|S| + 1) (e^{-c (l / (R + 1))^β} + φ(R))`, for every `R`. The constants depend on the listed
parameters only. The terms of radius above `R` are removed; the number of sites of the ball of
radius `l` does not occur. -/
theorem exists_norm_heisenbergAverage_sub_le_of_tail {β C₀ c₀ : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hC₀ : 0 ≤ C₀) (hc₀ : 0 < c₀) (R₀ vR : ℕ) (b₀ Kg : ℝ) (kg : ℕ) {f φ : ℕ → ℝ}
    (hf0 : ∀ r, 0 ≤ f r) (hφ0 : ∀ r, 0 ≤ φ r)
    (hφ : ∀ R N : ℕ, ∑ r ∈ Finset.Ico R N, ((r : ℝ) + 1) ^ (kg + 1) * f r ≤ φ R) {B a : ℝ}
    (hB : 0 ≤ B) (ha : 2 * ((kg : ℝ) + 1) < a) (hφB : ∀ R, φ R ≤ B / ((R : ℝ) + 1) ^ a) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), IsUniformlyLocal G Φ R₀ vR b₀ Kg kg →
        (∀ i, (Φ.term i).IsHermitian) →
        ∀ (N : ℕ) (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))),
        (∀ k, (Ψ.term k).IsHermitian) → (∀ k, ‖Ψ.term k‖ ≤ f k.2) →
        ∀ k : ℝ → ℝ, (∀ t, |k t| ≤ C₀ * Real.exp (-(c₀ * |t| ^ β))) → Integrable k →
        ∀ S : Finset V, ∀ A ∈ supportedOperators X S, ∀ l R : ℕ,
          ‖heisenbergAverage k (Φ.append Ψ).hamiltonian A -
              regionExpectation (graphNeighborhood G S l)
                (heisenbergAverage k (Φ.append Ψ).hamiltonian A)‖ ≤
            ‖A‖ * (S.card + 1) *
              (C * (Real.exp (-(c * (1 / ((R : ℝ) + 1) * l) ^ β)) + φ R)) := by
  have hkg : (0 : ℝ) ≤ kg := Nat.cast_nonneg _
  have ha0 : 0 < a := by linarith
  -- the decay bounds of the interactions without the terms of radius above `R`
  set m₀ : ℝ := Real.exp (-(R₀ : ℝ)) / ((R₀ : ℝ) + 1) ^ a with hm₀
  have hm₀0 : 0 < m₀ := by positivity
  set b : ℝ := |b₀| / m₀ + |Kg| * (B * 2 ^ a * Real.exp 2) with hb
  have hb0 : 0 ≤ b := by positivity
  have hq : (kg : ℝ) + 1 < a := by linarith
  -- a cutoff `j^{1-η}` for which the weights of the sites are summable
  obtain ⟨η, hη, hη1, hηa⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ 2 * ((kg : ℝ) + 1) < (1 - η) * a := by
    refine ⟨(1 - 2 * ((kg : ℝ) + 1) / a) / 2, ?_, ?_, ?_⟩
    · linarith [(div_lt_one ha0).mpr ha]
    · linarith [div_nonneg (by positivity : 0 ≤ 2 * ((kg : ℝ) + 1)) ha0.le]
    · have h1 : 2 * ((kg : ℝ) + 1) / a * a = 2 * ((kg : ℝ) + 1) := div_mul_cancel₀ _ ha0.ne'
      nlinarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ n, ∑ j ∈ Finset.range n,
      ((j : ℝ) + 1) ^ (2 * kg + 1) * (|Kg| * φ ⌊(j : ℝ) ^ (1 - η)⌋₊) ≤ M := by
    have hs : Summable fun j : ℕ ↦ |Kg| * (B * 2 ^ a) *
        (1 / ((j : ℝ) + 1) ^ ((1 - η) * a - (2 * kg + 1))) := by
      have h1 : 1 < (1 - η) * a - (2 * kg + 1) := by linarith
      exact ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr h1)).congr
        (fun j ↦ by push_cast; rfl) |>.mul_left _
    refine ⟨_, fun n ↦ (Finset.sum_le_sum fun j _ ↦ ?_).trans
      (hs.sum_le_tsum (Finset.range n) fun j _ ↦ by positivity)⟩
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h1 : ((j : ℝ) + 1) ^ (1 - η) ≤ 2 * ((⌊(j : ℝ) ^ (1 - η)⌋₊ : ℝ) + 1) := by
      have h2 := Real.rpow_add_le_add_rpow (Nat.cast_nonneg (α := ℝ) j) zero_le_one
        (sub_nonneg.mpr hη1) (by linarith : 1 - η ≤ 1)
      rw [Real.one_rpow] at h2
      linarith [Nat.lt_floor_add_one ((j : ℝ) ^ (1 - η)),
        Nat.cast_nonneg (α := ℝ) ⌊(j : ℝ) ^ (1 - η)⌋₊]
    have h3 : φ ⌊(j : ℝ) ^ (1 - η)⌋₊ ≤ B * 2 ^ a / ((j : ℝ) + 1) ^ ((1 - η) * a) := by
      refine (hφB _).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc,
        ← Real.mul_rpow zero_le_two (by positivity), Real.rpow_mul hj.le]
      gcongr
    calc _ ≤ ((j : ℝ) + 1) ^ (2 * kg + 1) *
          (|Kg| * (B * 2 ^ a / ((j : ℝ) + 1) ^ ((1 - η) * a))) := by gcongr
      _ = _ := by
          rw [Real.rpow_sub hj, show (2 * (kg : ℝ) + 1) = ((2 * kg + 1 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast]
          field_simp
  obtain ⟨C₁, P, hC₁, hrem⟩ := exists_norm_heisenbergEvolution_sub_restrict_le_of_tail.{uV, uX,
    max uk uV} Kg kg hq hη hη1 hb0 (fun R ↦ mul_nonneg (abs_nonneg Kg) (hφ0 R)) hM
  obtain ⟨N₀, C, hN₀, hC, hF⟩ := exists_isDecayFunction_stretchedDecayFunction_of_lt.{uV} Kg hq
  set v : ℝ := 2 * b * C + 1 with hv
  have hv0 : 0 < v := by positivity
  obtain ⟨C₂, c₂, hC₂, hc₂, havg⟩ :=
    exists_norm_heisenbergAverage_sub_regionExpectation_le.{uV, uX} hβ hβ1 hC₀ hc₀ hv0
  let k₀ : ℝ → ℝ := fun t ↦ C₀ * Real.exp (-(c₀ * |t| ^ β))
  have hk₀0 (t : ℝ) : 0 ≤ k₀ t := by positivity
  have hg : Integrable fun t ↦ k₀ t * (1 + |t|) ^ P := by
    have h1 : Integrable fun t : ℝ ↦ ∑ m ∈ Finset.range (P + 1),
        C₀ * (P.choose m) * (|t| ^ m * Real.exp (-(c₀ * |t| ^ β))) :=
      integrable_finsetSum _ fun m _ ↦
        (Real.integrable_pow_abs_mul_exp_neg_mul_rpow m hc₀ hβ).const_mul _
    refine h1.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [k₀]
    rw [add_comm (1 : ℝ), add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [one_pow]
    ring
  set I := ∫ t, k₀ t * (1 + |t|) ^ P with hI
  have hI0 : 0 ≤ I := integral_nonneg fun t ↦ mul_nonneg (hk₀0 t) (by positivity)
  set K := (2 * N₀ / C + 1) * C₂ + 2 * C₁ * |Kg| * I with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K, c₂, hK0, hc₂, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ hΦ hΦh N Ψ hΨh hΨ k hk hki S A hA l R
  classical
  have hG := hΦ.card_sphere_le
  let rad : ι ⊕ (V × Fin N) → ℕ := Sum.elim (fun _ ↦ 0) fun k ↦ (k.2 : ℕ)
  set Θ := Φ.append Ψ
  have hΘh (k) : (Θ.term k).IsHermitian := Interaction.forall_append_term hΦh hΨh k
  have hdec (R : ℕ) : HasDecayBound G (Sum.elim T fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))
      (fun k ↦ ‖(Θ.restrict fun k ↦ rad k ≤ R).term k‖)
      (stretchedDecayFunction (1 / ((R : ℝ) + 1)) 1 a) b := by
    have hc1 : 1 / ((R : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; simp
    have h1 := hΦ.hasDecayBound (antitone_stretchedDecayFunction (c := 1 / ((R : ℝ) + 1))
      (by positivity) zero_le_one a ha0.le) (stretchedDecayFunction_nonneg _ _ _) hm₀0 (by
        rw [stretchedDecayFunction_natCast, Real.rpow_one, hm₀]
        gcongr
        exact mul_le_of_le_one_left (Nat.cast_nonneg _) hc1)
    have h2 := hasDecayBound_graphBall_truncated_of_tail hG hf0 hφ ha0.le hB hφB R
      (β := fun k ↦ ‖(Θ.restrict fun k ↦ rad k ≤ R).term (.inr k)‖) fun k ↦ by
        by_cases hkR : (k.2 : ℕ) ≤ R
        · rw [ite_eq_left hkR, Interaction.restrict_term_of_pos (p := fun k ↦ rad k ≤ R)
            (i := .inr k) hkR]
          exact hΨ k
        · rw [ite_eq_right hkR,
            Interaction.restrict_term_of_neg (p := fun k ↦ rad k ≤ R)
            (i := .inr k) hkR, norm_zero]
    convert h1.sumElim h2 using 1
    ext k
    rcases k with k | k
    · rw [Interaction.restrict_term_of_pos (p := fun k ↦ rad k ≤ R) (i := .inl k)
        (Nat.zero_le R)]; rfl
    · rfl
  have htail (R : ℕ) (y : V) :
      ∑ k with y ∈ Sum.elim T (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ)) k ∧ ¬ rad k ≤ R,
        ‖Θ.term k‖ ≤ |Kg| * φ R := by
    have h := sum_graphBall_tail_le hG hf0 hφ R hΨ y
    rw [Finset.sum_filter] at h ⊢
    rw [Fintype.sum_sum_type]
    simpa [rad, Θ, Interaction.append] using h
  set Θ' := Θ.restrict fun k ↦ rad k ≤ R with hΘ'
  have hΘ'h (k) : (Θ'.term k).IsHermitian :=
    Interaction.forall_restrict_term isHermitian_zero (hΘh k)
  have hH := Interaction.isHermitian_hamiltonian hΘh
  have hH' := Interaction.isHermitian_hamiltonian hΘ'h
  -- the average for the remaining interaction
  set B₁ := heisenbergAverage k Θ.hamiltonian A
  set B₂ := heisenbergAverage k Θ'.hamiltonian A
  set D := graphNeighborhood G S l
  have hc0 : (0 : ℝ) ≤ 1 / ((R : ℝ) + 1) := by positivity
  have h1 : ‖B₂ - regionExpectation D B₂‖ ≤ (‖A‖ * S.card * (2 * N₀ / C) + ‖A‖) *
      (C₂ * Real.exp (-(c₂ * (1 / ((R : ℝ) + 1) * l) ^ β))) := by
    refine havg hH' k hk A D _ _ (by positivity) (by positivity) fun t ↦ ?_
    obtain ⟨hF1, hF2⟩ := hF G hG (1 / ((R : ℝ) + 1)) 1 hc0 one_pos le_rfl
    refine (norm_heisenbergEvolution_sub_regionExpectation_le G hF1 hC Θ' hb0 hΘ'h (hdec R)
      subset_graphNeighborhood hA t).trans ?_
    have h3 : ∑ x ∈ S, ∑ y ∈ Dᶜ, stretchedDecayFunction (1 / ((R : ℝ) + 1)) 1 a (G.edist x y) ≤
        S.card * (N₀ * Real.exp (-(1 / ((R : ℝ) + 1) * l))) := by
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun x hx ↦ ?_
      have h := hF2 x Dᶜ l fun y hy ↦
        (lt_edist_of_notMem_graphNeighborhood (Finset.mem_compl.mp hy) hx).le
      rwa [Real.rpow_one] at h
    have h4 : (Real.exp (2 * b * C * |t|) - 1) / C ≤ Real.exp (v * |t|) / C := by
      refine div_le_div_of_nonneg_right ((sub_le_self _ zero_le_one).trans ?_) hC.le
      gcongr
      linarith
    calc _ ≤ 2 * ‖A‖ * (Real.exp (v * |t|) / C) *
          (S.card * (N₀ * Real.exp (-(1 / ((R : ℝ) + 1) * l)))) :=
          mul_le_mul (by gcongr) h3 (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            stretchedDecayFunction_nonneg _ _ _ _) (by positivity)
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring
  -- the difference of the averages
  have h2 : ‖B₁ - B₂‖ ≤ C₁ * ‖A‖ * S.card * (|Kg| * φ R) * I := by
    rw [show B₁ - B₂ = ∫ t, (k t • heisenbergEvolution Θ.hamiltonian t A -
        k t • heisenbergEvolution Θ'.hamiltonian t A) from
      (integral_sub (integrable_smul_heisenbergEvolution hki hH A)
        (integrable_smul_heisenbergEvolution hki hH' A)).symm, hI, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hg.const_mul _) (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    calc _ ≤ k₀ t * (C₁ * ‖A‖ * S.card * (|Kg| * φ R) * (1 + |t|) ^ P) :=
          mul_le_mul (hk t) (hrem G hG Θ rad hΘh hdec htail R S A hA t) (norm_nonneg _) (hk₀0 t)
      _ = _ := by ring
  have hφR := hφ0 R
  have h3 : B₁ - regionExpectation D B₁ =
      (B₂ - regionExpectation D B₂) + ((B₁ - B₂) - regionExpectation D (B₁ - B₂)) := by
    rw [regionExpectation_sub]
    abel
  rw [h3]
  set e := Real.exp (-(c₂ * (1 / ((R : ℝ) + 1) * l) ^ β))
  have he : 0 < e := Real.exp_pos _
  calc _ ≤ (‖A‖ * S.card * (2 * N₀ / C) + ‖A‖) * (C₂ * e) + 2 * ‖B₁ - B₂‖ := by
        refine (norm_add_le _ _).trans (add_le_add h1 ((norm_sub_le _ _).trans ?_))
        rw [two_mul]
        gcongr
        exact norm_regionExpectation_le _
    _ ≤ (‖A‖ * (S.card + 1) * (2 * N₀ / C + 1)) * (C₂ * e) +
          2 * (C₁ * ‖A‖ * (S.card + 1) * (|Kg| * φ R) * I) := by
        have h4 : 0 ≤ ‖A‖ * S.card := by positivity
        have h5 : 0 ≤ ‖A‖ * (2 * N₀ / C) := by positivity
        gcongr
        · linarith
        · refine h2.trans ?_
          gcongr
          linarith
    _ = ‖A‖ * (S.card + 1) * ((2 * N₀ / C + 1) * C₂ * e + 2 * C₁ * |Kg| * I * φ R) := by ring
    _ ≤ ‖A‖ * (S.card + 1) * (K * e + K * φ R) := by
        gcongr
        · exact le_add_of_nonneg_right (by positivity)
        · exact le_add_of_nonneg_left (by positivity)
    _ = _ := by ring

/-- `e^{-c (l / (√l + 1))^β}` has rapid decay in `l`. -/
private theorem hasRapidDecay_exp_div_sqrt {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    HasRapidDecay fun l : ℕ ↦
      Real.exp (-(c * (1 / ((l.sqrt : ℝ) + 1) * (l : ℝ) ^ (1 : ℝ)) ^ β)) := by
  have h := ((hasRapidDecay_exp_rpow (c := c * (1 / 2) ^ β) (by positivity) hβ).comp_sqrt)
  refine h.mono fun l ↦ ?_
  rw [Real.abs_exp, Real.abs_exp, Real.exp_le_exp, neg_le_neg_iff, mul_assoc,
    ← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _), Real.rpow_one]
  gcongr c * ?_ ^ β
  rw [one_div, one_div, inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ two_pos (by positivity)]
  have h1 : (l.sqrt : ℝ) * l.sqrt ≤ l := by exact_mod_cast l.sqrt_le
  have h2 : (l.sqrt : ℝ) ≤ l := by exact_mod_cast l.sqrt_le_self
  linarith

/-- **Locality of time averages for a perturbation of rapid decay.** Let `Φ` be uniformly local and
let `Ψ` have terms on the balls `B_r(u)` of norm at most `f r`, where `f` decays faster than every
power. For a kernel `k` with `|k t| ≤ C₀ e^{-c₀ |t|^β}`, the average of the evolution of an operator
`A` on `S` under the two interactions together is localized on the neighbourhood of radius `l` of
`S` up to `‖A‖ (|S| + 1) E l`. The function `E` has rapid decay and depends on the listed parameters
only. -/
theorem exists_norm_heisenbergAverage_sub_le_of_hasRapidDecay {β C₀ c₀ : ℝ} (hβ : 0 < β)
    (hβ1 : β ≤ 1) (hC₀ : 0 ≤ C₀) (hc₀ : 0 < c₀) (R₀ vR : ℕ) (b₀ Kg : ℝ) (kg : ℕ) {f : ℕ → ℝ}
    (hf : HasRapidDecay f) (hf0 : ∀ r, 0 ≤ f r) :
    ∃ E : ℕ → ℝ, HasRapidDecay E ∧ (∀ l, 0 ≤ E l) ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), IsUniformlyLocal G Φ R₀ vR b₀ Kg kg →
        (∀ i, (Φ.term i).IsHermitian) →
        ∀ (N : ℕ) (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))),
        (∀ k, (Ψ.term k).IsHermitian) → (∀ k, ‖Ψ.term k‖ ≤ f k.2) →
        ∀ k : ℝ → ℝ, (∀ t, |k t| ≤ C₀ * Real.exp (-(c₀ * |t| ^ β))) → Integrable k →
        ∀ S : Finset V, ∀ A ∈ supportedOperators X S, ∀ l : ℕ,
          ‖heisenbergAverage k (Φ.append Ψ).hamiltonian A -
              regionExpectation (graphNeighborhood G S l)
                (heisenbergAverage k (Φ.append Ψ).hamiltonian A)‖ ≤
            ‖A‖ * (S.card + 1) * E l := by
  obtain ⟨φ, hφ, -, hφ0, hφs, -⟩ := (hf.pow_mul (kg + 1)).exists_antitone_tail
    fun r ↦ mul_nonneg (by positivity) (hf0 r)
  obtain ⟨B, hB, hφB⟩ := hφ.exists_nonneg_bound (2 * kg + 3)
  obtain ⟨C, c, hC, hc, h⟩ := exists_norm_heisenbergAverage_sub_le_of_tail.{uV, uX, uk} hβ hβ1 hC₀
    hc₀ R₀ vR b₀ Kg kg hf0 hφ0 hφs (a := ((2 * kg + 3 : ℕ) : ℝ)) hB (by push_cast; linarith)
    fun R ↦ by rw [Real.rpow_natCast]; exact (le_abs_self _).trans (hφB R)
  refine ⟨fun l ↦ C * (Real.exp (-(c * (1 / ((l.sqrt : ℝ) + 1) * (l : ℝ) ^ (1 : ℝ)) ^ β)) +
    φ l.sqrt), ((hasRapidDecay_exp_div_sqrt hc hβ).add hφ.comp_sqrt).const_mul C, fun l ↦ ?_, ?_⟩
  · have := hφ0 l.sqrt
    positivity
  · intro V _ _ X _ _ ι _ T G Φ hΦ hΦh N Ψ hΨh hΨ k hk hki S A hA l
    simpa only [Real.rpow_one] using h G Φ hΦ hΦh N Ψ hΨh hΨ k hk hki S A hA l l.sqrt

/-- **Locality of the spectral flow and of the filter for a perturbation of rapid decay.** Let `Φ`
be uniformly local and let `Ψ` have terms on the balls `B_r(u)` of norm at most `f r`. The generator
of the spectral flow and the filtered operator of the two interactions together have the error
`‖A‖ (|S| + 1) E l` on the neighbourhood of radius `l` of the support `S` of `A`. The function `E`
decays rapidly if `f` does. If `f` decays like a stretched exponential with the exponent `α`, so
does `E` with the exponent `α p / (p + 1)`. -/
theorem exists_norm_spectralFlowGenerator_sub_le_of_hasRapidDecay {p : ℕ} (hp : 1 ≤ p) {δ : ℝ}
    (hδ : 0 < δ) (R₀ vR : ℕ) (b₀ Kg : ℝ) (kg : ℕ) {f : ℕ → ℝ} (hf : HasRapidDecay f)
    (hf0 : ∀ r, 0 ≤ f r) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ E : ℕ → ℝ, HasRapidDecay E ∧ (∀ l, 0 ≤ E l) ∧
      (HasStretchedRate f α → HasStretchedRate E (α * (p / (p + 1)))) ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), IsUniformlyLocal G Φ R₀ vR b₀ Kg kg →
        (∀ i, (Φ.term i).IsHermitian) →
        ∀ (N : ℕ) (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))),
        (∀ k, (Ψ.term k).IsHermitian) → (∀ k, ‖Ψ.term k‖ ≤ f k.2) →
        ∀ S : Finset V, ∀ A ∈ supportedOperators X S, ∀ l : ℕ,
          ‖spectralFlowGenerator p δ (Φ.append Ψ).hamiltonian A -
              regionExpectation (graphNeighborhood G S l)
                (spectralFlowGenerator p δ (Φ.append Ψ).hamiltonian A)‖ ≤
            ‖A‖ * (S.card + 1) * E l ∧
          ‖filterIntegral p δ (Φ.append Ψ).hamiltonian A -
              regionExpectation (graphNeighborhood G S l)
                (filterIntegral p δ (Φ.append Ψ).hamiltonian A)‖ ≤
            ‖A‖ * (S.card + 1) * E l := by
  by_cases hr : HasStretchedRate f α
  · obtain ⟨Cf, cf, -, hcf, hfr⟩ := hr
    obtain ⟨b₁, c₁, hb₁, hc₁, hdec⟩ :=
      exists_hasDecayBound_append.{uV, uX, uk} R₀ vR b₀ Kg kg Cf hcf hα hα1
    obtain ⟨C, c, hC, hc, hgen⟩ :=
      exists_norm_spectralFlowGenerator_sub_le_of_hasDecayBound.{uV, uX, max uk uV} hp hδ Kg kg b₁
        hc₁ hα hα1
    have hE := (hasStretchedRate_exp_rpow hc (α * (p / (p + 1)))).const_mul C
    refine ⟨_, hE.hasRapidDecay (mul_pos hα (kernelExponent_pos hp)), fun l ↦ by positivity,
      fun _ ↦ hE, ?_⟩
    intro V _ _ X _ _ ι _ T G Φ hΦ hΦh N Ψ hΨh hΨ S A hA l
    exact hgen G hΦ.card_sphere_le (Φ.append Ψ) b₁ hb₁.le le_rfl
      (Interaction.forall_append_term hΦh hΨh)
      (hdec G Φ hΦ N Ψ fun k ↦ (hΨ k).trans ((le_abs_self _).trans (hfr _))) S A hA l
  · obtain ⟨C₀, c₀, hC₀, hc₀, hW, hw⟩ := exists_abs_kernels_le_exp hp hδ
    obtain ⟨E, hE, hE0, h⟩ := exists_norm_heisenbergAverage_sub_le_of_hasRapidDecay.{uV, uX, uk}
      (kernelExponent_pos hp) (kernelExponent_le_one p) hC₀.le hc₀ R₀ vR b₀ Kg kg hf hf0
    refine ⟨E, hE, hE0, fun h ↦ absurd h hr, ?_⟩
    intro V _ _ X _ _ ι _ T G Φ hΦ hΦh N Ψ hΨh hΨ S A hA l
    refine ⟨h G Φ hΦ hΦh N Ψ hΨh hΨ _ hW (integrable_spectralFlowKernel hp hδ) S A hA l, ?_⟩
    rw [filterIntegral_eq_heisenbergAverage]
    exact h G Φ hΦ hΦh N Ψ hΨh hΨ _ hw (integrable_spectralKernel hp hδ) S A hA l

end ManyBody
