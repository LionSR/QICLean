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
import QICLean.ManyBody.Dynamics.RemovedTerms
import QICLean.Analysis.FilterFunction.FlowKernelDecay
import QICLean.Analysis.Real.StretchedExponentialSummability

/-!
# Locality of time averages for perturbations of rapid decay

Let `H` be the Hamiltonian of a uniformly local interaction with a perturbation on balls whose terms
decay faster than every power of the radius. The propagation bound with a power of the distance has
the error `e^{v|t|} l^{-q}`, which is useful only for times of order `log l`, whereas the averages
of the spectral flow need times of order a power of `l`. The terms of radius above `R = √l` are
therefore removed. The remaining interaction has a propagation bound with the error
`e^{v|t| - l / (R + 1)}` and a velocity `v` that does not depend on `R`; the removed terms change
the evolution by at most `|t|` times a function of rapid decay in `R`. Hence the average against a
kernel with stretched-exponential decay is localized on the neighbourhood of radius `l` up to an
error of rapid decay in `l`.

## Main results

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

/-- The average of `|t|` against a kernel with stretched-exponential decay. -/
private theorem exists_integral_abs_mul_le {β C₀ c₀ : ℝ} (hβ : 0 < β) (hC₀ : 0 ≤ C₀)
    (hc₀ : 0 < c₀) :
    ∃ g : ℝ → ℝ, Integrable g ∧ (∀ t, 0 ≤ g t) ∧
      ∀ t, C₀ * Real.exp (-(c₀ * |t| ^ β)) * |t| ≤ g t := by
  obtain ⟨M, hM, h⟩ := Real.exists_one_add_pow_mul_exp_neg_rpow_le (half_pos hc₀) hβ 1
  refine ⟨fun t ↦ C₀ * M * Real.exp (-(c₀ / 2 * |t| ^ β)),
    (integrable_exp_neg_mul_abs_rpow (half_pos hc₀) hβ).const_mul _, fun t ↦ by positivity,
    fun t ↦ ?_⟩
  have h1 : |t| * Real.exp (-(c₀ / 2 * |t| ^ β)) ≤ M := by
    refine (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le).trans (h |t| (abs_nonneg t))
    rw [pow_one]
    exact (lt_add_one _).le
  calc _ = C₀ * (|t| * Real.exp (-(c₀ / 2 * |t| ^ β))) * Real.exp (-(c₀ / 2 * |t| ^ β)) := by
        rw [show -(c₀ * |t| ^ β) = -(c₀ / 2 * |t| ^ β) + -(c₀ / 2 * |t| ^ β) by ring, Real.exp_add]
        ring
    _ ≤ C₀ * M * Real.exp (-(c₀ / 2 * |t| ^ β)) := by gcongr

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
  -- the interaction without the terms of radius above `R`
  obtain ⟨bΨ, hbΨ, hΨdec⟩ := exists_hasDecayBound_graphBall_truncated.{uV} Kg kg (kg + 2) hf
  obtain ⟨ε, hε, hε0, htail⟩ := exists_sum_graphBall_tail_le.{uV} Kg kg hf hf0
  set m₀ : ℝ := Real.exp (-(R₀ : ℝ)) / ((R₀ : ℝ) + 1) ^ (kg + 2) with hm₀
  have hm₀0 : 0 < m₀ := by positivity
  set b : ℝ := |b₀| / m₀ + bΨ with hb
  have hb0 : 0 ≤ b := by positivity
  obtain ⟨C₁, c₁, hC₁, hc₁, hloc⟩ := exists_norm_heisenbergAverage_sub_le_of_hasDecayBound.{uV, uX,
    max uk uV} hβ hβ1 hC₀ hc₀ Kg kg b
  obtain ⟨N₀, C, -, hC, hF⟩ := exists_isDecayFunction_stretchedDecayFunction.{uV} Kg kg
  set v : ℝ := 2 * b * C + 1 with hv
  have hv0 : 0 < v := by positivity
  obtain ⟨C₂, c₂, hC₂, hc₂, havg⟩ := exists_norm_map_integral_smul_le.{0, 0} hβ hβ1 hC₀ hc₀ hv0
  obtain ⟨g, hg, hg0, hkg⟩ := exists_integral_abs_mul_le hβ hC₀ hc₀
  set I := ∫ t, g t with hI
  have hI0 : 0 ≤ I := integral_nonneg hg0
  set K : ℝ := 2 * |Kg| * (1 + 2 / C) with hK
  have hK0 : 0 ≤ K := by positivity
  set μ : ℕ → ℝ := fun l ↦ 1 / ((l.sqrt : ℝ) + 1) * (l : ℝ) ^ (1 : ℝ) with hμ
  refine ⟨fun l ↦ C₁ * Real.exp (-(c₁ * μ l ^ β)) + 8 * C₂ * Real.exp (-(c₂ * μ l ^ β)) +
    2 * K * I * (((l : ℝ) + 1) ^ (kg + 1) * ε l.sqrt),
    (((hasRapidDecay_exp_div_sqrt hc₁ hβ).const_mul C₁).add
      ((hasRapidDecay_exp_div_sqrt hc₂ hβ).const_mul (8 * C₂))).add
      ((hε.comp_sqrt.pow_mul (kg + 1)).const_mul (2 * K * I)), fun l ↦ ?_, ?_⟩
  · have := hε0 l.sqrt
    positivity
  intro V _ _ X _ _ ι _ T G Φ hΦ hΦh N Ψ hΨh hΨ k hk hki S A hA l
  classical
  have hG := hΦ.card_sphere_le
  set R := l.sqrt with hR
  set c : ℝ := 1 / ((R : ℝ) + 1) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by rw [hc, div_le_one (by positivity)]; simp
  let p : ι ⊕ (V × Fin N) → Prop := Sum.elim (fun _ ↦ True) fun k ↦ (k.2 : ℕ) ≤ R
  set Θ := Φ.append Ψ with hΘ
  have hΘh (k) : (Θ.term k).IsHermitian := Interaction.forall_append_term hΦh hΨh k
  have hΘ'h (k) : ((Θ.restrict p).term k).IsHermitian :=
    Interaction.forall_restrict_term isHermitian_zero (hΘh k)
  have hdec : HasDecayBound G (Sum.elim T fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))
      (fun k ↦ ‖(Θ.restrict p).term k‖) (stretchedDecayFunction c 1 (kg + 2)) b := by
    have h1 := hΦ.hasDecayBound (antitone_stretchedDecayFunction hc0.le zero_le_one (kg + 2))
      (stretchedDecayFunction_nonneg _ _ _) hm₀0 (by
        rw [stretchedDecayFunction_natCast, Real.rpow_one, hm₀]
        gcongr
        exact mul_le_of_le_one_left (Nat.cast_nonneg _) hc1)
    have h2 := hΨdec G hG R N (fun k ↦ ‖(Θ.restrict p).term (.inr k)‖) fun k ↦ by
      by_cases hkR : (k.2 : ℕ) ≤ R
      · rw [ite_eq_left hkR, Interaction.restrict_term_of_pos (show p (.inr k) from hkR)]
        exact hΨ k
      · rw [ite_eq_right hkR, Interaction.restrict_term_of_neg (show ¬ p (.inr k) from hkR),
          norm_zero]
    convert h1.sumElim h2 using 1
    ext k
    rcases k with k | k
    · rw [Interaction.restrict_term_of_pos (show p (.inl k) from trivial)]; rfl
    · rfl
  have hΘtail (y : V) : ∑ k with y ∈ Sum.elim T (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ)) k ∧
      ¬ p k, ‖Θ.term k‖ ≤ ε R := by
    have h := htail G hG R N (fun k ↦ ‖Ψ.term k‖) hΨ y
    rw [Finset.sum_filter] at h ⊢
    rw [Fintype.sum_sum_type]
    simpa [p, Θ, Interaction.append] using h
  have hH := Interaction.isHermitian_hamiltonian hΘh
  have hH' := Interaction.isHermitian_hamiltonian hΘ'h
  -- the average for the remaining interaction
  have h1 := hloc hc0 one_pos le_rfl G hG (Θ.restrict p) b hb0 le_rfl hΘ'h hdec k hk S A hA l
  -- the difference of the two evolutions
  set D := graphNeighborhood G S l with hD
  set P : ℝ := ((l : ℝ) + 1) ^ (kg + 1) with hP
  have hP1 : 1 ≤ P := one_le_pow₀ (by simp)
  have hεR := hε0 R
  have hDcard : (D.card : ℝ) ≤ S.card * (|Kg| * P) := by
    have h2 : (D.card : ℝ) ≤ ∑ x ∈ S, ((graphBall G x l).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine h2.trans ((Finset.sum_le_card_nsmul _ _ _ fun x _ ↦
      card_graphBall_le_of_card_sphere_le hG x l).trans_eq (nsmul_eq_mul _ _))
  set M : ℝ := ‖A‖ * S.card * (K * (P * ε R)) with hM
  have hM0 : 0 ≤ M := by positivity
  let h : ℝ → ℝ := fun t ↦ min 1 (Real.exp (v * |t| - μ l))
  have hh0 (t : ℝ) : 0 ≤ h t := le_min zero_le_one (Real.exp_pos _).le
  have hdiff (t : ℝ) : ‖heisenbergEvolution Θ.hamiltonian t A -
      heisenbergEvolution (Θ.restrict p).hamiltonian t A‖ ≤ 2 * ‖A‖ * h t + M * |t| := by
    rcases le_or_gt (v * |t|) (μ l) with ht | ht
    · refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (hh0 t)) ?_
      have h2 := norm_heisenbergEvolution_sub_restrict_le G (hF G hG c 1 hc0.le one_pos le_rfl) hC Θ
        p hb0 hΘh hdec hΘtail (subset_graphNeighborhood (G := G) (l := l)) hA t
      have h3 := sum_stretchedDecayFunction_neighborhood_le hc0.le zero_le_one hG S l
      have h4 : (Real.exp (2 * b * C * |t|) - 1) / C ≤ Real.exp (v * |t|) / C := by
        refine div_le_div_of_nonneg_right ((sub_le_self _ zero_le_one).trans ?_) hC.le
        gcongr
        linarith
      have h5 : Real.exp (v * |t|) * Real.exp (-(c * (l : ℝ) ^ (1 : ℝ))) ≤ 1 := by
        rw [← Real.exp_add, Real.exp_le_one_iff]
        exact add_neg_nonpos_iff.mpr ht
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg t))
      calc _ ≤ 2 * ‖A‖ * ε R * (S.card * (|Kg| * P) + Real.exp (v * |t|) / C *
            (S.card * (2 * |Kg| * Real.exp (-(c * (l : ℝ) ^ (1 : ℝ)))))) := by
            gcongr
            exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
              stretchedDecayFunction_nonneg _ _ _ _
        _ = 2 * ‖A‖ * ε R * S.card * |Kg| * (P + 2 / C *
            (Real.exp (v * |t|) * Real.exp (-(c * (l : ℝ) ^ (1 : ℝ))))) := by ring
        _ ≤ 2 * ‖A‖ * ε R * S.card * |Kg| * (P + 2 / C * P) := by
            gcongr
            exact h5.trans hP1
        _ = M := by rw [hM, hK]; ring
    · have h2 : h t = 1 := min_eq_left (Real.one_le_exp (sub_nonneg.mpr ht.le))
      rw [h2, mul_one, two_mul]
      refine le_add_of_le_of_nonneg ((norm_sub_le _ _).trans_eq ?_) (by positivity)
      rw [norm_heisenbergEvolution hH, norm_heisenbergEvolution hH']
  -- its average
  let k₀ : ℝ → ℝ := fun t ↦ C₀ * Real.exp (-(c₀ * |t| ^ β))
  have hk₀0 (t : ℝ) : 0 ≤ k₀ t := by positivity
  have hk₀i : Integrable k₀ := (integrable_exp_neg_mul_abs_rpow hc₀ hβ).const_mul _
  have hhi : Integrable fun t ↦ k₀ t • h t :=
    hk₀i.mul_bdd (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hh0 t)]
      exact min_le_left _ _)
  have hhint : ∫ t, k₀ t • h t ≤ 2 * (C₂ * Real.exp (-(c₂ * μ l ^ β))) := by
    have h2 := havg (k := k₀) (fun t ↦ (abs_of_nonneg (hk₀0 t)).le) h
      (ContinuousLinearMap.id ℝ ℝ) (a := 1) (K := 1) (m := μ l) zero_le_one (by positivity)
      (fun t ↦ (abs_of_nonneg (hh0 t)).trans_le (min_le_left _ _))
      (fun t ↦ ((abs_of_nonneg (hh0 t)).trans_le (min_le_right _ _)).trans_eq (one_mul _).symm)
    refine (le_abs_self _).trans (h2.trans_eq (by ring))
  have h2 : ‖heisenbergAverage k Θ.hamiltonian A -
      heisenbergAverage k (Θ.restrict p).hamiltonian A‖ ≤
        2 * ‖A‖ * (2 * (C₂ * Real.exp (-(c₂ * μ l ^ β)))) + M * I := by
    rw [heisenbergAverage, heisenbergAverage,
      ← integral_sub (integrable_smul_heisenbergEvolution hki hH A)
        (integrable_smul_heisenbergEvolution hki hH' A)]
    refine (norm_integral_le_of_norm_le (g := fun t ↦ 2 * ‖A‖ * (k₀ t • h t) + M * g t)
      ((hhi.const_mul _).add (hg.const_mul _)) (Filter.Eventually.of_forall fun t ↦ ?_)).trans ?_
    · rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      calc _ ≤ k₀ t * (2 * ‖A‖ * h t + M * |t|) :=
            mul_le_mul (hk t) (hdiff t) (norm_nonneg _) (hk₀0 t)
        _ = 2 * ‖A‖ * (k₀ t • h t) + M * (k₀ t * |t|) := by rw [smul_eq_mul]; ring
        _ ≤ _ := by gcongr; exact hkg t
    · rw [integral_add (hhi.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul]
      gcongr
  set B := heisenbergAverage k Θ.hamiltonian A
  set B' := heisenbergAverage k (Θ.restrict p).hamiltonian A
  have h3 : B - regionExpectation D B =
      (B' - regionExpectation D B') + ((B - B') - regionExpectation D (B - B')) := by
    rw [← regionExpectationCLM_apply, ← regionExpectationCLM_apply, ← regionExpectationCLM_apply,
      map_sub]
    abel
  rw [h3]
  calc _ ≤ ‖A‖ * (S.card + 1) * (C₁ * Real.exp (-(c₁ * μ l ^ β))) + 2 * ‖B - B'‖ := by
        refine (norm_add_le _ _).trans (add_le_add h1 ((norm_sub_le _ _).trans ?_))
        rw [two_mul]
        gcongr
        exact norm_regionExpectation_le _
    _ ≤ ‖A‖ * (S.card + 1) * (C₁ * Real.exp (-(c₁ * μ l ^ β))) +
          2 * (2 * ‖A‖ * (2 * (C₂ * Real.exp (-(c₂ * μ l ^ β)))) + M * I) := by gcongr
    _ ≤ _ := by
        have h4 : 0 ≤ ‖A‖ * S.card * (C₂ * Real.exp (-(c₂ * μ l ^ β))) := by positivity
        have h5 : 0 ≤ ‖A‖ * (K * I * (P * ε R)) := by positivity
        rw [hM]
        linarith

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
    have hE : HasStretchedRate
        (fun l : ℕ ↦ C * Real.exp (-(c * (l : ℝ) ^ (α * (p / (p + 1)))))) (α * (p / (p + 1))) :=
      HasStretchedDecay.hasStretchedRate (fun _ ↦ le_rfl) hc fun l ↦ by positivity
    refine ⟨_, hE.hasRapidDecay (mul_pos hα (kernelExponent_pos hp)), fun l ↦ by positivity,
      fun _ ↦ hE, ?_⟩
    intro V _ _ X _ _ ι _ T G Φ hΦ hΦh N Ψ hΨh hΨ S A hA l
    have h := hdec (fun r ↦ (le_abs_self _).trans (hfr r)) G Φ hΦ N Ψ 1 zero_le_one le_rfl
      (by simpa using hΨ) 1 (by simp)
    rw [show (1 : ℝ) • Ψ = Ψ from LocalInteraction.ext (one_smul ℝ Ψ.term)] at h
    exact hgen G hΦ.card_sphere_le (Φ.append Ψ) b₁ hb₁.le le_rfl
      (Interaction.forall_append_term hΦh hΨh) h S A hA l
  · obtain ⟨C₁, c₁, hC₁, hc₁, hW⟩ := exists_abs_spectralFlowKernel_le_exp hp hδ
    obtain ⟨C₂, c₂, hC₂, hc₂, hw⟩ := exists_abs_spectralKernel_le_exp hp hδ
    obtain ⟨E₁, hE₁, hE₁0, h₁⟩ := exists_norm_heisenbergAverage_sub_le_of_hasRapidDecay.{uV, uX,
      uk} (kernelExponent_pos hp) (kernelExponent_le_one p) hC₁.le hc₁ R₀ vR b₀ Kg kg hf hf0
    obtain ⟨E₂, hE₂, hE₂0, h₂⟩ := exists_norm_heisenbergAverage_sub_le_of_hasRapidDecay.{uV, uX,
      uk} (kernelExponent_pos hp) (kernelExponent_le_one p) hC₂.le hc₂ R₀ vR b₀ Kg kg hf hf0
    refine ⟨fun l ↦ E₁ l + E₂ l, hE₁.add hE₂, fun l ↦ add_nonneg (hE₁0 l) (hE₂0 l),
      fun h ↦ absurd h hr, ?_⟩
    intro V _ _ X _ _ ι _ T G Φ hΦ hΦh N Ψ hΨh hΨ S A hA l
    refine ⟨(h₁ G Φ hΦ hΦh N Ψ hΨh hΨ _ hW (integrable_spectralFlowKernel hp hδ) S A hA l).trans ?_,
      ?_⟩
    · gcongr
      exact le_add_of_nonneg_right (hE₂0 l)
    · rw [filterIntegral_eq_heisenbergAverage]
      refine (h₂ G Φ hΦ hΦh N Ψ hΨh hΨ _ hw (integrable_spectralKernel hp hδ) S A hA l).trans ?_
      gcongr
      exact le_add_of_nonneg_left (hE₁0 l)

end ManyBody
