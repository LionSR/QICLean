/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.SpectralFlow.Defs
public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Sites.RegionExpectation
public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Sites.GraphBall
import QICLean.ManyBody.Hamiltonian.SpectralFlow.TransformedHamiltonian
import QICLean.ManyBody.Hamiltonian.SpectralFlow.MultiscaleLocality
import QICLean.ManyBody.Dynamics.MultiscalePropagation
import QICLean.Analysis.Real.PowerExponential
import QICLean.ManyBody.Dynamics.DecayFunction.RapidDecay
import QICLean.ManyBody.Hamiltonian.SpectralFlow.Unitary
import QICLean.ManyBody.Hamiltonian.Stability.Transformation
import QICLean.Analysis.FilterFunction.FlowKernelDecay
import QICLean.Spectral.Filter.FilterLocality
import QICLean.ManyBody.Dynamics.QuasiLocalConjugation
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval
import QICLean.ManyBody.Dynamics.DecayFunction.Neighborhoods
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The quasi-local transformation along an ordered path

Let `H₀` be the Hamiltonian of a uniformly local interaction and let `V = ∑_{u,r} V_{u,r}` be a
perturbation with terms on the balls `B_r(u)`, of norm at most `J f r`, where `f` decays with an
exponent `q`. Along the path `H₀ + s V` the terms of small radius are transformed together with
those of large radius, and the sum over the centres of the large balls costs a factor of their
volume. Here the terms are switched on in the order of their radii: the path is
`H(s) = H₀ + ∑_{u,r} χ_r(s) V_{u,r}`, where `χ_r` grows from `0` to `1` in the interval
`[τ_r, τ_{2r+1}]` with `τ_r = 1 - (r + 1)^{-σ}`. While the terms of radius `r` are switched on, the
Hamiltonian and the flow up to that time contain only terms of radius at most `2 r + 1`.

The part of the transformed perturbation that comes from `V_{u,r}` has therefore norm at most a
constant times `J (r + 1)^σ f r`. On the balls `B_ρ(u)` it is localized up to this norm times
`((r + 1)^{1+ε} / (ρ + 1))^P`, for every given `P`. The transformed perturbation about `u` has the
profile `(r + 1)^{-ν}` for every `ν < q - 1`. No factor of the volume is lost. The condition is
`q > D + 1`, where `D = kg + 1` bounds the growth of the balls. The propagation bounds for the
Hamiltonian and for the flow are those of `QICLean/ManyBody/Dynamics/MultiscalePropagation.lean`:
their errors are powers of `(R + 1)^{1 + ε} / (l + 1)`, where `R` is the largest radius.

Within the proof the errors have the form `(a^{1+ε} / b)^P`, where `a = r + 1`, `b = ρ + 1` and `P`
is arbitrary, in place of stretched exponentials.

## Main results

* `ManyBody.exists_ordered_quasilocal_transformation` — the transformation.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Section `sec:perturbation`, for the path `H₀ + s V`.
-/

public section

open Matrix MeasureTheory SpectralFilter
open scoped Matrix.Norms.L2Operator

namespace ManyBody

/-! ### The order of the radii -/

/-- Functions `χ_r` of the time with derivatives `χ'_r` of order `(r + 1)^σ`. While `χ_r` varies,
and before, only the radii up to `2 r + 1` occur. -/
private structure IsRamp (χ χ' : ℕ → ℝ → ℝ) (C σ : ℝ) : Prop where
  hasDerivAt : ∀ r t, HasDerivAt (χ r) (χ' r t) t
  continuous_deriv : ∀ r, Continuous (χ' r)
  abs_le : ∀ r t, |χ r t| ≤ 1
  abs_deriv_le : ∀ r t, |χ' r t| ≤ C * ((r : ℝ) + 1) ^ σ
  radius_le : ∀ {r ρ : ℕ} {s t : ℝ}, t ≤ s → χ' r s ≠ 0 → χ ρ t ≠ 0 ∨ χ' ρ t ≠ 0 → ρ ≤ 2 * r + 1

private theorem IsRamp.continuous {χ χ' : ℕ → ℝ → ℝ} {C σ : ℝ} (h : IsRamp χ χ' C σ) (r : ℕ) :
    Continuous (χ r) :=
  continuous_iff_continuousAt.mpr fun t ↦ (h.hasDerivAt r t).continuousAt

/-- The part of the path up to the time `s₀`, run through in the time `1`. -/
private theorem IsRamp.comp_mul {χ χ' : ℕ → ℝ → ℝ} {C σ : ℝ} (h : IsRamp χ χ' C σ) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) :
    IsRamp (fun r s ↦ χ r (s * s₀)) (fun r s ↦ χ' r (s * s₀) * s₀) C σ where
  hasDerivAt r t := by
    simpa [Function.comp_def] using (h.hasDerivAt r (t * s₀)).comp t (hasDerivAt_mul_const s₀)
  continuous_deriv r := by have := h.continuous_deriv r; fun_prop
  abs_le r t := h.abs_le r _
  abs_deriv_le r t := by
    rw [abs_mul, abs_of_nonneg hs₀.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hs₀.2).trans (h.abs_deriv_le r _)
  radius_le hts h1 h2 := h.radius_le (mul_le_mul_of_nonneg_right hts hs₀.1)
    (left_ne_zero_of_mul h1) (h2.imp_right left_ne_zero_of_mul)

private theorem exists_isRamp {σ : ℝ} (hσ : 0 < σ) :
    ∃ (C : ℝ) (χ χ' : ℕ → ℝ → ℝ), 0 < C ∧ IsRamp χ χ' C σ ∧ ∀ r, χ r 0 = 0 ∧ χ r 1 = 1 := by
  have hd : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
  have hdc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)
  have hd0 {x : ℝ} (hx : x ≤ 0) : deriv Real.smoothTransition x = 0 :=
    IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.smoothTransition.zero_of_nonpos hx]; exact Real.smoothTransition.nonneg y)
  have hd1 {x : ℝ} (hx : 1 ≤ x) : deriv Real.smoothTransition x = 0 :=
    IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.smoothTransition.one_of_one_le hx]; exact Real.smoothTransition.le_one y)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hdc.continuousOn
  have hM' (x : ℝ) : |deriv Real.smoothTransition x| ≤ |M| := by
    rcases le_total x 0 with h | h
    · simp [hd0 h]
    rcases le_total 1 x with h' | h'
    · simp [hd1 h']
    · exact (hM x ⟨h, h'⟩).trans (le_abs_self M)
  -- the times
  set τ : ℕ → ℝ := fun r ↦ 1 - ((r : ℝ) + 1) ^ (-σ) with hτ
  have hτm : Monotone τ := fun r ρ h ↦ sub_le_sub_left (Real.rpow_le_rpow_of_nonpos (by positivity)
    (by gcongr) (by linarith)) 1
  set w : ℝ := 1 - 2 ^ (-σ) with hw
  have hw0 : 0 < w := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have hτw (r : ℕ) : τ (2 * r + 1) = τ r + w * ((r : ℝ) + 1) ^ (-σ) := by
    have : ((2 * r + 1 : ℕ) : ℝ) + 1 = 2 * ((r : ℝ) + 1) := by push_cast; ring
    simp only [hτ, hw, this, Real.mul_rpow zero_le_two (by positivity : (0 : ℝ) ≤ (r : ℝ) + 1)]
    ring
  have hl0 (r : ℕ) : 0 < w * ((r : ℝ) + 1) ^ (-σ) := by positivity
  set g : ℕ → ℝ → ℝ := fun r t ↦ (t - τ r) / (w * ((r : ℝ) + 1) ^ (-σ)) with hg
  have hg0 {r : ℕ} {t : ℝ} (h : t ≤ τ r) : g r t ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (hl0 r).le
  have hg1 {r : ℕ} {t : ℝ} (h : τ (2 * r + 1) ≤ t) : 1 ≤ g r t := by
    rw [hτw] at h
    exact (one_le_div (hl0 r)).mpr (by linarith)
  refine ⟨(|M| + 1) / w, fun r t ↦ Real.smoothTransition (g r t),
    fun r t ↦ deriv Real.smoothTransition (g r t) * (1 / (w * ((r : ℝ) + 1) ^ (-σ))),
    by positivity, ⟨fun r t ↦ ?_, fun r ↦ ?_, fun r t ↦ ?_, fun r t ↦ ?_, fun {r ρ s t} hts h1 h2 ↦
      ?_⟩, fun r ↦ ⟨?_, ?_⟩⟩
  · exact (hd _).hasDerivAt.comp t (((hasDerivAt_id t).sub_const _).div_const _)
  · exact (hdc.comp (by fun_prop)).mul_const _
  · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · rw [abs_mul, abs_of_nonneg (one_div_pos.mpr (hl0 r)).le, Real.rpow_neg (by positivity)]
    calc _ ≤ (|M| + 1) * (1 / (w * (((r : ℝ) + 1) ^ σ)⁻¹)) := by
          gcongr
          linarith [hM' (g r t)]
      _ = _ := by field_simp
  · have h3 : τ ρ < t := by
      by_contra! h
      rcases h2 with h2 | h2
      · exact h2 (Real.smoothTransition.zero_of_nonpos (hg0 h))
      · exact h2 (by rw [hd0 (hg0 h), zero_mul])
    have h4 : s < τ (2 * r + 1) := by
      by_contra! h
      exact h1 (by rw [hd1 (hg1 h), zero_mul])
    by_contra! h
    linarith [hτm h.le]
  · refine Real.smoothTransition.zero_of_nonpos (hg0 (sub_nonneg.mpr ?_))
    exact Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith)
  · exact Real.smoothTransition.one_of_one_le (hg1 (sub_le_self _ (by positivity)))

/-! ### The path -/

section Path

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {G : SimpleGraph V} {N : ℕ}
  (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ)))

/-- The perturbation whose terms of radius `r` are multiplied by `c r`. -/
private noncomputable def weighted (c : ℕ → ℝ) :
    Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ)) :=
  ⟨fun k ↦ (c k.2 : ℂ) • Ψ.term k, fun k ↦ Subalgebra.smul_mem _ (Ψ.mem k) _⟩

/-- The sum of the terms about `u`, multiplied by `c r`. -/
private noncomputable def weightedSite (c : ℕ → ℝ) (u : V) : Matrix (Config X) (Config X) ℂ :=
  ∑ r, (weighted Ψ c).term (u, r)

private theorem sum_weightedSite (c : ℕ → ℝ) :
    ∑ u, weightedSite Ψ c u = (weighted Ψ c).hamiltonian := by
  rw [LocalInteraction.hamiltonian, Fintype.sum_prod_type]
  rfl

variable {Ψ}

private theorem isHermitian_weighted (hΨ : ∀ k, (Ψ.term k).IsHermitian) (c : ℕ → ℝ) (k) :
    ((weighted Ψ c).term k).IsHermitian :=
  (hΨ k).smul (Complex.conj_ofReal _)

private theorem isHermitian_weightedSite (hΨ : ∀ k, (Ψ.term k).IsHermitian) (c : ℕ → ℝ) (u : V) :
    (weightedSite Ψ c u).IsHermitian :=
  (isSelfAdjoint_sum _ fun r _ ↦ (isHermitian_weighted hΨ c (u, r)).isSelfAdjoint).isHermitian

private theorem norm_weighted_le {c : ℕ → ℝ} {f : ℕ → ℝ} {J K : ℝ} {k : V × Fin N}
    (hΨ : ‖Ψ.term k‖ ≤ J * f k.2) (hc : |c k.2| ≤ K) :
    ‖(weighted Ψ c).term k‖ ≤ J * (K * f k.2) := by
  change ‖(c k.2 : ℂ) • Ψ.term k‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul hc hΨ (norm_nonneg _) ((abs_nonneg _).trans hc)).trans_eq (by ring)

variable {ι : Type*} [Fintype ι] {T : ι → Finset V} (Φ : Interaction X T)

private theorem hasDerivAt_path {χ χ' : ℕ → ℝ → ℝ} {C σ : ℝ} (hχ : IsRamp χ χ' C σ) (s : ℝ) :
    HasDerivAt (fun s ↦ (Φ.append (weighted Ψ fun r ↦ χ r s)).hamiltonian)
      (∑ u, weightedSite Ψ (fun r ↦ χ' r s) u) s := by
  rw [sum_weightedSite]
  simp only [Interaction.hamiltonian_append]
  exact (HasDerivAt.fun_sum fun k _ ↦
    ((hχ.hasDerivAt k.2 s).ofReal_comp.smul_const (Ψ.term k))).const_add _

private theorem continuous_weightedSite {c : ℕ → ℝ → ℝ} (hc : ∀ r, Continuous (c r)) (u : V) :
    Continuous fun s ↦ weightedSite Ψ (fun r ↦ c r s) u :=
  continuous_finsetSum _ fun r _ ↦
    (Complex.continuous_ofReal.comp (hc r)).smul continuous_const

end Path

universe uV uX uk

/-! ### The filtered terms -/

/-- The sum over the radii at one centre. -/
private theorem sum_center_le {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ} (f : ℕ → ℝ) (v : V)
    (R : ℕ) : ∑ k : V × Fin N with k.1 = v ∧ R ≤ (k.2 : ℕ), f k.2 = ∑ r ∈ Finset.Ico R N, f r := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single v
    (fun u _ hu ↦ by simp [hu]) (by simp)]
  simp only [true_and]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ if R ≤ r then f r else 0), ← Finset.sum_filter]
  congr 1
  ext r
  simp [and_comm]

/-- **The filtered term of radius `r`.** Let the perturbation have no terms of radius above
`2 r + 1`. For an operator `A` on `B_r(u)`, the generator `D(H, A)` and the filtered operator
`F(H, A)` are localized on `B_ρ(u)` up to `C ‖A‖ ((r + 1)^{1+ε} / (ρ + 1))^P`, for every given `P`
and `ε`. -/
private theorem exists_norm_filtered_sub_graphBall_le {p : ℕ} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ)
    (R vR : ℕ) (b₀ Kg : ℝ) (kg : ℕ) {f : ℕ → ℝ} {q : ℝ} (hf : HasPowerDecay f q)
    (hf0 : ∀ r, 0 ≤ f r) (hq : (kg : ℝ) + 1 + 1 < q) {ε P : ℝ} (hε : 0 < ε) (hP : 0 ≤ P) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), IsUniformlyLocal G Φ R vR b₀ Kg kg →
        (∀ i, (Φ.term i).IsHermitian) →
        ∀ (N : ℕ) (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))) (r : ℕ),
        (∀ k, (Ψ.term k).IsHermitian) →
        (∀ k, ‖Ψ.term k‖ ≤ if (k.2 : ℕ) ≤ 2 * r + 1 then f k.2 else 0) →
        ∀ u : V, ∀ A ∈ supportedOperators X (graphBall G u r),
          ∀ D ∈ ({spectralFlowGenerator p δ (Φ.append Ψ).hamiltonian A,
            filterIntegral p δ (Φ.append Ψ).hamiltonian A} : Set (Matrix (Config X) (Config X) ℂ)),
            ‖D‖ ≤ ‖A‖ * C ∧ ∀ ρ : ℕ, ‖D - regionExpectation (graphBall G u ρ) D‖ ≤
              ‖A‖ * (C * (((r : ℝ) + 1) ^ (1 + ε) / ((ρ : ℝ) + 1)) ^ P) := by
  obtain ⟨B, hB, hφ⟩ := exists_sum_Ico_pow_mul_le hf (k := 0) (by push_cast; linarith)
  simp only [abs_of_nonneg (hf0 _), pow_zero, one_mul, CharP.cast_eq_zero, sub_zero] at hφ
  obtain ⟨C₀, c₀, hC₀, hc₀, hW, hw⟩ := exists_abs_kernels_le_exp hp hδ
  have hβ := kernelExponent_pos hp
  -- a power `Q` that absorbs the number of sites of the ball
  set Q : ℝ := max P (2 * (kg + 1) / ε) with hQ
  have hPQ : P ≤ Q := le_max_left _ _
  have hQ0 : 0 ≤ Q := hP.trans hPQ
  have hQε : 2 * ((kg : ℝ) + 1) ≤ ε * Q := by
    rw [← div_le_iff₀' hε]; exact le_max_right _ _
  obtain ⟨C₁, hC₁, h⟩ := exists_norm_heisenbergAverage_sub_le_rpow.{uV, uX, max uk uV} hβ hC₀.le hc₀
    Kg kg (p := q - 1) (ε := ε / 2) (J := |b₀| * ((R : ℝ) + 1) ^ (q - 1) + B) (by linarith)
    (half_pos hε) hQ0 (by positivity)
  set L := max (∫ t, |spectralFlowKernel p δ t|) (∫ t, |spectralKernel p δ t|)
  have hL0 : 0 ≤ L := (integral_nonneg fun t ↦ abs_nonneg _).trans (le_max_left _ _)
  set C₂ := 2 * |Kg| * C₁ * (((R : ℝ) + 2) ^ (1 + ε / 2) * 2) ^ Q with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  set C := 2 * L * 2 ^ Q + C₂ + 1 with hC
  have h2Q : (1 : ℝ) ≤ 2 ^ Q := Real.one_le_rpow one_le_two hQ0
  have hLC : 2 * L * 2 ^ Q ≤ C := by linarith
  have hLC' : 2 * L ≤ C := (le_mul_of_one_le_right (by positivity) h2Q).trans hLC
  refine ⟨C, by positivity, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ hΦ hΦh N Ψ r hΨh hΨ u A hA D hD
  have hΘh := Interaction.forall_append_term hΦh hΨh
  have hH : (Φ.append Ψ).hamiltonian.IsHermitian := Interaction.isHermitian_hamiltonian hΘh
  have ha : (1 : ℝ) ≤ (r : ℝ) + 1 := by simp
  have ha0 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  -- centres and radii of all terms
  set R₁ := 2 * r + 1 + R with hR₁
  let c : ι ⊕ V × Fin N → V := Sum.elim (fun i ↦ (hΦ.nonempty i).choose) Prod.fst
  let ϱ : ι ⊕ V × Fin N → ℕ := Sum.elim (fun _ ↦ R) fun k ↦ k.2
  have hT (k) : Sum.elim T (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ)) k ⊆
      graphBall G (c k) (ϱ k) := by
    rcases k with i | k
    · exact fun y hy ↦ mem_graphBall.mpr (hΦ.edist_le i _ (hΦ.nonempty i).choose_spec y hy)
    · exact subset_rfl
  have htail (v : V) (R' : ℕ) : ∑ k with c k = v ∧ R' ≤ ϱ k, ‖(Φ.append Ψ).term k‖ ≤
      (|b₀| * ((R : ℝ) + 1) ^ (q - 1) + B) / ((R' : ℝ) + 1) ^ (q - 1) := by
    rw [Finset.sum_filter, Fintype.sum_sum_type, ← Finset.sum_filter, ← Finset.sum_filter, add_div]
    refine add_le_add ?_ ?_
    · rcases le_or_gt R' R with hR | hR
      · have h1 : ∑ i with c (Sum.inl i) = v ∧ R' ≤ ϱ (Sum.inl i), ‖Φ.term i‖ ≤ |b₀| :=
          (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact hi.1 ▸ (hΦ.nonempty i).choose_spec) fun _ _ _ ↦ norm_nonneg _).trans
            ((hΦ.sum_norm_le v).trans (le_abs_self _))
        refine h1.trans ?_
        rw [mul_div_assoc]
        refine le_mul_of_one_le_right (abs_nonneg _) ((one_le_div (by positivity)).mpr ?_)
        gcongr
        linarith
      · rw [Finset.filter_false_of_mem fun i _ h ↦ absurd h.2 (not_le.mpr hR), Finset.sum_empty]
        positivity
    · refine le_trans ?_ (hφ R' N)
      rw [← sum_center_le f v R']
      refine Finset.sum_le_sum fun k _ ↦ (hΨ k).trans ?_
      split_ifs
      exacts [le_rfl, hf0 _]
  have hR (k) (hk : R₁ < ϱ k) : (Φ.append Ψ).term k = 0 := by
    rcases k with i | k
    · exact absurd hk (not_lt.mpr (Nat.le_add_left _ _))
    · have h1 : ¬ (k.2 : ℕ) ≤ 2 * r + 1 := by
        have : R₁ < (k.2 : ℕ) := hk
        omega
      have h2 := hΨ k
      rw [ite_eq_right h1] at h2
      exact norm_le_zero_iff.mp h2
  obtain ⟨hDn, hDl⟩ : ‖D‖ ≤ L * ‖A‖ ∧ ∀ l : ℕ,
      ‖D - regionExpectation (graphNeighborhood G (graphBall G u r) l) D‖ ≤
        ‖A‖ * (graphBall G u r).card *
          (C₁ * (((R₁ : ℝ) + 1) ^ (1 + ε / 2) / ((l : ℝ) + 1)) ^ Q) := by
    rcases hD with rfl | rfl
    · exact ⟨(norm_spectralFlowGenerator_le hp hδ hH A).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
        h G hΦ.card_sphere_le _ c ϱ R₁ hT hΘh htail hR _ (integrable_spectralFlowKernel hp hδ) hW _
          A hA⟩
    · refine ⟨(norm_filterIntegral_le hp hδ hH A).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)), ?_⟩
      rw [filterIntegral_eq_heisenbergAverage]
      exact h G hΦ.card_sphere_le _ c ϱ R₁ hT hΘh htail hR _ (integrable_spectralKernel hp hδ) hw _
        A hA
  refine ⟨hDn.trans ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left (by linarith)
    (norm_nonneg _))), fun ρ ↦ ?_⟩
  have htriv : ‖D - regionExpectation (graphBall G u ρ) D‖ ≤ ‖A‖ * (2 * L) :=
    ((norm_sub_le D (regionExpectation (graphBall G u ρ) D)).trans
      (add_le_add hDn ((norm_regionExpectation_le _).trans hDn))).trans_eq (by ring)
  have hb0 : (0 : ℝ) < (ρ : ℝ) + 1 := by positivity
  rcases Real.one_le_or_rpow_div_rpow_le (B := (kg + 1 : ℕ) + (1 + ε / 2) * Q) (ε := ε) ha
    hb0 hP hPQ (by push_cast; linarith) with h1 | h1
  · refine htriv.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact hLC'.trans (le_mul_of_one_le_right (by positivity) h1)
  rcases le_total ρ (2 * r) with hρ | hρ
  · refine htriv.trans (mul_le_mul_of_nonneg_left (le_trans ?_
      (mul_le_mul_of_nonneg_left h1 (by positivity))) (norm_nonneg _))
    have h3 : (ρ : ℝ) + 1 ≤ 2 * (r + 1) := by exact_mod_cast (by omega : ρ + 1 ≤ 2 * (r + 1))
    have h4 : 1 / 2 ^ Q ≤ ((r : ℝ) + 1) ^ ((kg + 1 : ℕ) + (1 + ε / 2) * Q) / ((ρ : ℝ) + 1) ^ Q := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc ((ρ : ℝ) + 1) ^ Q ≤ (2 * ((r : ℝ) + 1)) ^ Q := by gcongr
        _ = ((r : ℝ) + 1) ^ Q * 2 ^ Q := by
            rw [Real.mul_rpow zero_le_two (by positivity), mul_comm]
        _ ≤ _ := by
            gcongr
            have := mul_nonneg hε.le hQ0
            push_cast
            linarith [Nat.cast_nonneg (α := ℝ) kg]
    calc 2 * L = 2 * L * 2 ^ Q * (1 / 2 ^ Q) := by field_simp
      _ ≤ _ := by gcongr
  · have h2 : (((R₁ : ℝ) + 1) ^ (1 + ε / 2) / (((ρ - r : ℕ) : ℝ) + 1)) ^ Q ≤
        (((R : ℝ) + 2) ^ (1 + ε / 2) * 2) ^ Q *
          (((r : ℝ) + 1) ^ ((1 + ε / 2) * Q) / ((ρ : ℝ) + 1) ^ Q) := by
      have h3 : (R₁ : ℝ) + 1 ≤ (R + 2) * (r + 1) := by
        rw [hR₁]
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) R) (Nat.cast_nonneg (α := ℝ) r)]
      have h4 : (ρ : ℝ) + 1 ≤ 2 * (((ρ - r : ℕ) : ℝ) + 1) := by
        exact_mod_cast (by omega : ρ + 1 ≤ 2 * (ρ - r + 1))
      have h5 : ((R₁ : ℝ) + 1) ^ (1 + ε / 2) / (((ρ - r : ℕ) : ℝ) + 1) ≤
          ((R : ℝ) + 2) ^ (1 + ε / 2) * 2 * (((r : ℝ) + 1) ^ (1 + ε / 2) / ((ρ : ℝ) + 1)) := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hb0]
        calc _ ≤ (((R : ℝ) + 2) * (r + 1)) ^ (1 + ε / 2) * (2 * (((ρ - r : ℕ) : ℝ) + 1)) := by
              gcongr
          _ = _ := by rw [Real.mul_rpow (by positivity) ha0.le]; ring
      refine (Real.rpow_le_rpow (by positivity) h5 hQ0).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), Real.div_rpow (by positivity) hb0.le,
        ← Real.rpow_mul ha0.le]
    refine (norm_sub_regionExpectation_le_of_subset
      ((graphNeighborhood_graphBall_subset G u r (ρ - r)).trans
        (graphBall_mono G u (by omega))) _).trans ?_
    calc _ ≤ 2 * (‖A‖ * (|Kg| * ((r : ℝ) + 1) ^ (kg + 1)) * (C₁ *
          ((((R : ℝ) + 2) ^ (1 + ε / 2) * 2) ^ Q *
            (((r : ℝ) + 1) ^ ((1 + ε / 2) * Q) / ((ρ : ℝ) + 1) ^ Q)))) := by
          refine mul_le_mul_of_nonneg_left ((hDl _).trans ?_) zero_le_two
          gcongr
          exact card_graphBall_le_of_card_sphere_le hΦ.card_sphere_le u r
      _ = ‖A‖ * (C₂ * (((r : ℝ) + 1) ^ ((kg + 1 : ℕ) + (1 + ε / 2) * Q) / ((ρ : ℝ) + 1) ^ Q)) := by
          rw [Real.rpow_add ha0, Real.rpow_natCast, hC₂]
          ring
      _ ≤ _ := by
          gcongr
          have : 0 ≤ 2 * L * 2 ^ Q := by positivity
          linarith

/-- The bounds of the terms of the derivative of the path. -/
private noncomputable def derivBound (f : ℕ → ℝ) (Cσ σ : ℝ) (r : ℕ) : ℝ :=
  Cσ * ((r : ℝ) + 1) ^ σ * f r

private theorem derivBound_nonneg {f : ℕ → ℝ} (hf0 : ∀ r, 0 ≤ f r) {Cσ σ : ℝ} (hC : 0 < Cσ)
    (r : ℕ) : 0 ≤ derivBound f Cσ σ r :=
  mul_nonneg (by positivity) (hf0 r)

private theorem exists_sum_derivBound_le {f : ℕ → ℝ} {q : ℝ} (hf : HasPowerDecay f q)
    (hf0 : ∀ r, 0 ≤ f r) {Cσ σ e : ℝ} (hC : 0 < Cσ) (he : σ + e + 1 < q) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ N, ∑ r ∈ Finset.range N, derivBound f Cσ σ r * ((r : ℝ) + 1) ^ e ≤ S := by
  obtain ⟨C, hC0, hC1⟩ := hf.exists_nonneg_bound
  have h : HasPowerDecay (fun r ↦ derivBound f Cσ σ r * ((r : ℝ) + 1) ^ e) (q - (σ + e)) := by
    refine ⟨Cσ * C, fun r ↦ ?_⟩
    have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have h1 := hC1 r
    rw [abs_of_nonneg (hf0 r)] at h1
    rw [abs_of_nonneg (mul_nonneg (derivBound_nonneg hf0 hC r) (by positivity)), derivBound]
    calc _ ≤ Cσ * ((r : ℝ) + 1) ^ σ * (C / ((r : ℝ) + 1) ^ q) * ((r : ℝ) + 1) ^ e := by gcongr
      _ = _ := by rw [Real.rpow_sub hr, Real.rpow_add hr]; field_simp
  obtain ⟨S, hS, hs⟩ := exists_sum_Ico_pow_mul_le h (k := 0) (by push_cast; linarith)
  refine ⟨S, hS, fun N ↦ ?_⟩
  simpa [abs_of_nonneg (mul_nonneg (derivBound_nonneg hf0 hC _) (by positivity :
    (0 : ℝ) ≤ ((_ : ℕ) + 1 : ℝ) ^ e))] using hs 0 N

private theorem rpow_div_rpow_eq (ε P : ℝ) (r ρ : ℕ) :
    (((r : ℝ) + 1) ^ (1 + ε) / ((ρ : ℝ) + 1)) ^ P =
      ((r : ℝ) + 1) ^ ((1 + ε) * P) / ((ρ : ℝ) + 1) ^ P := by
  rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]

/-- The filtered terms of the derivative of the path. -/
private theorem exists_norm_filtered_term_sub_le {p : ℕ} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ)
    (R vR : ℕ) (b₀ Kg : ℝ) (kg : ℕ) {f : ℕ → ℝ} {q : ℝ} (hf : HasPowerDecay f q)
    (hf0 : ∀ r, 0 ≤ f r) (hq : (kg : ℝ) + 1 + 1 < q) {ε P : ℝ} (hε : 0 < ε) (hP : 0 ≤ P)
    (Cσ σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), IsUniformlyLocal G Φ R vR b₀ Kg kg →
        (∀ i, (Φ.term i).IsHermitian) →
        ∀ (N : ℕ) (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))) (J : ℝ),
        0 ≤ J → J ≤ 1 → (∀ k, (Ψ.term k).IsHermitian) → (∀ k, ‖Ψ.term k‖ ≤ J * f k.2) →
        ∀ χ χ' : ℕ → ℝ → ℝ, IsRamp χ χ' Cσ σ → ∀ (t : ℝ) (k : V × Fin N),
          ∀ D, D = spectralFlowGenerator p δ (Φ.append (weighted Ψ fun r ↦ χ r t)).hamiltonian
              ((weighted Ψ fun r ↦ χ' r t).term k) ∨
            D = filterIntegral p δ (Φ.append (weighted Ψ fun r ↦ χ r t)).hamiltonian
              ((weighted Ψ fun r ↦ χ' r t).term k) →
            (χ' k.2 t = 0 → D = 0) ∧ ‖D‖ ≤ J * derivBound f Cσ σ k.2 * C ∧
            ∀ ρ : ℕ, ‖D - regionExpectation (graphBall G k.1 ρ) D‖ ≤ J * derivBound f Cσ σ k.2 *
              (C * ((((k.2 : ℕ) : ℝ) + 1) ^ (1 + ε) / ((ρ : ℝ) + 1)) ^ P) := by
  obtain ⟨C, hC, h⟩ := exists_norm_filtered_sub_graphBall_le.{uV, uX, uk} hp hδ R vR b₀ Kg kg hf hf0
    hq hε hP
  refine ⟨C, hC, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ hΦ hΦh N Ψ J hJ hJ1 hΨh hΨ χ χ' hχ t k D hD
  have hn : ‖(weighted Ψ fun r ↦ χ' r t).term k‖ ≤ J * derivBound f Cσ σ k.2 :=
    norm_weighted_le (hΨ k) (hχ.abs_deriv_le _ _)
  have h0 (h0 : χ' k.2 t = 0) : D = 0 := by
    have h1 : (weighted Ψ fun r ↦ χ' r t).term k = (0 : ℂ) • Ψ.term k := by
      change (χ' k.2 t : ℂ) • _ = _
      rw [h0, Complex.ofReal_zero]
    rw [h1, spectralFlowGenerator_smul, filterIntegral_smul, zero_smul, zero_smul] at hD
    simpa using hD
  refine ⟨h0, ?_⟩
  by_cases hk : χ' k.2 t = 0
  · have h1 := (norm_nonneg _).trans hn
    rw [h0 hk]
    simp only [norm_zero, sub_zero, regionExpectation_zero]
    exact ⟨by positivity, fun ρ ↦ by positivity⟩
  have hle (j : V × Fin N) : ‖(weighted Ψ fun r ↦ χ r t).term j‖ ≤
      if (j.2 : ℕ) ≤ 2 * k.2 + 1 then f j.2 else 0 := by
    split_ifs with hj
    · refine (norm_weighted_le (hΨ j) (hχ.abs_le _ _)).trans ?_
      rw [one_mul]
      exact mul_le_of_le_one_left (hf0 _) hJ1
    · have h3 : χ j.2 t = 0 := by
        by_contra h3
        exact hj (hχ.radius_le le_rfl hk (Or.inl h3))
      change ‖(χ j.2 t : ℂ) • _‖ ≤ 0
      rw [h3, Complex.ofReal_zero, zero_smul, norm_zero]
  obtain ⟨h1, h2⟩ := h G Φ hΦ hΦh N (weighted Ψ fun r ↦ χ r t) k.2
    (isHermitian_weighted hΨh _) hle k.1 _ ((weighted Ψ fun r ↦ χ' r t).mem k) D hD
  exact ⟨h1.trans (by gcongr), fun ρ ↦ (h2 ρ).trans (by gcongr)⟩

/-- **The generator about one site.** If only the radii up to `R'` occur in the derivative of the
path, the generator about `u` is localized on `B_ρ(u)` up to `J` times the minimum of
`C (ρ + 1)^{-ν}` and `(R' + 1)^{(1+ε) μ} C (ρ + 1)^{-μ}`. -/
private theorem exists_norm_generator_site_sub_le {p : ℕ} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ)
    (R vR : ℕ) (b₀ Kg : ℝ) (kg : ℕ) {f : ℕ → ℝ} {q : ℝ} (hf : HasPowerDecay f q)
    (hf0 : ∀ r, 0 ≤ f r) (hq : (kg : ℝ) + 1 + 1 < q) {ε ν μ Cσ σ : ℝ} (hε : 0 < ε)
    (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hCσ : 0 < Cσ) (hσ : σ + (1 + ε) * ν + 1 < q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), IsUniformlyLocal G Φ R vR b₀ Kg kg →
        (∀ i, (Φ.term i).IsHermitian) →
        ∀ (N : ℕ) (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))) (J : ℝ),
        0 ≤ J → J ≤ 1 → (∀ k, (Ψ.term k).IsHermitian) → (∀ k, ‖Ψ.term k‖ ≤ J * f k.2) →
        ∀ χ χ' : ℕ → ℝ → ℝ, IsRamp χ χ' Cσ σ → ∀ (t : ℝ) (R' : ℕ), (∀ r, χ' r t ≠ 0 → r ≤ R') →
        ∀ u : V, ∀ D, D = spectralFlowGenerator p δ
            (Φ.append (weighted Ψ fun r ↦ χ r t)).hamiltonian
            (weightedSite Ψ (fun r ↦ χ' r t) u) →
          ‖D‖ ≤ J * C ∧ ∀ ρ : ℕ, ‖D - regionExpectation (graphBall G u ρ) D‖ ≤
            J * min (C / ((ρ : ℝ) + 1) ^ ν)
              (((R' : ℝ) + 1) ^ ((1 + ε) * μ) * (C / ((ρ : ℝ) + 1) ^ μ)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_filtered_term_sub_le.{uV, uX, uk} hp hδ R vR b₀ Kg kg hf hf0
    hq hε hν Cσ σ
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_filtered_term_sub_le.{uV, uX, uk} hp hδ R vR b₀ Kg kg hf hf0
    hq hε hμ Cσ σ
  obtain ⟨S, hS, hs⟩ := exists_sum_derivBound_le hf hf0 hCσ hσ
  have hn0 := derivBound_nonneg (σ := σ) hf0 hCσ
  have hs' (N : ℕ) : ∑ r ∈ Finset.range N, derivBound f Cσ σ r ≤ S :=
    (Finset.sum_le_sum fun r _ ↦ le_mul_of_one_le_right (hn0 r)
      (Real.one_le_rpow (by simp) (by positivity))).trans (hs N)
  refine ⟨S * (C₁ + C₂) + 1, by positivity, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ hΦ hΦh N Ψ J hJ hJ1 hΨh hΨ χ χ' hχ t R' hR u D hD
  have hH : (Φ.append (weighted Ψ fun r ↦ χ r t)).hamiltonian.IsHermitian :=
    Interaction.isHermitian_hamiltonian
      (Interaction.forall_append_term hΦh (isHermitian_weighted hΨh _))
  rw [weightedSite, spectralFlowGenerator_sum hp hδ hH] at hD
  have h₁ (r : Fin N) := h₁ G Φ hΦ hΦh N Ψ J hJ hJ1 hΨh hΨ χ χ' hχ t (u, r) _ (Or.inl rfl)
  have h₂ (r : Fin N) := h₂ G Φ hΦ hΦh N Ψ J hJ hJ1 hΨh hΨ χ χ' hχ t (u, r) _ (Or.inl rfl)
  -- a sum over the radii
  have hsum {a : Fin N → ℝ} {w : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
      (ha : ∀ r : Fin N, a r ≤ J * (w r * c)) (hw : ∑ r ∈ Finset.range N, w r ≤ S) :
      ∑ r, a r ≤ J * (S * c) := by
    refine (Finset.sum_le_sum fun r _ ↦ ha r).trans ?_
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ J * (w r * c)), ← Finset.mul_sum, ← Finset.sum_mul]
    gcongr
  subst hD
  constructor
  · refine (norm_sum_le _ _).trans ((hsum (w := derivBound f Cσ σ) hC₁.le (fun r ↦
      (h₁ r).2.1.trans_eq (by ring)) (hs' N)).trans ?_)
    gcongr
    linarith [mul_nonneg hS hC₂.le]
  · intro ρ
    refine (norm_sum_sub_regionExpectation_le _ _ _).trans ?_
    rw [mul_min_of_nonneg _ _ hJ]
    refine le_min ?_ ?_
    · refine (hsum (w := fun r ↦ derivBound f Cσ σ r * ((r : ℝ) + 1) ^ ((1 + ε) * ν))
        (c := C₁ / ((ρ : ℝ) + 1) ^ ν) (by positivity) (fun r ↦ ((h₁ r).2.2 ρ).trans_eq ?_)
        (hs N)).trans ?_
      · rw [rpow_div_rpow_eq]; ring
      · rw [← mul_div_assoc]
        gcongr
        linarith [mul_nonneg hS hC₂.le]
    · refine (hsum (w := derivBound f Cσ σ)
        (c := ((R' : ℝ) + 1) ^ ((1 + ε) * μ) * (C₂ / ((ρ : ℝ) + 1) ^ μ)) (by positivity)
        (fun r ↦ ?_) (hs' N)).trans ?_
      · by_cases hr : χ' r t = 0
        · have := hn0 r
          rw [(h₂ r).1 hr, regionExpectation_zero, sub_zero, norm_zero]
          positivity
        · refine ((h₂ r).2.2 ρ).trans ?_
          have := hn0 r
          rw [rpow_div_rpow_eq, mul_assoc J]
          gcongr J * (_ * ?_)
          calc _ = ((r : ℝ) + 1) ^ ((1 + ε) * μ) * (C₂ / ((ρ : ℝ) + 1) ^ μ) := by ring
            _ ≤ _ := by gcongr; exact hR r hr
      · rw [mul_left_comm S, ← mul_div_assoc]
        gcongr
        linarith [mul_nonneg hS hC₁.le]

/-! ### The flow -/

private theorem dyadicWeight_le_mul {h h' : ℕ → ℝ} {c : ℝ} (hle : ∀ r, h r ≤ c * h' r) (r : ℕ) :
    dyadicWeight h r ≤ c * dyadicWeight h' r := by
  unfold dyadicWeight
  split_ifs
  · linarith [hle (r / 2)]
  · simp

private theorem hasPowerDecay_div_rpow (C p : ℝ) :
    HasPowerDecay (fun r : ℕ ↦ C / ((r : ℝ) + 1) ^ p) p :=
  ⟨|C|, fun r ↦ by rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((r : ℝ) + 1) ^ p)]⟩

/-- **Locality of the flow up to the radius `R'`.** If only the radii up to `R'` occur in the
derivative of the path, the flow at the time `1` moves an operator on `S` into the neighbourhood of
radius `l` of `S` up to `‖A‖ |S| C (R' + 1)^{(1+ε)(Q+2kg+4)} / (l + 1)^Q`, for every given `Q`. -/
private theorem exists_norm_orderedFlow_one_sub_le {p : ℕ} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ)
    (R vR : ℕ) (b₀ Kg : ℝ) (kg : ℕ) {f : ℕ → ℝ} {q : ℝ} (hf : HasPowerDecay f q)
    (hf0 : ∀ r, 0 ≤ f r) {ε ν Q Cσ σ : ℝ} (hε : 0 < ε)
    (hν : (kg : ℝ) + 1 < ν) (hQ : 0 ≤ Q) (hσ0 : 0 < σ) (hCσ : 0 < Cσ)
    (hσ : σ + (1 + ε) * ν + 1 < q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), IsUniformlyLocal G Φ R vR b₀ Kg kg →
        (∀ i, (Φ.term i).IsHermitian) →
        ∀ (N : ℕ) (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))) (J : ℝ),
        0 ≤ J → J ≤ 1 → (∀ k, (Ψ.term k).IsHermitian) → (∀ k, ‖Ψ.term k‖ ≤ J * f k.2) →
        ∀ χ χ' : ℕ → ℝ → ℝ, IsRamp χ χ' Cσ σ → ∀ R' : ℕ,
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r, χ' r t ≠ 0 → r ≤ R') →
        ∀ U : ℝ → Matrix (Config X) (Config X) ℂ, U 0 = 1 →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt U (Complex.I •
          (spectralFlowGenerator p δ (Φ.append (weighted Ψ fun r ↦ χ r t)).hamiltonian
            (∑ u, weightedSite Ψ (fun r ↦ χ' r t) u) * U t)) (Set.Icc 0 1) t) →
        ∀ (S : Finset V), ∀ A ∈ supportedOperators X S, ∀ l : ℕ,
          ‖(U 1)ᴴ * A * U 1 - regionExpectation (graphNeighborhood G S l) ((U 1)ᴴ * A * U 1)‖ ≤
            ‖A‖ * S.card *
              (C * (((R' : ℝ) + 1) ^ ((1 + ε) * (Q + 2 * kg + 4)) / ((l : ℝ) + 1) ^ Q)) := by
  have hkg : (0 : ℝ) ≤ kg := Nat.cast_nonneg _
  have hν0 : 0 < ν := by linarith
  set μ := 2 * (Q + 2 * kg + 4) with hμ
  have hμ0 : 0 ≤ μ := by positivity
  obtain ⟨C₁, hC₁, hD⟩ := exists_norm_generator_site_sub_le.{uV, uX, uk} hp hδ R vR b₀ Kg kg hf hf0
    (by nlinarith) hε hν0.le hμ0 hCσ hσ
  have h1p (ν : ℝ) (r : ℕ) : 0 ≤ C₁ / ((r : ℝ) + 1) ^ ν := by positivity
  obtain ⟨B₁, hB₁, hs₁⟩ := (hasPowerDecay_div_rpow C₁ ν).exists_sum_dyadicWeight_le (h1p ν)
    (k := 0) (by push_cast; linarith)
  simp only [pow_zero, one_mul, CharP.cast_eq_zero, sub_zero] at hs₁
  obtain ⟨B₂, hB₂, hs₂⟩ := (hasPowerDecay_div_rpow C₁ μ).exists_sum_dyadicWeight_le (h1p μ)
    (k := kg + 1) (by push_cast; linarith)
  obtain ⟨η, P, C₃, hη, hP, hC₃, hcut⟩ := Real.exists_cutoff_rpow hQ
  obtain ⟨C₂, hC₂, hprop⟩ := exists_norm_propagator_sub_le_of_radius.{uV, uX, uV} Kg kg hν hη hP hB₁
  refine ⟨C₂ * (C₃ + √(|Kg| * B₂)), by positivity, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ hΦ hΦh N Ψ J hJ hJ1 hΨh hΨ χ χ' hχ R' hR U hU0 hU S A hA l
  have hH (t : ℝ) : (Φ.append (weighted Ψ fun r ↦ χ r t)).hamiltonian.IsHermitian :=
    Interaction.isHermitian_hamiltonian
      (Interaction.forall_append_term hΦh (isHermitian_weighted hΨh _))
  set a : ℝ := ((R' : ℝ) + 1) ^ ((1 + ε) * μ) with ha
  have ha1 : 1 ≤ a := Real.one_le_rpow (by simp) (by positivity)
  set h : ℕ → ℝ := fun r ↦ min (C₁ / ((r : ℝ) + 1) ^ ν) (a * (C₁ / ((r : ℝ) + 1) ^ μ)) with hh
  have hh0 (r : ℕ) : 0 ≤ h r := le_min (h1p ν r) (mul_nonneg (by positivity) (h1p μ r))
  have hha : Antitone h := fun r r' hr ↦ by
    simp only [hh]
    gcongr
  have hh00 : h 0 = C₁ := by simp [hh, le_mul_of_one_le_left hC₁.le ha1]
  -- the generator as an interaction on balls
  let D (t : ℝ) (u : V) := spectralFlowGenerator p δ
    (Φ.append (weighted Ψ fun r ↦ χ r t)).hamiltonian (weightedSite Ψ (fun r ↦ χ' r t) u)
  have hDb (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) (u : V) : ‖D t u‖ ≤ J * h 0 ∧
      ∀ r : ℕ, ‖D t u - regionExpectation (graphBall G u r) (D t u)‖ ≤ J * h r := by
    rw [hh00]
    exact hD G Φ hΦ hΦh N Ψ J hJ hJ1 hΨh hΨ χ χ' hχ t R' (hR t ht) u _ rfl
  let Ω (t : ℝ) : Interaction X
      (fun k : V × Fin (2 * Fintype.card V + 1) ↦ graphBall G k.1 (k.2 : ℕ)) :=
    ⟨fun k ↦ dyadicShell G k.1 (D t k.1) k.2, fun k ↦ dyadicShell_mem_supportedOperators _ _ _ _⟩
  have hhp : HasPowerDecay h ν := (hasPowerDecay_div_rpow C₁ ν).mono fun r ↦ by
    rw [abs_of_nonneg (hh0 r), abs_of_nonneg (h1p ν r)]
    exact min_le_left _ _
  have hΩH (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) : (Ω t).hamiltonian =
      spectralFlowGenerator p δ (Φ.append (weighted Ψ fun r ↦ χ r t)).hamiltonian
        (∑ u, weightedSite Ψ (fun r ↦ χ' r t) u) := by
    rw [spectralFlowGenerator_sum hp hδ (hH t), LocalInteraction.hamiltonian,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← sum_dyadicShell_eq_self (A := spectralFlowGenerator p δ _ _)
      ((hhp.const_mul J).tendsto_zero hν0) (hDb t ht u).2]
    exact Fin.sum_univ_eq_sum_range (fun r ↦ dyadicShell G u (D t u) r) _
  obtain ⟨R, hR1, hR2⟩ := hcut l
  have hx : (1 : ℝ) ≤ (R : ℝ) + 1 := by simp
  have hx0 : (0 : ℝ) < (R : ℝ) + 1 := by positivity
  set θ := |Kg| * (a * (B₂ / ((R : ℝ) + 1) ^ (μ - (kg + 1 : ℕ)))) with hθ
  have htail (y : V) : ∑ k : V × Fin (2 * Fintype.card V + 1) with
      y ∈ graphBall G k.1 (k.2 : ℕ) ∧ ¬ (k.2 : ℕ) ≤ R, dyadicWeight h k.2 ≤ θ := by
    simpa only [not_le] using sum_graphBall_tail_le hΦ.card_sphere_le (dyadicWeight_nonneg hh0)
      (φ := fun R ↦ a * (B₂ / ((R : ℝ) + 1) ^ (μ - (kg + 1 : ℕ)))) (fun R N ↦ by
        refine (Finset.sum_le_sum fun r _ ↦ (mul_le_mul_of_nonneg_left (dyadicWeight_le_mul (c := a)
          (fun r ↦ min_le_right _ _) r) (by positivity)).trans_eq (mul_left_comm _ _ _)).trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hs₂ R N) (by positivity)) R (fun k ↦ le_rfl) y
  have hmain := hprop G hΦ.card_sphere_le Ω (fun k ↦ dyadicWeight h k.2) Prod.fst
    (fun k ↦ (k.2 : ℕ)) (fun k ↦ subset_rfl)
    (fun t _ k ↦ isHermitian_dyadicShell _ _ (isHermitian_spectralFlowGenerator p δ (hH t)
      (isHermitian_weightedSite hΨh _ k.1)) _)
    (fun k ↦ (continuous_dyadicShell _ _ _).comp_continuousOn (continuousOn_spectralFlowGenerator hp
      hδ (fun t _ ↦ hH t) (fun t _ ↦ (hasDerivAt_path Φ hχ t).continuousAt.continuousWithinAt)
      (continuous_weightedSite hχ.continuous_deriv k.1).continuousOn))
    (fun t ht k ↦ (norm_dyadicShell_le hJ hh0 hha (hDb t ht k.1).1 (hDb t ht k.1).2 _).trans
      (mul_le_of_le_one_left (dyadicWeight_nonneg hh0 _) hJ1))
    (fun u R' ↦ by
      rw [sum_center_le (dyadicWeight h) u R']
      exact (Finset.sum_le_sum fun r _ ↦ (dyadicWeight_le_mul (c := 1)
        (fun r ↦ (min_le_left _ _).trans_eq (one_mul _).symm) r).trans_eq (one_mul _)).trans
        (hs₁ R' _))
    U hU0 (fun t ht ↦ by rw [hΩH t ht]; exact hU t ht) R θ (by positivity) htail S A hA l 1
    ⟨zero_le_one, le_rfl⟩
  refine hmain.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  set a' : ℝ := ((R' : ℝ) + 1) ^ ((1 + ε) * (Q + 2 * kg + 4)) with ha'
  have ha'1 : 1 ≤ a' := Real.one_le_rpow (by simp) (by positivity)
  have haa : a = a' ^ 2 := by
    rw [ha, ha', ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hμ]
    push_cast
    ring_nf
  -- the terms of large radius
  have h4 : ((R : ℝ) + 1) ^ (kg + 3) * √θ ≤ √(|Kg| * B₂) * (a' * (1 / ((l : ℝ) + 1) ^ Q)) := by
    have h5 : θ = |Kg| * B₂ * (a' * (((R : ℝ) + 1) ^ (kg + 3) *
        ((R : ℝ) + 1) ^ (Q + (kg : ℝ) / 2 + 1 / 2))⁻¹) ^ 2 := by
      rw [hθ, haa, mul_pow, inv_pow, mul_pow, ← Real.rpow_natCast (_ ^ (Q + _ + _)),
        ← Real.rpow_mul hx0.le, ← pow_mul, ← Real.rpow_natCast _ ((kg + 3) * 2),
        ← Real.rpow_add hx0, div_eq_mul_inv, show μ - (kg + 1 : ℕ) = (((kg + 3) * 2 : ℕ) : ℝ) +
          (Q + (kg : ℝ) / 2 + 1 / 2) * (2 : ℕ) by rw [hμ]; push_cast; ring]
      ring
    rw [h5, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    calc _ = √(|Kg| * B₂) * (a' * (1 / ((R : ℝ) + 1) ^ (Q + (kg : ℝ) / 2 + 1 / 2))) := by
          field_simp
      _ ≤ _ := by
          gcongr √_ * (a' * ?_)
          refine le_trans ?_ hR2
          gcongr
          linarith
  calc _ ≤ C₂ * (a' * (C₃ / ((l : ℝ) + 1) ^ Q) +
        √(|Kg| * B₂) * (a' * (1 / ((l : ℝ) + 1) ^ Q))) := by
        gcongr
        exact hR1.trans (le_mul_of_one_le_left (by positivity) ha'1)
    _ = _ := by ring

private theorem weightedSite_mul_const {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {G : SimpleGraph V} {N : ℕ}
    (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))) (c : ℕ → ℝ) (s : ℝ)
    (u : V) : weightedSite Ψ (fun r ↦ c r * s) u = (s : ℂ) • weightedSite Ψ c u := by
  rw [weightedSite, weightedSite, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change ((c r * s : ℝ) : ℂ) • _ = (s : ℂ) • (c r : ℂ) • _
  rw [smul_smul, Complex.ofReal_mul, mul_comm]

/-- **Conjugation of a filtered term of radius `r` by a flow with radii up to `2 r + 1`.** -/
private theorem exists_norm_conj_term_sub_le (Kg : ℝ) (kg : ℕ) {ε ν C₁ : ℝ} (hε : 0 < ε)
    (hν : (kg : ℝ) + 1 < ν) (hC₁ : 0 < C₁) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ C₂ : ℝ, 0 < C₂ → ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] (G : SimpleGraph V),
        (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
          Kg * ((d : ℝ) + 1) ^ kg) →
        ∀ U ∈ unitaryGroup (Config X) ℂ, ∀ r : ℕ,
        (∀ (S : Finset V), ∀ A ∈ supportedOperators X S, ∀ l : ℕ,
          ‖Uᴴ * A * U - regionExpectation (graphNeighborhood G S l) (Uᴴ * A * U)‖ ≤ ‖A‖ * S.card *
            (C₂ * ((((2 * r + 1 : ℕ) : ℝ) + 1) ^ ((1 + ε) * (Q + 2 * kg + 4)) /
              ((l : ℝ) + 1) ^ Q))) →
        ∀ (u : V) (B : Matrix (Config X) (Config X) ℂ) (K : ℝ), 0 ≤ K → ‖B‖ ≤ K * C₁ →
        (∀ ρ : ℕ, ‖B - regionExpectation (graphBall G u ρ) B‖ ≤
          K * (C₁ * (((r : ℝ) + 1) ^ (1 + ε) / ((ρ : ℝ) + 1)) ^ ν)) →
        ∀ ρ : ℕ, ‖Uᴴ * B * U - regionExpectation (graphBall G u ρ) (Uᴴ * B * U)‖ ≤
          K * (C * (((r : ℝ) + 1) ^ (1 + 2 * ε) / ((ρ : ℝ) + 1)) ^ ν) := by
  have hkg : (0 : ℝ) ≤ kg := Nat.cast_nonneg _
  have hν0 : 0 < ν := by linarith
  set Q : ℝ := max ν ((1 + ε) * (ν + 2 * kg + 4) / ε)
  have hνQ : ν ≤ Q := le_max_left _ _
  have hQ0 : 0 ≤ Q := hν0.le.trans hνQ
  have hQε : (1 + ε) * (ν + 2 * kg + 4) ≤ ε * Q := by
    rw [← div_le_iff₀' hε]; exact le_max_right _ _
  refine ⟨Q, hQ0, fun C₂ hC₂ ↦ ?_⟩
  obtain ⟨B₁, hB₁, hs⟩ := (hasPowerDecay_div_rpow 1 ν).exists_sum_dyadicWeight_le
    (fun r ↦ by positivity) (k := kg + 1) (by push_cast; linarith)
  set E := (1 + ε) * (Q + 2 * kg + 4) with hE
  set C₃ := |Kg| * (C₁ * B₁) * (C₂ * 2 ^ E * 2 ^ Q) with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  refine ⟨2 * C₁ + 2 * (C₃ + C₁ * 4 ^ ν), by positivity, ?_⟩
  intro V _ _ X _ _ G hG U hU r hUloc u B K hK hB hloc ρ
  have ha : (1 : ℝ) ≤ (r : ℝ) + 1 := by simp
  have ha0 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hb0 : (0 : ℝ) < (ρ : ℝ) + 1 := by positivity
  set y := (((r : ℝ) + 1) ^ (1 + 2 * ε) / ((ρ : ℝ) + 1)) ^ ν with hy
  have hy0 : 0 < y := by positivity
  rcases Real.one_le_or_rpow_div_rpow_le (B := (1 + ε) * ν + E) (ε := 2 * ε) ha hb0 hν0.le hνQ
    (by rw [hE]; nlinarith) with h1 | h1
  · have h2 : ‖Uᴴ * B * U‖ ≤ K * C₁ := by
      rwa [MatrixEvolution.norm_conjTranspose_mul_mul_eq hU hU]
    refine (norm_sub_le _ _).trans
      ((add_le_add h2 ((norm_regionExpectation_le _).trans h2)).trans ?_)
    calc _ = K * (2 * C₁ * 1) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  set c := C₁ * ((r : ℝ) + 1) ^ ((1 + ε) * ν) with hc
  have hc0 : 0 < c := by positivity
  set h : ℕ → ℝ := fun ρ ↦ C₁ * (((r : ℝ) + 1) ^ (1 + ε) / ((ρ : ℝ) + 1)) ^ ν with hh
  have hhc (ρ : ℕ) : h ρ = c * (1 / ((ρ : ℝ) + 1) ^ ν) := by
    simp only [hh, rpow_div_rpow_eq, hc]; ring
  have h2 := norm_conj_sub_regionExpectation_graphBall_le hG hU (u := u) (A := B) (K := K) (h := h)
    (M := c * B₁) (fun l ↦ by positivity) hUloc hK (fun ρ ↦ by positivity)
    (fun ρ ρ' hρ ↦ by simp only [hhc]; gcongr)
    (hB.trans (mul_le_mul_of_nonneg_left (by
      simpa [hhc, hc] using le_mul_of_one_le_right hC₁.le (Real.one_le_rpow ha
        (by positivity : 0 ≤ (1 + ε) * ν))) hK)) hloc
    (fun N ↦ by
      refine (Finset.sum_le_sum fun r _ ↦ (mul_le_mul_of_nonneg_left (dyadicWeight_le_mul (c := c)
        (fun r ↦ (hhc r).le) r) (by positivity)).trans_eq (mul_left_comm _ _ _)).trans ?_
      rw [← Finset.mul_sum, Finset.range_eq_Ico]
      exact mul_le_mul_of_nonneg_left ((hs 0 N).trans_eq (by simp)) hc0.le) ρ
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ hK)
  have h3 : 1 / (((ρ / 2 : ℕ) : ℝ) + 1) ^ Q ≤ 2 ^ Q / ((ρ : ℝ) + 1) ^ Q := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      ← Real.mul_rpow zero_le_two (by positivity)]
    gcongr
    exact_mod_cast (by omega : ρ + 1 ≤ 2 * (ρ / 2 + 1))
  have h4 : 1 / (((ρ / 4 : ℕ) : ℝ) + 1) ^ ν ≤ 4 ^ ν / ((ρ : ℝ) + 1) ^ ν := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      ← Real.mul_rpow (by norm_num) (by positivity)]
    gcongr
    exact_mod_cast (by omega : ρ + 1 ≤ 4 * (ρ / 4 + 1))
  have h5 : (((2 * r + 1 : ℕ) : ℝ) + 1) ^ E = 2 ^ E * ((r : ℝ) + 1) ^ E := by
    rw [← Real.mul_rpow zero_le_two ha0.le]; push_cast; ring_nf
  have h6 : |Kg| * (c * B₁) * (C₂ * ((((2 * r + 1 : ℕ) : ℝ) + 1) ^ E /
      (((ρ / 2 : ℕ) : ℝ) + 1) ^ Q)) ≤ C₃ * y := by
    calc _ = |Kg| * (c * B₁) * (C₂ * (2 ^ E * ((r : ℝ) + 1) ^ E)) *
          (1 / (((ρ / 2 : ℕ) : ℝ) + 1) ^ Q) := by rw [h5]; ring
      _ ≤ |Kg| * (c * B₁) * (C₂ * (2 ^ E * ((r : ℝ) + 1) ^ E)) *
          (2 ^ Q / ((ρ : ℝ) + 1) ^ Q) := by gcongr
      _ = C₃ * (((r : ℝ) + 1) ^ ((1 + ε) * ν + E) / ((ρ : ℝ) + 1) ^ Q) := by
          rw [Real.rpow_add ha0, hC₃, hc]; ring
      _ ≤ _ := by gcongr
  have h7 : h (ρ / 4) ≤ C₁ * 4 ^ ν * y := by
    rw [hhc]
    calc _ ≤ c * (4 ^ ν / ((ρ : ℝ) + 1) ^ ν) := by gcongr
      _ = C₁ * 4 ^ ν * (((r : ℝ) + 1) ^ ((1 + ε) * ν) / ((ρ : ℝ) + 1) ^ ν) := by rw [hc]; ring
      _ ≤ _ := by
          rw [hy, rpow_div_rpow_eq]
          gcongr
          linarith
  linarith [mul_pos hC₁ hy0]

/-! ### The transformation -/

/-- **The quasi-local transformation along an ordered path.** Let the terms of a perturbation on
the balls `B_r(u)` have norm at most `J f r`, where `J ≤ 1` and `f` decays with an exponent
`q > kg + 2`, and let `ν < q - 1`. There are continuous functions `χ_r` with `χ_r(0) = 0`
and `χ_r(1) = 1`, which do not depend on the system, with the following property. If the path
`H(s) = H₀ + ∑_{u,r} χ_r(s) V_{u,r}` has a continuous family of spectral patches `P(s)`,
`0 ≤ s ≤ s₀`, with separation `δ`, there is a unitary `U` with `P(s₀) = U P(0) Uᴴ` that transforms
`H(s₀)` into `H₀ + ∑_u Y u`. The Hermitian operator `Y u` commutes with `P(0)`, has norm at most
`J C`, and is localized on the balls `B_r(u)` up to `J C (r + 1)^{-ν}`. A matrix that commutes with
`H₀` and with every `V_{u,r}` commutes with every `Y u`.

The path of Michalakis and Zwolak, arXiv:1109.1588, Section `sec:perturbation`, is `H₀ + s V`. For
that path `exists_quasilocal_transformation` has `ν < q - (2 kg + 3)`. -/
theorem exists_ordered_quasilocal_transformation {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ) (b₀ Kg : ℝ)
    (kg : ℕ) {f : ℕ → ℝ} {q ν : ℝ} (hf : HasPowerDecay f q) (hf0 : ∀ r, 0 ≤ f r)
    (hq : (kg : ℝ) + 1 + 1 < q) (hν : ν < q - 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ χ : ℕ → ℝ → ℝ, (∀ r, Continuous (χ r)) ∧ (∀ r, χ r 0 = 0 ∧ χ r 1 = 1) ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), IsUniformlyLocal G Φ R vR b₀ Kg kg →
        (∀ i, (Φ.term i).IsHermitian) →
        ∀ (N : ℕ) (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))) (J : ℝ),
        0 ≤ J → J ≤ 1 → (∀ k, (Ψ.term k).IsHermitian) → (∀ k, ‖Ψ.term k‖ ≤ J * f k.2) →
        ∀ s₀ ∈ Set.Icc (0 : ℝ) 1, ∀ P : ℝ → Matrix (Config X) (Config X) ℂ,
        ContinuousOn P (Set.Icc 0 s₀) →
        (∀ s ∈ Set.Icc (0 : ℝ) s₀,
          IsSpectralPatch (Φ.hamiltonian + ∑ k, (χ k.2 s : ℂ) • Ψ.term k) (P s) δ) →
        ∃ U ∈ unitaryGroup (Config X) ℂ, ∃ Y : V → Matrix (Config X) (Config X) ℂ,
          P s₀ = U * P 0 * Uᴴ ∧
          Uᴴ * (Φ.hamiltonian + ∑ k, (χ k.2 s₀ : ℂ) • Ψ.term k) * U = Φ.hamiltonian + ∑ u, Y u ∧
          (∀ M : Matrix (Config X) (Config X) ℂ, Commute M Φ.hamiltonian →
            (∀ k, Commute M (Ψ.term k)) → ∀ u, Commute M (Y u)) ∧
          ∀ u, (Y u).IsHermitian ∧ Commute (Y u) (P 0) ∧ ‖Y u‖ ≤ J * C ∧
            ∀ r : ℕ, ‖Y u - regionExpectation (graphBall G u r) (Y u)‖ ≤
              J * (C / ((r : ℝ) + 1) ^ ν) := by
  have hkg : (0 : ℝ) ≤ kg := Nat.cast_nonneg _
  -- the exponents
  obtain ⟨ν', hν1, hνq⟩ : ∃ ν', max ν ((kg : ℝ) + 1) < ν' ∧ ν' < q - 1 :=
    exists_between (max_lt hν (by linarith))
  obtain ⟨hνν', hν'⟩ := max_lt_iff.mp hν1
  have hν'0 : 0 < ν' := by linarith
  set σ := (q - 1 - ν') / 3 with hσ
  have hσ0 : 0 < σ := by rw [hσ]; linarith
  set ε := σ / (2 * ν') with hε
  have hε0 : 0 < ε := by positivity
  have hεν : 2 * ε * ν' = σ := by rw [hε]; field_simp
  have hq' : σ + (1 + 2 * ε) * ν' + 1 < q := by linarith
  have hq'' : σ + (1 + ε) * ν' + 1 < q := by nlinarith
  obtain ⟨Cσ, χ, χ', hCσ, hχ, hχ01⟩ := exists_isRamp hσ0
  have hp : 1 ≤ 1 := le_rfl
  obtain ⟨C₁, hC₁, hF⟩ := exists_norm_filtered_term_sub_le.{uV, uX, uk} hp hδ R vR b₀ Kg kg hf hf0
    hq hε0 hν'0.le Cσ σ
  obtain ⟨Q, hQ, hconj⟩ :=
    exists_norm_conj_term_sub_le.{uV, uX} Kg kg hε0 (by linarith : _ < ν') hC₁
  obtain ⟨C₂, hC₂, hflow⟩ := exists_norm_orderedFlow_one_sub_le.{uV, uX, uk} hp hδ R vR b₀ Kg kg hf
    hf0 hε0 hν' hQ hσ0 hCσ hq''
  obtain ⟨C₃, hC₃, hconj⟩ := hconj C₂ hC₂
  obtain ⟨S, hS, hs⟩ := exists_sum_derivBound_le hf hf0 hCσ hq'
  have hn0 := derivBound_nonneg (σ := σ) hf0 hCσ
  refine ⟨S * (C₁ + C₃), by positivity, χ, hχ.continuous, hχ01, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ hΦ hΦh N Ψ J hJ hJ1 hΨh hΨ s₀ hs₀ P hPc hP
  -- the path up to the time `s₀`
  have hη := hχ.comp_mul hs₀
  set η : ℕ → ℝ → ℝ := fun r s ↦ χ r (s * s₀) with hηdef
  set η' : ℕ → ℝ → ℝ := fun r s ↦ χ' r (s * s₀) * s₀
  let H (s : ℝ) := (Φ.append (weighted Ψ fun r ↦ η r s)).hamiltonian
  have hHs (s : ℝ) : H s = Φ.hamiltonian + ∑ k, (χ k.2 (s * s₀) : ℂ) • Ψ.term k :=
    Interaction.hamiltonian_append _ _
  have hHh (s : ℝ) : (H s).IsHermitian := Interaction.isHermitian_hamiltonian
    (Interaction.forall_append_term hΦh (isHermitian_weighted hΨh _))
  have hd (s : ℝ) := hasDerivAt_path (Ψ := Ψ) Φ hη s
  have hHc : Continuous H := continuous_iff_continuousAt.mpr fun s ↦ (hd s).continuousAt
  have hKc (u : V) := continuous_weightedSite (Ψ := Ψ) hη.continuous_deriv u
  have hmem (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) : s * s₀ ∈ Set.Icc (0 : ℝ) s₀ :=
    ⟨mul_nonneg hs.1 hs₀.1, mul_le_of_le_one_left hs₀.1 hs.2⟩
  have hP' (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) : IsSpectralPatch (H s) (P (s * s₀)) δ := by
    rw [hHs]; exact hP _ (hmem s hs)
  obtain ⟨U, hU0, hUu, hU, hPU⟩ := exists_spectralFlow hp hδ (fun s _ ↦ hHh s)
    (fun s _ ↦ (hd s).hasDerivWithinAt) (continuous_finsetSum _ fun u _ ↦ hKc u).continuousOn hP'
    (hPc.comp (by fun_prop) hmem)
  have hUc : ContinuousOn U (Set.Icc 0 1) := fun s hs ↦ (hU s hs).continuousWithinAt
  obtain ⟨htrans, hcomm⟩ := conj_spectralFlow_eq_add_sum hp hδ
    (K := fun u s ↦ weightedSite Ψ (fun r ↦ η' r s) u) (fun s _ ↦ hHh s)
    (fun s _ ↦ (hd s).hasDerivWithinAt) (fun u ↦ (hKc u).continuousOn) hP' hU0 hUu hU hPU
  -- the flow up to the time `s`
  have hUloc (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) (hr : η' r s ≠ 0) (S : Finset V)
      (A) (hA : A ∈ supportedOperators X S) (l : ℕ) :
      ‖(U s)ᴴ * A * U s - regionExpectation (graphNeighborhood G S l) ((U s)ᴴ * A * U s)‖ ≤
        ‖A‖ * S.card * (C₂ * ((((2 * r + 1 : ℕ) : ℝ) + 1) ^ ((1 + ε) * (Q + 2 * kg + 4)) /
          ((l : ℝ) + 1) ^ Q)) := by
    have hts (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) : t * s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg ht.1 hs.1, (mul_le_of_le_one_left hs.1 ht.2).trans hs.2⟩
    have h := hflow G Φ hΦ hΦh N Ψ J hJ hJ1 hΨh hΨ _ _ (hη.comp_mul hs) (2 * r + 1)
      (fun t ht ρ hρ ↦ hη.radius_le (mul_le_of_le_one_left hs.1 ht.2) hr
        (Or.inr (left_ne_zero_of_mul hρ)))
      (fun t ↦ U (t * s)) (by simpa using hU0) (fun t ht ↦ ?_) S A hA l
    · simpa using h
    · have h1 := (hU _ (hts t ht)).scomp t
        ((hasDerivAt_mul_const s).hasDerivWithinAt (s := Set.Icc 0 1)) (fun t ht ↦ hts t ht)
      refine h1.congr_deriv ?_
      simp only [weightedSite_mul_const, ← Finset.smul_sum, spectralFlowGenerator_smul,
        Matrix.smul_mul]
      rw [smul_comm Complex.I, Complex.coe_smul]
  -- the terms of the transformed perturbation
  let Z (s : ℝ) (u : V) (r : Fin N) :=
    (U s)ᴴ * filterIntegral 1 δ (H s) ((weighted Ψ fun r ↦ η' r s).term (u, r)) * U s
  have hZ (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) (u : V) (r : Fin N) :
      ‖Z s u r‖ ≤ J * derivBound f Cσ σ r * C₁ ∧
        ∀ ρ : ℕ, ‖Z s u r - regionExpectation (graphBall G u ρ) (Z s u r)‖ ≤
          J * derivBound f Cσ σ r *
            (C₃ * (((r : ℝ) + 1) ^ (1 + 2 * ε) / ((ρ : ℝ) + 1)) ^ ν') := by
    have hJn := mul_nonneg hJ (hn0 r)
    obtain ⟨h0, h1, h2⟩ := hF G Φ hΦ hΦh N Ψ J hJ hJ1 hΨh hΨ η η' hη s (u, r) _ (Or.inr rfl)
    refine ⟨by rwa [MatrixEvolution.norm_conjTranspose_mul_mul_eq (hUu s hs) (hUu s hs)], ?_⟩
    by_cases hr : η' r s = 0
    · intro ρ
      simp only [Z, H, h0 hr, Matrix.mul_zero, Matrix.zero_mul, regionExpectation_zero, sub_zero,
        norm_zero]
      positivity
    · exact hconj G hΦ.card_sphere_le (U s) (hUu s hs) r (hUloc s hs r hr) u _ _ hJn h1 h2
  have hsumZ (s : ℝ) (u : V) :
      (U s)ᴴ * filterIntegral 1 δ (H s) (weightedSite Ψ (fun r ↦ η' r s) u) * U s =
        ∑ r, Z s u r := by
    rw [weightedSite, filterIntegral_finset_sum hp hδ (hHh s), Finset.mul_sum, Finset.sum_mul]
  have hs' (N : ℕ) : ∑ r ∈ Finset.range N, derivBound f Cσ σ r ≤ S :=
    (Finset.sum_le_sum fun r _ ↦ le_mul_of_one_le_right (hn0 r)
      (Real.one_le_rpow (by simp) (by positivity))).trans (hs N)
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.mpr zero_le_one
  have hH0 : H 0 = Φ.hamiltonian := by simp [hHs, hχ01]
  refine ⟨U 1, hUu 1 h1, fun u ↦ ∫ s in (0 : ℝ)..1,
    (U s)ᴴ * filterIntegral 1 δ (H s) (weightedSite Ψ (fun r ↦ η' r s) u) * U s,
    by simpa using hPU 1 h1, ?_, fun M hM hMΨ u ↦ ?_, fun u ↦
    ⟨isHermitian_integral_conj_filterIntegral 1 δ U (fun s _ ↦ hHh s)
      fun s _ ↦ isHermitian_weightedSite hΨh _ u, by simpa using hcomm u, ?_, fun ρ ↦ ?_⟩⟩
  · have h2 := hHs 1
    rw [one_mul] at h2
    rw [← h2, htrans, hH0]
  · have hMk (c : ℕ → ℝ) (k) : Commute M ((weighted Ψ c).term k) := (hMΨ k).smul_right _
    exact commute_integral_conj_filterIntegral_of_commute hp hδ (fun s _ ↦ hHh s)
      (fun s _ ↦ (hd s).hasDerivWithinAt) (continuous_finsetSum _ fun u _ ↦ hKc u).continuousOn
      (hKc u).continuousOn hU0 hUu hU
      (fun s _ ↦ by
        rw [hHs]
        exact hM.add_right (Commute.sum_right _ _ _ fun k _ ↦ (hMΨ k).smul_right _))
      fun s _ ↦ Commute.sum_right _ _ _ fun r _ ↦ hMk _ (u, r)
  · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := J * (S * (C₁ + C₃)))
      fun s hs ↦ ?_).trans_eq (by rw [sub_zero, abs_one, mul_one])
    rw [Set.uIoc_of_le zero_le_one] at hs
    rw [hsumZ]
    refine (norm_sum_le_of_le _ fun r _ ↦ (hZ s (Set.Ioc_subset_Icc_self hs) u r).1).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (derivBound f Cσ σ),
      mul_assoc]
    have := hs' N
    gcongr
    linarith
  · refine norm_integral_sub_regionExpectation_le (continuousOn_conj_filterIntegral hp hδ
      (fun s _ ↦ hHh s) hHc.continuousOn (hKc u).continuousOn hUc) fun s hs' ↦ ?_
    rw [hsumZ]
    refine (norm_sum_sub_regionExpectation_le _ _ _).trans
      ((Finset.sum_le_sum fun r _ ↦ (hZ s hs' u r).2 ρ).trans ?_)
    calc _ = J * ((∑ r ∈ Finset.range N,
          derivBound f Cσ σ r * ((r : ℝ) + 1) ^ ((1 + 2 * ε) * ν')) * C₃ /
            ((ρ : ℝ) + 1) ^ ν') := by
          rw [← Fin.sum_univ_eq_sum_range (fun r ↦
            derivBound f Cσ σ r * ((r : ℝ) + 1) ^ ((1 + 2 * ε) * ν')), Finset.sum_mul,
            Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [rpow_div_rpow_eq]
          ring
      _ ≤ J * (S * (C₁ + C₃) / ((ρ : ℝ) + 1) ^ ν) := by
          have := hs N
          gcongr
          · linarith
          · simp

end ManyBody
