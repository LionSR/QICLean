/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Constraint.CrossingBudget
public import QICLean.Analysis.Parameter.TruncationRadius
public import QICLean.Analysis.Real.StretchedExponentialSummability
public import QICLean.Analysis.TraceNorm.TraceDistance
public import QICLean.ManyBody.Hamiltonian.GroundSpace
import QICLean.Spectral.Perturbation.GapPerturbation

/-!
# The truncated Hamiltonian keeps a unique gapped ground vector

Truncating the positive constraints near a finite set `S₀` with base radius
`r₀ = ⌈C₁ (log n)²⌉` changes their sum by at most `ε_n = min {n^{-1000}, g/4}`. The
truncated sum is again a sum of positive contractions, and by the gap-stability statement
its ground vector is unique, its ground energy lies in `[0, ε_n]`, its gap is at least
`g/2`, and its ground vector is `2 √(ε_n/g)`-close to `Ω` after a choice of phase, with
trace distance at most `√(2 ε_n / g)`.

## Main results

* `ManyBody.finiteSetTruncation`: Proposition 4.5, first part, for any family of constraints with
  the conclusions of Proposition 4.3 at `p = 1`.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026,
  Proposition 4.5 (`prop:truncation`), section file `03-quasilocal.tex`, lines 405–433 and
  457–505. Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
  Independently formalized from the manuscript; no upstream Lean proof text is reused.
-/

@[expose] public section

open Real (mul_exp_neg_truncationRadiusConstant_le shellSeriesConstant
  shellSeriesConstant_nonneg sum_shell_le truncationRadiusConstant truncationRadiusConstant_pos)

section

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody

open QuantumCircuit

/-- Each truncated constraint is a positive contraction (`03-quasilocal.tex`, line 426). -/
theorem truncatedConstraint_mem_Icc {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) (S₀ : Finset ι) (r₀ : ℕ) (a : ι)
    {k : Matrix (ι → Fin q) (ι → Fin q) ℂ} (hk₀ : 0 ≤ k) (hk₁ : k ≤ 1) :
    0 ≤ truncatedConstraint q G S₀ r₀ a k ∧ truncatedConstraint q G S₀ r₀ a k ≤ 1 := by
  unfold truncatedConstraint
  split_ifs
  · exact ⟨hk₀, hk₁⟩
  · exact ⟨(Matrix.nonneg_iff_posSemidef.mpr (ManyBody.posSemidef_regionExpectation
      (Matrix.nonneg_iff_posSemidef.mp
          hk₀))), ((ManyBody.regionExpectation_mono hk₁).trans_eq ManyBody.regionExpectation_one)⟩

/-- The truncation constant `C₁ = truncationRadiusConstant (C μ K_b A) C₀ c g` of
Proposition 4.5, with `A = shellSeriesConstant c (1/2)` the constant of the volume-free
series (`03-quasilocal.tex`, lines 457–485). -/
noncomputable def finiteSetTruncationConstant (C c g μ Kb C₀ : ℝ) : ℝ :=
  truncationRadiusConstant (C * μ * Kb * shellSeriesConstant c (1 / 2)) C₀ c g

theorem finiteSetTruncationConstant_pos {C c g μ Kb C₀ : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hg : 0 < g) (hμ : 0 ≤ μ) (hKb : 0 ≤ Kb) (hC₀ : 0 ≤ C₀) :
    0 < finiteSetTruncationConstant C c g μ Kb C₀ :=
  truncationRadiusConstant_pos (mul_nonneg (by positivity) (shellSeriesConstant_nonneg c _)) hC₀
    hc hg

/-- **Truncation near a finite set** (Proposition 4.5, `prop:truncation`, first part,
`03-quasilocal.tex`, lines 405–433 and 457–505), for constraints with the conclusions of
Proposition 4.3 at `p = 1`: `0 ≤ kᵢ ≤ I`, `kᵢ Ω = 0`, `∑ᵢ kᵢ ≥ g (I - |Ω⟩⟨Ω|)`, and ball tails
`C e^{-c √l}`, on a graph whose balls of radius `d` have at most `K_b (d + 1)²` sites and
whose sites anchor at most `μ` labels. Let `n ≥ 2` and `|S₀| ≤ C₀ n²`, and put
`r₀ = ⌈C₁ (log n)²⌉`, `C₁ = finiteSetTruncationConstant C c g μ K_b C₀`, and
`ε = min {n^{-1000}, g/4}`. The sum `H'` of the truncated constraints satisfies
`‖H' - ∑ᵢ kᵢ‖ ≤ ε`; it has a ground energy `e ∈ [0, ε]` with gap at least `g/2` and a unique
ground vector `Ω₀` up to a scalar, with `‖Ω₀ - e^{iθ} Ω‖ ≤ 2 √(ε / g)` for some phase and trace
distance at most `√(2 ε / g)` from `Ω` (`eq:quasilocal-truncation-error`,
`eq:quasilocal-ground-distance`). -/
theorem finiteSetTruncation {C c g μ Kb C₀ : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hg : 0 < g)
    (hμ : 0 ≤ μ) (hKb : 0 ≤ Kb) (hC₀ : 0 ≤ C₀) {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} [Fintype κ] (G : SimpleGraph ι) (a : κ → ι)
    {k : κ → Matrix (ι → Fin q) (ι → Fin q) ℂ} {Ω : EuclideanSpace ℂ (ι → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hk₀ : ∀ i, 0 ≤ k i) (hk₁ : ∀ i, k i ≤ 1) (hkΩ : ∀ i, k i *ᵥ WithLp.ofLp Ω = 0)
    (hgap : (g : ℂ) • (1 - Matrix.vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) ≤ ∑ i, k i)
    (htail : ∀ i (l : ℕ), ‖k i - regionExpectation (graphBall G (a i) l) (k i)‖ ≤
      C * Real.exp (-(c * (l : ℝ) ^ (1 / 2 : ℝ))))
    (hBall : ∀ x (d : ℕ), ((graphBall G x d).card : ℝ) ≤ Kb * ((d : ℝ) + 1) ^ 2)
    (hMult : ∀ x, ((Finset.univ.filter fun i => a i = x).card : ℝ) ≤ μ)
    {n : ℝ} (hn : 2 ≤ n) {S₀ : Finset ι} (hS₀ : (S₀.card : ℝ) ≤ C₀ * n ^ 2) :
    let r₀ := ⌈finiteSetTruncationConstant C c g μ Kb C₀ * Real.log n ^ 2⌉₊
    let ε := min (n ^ (-1000 : ℝ)) (g / 4)
    let Ht := ∑ i, truncatedConstraint q G S₀ r₀ (a i) (k i)
    ‖Ht - ∑ i, k i‖ ≤ ε ∧
    ∃ (e : ℝ) (Ω₀ : EuclideanSpace ℂ (ι → Fin q)), ‖Ω₀‖ = 1 ∧ IsGapped Ht e (g / 2) ∧
      groundSpace Ht e = Submodule.span ℂ {Ω₀} ∧ 0 ≤ e ∧ e ≤ ε ∧
      (∃ θ : ℝ, ‖Ω₀ - Complex.exp (θ * Complex.I) • Ω‖ ≤ 2 * Real.sqrt (ε / g)) ∧
      Matrix.traceDistance (Matrix.vecMulVec (WithLp.ofLp Ω₀) (star (WithLp.ofLp Ω₀)))
          (Matrix.vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) ≤
        Real.sqrt (2 * ε / g) := by
  intro r₀ ε Ht
  set A := shellSeriesConstant c (1 / 2)
  have hA0 : 0 ≤ A := shellSeriesConstant_nonneg c _
  have hA := sum_shell_le hc (by norm_num : (0 : ℝ) < 1 / 2)
  have herr : ‖Ht - ∑ i, k i‖ ≤ ε := by
    refine (norm_sum_truncatedConstraint_sub_le G S₀ a k hC hKb hμ htail hBall hMult hA r₀).trans
      ?_
    have := mul_exp_neg_truncationRadiusConstant_le (B := C * μ * Kb * A) (by positivity) hC₀ hc
      hg hn hS₀
    calc C * μ * Kb * S₀.card * A * Real.exp (-(c / 2 * (r₀ : ℝ) ^ (1 / 2 : ℝ)))
        = C * μ * Kb * A * S₀.card * Real.exp (-(c / 2 * (r₀ : ℝ) ^ (1 / 2 : ℝ))) := by ring
      _ ≤ ε := this
  have hHt : Ht.PosSemidef := Matrix.nonneg_iff_posSemidef.mp <|
    Finset.sum_nonneg fun i _ => (truncatedConstraint_mem_Icc G S₀ r₀ (a i) (hk₀ i) (hk₁ i)).1
  have hHFΩ : (∑ i, k i) *ᵥ WithLp.ofLp Ω = 0 := by
    rw [Matrix.sum_mulVec]; exact Finset.sum_eq_zero fun i _ => hkΩ i
  obtain ⟨e, Ω₀, hΩ₀, heig, he₀, heε, hgap₀, hphase, htrace⟩ :=
    Matrix.exists_posSemidef_gap_of_norm_sub_le hΩ hg (min_le_right _ _) (Matrix.le_iff.mp hgap)
      hHFΩ hHt herr
  obtain ⟨-, -, hgapped, hspan⟩ := (isGapped_and_groundSpace_eq_span_iff (half_pos hg) Ω₀).mp
    ⟨hΩ₀, congrArg (WithLp.toLp 2) heig, hgap₀⟩
  exact ⟨herr, e, Ω₀, hΩ₀, hgapped, hspan, he₀, heε, hphase, htrace⟩

end ManyBody

end
