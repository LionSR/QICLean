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
import QICLean.ManyBody.Hamiltonian.SpectralFlow.DecayLocality
import QICLean.ManyBody.Hamiltonian.SpectralFlow.RapidDecayLocality
import QICLean.ManyBody.Hamiltonian.SpectralFlow.Unitary
import QICLean.Spectral.Filter.FilterLocality
import QICLean.ManyBody.Dynamics.QuasiLocalConjugation
import QICLean.ManyBody.Dynamics.DecayFunction.RapidDecay
import QICLean.ManyBody.Dynamics.RapidDecay
import QICLean.ManyBody.Dynamics.DecayPropagationLocalization
import QICLean.ManyBody.Dynamics.DecayFunction.Neighborhoods
import QICLean.ManyBody.Dynamics.BallDecomposition

/-!
# The quasi-local transformation of a perturbed Hamiltonian

Let `H₀` be the Hamiltonian of a uniformly local interaction and let `V = ∑ₖ Vₖ` be a perturbation
with terms on balls, of norm at most `J f r`, where `f` decays faster than every power. Suppose that
the path `H₀ + s V`, `0 ≤ s ≤ s₀`, has a continuous family of spectral patches `P(s)` with a uniform
separation. The unitary `U` of the spectral flow satisfies `P(s₀) = U P(0) Uᴴ` and
`Uᴴ (H₀ + s₀ V) U = H₀ + ∑_u ∑_r Z u r`, where `Z u r` is an operator on the ball `B_r(u)` of norm
at most `J g r` and, for every centre `u`, the sum `∑_r Z u r` commutes with `P(0)`. The function
`g` decays faster than every power and does not depend on the number of sites. If `f` decays like a
stretched exponential, so does `g`, with a smaller exponent.

The operators `Z u r` are the rearranged shells of
`∫₀¹ U(s)ᴴ F(H₀ + s s₀ V, s₀ Vₖ) U(s) ds`, where `F` is the spectral cutoff. Michalakis and Zwolak
compare instead the transformed terms of `H₀ + s V` with the terms of `H₀`. The present form has the
factor `J` from the start and does not use that comparison.

## Main results

* `ManyBody.exists_norm_perturbedFlow_sub_regionExpectation_le` — locality of the flow.
* `ManyBody.exists_quasilocal_transformation` — the transformation.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Section `sec:perturbation`, Lemmas `lemma:global` and
  `lemma:local`.
-/

public section

open Matrix MeasureTheory SpectralFilter
open scoped Matrix.Norms.L2Operator

namespace ManyBody

section Terms

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {G : SimpleGraph V} {N : ℕ}

/-- The term of a perturbation on balls with centre `u` and radius `r`, and zero for `r ≥ N`. -/
private def ballPart (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))) (u : V)
    (r : ℕ) : Matrix (Config X) (Config X) ℂ :=
  if h : r < N then Ψ.term (u, ⟨r, h⟩) else 0

variable (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ)))

private theorem ballPart_of_le (u : V) {r : ℕ} (h : N ≤ r) : ballPart Ψ u r = 0 :=
  dite_eq_right (not_lt.mpr h)

private theorem ballPart_mem (u : V) (r : ℕ) :
    ballPart Ψ u r ∈ supportedOperators X (graphBall G u r) := by
  rw [ballPart]
  split_ifs with h
  · exact Ψ.mem (u, ⟨r, h⟩)
  · exact zero_mem _

private theorem isHermitian_ballPart (hΨ : ∀ k, (Ψ.term k).IsHermitian) (u : V) (r : ℕ) :
    (ballPart Ψ u r).IsHermitian := by
  rw [ballPart]
  split_ifs with h
  · exact hΨ _
  · exact isHermitian_zero

private theorem norm_ballPart_le {J : ℝ} {f : ℕ → ℝ} (hJ : 0 ≤ J) (hf0 : ∀ r, 0 ≤ f r)
    (hΨ : ∀ k, ‖Ψ.term k‖ ≤ J * f k.2) (u : V) (r : ℕ) : ‖ballPart Ψ u r‖ ≤ J * f r := by
  rw [ballPart]
  split_ifs with h
  · exact hΨ (u, ⟨r, h⟩)
  · simpa using mul_nonneg hJ (hf0 r)

/-- Sums over the terms as sums over the centres and the radii. -/
private theorem sum_apply_term {E : Type*} [AddCommMonoid E]
    (g : Matrix (Config X) (Config X) ℂ → E) :
    ∑ k, g (Ψ.term k) = ∑ u, ∑ r ∈ Finset.range N, g (ballPart Ψ u r) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range (fun r ↦ g (ballPart Ψ u r))]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [ballPart, dite_eq_left r.isLt]

/-- The perturbed Hamiltonian is the Hamiltonian of the two interactions together. -/
private theorem hamiltonian_append_smul {ι : Type*} [Fintype ι] {T : ι → Finset V}
    (Φ : Interaction X T) (s : ℝ) :
    (Φ.append (s • Ψ)).hamiltonian = Φ.hamiltonian + (s : ℂ) • Ψ.hamiltonian := by
  rw [Interaction.hamiltonian_append, Interaction.hamiltonian_smul,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

section Path

variable {ι : Type*} [Fintype ι] {T : ι → Finset V} (p : ℕ) (δ : ℝ) (Φ : Interaction X T)
  (s₀ : ℝ)

/-- The path `H₀ + s s₀ V`, `0 ≤ s ≤ 1`. -/
private noncomputable def pertPath (s : ℝ) : Matrix (Config X) (Config X) ℂ :=
  Φ.hamiltonian + ((s * s₀ : ℝ) : ℂ) • Ψ.hamiltonian

/-- The generator of the spectral flow of one term of the perturbation. -/
private noncomputable def pertGen (s : ℝ) (u : V) (r : ℕ) : Matrix (Config X) (Config X) ℂ :=
  spectralFlowGenerator p δ (pertPath Ψ Φ s₀ s) ((s₀ : ℂ) • ballPart Ψ u r)

/-- One term of the perturbation, filtered along the path. -/
private noncomputable def pertCutoff (s : ℝ) (u : V) (r : ℕ) :
    Matrix (Config X) (Config X) ℂ :=
  filterIntegral p δ (pertPath Ψ Φ s₀ s) ((s₀ : ℂ) • ballPart Ψ u r)

variable {Φ Ψ s₀}

private theorem isHermitian_pertPath (hΦ : ∀ i, (Φ.term i).IsHermitian)
    (hΨ : ∀ k, (Ψ.term k).IsHermitian) (s : ℝ) : (pertPath Ψ Φ s₀ s).IsHermitian :=
  (Interaction.isHermitian_hamiltonian hΦ).add
    ((Interaction.isHermitian_hamiltonian hΨ).smul (Complex.conj_ofReal _))

private theorem continuous_pertPath : Continuous (pertPath Ψ Φ s₀) := by
  unfold pertPath
  fun_prop

private theorem norm_smul_ballPart_le {J : ℝ} {f : ℕ → ℝ} (hJ : 0 ≤ J) (hf0 : ∀ r, 0 ≤ f r)
    (hΨ : ∀ k, ‖Ψ.term k‖ ≤ J * f k.2) (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) (u : V) (r : ℕ) :
    ‖(s₀ : ℂ) • ballPart Ψ u r‖ ≤ J * f r := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs₀.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs₀.2).trans (norm_ballPart_le Ψ hJ hf0 hΨ u r)

private theorem isHermitian_smul_ballPart (hΨ : ∀ k, (Ψ.term k).IsHermitian) (u : V) (r : ℕ) :
    ((s₀ : ℂ) • ballPart Ψ u r).IsHermitian :=
  (isHermitian_ballPart Ψ hΨ u r).smul (Complex.conj_ofReal _)

private theorem isHermitian_pertGen (hΦ : ∀ i, (Φ.term i).IsHermitian)
    (hΨ : ∀ k, (Ψ.term k).IsHermitian) (s : ℝ) (u : V) (r : ℕ) :
    (pertGen Ψ p δ Φ s₀ s u r).IsHermitian :=
  isHermitian_spectralFlowGenerator p δ (isHermitian_pertPath hΦ hΨ s)
    (isHermitian_smul_ballPart hΨ u r)

variable {p δ}

private theorem norm_pertGen_le (hp : 1 ≤ p) (hδ : 0 < δ) (hΦ : ∀ i, (Φ.term i).IsHermitian)
    (hΨh : ∀ k, (Ψ.term k).IsHermitian) {J : ℝ} {f : ℕ → ℝ} (hJ : 0 ≤ J) (hf0 : ∀ r, 0 ≤ f r)
    (hΨ : ∀ k, ‖Ψ.term k‖ ≤ J * f k.2) (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) (u : V) (r : ℕ) :
    ‖pertGen Ψ p δ Φ s₀ s u r‖ ≤ J * f r * ∫ t, |spectralFlowKernel p δ t| := by
  refine (norm_spectralFlowGenerator_le hp hδ (isHermitian_pertPath hΦ hΨh s) _).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_smul_ballPart_le hJ hf0 hΨ hs₀ u r)
    (integral_nonneg fun _ ↦ abs_nonneg _)

private theorem norm_pertCutoff_le (hp : 1 ≤ p) (hδ : 0 < δ) (hΦ : ∀ i, (Φ.term i).IsHermitian)
    (hΨh : ∀ k, (Ψ.term k).IsHermitian) {J : ℝ} {f : ℕ → ℝ} (hJ : 0 ≤ J) (hf0 : ∀ r, 0 ≤ f r)
    (hΨ : ∀ k, ‖Ψ.term k‖ ≤ J * f k.2) (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) (u : V) (r : ℕ) :
    ‖pertCutoff Ψ p δ Φ s₀ s u r‖ ≤ J * f r * ∫ t, |spectralKernel p δ t| := by
  refine (norm_filterIntegral_le hp hδ (isHermitian_pertPath hΦ hΨh s) _).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_smul_ballPart_le hJ hf0 hΨ hs₀ u r)
    (integral_nonneg fun _ ↦ abs_nonneg _)

private theorem pertGen_of_le (s : ℝ) (u : V) {r : ℕ} (hr : N ≤ r) :
    pertGen Ψ p δ Φ s₀ s u r = 0 := by
  rw [pertGen, ballPart_of_le Ψ u hr, smul_zero]
  simpa using spectralFlowGenerator_smul p δ (pertPath Ψ Φ s₀ s) (0 : ℂ) 0

private theorem continuous_pertGen (hp : 1 ≤ p) (hδ : 0 < δ)
    (hΦ : ∀ i, (Φ.term i).IsHermitian) (hΨ : ∀ k, (Ψ.term k).IsHermitian) (u : V) (r : ℕ) :
    ContinuousOn (fun s ↦ pertGen Ψ p δ Φ s₀ s u r) (Set.Icc 0 1) :=
  continuousOn_spectralFlowGenerator hp hδ (fun s _ ↦ isHermitian_pertPath hΦ hΨ s)
    continuous_pertPath.continuousOn continuousOn_const

private theorem pertCutoff_of_le (s : ℝ) (u : V) {r : ℕ} (hr : N ≤ r) :
    pertCutoff Ψ p δ Φ s₀ s u r = 0 := by
  rw [pertCutoff, ballPart_of_le Ψ u hr, smul_zero]
  simpa using filterIntegral_smul p δ (pertPath Ψ Φ s₀ s) (0 : ℂ) 0

private theorem hasDerivWithinAt_pertPath (S : Set ℝ) (s : ℝ) :
    HasDerivWithinAt (pertPath Ψ Φ s₀) (∑ k, (s₀ : ℂ) • Ψ.term k) S s := by
  have h := ((((hasDerivAt_id s).mul_const s₀).ofReal_comp).smul_const
    Ψ.hamiltonian).const_add Φ.hamiltonian
  rw [one_mul] at h
  rw [← Finset.smul_sum]
  exact h.hasDerivWithinAt

/-- The generator of the whole perturbation is the sum of the generators of the terms. -/
private theorem spectralFlowGenerator_eq_sum_pertGen (hp : 1 ≤ p) (hδ : 0 < δ)
    (hΦ : ∀ i, (Φ.term i).IsHermitian) (hΨ : ∀ k, (Ψ.term k).IsHermitian) (s : ℝ) :
    spectralFlowGenerator p δ (pertPath Ψ Φ s₀ s) ((s₀ : ℂ) • Ψ.hamiltonian) =
      ∑ u, ∑ r ∈ Finset.range N, pertGen Ψ p δ Φ s₀ s u r := by
  rw [LocalInteraction.hamiltonian, Finset.smul_sum,
    spectralFlowGenerator_sum hp hδ (isHermitian_pertPath hΦ hΨ s)]
  exact sum_apply_term Ψ fun M ↦ spectralFlowGenerator p δ (pertPath Ψ Φ s₀ s) ((s₀ : ℂ) • M)

end Path

end Terms

universe uV uX uk

/-- The size and the localization of a filtered term, in the form needed for the rearrangement into
shells. The factor `|S| + 1` of the size of the support is bounded by a power of the radius. -/
private theorem card_graphBall_add_one_le {V : Type*} [Fintype V] {G : SimpleGraph V} {Kg : ℝ}
    {kg : ℕ} (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg) (u : V) (r : ℕ) :
    ((graphBall G u r).card : ℝ) + 1 ≤ ((r : ℝ) + 1) ^ (kg + 1) * (|Kg| + 1) := by
  have h1 : (1 : ℝ) ≤ ((r : ℝ) + 1) ^ (kg + 1) := one_le_pow₀ (by simp)
  have h2 := card_graphBall_le_of_card_sphere_le hG u r
  linarith

/-- **The filtered terms of the perturbation.** The generator `D(H₀ + s s₀ V, s₀ Vₖ)` and the
filtered term `F(H₀ + s s₀ V, s₀ Vₖ)` of a term on the ball `B_r(u)` are localized on the
neighbourhoods of the ball up to `J f r (r + 1)^{kg + 1} E l`. -/
private theorem exists_norm_filtered_ballPart_sub_le {p : ℕ} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ)
    (R vR : ℕ) (b₀ Kg : ℝ) (kg : ℕ) {f : ℕ → ℝ} (hf : HasRapidDecay f) (hf0 : ∀ r, 0 ≤ f r) {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ E : ℕ → ℝ, HasRapidDecay E ∧ Antitone E ∧ (∀ l, 0 ≤ E l) ∧ 1 ≤ E 0 ∧
      (HasStretchedRate f α → HasStretchedRate E (α * (p / (p + 1)))) ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), IsUniformlyLocal G Φ R vR b₀ Kg kg →
        (∀ i, (Φ.term i).IsHermitian) →
        ∀ (N : ℕ) (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))) (J : ℝ),
        0 ≤ J → J ≤ 1 → (∀ k, (Ψ.term k).IsHermitian) → (∀ k, ‖Ψ.term k‖ ≤ J * f k.2) →
        ∀ s₀ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ (u : V) (r l : ℕ),
          ‖pertGen Ψ p δ Φ s₀ s u r -
              regionExpectation (graphNeighborhood G (graphBall G u r) l)
                (pertGen Ψ p δ Φ s₀ s u r)‖ ≤ J * (((r : ℝ) + 1) ^ (kg + 1) * f r) * E l ∧
          ‖pertCutoff Ψ p δ Φ s₀ s u r -
              regionExpectation (graphNeighborhood G (graphBall G u r) l)
                (pertCutoff Ψ p δ Φ s₀ s u r)‖ ≤ J * (((r : ℝ) + 1) ^ (kg + 1) * f r) * E l := by
  obtain ⟨E₀, hE₀, hE₀0, hE₀r, hgen⟩ :=
    exists_norm_spectralFlowGenerator_sub_le_of_hasRapidDecay.{uV, uX, uk} hp hδ R vR b₀ Kg kg hf
      hf0 hα hα1
  obtain ⟨E, hE, hEa, hE0, hE1, hEle, hEr⟩ := (hE₀.const_mul (|Kg| + 1)).exists_antitone_majorant
  refine ⟨E, hE, hEa, hE0, hE1,
    fun h ↦ hEr _ (mul_pos hα (kernelExponent_pos hp)) ((hE₀r h).const_mul _), ?_⟩
  intro V _ _ X _ _ ι _ T G Φ hΦ hΦh N Ψ J hJ hJ1 hΨh hΨ s₀ hs₀ s hs u r l
  have hss : |s * s₀| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hs.1 hs₀.1)]
    exact (mul_le_of_le_one_left hs₀.1 hs.2).trans hs₀.2
  have hn := norm_smul_ballPart_le hJ hf0 hΨ hs₀ u r
  have h := hgen G Φ hΦ hΦh N ((s * s₀) • Ψ) (fun k ↦ Interaction.isHermitian_smul_term _ (hΨh k))
    (fun k ↦ by
      rw [Interaction.norm_smul_term]
      exact (mul_le_of_le_one_left (norm_nonneg _) hss).trans
        ((hΨ k).trans (mul_le_of_le_one_left (hf0 _) hJ1)))
    (graphBall G u r) ((s₀ : ℂ) • ballPart Ψ u r)
    (Subalgebra.smul_mem _ (ballPart_mem Ψ u r) _) l
  rw [hamiltonian_append_smul] at h
  have hf1 := mul_nonneg hJ (hf0 r)
  have hE₀l := hE₀0 l
  have hb : ‖(s₀ : ℂ) • ballPart Ψ u r‖ * ((graphBall G u r).card + 1) * E₀ l ≤
      J * (((r : ℝ) + 1) ^ (kg + 1) * f r) * E l := by
    calc _ ≤ J * f r * (((r : ℝ) + 1) ^ (kg + 1) * (|Kg| + 1)) * E₀ l := by
          gcongr
          exact card_graphBall_add_one_le hΦ.card_sphere_le u r
      _ = J * f r * ((r : ℝ) + 1) ^ (kg + 1) * ((|Kg| + 1) * E₀ l) := by ring
      _ ≤ J * f r * ((r : ℝ) + 1) ^ (kg + 1) * E l := by
          gcongr
          exact (le_abs_self _).trans (hEle l)
      _ = _ := by ring
  exact ⟨h.1.trans hb, h.2.trans hb⟩

/-- `2^α (c / 4) < c` for `0 < α ≤ 1`: the loss of rate that `exists_hasDecayBound_graphBall`
admits. -/
private theorem two_rpow_mul_quarter_lt {c α : ℝ} (hc : 0 < c) (hα1 : α ≤ 1) :
    (2 : ℝ) ^ α * (c / 4) < c := by
  calc (2 : ℝ) ^ α * (c / 4) ≤ 2 * (c / 4) := by
        gcongr
        exact (Real.rpow_le_rpow_of_exponent_le one_le_two hα1).trans_eq (Real.rpow_one 2)
    _ < c := by linarith

/-- **Locality of the evolution by an interaction on balls.** If the terms on the balls `B_r(u)`
have norm at most `g r`, with `g` of rapid decay, the evolution at the times in `[0, 1]` moves an
operator on `S` into the neighbourhoods of `S` up to `‖A‖ |S| E l`, with `E` of rapid decay. A
stretched-exponential rate of `g` is kept. -/
private theorem exists_norm_ballPropagator_sub_regionExpectation_le (Kg : ℝ) (kg : ℕ) {g : ℕ → ℝ}
    (hg : HasRapidDecay g) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ E : ℕ → ℝ, HasRapidDecay E ∧ (∀ l, 0 ≤ E l) ∧
      (HasStretchedRate g α → HasStretchedRate E α) ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] (G : SimpleGraph V),
        (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
          Kg * ((d : ℝ) + 1) ^ kg) →
        ∀ (N : ℕ) (Ω : ℝ → Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))),
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Ω t).term k).IsHermitian) →
        (∀ k, ContinuousOn (fun t ↦ (Ω t).term k) (Set.Icc 0 1)) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ‖(Ω t).term k‖ ≤ g k.2) →
        ∀ U : ℝ → Matrix (Config X) (Config X) ℂ, U 0 = 1 →
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt U (Complex.I • ((Ω t).hamiltonian * U t)) (Set.Icc 0 1) t) →
        ∀ (S : Finset V), ∀ A ∈ supportedOperators X S, ∀ (l : ℕ), ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖(U t)ᴴ * A * U t -
              regionExpectation (graphNeighborhood G S l) ((U t)ᴴ * A * U t)‖ ≤
            ‖A‖ * S.card * E l := by
  by_cases hr : HasStretchedRate g α
  · obtain ⟨Cg, cg, hCg, hcg, hgr⟩ := hr
    obtain ⟨C₄, hC₄, hdec⟩ := exists_hasDecayBound_graphBall.{uV} Kg kg hCg hα hα1
      (by positivity : 0 ≤ cg / 4) (two_rpow_mul_quarter_lt hcg hα1)
    obtain ⟨C₅, hC₅, hprop⟩ := exists_norm_propagator_sub_regionExpectation_le.{uV, uX, uV} Kg kg
      C₄ (by positivity : 0 < cg / 4) hα hα1
    have hE : HasStretchedRate (fun l : ℕ ↦ C₄ * (C₅ * Real.exp (-(cg / 4 * (l : ℝ) ^ α)))) α :=
      (HasStretchedDecay.hasStretchedRate (fun _ ↦ le_rfl) (by positivity)
        fun l ↦ by positivity).const_mul C₄
    refine ⟨_, hE.hasRapidDecay hα, fun l ↦ by positivity, fun _ ↦ hE, ?_⟩
    intro V _ _ X _ _ G hG N Ω hΩh hΩc hΩ U hU0 hU S A hA l t ht
    refine (hprop G hG Ω (fun k ↦ g k.2) C₄ hC₄.le le_rfl hΩh hΩc hΩ ?_ U hU0 hU S A hA l t
      ht).trans_eq (by ring)
    simpa using hdec G hG 1 zero_le_one N (fun k ↦ g k.2) fun k ↦ by
      simpa using (le_abs_self _).trans (hgr k.2)
  · choose b hb0 hdec using fun q ↦ exists_hasDecayBound_graphBall_pow.{uV} Kg kg (kg + q + 2) hg 1
    choose C hC hprop using fun q ↦
      exists_norm_propagator_sub_regionExpectation_le_pow.{uV, uX, uV} Kg kg q (b q)
    obtain ⟨E, hE, hE0, hEle⟩ := exists_hasRapidDecay_envelope C
    refine ⟨E, hE, hE0, fun h ↦ absurd h hr, ?_⟩
    intro V _ _ X _ _ G hG N Ω hΩh hΩc hΩ U hU0 hU S A hA l t ht
    exact hEle l _ _ (by positivity) fun q ↦ hprop q G hG Ω (fun k ↦ g k.2) (hb0 q) hΩh hΩc hΩ
      (hdec q G hG N _ fun k ↦ le_rfl) U hU0 hU S A hA l t ht

/-- The profile of the collected shells of operators of size `D r` with the localization error
`D r E l`. -/
private theorem hasRapidDecay_shellProfile {D E : ℕ → ℝ} (hD : HasRapidDecay D)
    (hE : HasRapidDecay E) :
    HasRapidDecay (fun q : ℕ ↦ 2 * (((q : ℝ) + 1) ^ 1 * (E 0 * D (q / 2) + D 0 * E (q / 2)))) :=
  (((hD.half.const_mul _).add (hE.half.const_mul _)).pow_mul 1).const_mul 2

private theorem hasStretchedRate_shellProfile {D E : ℕ → ℝ} {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hD : HasStretchedRate D α) (hE : HasStretchedRate E α) :
    HasStretchedRate
      (fun q : ℕ ↦ 2 * (((q : ℝ) + 1) ^ 1 * (E 0 * D (q / 2) + D 0 * E (q / 2)))) α :=
  ((((hD.comp_of_le hα hα1 fun r ↦ by omega).const_mul _).add
    ((hE.comp_of_le hα hα1 fun r ↦ by omega).const_mul _)).pow_mul hα hα1 1).const_mul 2

/-- **Locality of the flow of a perturbed Hamiltonian.** The propagator of the generator
`D(H₀ + s s₀ V, s₀ V)` moves an operator on `S` into the neighbourhoods of `S` up to an error of
rapid decay in the radius, which does not depend on the system. If the norms `f` of the terms of the
perturbation decay like a stretched exponential with the exponent `α`, so does the error with the
exponent `α p / (p + 1)`. Michalakis and Zwolak, arXiv:1109.1588, Lemma `lemma:local`. -/
theorem exists_norm_perturbedFlow_sub_regionExpectation_le {p : ℕ} (hp : 1 ≤ p) {δ : ℝ}
    (hδ : 0 < δ) (R vR : ℕ) (b₀ Kg : ℝ) (kg : ℕ) {f : ℕ → ℝ} (hf : HasRapidDecay f)
    (hf0 : ∀ r, 0 ≤ f r) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ E : ℕ → ℝ, HasRapidDecay E ∧ (∀ l, 0 ≤ E l) ∧
      (HasStretchedRate f α → HasStretchedRate E (α * (p / (p + 1)))) ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), IsUniformlyLocal G Φ R vR b₀ Kg kg →
        (∀ i, (Φ.term i).IsHermitian) →
        ∀ (N : ℕ) (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))) (J : ℝ),
        0 ≤ J → J ≤ 1 → (∀ k, (Ψ.term k).IsHermitian) → (∀ k, ‖Ψ.term k‖ ≤ J * f k.2) →
        ∀ s₀ ∈ Set.Icc (0 : ℝ) 1, ∀ U : ℝ → Matrix (Config X) (Config X) ℂ, U 0 = 1 →
        (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt U (Complex.I •
          (spectralFlowGenerator p δ (Φ.hamiltonian + ((s * s₀ : ℝ) : ℂ) • Ψ.hamiltonian)
            ((s₀ : ℂ) • Ψ.hamiltonian) * U s)) (Set.Icc 0 1) s) →
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ (S : Finset V), ∀ A ∈ supportedOperators X S, ∀ l : ℕ,
          ‖(U s)ᴴ * A * U s - regionExpectation (graphNeighborhood G S l) ((U s)ᴴ * A * U s)‖ ≤
            ‖A‖ * S.card * E l := by
  have hα' : 0 < α * (p / (p + 1)) := mul_pos hα (kernelExponent_pos hp)
  have hαα' : α * (p / (p + 1)) ≤ α := mul_le_of_le_one_right hα.le (kernelExponent_le_one p)
  obtain ⟨E₂, hE₂, hE₂a, hE₂0, hE₂1, hE₂r, hgen⟩ :=
    exists_norm_filtered_ballPart_sub_le.{uV, uX, uk} hp hδ R vR b₀ Kg kg hf hf0 hα hα1
  generalize α * (p / (p + 1)) = α' at hα' hαα' hE₂r ⊢
  set L := ∫ t, |spectralFlowKernel p δ t|
  have hL0 : 0 ≤ L := integral_nonneg fun t ↦ abs_nonneg _
  obtain ⟨D, hD, hDa, hD0, -, hDle, hDr⟩ := (hf.pow_mul (kg + 1)).exists_antitone_majorant
  have hfD (r : ℕ) : ((r : ℝ) + 1) ^ (kg + 1) * f r ≤ D r := (le_abs_self _).trans (hDle r)
  have hfD' (r : ℕ) : f r ≤ D r :=
    (le_mul_of_one_le_left (hf0 r) (one_le_pow₀ (by simp))).trans (hfD r)
  set g : ℕ → ℝ := fun q ↦ (L + 1) *
    (2 * (((q : ℝ) + 1) ^ 1 * (E₂ 0 * D (q / 2) + D 0 * E₂ (q / 2)))) with hg
  have hg0 (q : ℕ) : 0 ≤ g q := by
    have := hE₂0 0; have := hD0 0; have := hE₂0 (q / 2); have := hD0 (q / 2)
    positivity
  obtain ⟨E, hE, hE0, hEr, hprop⟩ := exists_norm_ballPropagator_sub_regionExpectation_le.{uV, uX}
    Kg kg (g := g) ((hasRapidDecay_shellProfile hD hE₂).const_mul _) hα' (hαα'.trans hα1)
  refine ⟨E, hE, hE0, fun h ↦ hEr ((hasStretchedRate_shellProfile hα' (hαα'.trans hα1) (hDr _ hα'
    ((h.of_le_exponent hα' hαα').pow_mul hα' (hαα'.trans hα1) _)) (hE₂r h)).const_mul _), ?_⟩
  intro V _ _ X _ _ ι _ T G Φ hΦ hΦh N Ψ J hJ hJ1 hΨh hΨ s₀ hs₀ U hU0 hU s hs S A hA l
  have hDn := norm_pertGen_le hp hδ hΦh hΨh hJ hf0 hΨ hs₀
  have hDloc (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) (u : V) (r l : ℕ) :=
    (hgen G Φ hΦ hΦh N Ψ J hJ hJ1 hΨh hΨ s₀ hs₀ s hs u r l).1
  -- the generator as an interaction on balls
  let Ω (s : ℝ) : Interaction X
      (fun k : V × Fin (N + Fintype.card V) ↦ graphBall G k.1 (k.2 : ℕ)) :=
    ⟨fun k ↦ ballShell G k.1 (pertGen Ψ p δ Φ s₀ s k.1) k.2,
      fun k ↦ ballShell_mem_supportedOperators _ _ _ _⟩
  have hΩH (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) : (Ω s).hamiltonian =
      spectralFlowGenerator p δ (pertPath Ψ Φ s₀ s) ((s₀ : ℂ) • Ψ.hamiltonian) := by
    rw [spectralFlowGenerator_eq_sum_pertGen hp hδ hΦh hΨh, LocalInteraction.hamiltonian,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← sum_ballShell hE₂.tendsto_zero (fun r hr ↦ pertGen_of_le s u hr) (hDloc s hs u)]
    exact Fin.sum_univ_eq_sum_range (fun q ↦ ballShell G u (pertGen Ψ p δ Φ s₀ s u) q) _
  refine hprop G hΦ.card_sphere_le _ Ω
    (fun s hs k ↦ isHermitian_ballShell (isHermitian_pertGen p δ hΦh hΨh s k.1) _)
    (fun k ↦ continuousOn_ballShell (continuous_pertGen hp hδ hΦh hΨh k.1) _)
    (fun s hs k ↦ ?_) U hU0 (fun s hs ↦ by rw [hΩH s hs]; exact hU s hs) S A hA l s hs
  refine norm_ballShell_le (by positivity) hDa hD0 hE₂a hE₂0 hE₂1 (fun r ↦ ?_) (fun r l ↦ ?_) k.2
  · calc _ ≤ J * f r * L := hDn s k.1 r
      _ ≤ 1 * D r * (L + 1) := by
          have := hf0 r
          have := hD0 r
          gcongr
          exacts [hfD' r, (lt_add_one L).le]
      _ = _ := by ring
  · refine (hDloc s hs k.1 r l).trans (mul_le_mul_of_nonneg_right ?_ (hE₂0 l))
    exact mul_le_mul (hJ1.trans (le_add_of_nonneg_left hL0)) (hfD r)
      (mul_nonneg (by positivity) (hf0 r)) (by positivity)

/-- An integral over `[0, 1]` of operators with a uniform localization error has the same
localization error. -/
private theorem norm_integral_sub_regionExpectation_le {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {g : ℝ → Matrix (Config X) (Config X) ℂ} (hg : ContinuousOn g (Set.Icc 0 1)) {D : Finset V}
    {B : ℝ} (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖g s - regionExpectation D (g s)‖ ≤ B) :
    ‖(∫ s in (0 : ℝ)..1, g s) - regionExpectation D (∫ s in (0 : ℝ)..1, g s)‖ ≤ B := by
  have hi := hg.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hE : regionExpectation D (∫ s in (0 : ℝ)..1, g s) =
      ∫ s in (0 : ℝ)..1, regionExpectation D (g s) :=
    (((regionExpectationCLM (X := X) D).restrictScalars ℝ).intervalIntegral_comp_comm hi).symm
  have hi' : IntervalIntegrable (fun s ↦ regionExpectation D (g s)) volume 0 1 :=
    (((regionExpectationCLM (X := X) D).continuous.comp_continuousOn hg)).intervalIntegrable_of_Icc
      zero_le_one
  rw [hE, ← intervalIntegral.integral_sub hi hi']
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_).trans_eq
    (by rw [sub_zero, abs_one, mul_one])
  rw [Set.uIoc_of_le zero_le_one] at hs
  exact h s (Set.Ioc_subset_Icc_self hs)

/-- **The quasi-local transformation of a perturbed Hamiltonian.** Let `Φ` be a uniformly local
interaction with Hamiltonian `H₀`, and let `V` be the Hamiltonian of a perturbation on balls with
terms of norm at most `J f r`, where `J ≤ 1` and `f` decays rapidly. If `H₀ + s V` has a continuous
family of spectral patches `P(s)`, `0 ≤ s ≤ s₀`, with separation `δ`, there is a unitary `U` with
`P(s₀) = U P(0) Uᴴ` that transforms `H₀ + s₀ V` into `H₀ + ∑_u ∑_r Z u r`. The operator `Z u r`
lives on the ball `B_r(u)` and has norm at most `J g r`, and `∑_r Z u r` commutes with `P(0)`. The
function `g` decays rapidly and does not depend on the system. If `f` decays like a stretched
exponential with the exponent `α`, so does `g` with the exponent `α p / (p + 1)`. Michalakis and
Zwolak, arXiv:1109.1588, Section `sec:perturbation`. -/
theorem exists_quasilocal_transformation {p : ℕ} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ)
    (b₀ Kg : ℝ) (kg : ℕ) {f : ℕ → ℝ} (hf : HasRapidDecay f) (hf0 : ∀ r, 0 ≤ f r) {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ g : ℕ → ℝ, HasRapidDecay g ∧ (∀ r, 0 ≤ g r) ∧
      (HasStretchedRate f α → HasStretchedRate g (α * (p / (p + 1)))) ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), IsUniformlyLocal G Φ R vR b₀ Kg kg →
        (∀ i, (Φ.term i).IsHermitian) →
        ∀ (N : ℕ) (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))) (J : ℝ),
        0 ≤ J → J ≤ 1 → (∀ k, (Ψ.term k).IsHermitian) → (∀ k, ‖Ψ.term k‖ ≤ J * f k.2) →
        ∀ s₀ ∈ Set.Icc (0 : ℝ) 1, ∀ P : ℝ → Matrix (Config X) (Config X) ℂ,
        ContinuousOn P (Set.Icc 0 s₀) →
        (∀ s ∈ Set.Icc (0 : ℝ) s₀,
          IsSpectralPatch (Φ.hamiltonian + (s : ℂ) • Ψ.hamiltonian) (P s) δ) →
        ∃ U ∈ unitaryGroup (Config X) ℂ, ∃ (N' : ℕ) (Z : V → ℕ → Matrix (Config X) (Config X) ℂ),
          P s₀ = U * P 0 * Uᴴ ∧
          Uᴴ * (Φ.hamiltonian + (s₀ : ℂ) • Ψ.hamiltonian) * U =
            Φ.hamiltonian + ∑ u, ∑ r ∈ Finset.range N', Z u r ∧
          ∀ u, (∀ r, Z u r ∈ supportedOperators X (graphBall G u r) ∧ (Z u r).IsHermitian ∧
            ‖Z u r‖ ≤ J * g r) ∧ Commute (∑ r ∈ Finset.range N', Z u r) (P 0) := by
  have hα' : 0 < α * (p / (p + 1)) := mul_pos hα (kernelExponent_pos hp)
  have hαα' : α * (p / (p + 1)) ≤ α := mul_le_of_le_one_right hα.le (kernelExponent_le_one p)
  obtain ⟨E₂, hE₂, hE₂a, hE₂0, -, hE₂r, hcut⟩ :=
    exists_norm_filtered_ballPart_sub_le.{uV, uX, uk} hp hδ R vR b₀ Kg kg hf hf0 hα hα1
  obtain ⟨E₃, hE₃, hE₃0, hE₃r, hflow⟩ :=
    exists_norm_perturbedFlow_sub_regionExpectation_le.{uV, uX, uk} hp hδ R vR b₀ Kg kg hf hf0 hα
      hα1
  generalize α * (p / (p + 1)) = α' at hα' hαα' hE₂r hE₃r ⊢
  have hα'1 := hαα'.trans hα1
  set L := ∫ t, |spectralKernel p δ t|
  have hL0 : 0 ≤ L := integral_nonneg fun t ↦ abs_nonneg _
  obtain ⟨D, hD, hDa, hD0, -, hDle, hDr⟩ := (hf.pow_mul (kg + 1)).exists_antitone_majorant
  have hfD (r : ℕ) : ((r : ℝ) + 1) ^ (kg + 1) * f r ≤ D r := (le_abs_self _).trans (hDle r)
  have hfD' (r : ℕ) : f r ≤ D r :=
    (le_mul_of_one_le_left (hf0 r) (one_le_pow₀ (by simp))).trans (hfD r)
  -- the error after the conjugation with the flow
  set E₄ : ℕ → ℝ := fun l ↦ 2 * L * |Kg| * (((l : ℝ) + 1) ^ (kg + 1) * E₃ l) + 2 * E₂ l with hE₄
  have hE₄0 (l : ℕ) : 0 ≤ E₄ l := by
    have := hE₃0 l; have := hE₂0 l
    positivity
  obtain ⟨E, hE, hEa, hE0, hE1, hEle, hEr⟩ := (((hE₃.pow_mul (kg + 1)).const_mul
    (2 * L * |Kg|)).add (hE₂.const_mul 2)).half.exists_antitone_majorant
  refine ⟨fun q ↦ (L + 1) * (2 * (((q : ℝ) + 1) ^ 1 * (E 0 * D (q / 2) + D 0 * E (q / 2)))),
    (hasRapidDecay_shellProfile hD hE).const_mul _, fun q ↦ ?_, fun h ↦
    (hasStretchedRate_shellProfile hα' hα'1
      (hDr _ hα' ((h.of_le_exponent hα' hαα').pow_mul hα' hα'1 _))
      (hEr _ hα' (((((hE₃r h).pow_mul hα' hα'1 _).const_mul _).add
        ((hE₂r h).const_mul 2)).comp_of_le hα' hα'1 fun r ↦ by omega))).const_mul _, ?_⟩
  · have := hE0 0; have := hD0 0; have := hE0 (q / 2); have := hD0 (q / 2)
    positivity
  intro V _ _ X _ _ ι _ T G Φ hΦ hΦh N Ψ J hJ hJ1 hΨh hΨ s₀ hs₀ P hPc hP
  have hHh := isHermitian_pertPath (s₀ := s₀) hΦh hΨh
  have hmem (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) : s * s₀ ∈ Set.Icc (0 : ℝ) s₀ :=
    ⟨mul_nonneg hs.1 hs₀.1, mul_le_of_le_one_left hs₀.1 hs.2⟩
  have hP' (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      IsSpectralPatch (pertPath Ψ Φ s₀ s) (P (s * s₀)) δ := hP _ (hmem s hs)
  have hP'c : ContinuousOn (fun s ↦ P (s * s₀)) (Set.Icc 0 1) :=
    hPc.comp (by fun_prop) hmem
  have hsum : ∑ k, (s₀ : ℂ) • Ψ.term k = (s₀ : ℂ) • Ψ.hamiltonian := by
    rw [LocalInteraction.hamiltonian, Finset.smul_sum]
  obtain ⟨U, hU0, hUu, hU, hPU⟩ := exists_spectralFlow hp hδ (fun s _ ↦ hHh s)
    (fun s _ ↦ hasDerivWithinAt_pertPath (Ψ := Ψ) (Φ := Φ) (s₀ := s₀) (Set.Icc 0 1) s)
    continuousOn_const hP' hP'c
  have hUc : ContinuousOn U (Set.Icc 0 1) := fun s hs ↦ (hU s hs).continuousWithinAt
  -- the operators `X u r` before the rearrangement
  let Y (u : V) (r : ℕ) : Matrix (Config X) (Config X) ℂ :=
    ∫ s in (0 : ℝ)..1, (U s)ᴴ * pertCutoff Ψ p δ Φ s₀ s u r * U s
  obtain ⟨htrans, hcomm⟩ := conj_spectralFlow_eq_add_sum hp hδ
    (K := fun k _ ↦ (s₀ : ℂ) • Ψ.term k) (fun s _ ↦ hHh s)
    (fun s _ ↦ hasDerivWithinAt_pertPath (Ψ := Ψ) (Φ := Φ) (s₀ := s₀) (Set.Icc 0 1) s)
    (fun _ ↦ continuousOn_const) hP' hU0 hUu hU hPU
  have hYn (u : V) (r : ℕ) : ‖Y u r‖ ≤ J * f r * ∫ t, |spectralKernel p δ t| := by
    rw [mul_comm]
    exact norm_integral_conj_filterIntegral_le hp hδ (fun s _ ↦ hHh s) hUu
      fun s _ ↦ norm_smul_ballPart_le hJ hf0 hΨ hs₀ u r
  have hYh (u : V) (r : ℕ) : (Y u r).IsHermitian :=
    isHermitian_integral_conj_filterIntegral p δ U (fun s _ ↦ hHh s)
      fun s _ ↦ isHermitian_smul_ballPart hΨh u r
  have hY0 (u : V) (r : ℕ) (hr : N ≤ r) : Y u r = 0 := by
    simp only [Y, pertCutoff_of_le _ u hr, Matrix.mul_zero, Matrix.zero_mul,
      intervalIntegral.integral_zero]
  have hYloc (u : V) (r l : ℕ) :
      ‖Y u r - regionExpectation (graphNeighborhood G (graphBall G u r) l) (Y u r)‖ ≤
        J * (L + 1) * D r * E l := by
    have hf1 := mul_nonneg hJ (hf0 r)
    refine norm_integral_sub_regionExpectation_le (continuousOn_conj_filterIntegral hp hδ
      (fun s _ ↦ hHh s) continuous_pertPath.continuousOn continuousOn_const hUc) fun s hs ↦ ?_
    refine (norm_conj_sub_regionExpectation_graphBall_le hΦ.card_sphere_le (hUu s hs) hE₃0
      (fun S A hA l ↦ hflow G Φ hΦ hΦh N Ψ J hJ hJ1 hΨh hΨ s₀ hs₀ U hU0 (fun s hs ↦ by
        rw [← hsum]; exact hU s hs) s hs S A hA l)
      (norm_pertCutoff_le hp hδ hΦh hΨh hJ hf0 hΨ hs₀ s u r)
      (fun l ↦ (hcut G Φ hΦ hΦh N Ψ J hJ hJ1 hΨh hΨ s₀ hs₀ s hs u r l).2) l).trans ?_
    calc _ = J * (((r : ℝ) + 1) ^ (kg + 1) * f r) * E₄ (l / 2) := by rw [hE₄]; ring
      _ ≤ J * D r * E l := by
          have := hE₄0 (l / 2)
          have := hD0 r
          gcongr
          exacts [hfD r, (le_abs_self _).trans (hEle l)]
      _ ≤ _ := by
          have := hE0 l
          have := hD0 r
          gcongr
          exact le_mul_of_one_le_right hJ (le_add_of_nonneg_left hL0)
  have hZ (u : V) : ∑ q ∈ Finset.range (N + Fintype.card V), ballShell G u (Y u) q =
      ∑ r ∈ Finset.range N, Y u r := sum_ballShell hE.tendsto_zero (hY0 u) (hYloc u)
  refine ⟨U 1, hUu 1 (Set.right_mem_Icc.mpr zero_le_one), N + Fintype.card V,
    fun u ↦ ballShell G u (Y u), ?_, ?_, fun u ↦ ⟨fun q ↦ ⟨ballShell_mem_supportedOperators _ _ _ _,
      isHermitian_ballShell (hYh u) q, ?_⟩, ?_⟩⟩
  · simpa using hPU 1 (Set.right_mem_Icc.mpr zero_le_one)
  · have h0 : pertPath Ψ Φ s₀ 0 = Φ.hamiltonian := by simp [pertPath]
    have h1 : pertPath Ψ Φ s₀ 1 = Φ.hamiltonian + (s₀ : ℂ) • Ψ.hamiltonian := by simp [pertPath]
    rw [h0, h1] at htrans
    rw [htrans, Finset.sum_congr rfl fun u _ ↦ hZ u]
    exact congrArg _ (sum_apply_term Ψ fun M ↦ ∫ s in (0 : ℝ)..1,
      (U s)ᴴ * filterIntegral p δ (pertPath Ψ Φ s₀ s) ((s₀ : ℂ) • M) * U s)
  · refine (norm_ballShell_le (by positivity) hDa hD0 hEa hE0 hE1 (fun r ↦ (hYn u r).trans ?_)
      (hYloc u) q).trans_eq (by ring)
    calc J * f r * L ≤ J * D r * (L + 1) := by
          have := hD0 r
          gcongr
          exacts [hfD' r, (lt_add_one L).le]
      _ = _ := by ring
  · rw [hZ u]
    refine Commute.sum_left _ _ _ fun r hr ↦ ?_
    have h := hcomm (u, ⟨r, Finset.mem_range.mp hr⟩)
    simp only [zero_mul] at h
    simpa only [Y, pertCutoff, ballPart, dite_eq_left (Finset.mem_range.mp hr)] using h

end ManyBody
