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
import QICLean.ManyBody.Hamiltonian.SpectralFlow.PowerDecayLocality
import QICLean.ManyBody.Hamiltonian.SpectralFlow.Unitary
import QICLean.Spectral.Filter.FilterLocality
import QICLean.ManyBody.Dynamics.QuasiLocalConjugation
import QICLean.ManyBody.Dynamics.DecayFunction.RapidDecay
import QICLean.ManyBody.Dynamics.RapidDecay
import QICLean.ManyBody.Dynamics.DecayPropagationLocalization
import QICLean.ManyBody.Dynamics.PowerDecay
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval
import QICLean.ManyBody.Dynamics.TailPropagation
import QICLean.ManyBody.Dynamics.DecayFunction.Neighborhoods
import QICLean.ManyBody.Dynamics.DyadicShell

/-!
# The quasi-local transformation of a perturbed Hamiltonian

Let `H₀` be the Hamiltonian of a uniformly local interaction and let `V = ∑ₖ Vₖ` be a perturbation
with terms on balls, of norm at most `J f r`, where `f` decays like a sufficiently large power.
Suppose that the path `H₀ + s V`, `0 ≤ s ≤ s₀`, has a continuous family of spectral patches `P(s)`
with a uniform separation. The unitary `U` of the spectral flow satisfies `P(s₀) = U P(0) Uᴴ` and
`Uᴴ (H₀ + s₀ V) U = H₀ + ∑_u Y u`, where `Y u` commutes with `P(0)`, has norm at most `J g 0`, and
is localized on the balls `B_r(u)` up to `J g r`. The function `g` does not depend on the system.
If `f` decays with the exponent `q`, then `g` decays with every exponent below `q - 2 D - 1`, where
`D = kg + 1` bounds the growth of the balls. If `f` decays rapidly or like a stretched exponential,
so does `g`, in the latter case with a smaller exponent.

The operator `Y u` is `∫₀¹ U(s)ᴴ F(H₀ + s s₀ V, s₀ V_u) U(s) ds`, where `F` is the spectral cutoff
and `V_u` is the sum of the terms of `V` with the centre `u`. Michalakis and Zwolak compare instead
the transformed terms of `H₀ + s V` with the terms of `H₀`. The present form has the factor `J` from
the start and does not use that comparison.

Only the decomposition over radii that are powers of two occurs, and the terms of large radius are
estimated by their norms. In this way one factor of the number of sites of a ball is lost for the
filtered terms, one for the flow, and none for the conjugation.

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

/-- The sum of the terms of a perturbation on balls with the centre `u`. -/
private def sitePart (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))) (u : V) :
    Matrix (Config X) (Config X) ℂ :=
  ∑ r, Ψ.term (u, r)

variable (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ)))

private theorem sum_smul_sitePart (s₀ : ℝ) :
    ∑ u, (s₀ : ℂ) • sitePart Ψ u = (s₀ : ℂ) • Ψ.hamiltonian := by
  rw [LocalInteraction.hamiltonian, Fintype.sum_prod_type, Finset.smul_sum]
  rfl

private theorem smul_sitePart (s₀ : ℝ) (u : V) :
    (s₀ : ℂ) • sitePart Ψ u = ∑ r, (s₀ : ℂ) • Ψ.term (u, r) :=
  Finset.smul_sum

private theorem isHermitian_smul_sitePart (hΨ : ∀ k, (Ψ.term k).IsHermitian) (s₀ : ℝ) (u : V) :
    ((s₀ : ℂ) • sitePart Ψ u).IsHermitian :=
  (isSelfAdjoint_sum _ fun r _ ↦ (hΨ (u, r)).isSelfAdjoint).isHermitian.smul
    (Complex.conj_ofReal _)

/-- The perturbed Hamiltonian is the Hamiltonian of the two interactions together. -/
private theorem hamiltonian_append_smul {ι : Type*} [Fintype ι] {T : ι → Finset V}
    (Φ : Interaction X T) (s : ℝ) :
    (Φ.append (s • Ψ)).hamiltonian = Φ.hamiltonian + (s : ℂ) • Ψ.hamiltonian := by
  rw [Interaction.hamiltonian_append, LocalInteraction.hamiltonian_smul,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

/-- The path `H₀ + s s₀ V`, `0 ≤ s ≤ 1`. -/
private noncomputable def pertPath {ι : Type*} [Fintype ι] {T : ι → Finset V}
    (Φ : Interaction X T) (s₀ s : ℝ) : Matrix (Config X) (Config X) ℂ :=
  Φ.hamiltonian + ((s * s₀ : ℝ) : ℂ) • Ψ.hamiltonian

variable {Ψ} {ι : Type*} [Fintype ι] {T : ι → Finset V} {Φ : Interaction X T} {s₀ : ℝ}

private theorem isHermitian_pertPath (hΦ : ∀ i, (Φ.term i).IsHermitian)
    (hΨ : ∀ k, (Ψ.term k).IsHermitian) (s : ℝ) : (pertPath Ψ Φ s₀ s).IsHermitian :=
  (Interaction.isHermitian_hamiltonian hΦ).add
    ((Interaction.isHermitian_hamiltonian hΨ).smul (Complex.conj_ofReal _))

private theorem continuous_pertPath : Continuous (pertPath Ψ Φ s₀) := by
  unfold pertPath
  fun_prop

private theorem hasDerivWithinAt_pertPath (S : Set ℝ) (s : ℝ) :
    HasDerivWithinAt (pertPath Ψ Φ s₀) (∑ u, (s₀ : ℂ) • sitePart Ψ u) S s := by
  have h := ((((hasDerivAt_id s).mul_const s₀).ofReal_comp).smul_const
    Ψ.hamiltonian).const_add Φ.hamiltonian
  rw [one_mul] at h
  rw [sum_smul_sitePart]
  exact h.hasDerivWithinAt

end Terms

universe uV uX uk

/-- The factor `|S| + 1` of the localization error, for a ball `S`, is bounded by a power of the
radius. -/
private theorem card_graphBall_add_one_le {V : Type*} [Fintype V] {G : SimpleGraph V} {Kg : ℝ}
    {kg : ℕ} (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg) (u : V) (r : ℕ) :
    ((graphBall G u r).card : ℝ) + 1 ≤ ((r : ℝ) + 1) ^ (kg + 1) * (|Kg| + 1) := by
  have h1 : (1 : ℝ) ≤ ((r : ℝ) + 1) ^ (kg + 1) := one_le_pow₀ (by simp)
  have h2 := card_graphBall_le_of_card_sphere_le hG u r
  linarith

/-- **The filtered perturbation at one site.** Let `V_u` be the sum of the terms of the perturbation
with the centre `u`. The generator `D(H₀ + s s₀ V, s₀ V_u)` and the filtered operator
`F(H₀ + s s₀ V, s₀ V_u)` have norm at most `J h 0`, and are localized on the balls `B_r(u)` up to
`J h r`. -/
private theorem exists_norm_filtered_sitePart_sub_le {p : ℕ} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ)
    (R vR : ℕ) (b₀ Kg : ℝ) (kg : ℕ) {f : ℕ → ℝ} {q ν : ℝ} (hf : HasPowerDecay f q)
    (hf0 : ∀ r, 0 ≤ f r) (hq : 3 * ((kg : ℝ) + 1) + 1 < q) (hν0 : 0 ≤ ν) (hν : ν < q - (kg + 2))
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ h : ℕ → ℝ, Antitone h ∧ (∀ r, 0 ≤ h r) ∧ HasPowerDecay h ν ∧
      (HasRapidDecay f → HasRapidDecay h) ∧
      (HasStretchedRate f α → HasStretchedRate h (α * (p / (p + 1)))) ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), IsUniformlyLocal G Φ R vR b₀ Kg kg →
        (∀ i, (Φ.term i).IsHermitian) →
        ∀ (N : ℕ) (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))) (J : ℝ),
        0 ≤ J → J ≤ 1 → (∀ k, (Ψ.term k).IsHermitian) → (∀ k, ‖Ψ.term k‖ ≤ J * f k.2) →
        ∀ s₀ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u : V,
          ∀ D ∈ ({spectralFlowGenerator p δ (pertPath Ψ Φ s₀ s) ((s₀ : ℂ) • sitePart Ψ u),
            filterIntegral p δ (pertPath Ψ Φ s₀ s) ((s₀ : ℂ) • sitePart Ψ u)} :
              Set (Matrix (Config X) (Config X) ℂ)),
            ‖D‖ ≤ J * h 0 ∧ ∀ r : ℕ, ‖D - regionExpectation (graphBall G u r) D‖ ≤ J * h r := by
  have hα' : 0 < α * (p / (p + 1)) := mul_pos hα (kernelExponent_pos hp)
  have hαα' : α * (p / (p + 1)) ≤ α := mul_le_of_le_one_right hα.le (kernelExponent_le_one p)
  obtain ⟨E₀, hE₀0, hE₀, hE₀r, hE₀s, hgen⟩ :=
    exists_norm_spectralFlowGenerator_sub_le_of_hasPowerDecay.{uV, uX, uk} hp hδ R vR b₀ Kg kg hf
      hf0 hq hν hα hα1
  obtain ⟨E, hEa, hE0, -, hEle, hE, hEr, hEs⟩ :=
    (hE₀.const_mul (|Kg| + 1)).exists_antitone_majorant hν0
  -- the tails of the terms
  have hkg : (0 : ℝ) ≤ kg := Nat.cast_nonneg _
  obtain ⟨B, -, hB⟩ := exists_sum_Ico_pow_mul_le hf (k := kg + 1) (by push_cast; linarith)
  simp only [abs_of_nonneg (hf0 _)] at hB
  obtain ⟨φ, hφa, hφ0, hφt, hφ, hφr, hφs⟩ := exists_antitone_tail_of_sum_le
    (fun r ↦ mul_nonneg (by positivity) (hf0 r)) hB
  have hφt' (r M : ℕ) : ∑ j ∈ Finset.Ico r M, f j ≤ φ r :=
    (Finset.sum_le_sum fun j _ ↦ le_mul_of_one_le_left (hf0 j) (one_le_pow₀ (by simp))).trans
      (hφt r M)
  set L := max (∫ t, |spectralFlowKernel p δ t|) (∫ t, |spectralKernel p δ t|)
  have hL0 : 0 ≤ L := (integral_nonneg fun t ↦ abs_nonneg _).trans (le_max_left _ _)
  have hφν : HasPowerDecay φ ν := hφ.of_le (by push_cast; linarith)
  refine ⟨fun r ↦ 2 * (φ 0 * E (r / 2) + L * φ (r / 2)), fun a b hab ↦ ?_, fun r ↦ ?_,
    (((hE.comp_of_le (φ := fun r ↦ r / 2) (K := 2) hν0 fun r ↦ by omega).const_mul _).add
      ((hφν.comp_of_le (φ := fun r ↦ r / 2) (K := 2) hν0 fun r ↦ by omega).const_mul _)).const_mul
      2,
    fun hr ↦ (((hEr ((hE₀r hr).const_mul _)).half.const_mul _).add
      ((hφr (hr.pow_mul _)).half.const_mul _)).const_mul 2, fun hr ↦ ?_, ?_⟩
  · have h1 := hEa (Nat.div_le_div_right (c := 2) hab)
    have h2 := hφa (Nat.div_le_div_right (c := 2) hab)
    have := hφ0 0
    beta_reduce
    gcongr
  · have := hφ0 0; have := hE0 (r / 2); have := hφ0 (r / 2)
    positivity
  · have h1 := hEs _ hα' ((hE₀s hr).const_mul _)
    have h2 := (hφs α hα hα1 (hr.pow_mul hα hα1 _)).of_le_exponent hα' hαα'
    exact (((h1.comp_of_le hα' (hαα'.trans hα1) fun r ↦ by omega).const_mul _).add
      ((h2.comp_of_le hα' (hαα'.trans hα1) fun r ↦ by omega).const_mul _)).const_mul 2
  intro V _ _ X _ _ ι _ T G Φ hΦ hΦh N Ψ J hJ hJ1 hΨh hΨ s₀ hs₀ s hs u
  have hH := isHermitian_pertPath (s₀ := s₀) hΦh hΨh s
  have hn (r : Fin N) : ‖(s₀ : ℂ) • Ψ.term (u, r)‖ ≤ J * f r := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs₀.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs₀.2).trans (hΨ _)
  have hss : |s * s₀| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hs.1 hs₀.1)]
    exact (mul_le_of_le_one_left hs₀.1 hs.2).trans hs₀.2
  have hloc (r : Fin N) (l : ℕ) := hgen G Φ hΦ hΦh N ((s * s₀) • Ψ)
    (fun k ↦ LocalInteraction.isHermitian_smul_term _ (hΨh k))
    (fun k ↦ by
      rw [LocalInteraction.norm_smul_term]
      exact (mul_le_of_le_one_left (norm_nonneg _) hss).trans
        ((hΨ k).trans (mul_le_of_le_one_left (hf0 _) hJ1)))
    (graphBall G u r) ((s₀ : ℂ) • Ψ.term (u, r))
    (Subalgebra.smul_mem _ (Ψ.mem (u, r)) _) l
  rw [hamiltonian_append_smul] at hloc
  have hb (r : Fin N) (l : ℕ) : ‖(s₀ : ℂ) • Ψ.term (u, r)‖ * ((graphBall G u r).card + 1) * E₀ l ≤
      J * (((r : ℕ) : ℝ) + 1) ^ (kg + 1) * f r * E l := by
    have hf1 := mul_nonneg hJ (hf0 r)
    have hE₀l := hE₀0 l
    calc _ ≤ J * f r * ((((r : ℕ) : ℝ) + 1) ^ (kg + 1) * (|Kg| + 1)) * E₀ l := by
          gcongr
          exacts [hn r, card_graphBall_add_one_le hΦ.card_sphere_le u r]
      _ = J * f r * (((r : ℕ) : ℝ) + 1) ^ (kg + 1) * ((|Kg| + 1) * E₀ l) := by ring
      _ ≤ J * f r * (((r : ℕ) : ℝ) + 1) ^ (kg + 1) * E l := by
          gcongr
          exact (le_abs_self _).trans (hEle l)
      _ = _ := by ring
  -- the sum over the radii
  have hsum (Y : Fin N → Matrix (Config X) (Config X) ℂ) (hYn : ∀ r, ‖Y r‖ ≤ L * (J * f r))
      (hYl : ∀ (r : Fin N) (l : ℕ),
        ‖Y r - regionExpectation (graphNeighborhood G (graphBall G u r) l) (Y r)‖ ≤
          J * (((r : ℕ) : ℝ) + 1) ^ (kg + 1) * f r * E l) :
      ‖∑ r, Y r‖ ≤ J * (2 * (φ 0 * E (0 / 2) + L * φ (0 / 2))) ∧
      ∀ r : ℕ, ‖∑ r, Y r - regionExpectation (graphBall G u r) (∑ r, Y r)‖ ≤
        J * (2 * (φ 0 * E (r / 2) + L * φ (r / 2))) := by
    have h1 (r M : ℕ) : ∑ j ∈ Finset.Ico r M, L * (J * f j) ≤ J * (L * φ r) := by
      simp only [← mul_assoc, mul_comm J L]
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hφt' r M) (mul_nonneg hL0 hJ)
    refine ⟨?_, fun r ↦ ?_⟩
    · refine (norm_sum_le_of_le _ fun r _ ↦ hYn r).trans ?_
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ L * (J * f r)), Finset.range_eq_Ico]
      refine (h1 0 N).trans (mul_le_mul_of_nonneg_left ?_ hJ)
      have h2 := mul_nonneg (hφ0 0) (hE0 0)
      have h3 := mul_nonneg hL0 (hφ0 0)
      rw [Nat.zero_div]
      linarith
    · refine (norm_sum_sub_regionExpectation_graphBall_le
        (a := fun r ↦ L * (J * f r)) (b := fun r ↦ J * ((r : ℝ) + 1) ^ (kg + 1) * f r)
        (fun r ↦ mul_nonneg (by positivity) (hf0 r)) hEa hE0 hYn hYl r).trans ?_
      have h2 : ∑ r ∈ Finset.range N, J * ((r : ℝ) + 1) ^ (kg + 1) * f r ≤ J * φ 0 := by
        simp only [mul_assoc]
        rw [← Finset.mul_sum, Finset.range_eq_Ico]
        exact mul_le_mul_of_nonneg_left (hφt 0 N) hJ
      have h3 := mul_le_mul_of_nonneg_right h2 (hE0 (r / 2))
      have h4 := h1 (r / 2) N
      linarith
  rintro D (rfl | rfl)
  · rw [smul_sitePart, spectralFlowGenerator_sum hp hδ hH]
    refine hsum _ (fun r ↦ (norm_spectralFlowGenerator_le hp hδ hH _).trans ?_)
      fun r l ↦ (hloc r l).1.trans (hb r l)
    exact mul_le_mul (le_max_left _ _) (hn r) (norm_nonneg _) hL0
  · rw [smul_sitePart, filterIntegral_finset_sum hp hδ hH]
    refine hsum _ (fun r ↦ (norm_filterIntegral_le hp hδ hH _).trans ?_)
      fun r l ↦ (hloc r l).2.trans (hb r l)
    exact mul_le_mul (le_max_right _ _) (hn r) (norm_nonneg _) hL0

/-- `2^α (c / 4) < c` for `0 < α ≤ 1`: the loss of rate that `exists_hasDecayBound_graphBall`
admits. -/
private theorem two_rpow_mul_quarter_lt {c α : ℝ} (hc : 0 < c) (hα1 : α ≤ 1) :
    (2 : ℝ) ^ α * (c / 4) < c := by
  calc (2 : ℝ) ^ α * (c / 4) ≤ 2 * (c / 4) := by
        gcongr
        exact (Real.rpow_le_rpow_of_exponent_le one_le_two hα1).trans_eq (Real.rpow_one 2)
    _ < c := by linarith

/-- **Locality of the evolution by an interaction on balls.** If the terms on the balls `B_r(u)`
have norm at most `g r`, and the tails of `∑_r (r + 1)^{kg + 1} g r` decay with the exponent
`a > kg + 1`, the evolution at the times in `[0, 1]` moves an operator on `S` into the
neighbourhoods of `S` up to `‖A‖ |S| E l`, where `E` decays with the given exponent `ν < a`. Rapid
decay and a stretched-exponential rate of `g` are kept. -/
private theorem exists_norm_ballPropagator_sub_regionExpectation_le (Kg : ℝ) (kg : ℕ) {g : ℕ → ℝ}
    (hg0 : ∀ r, 0 ≤ g r) {B a ν : ℝ}
    (hg : ∀ R N : ℕ, ∑ r ∈ Finset.Ico R N, ((r : ℝ) + 1) ^ (kg + 1) * g r ≤
      B / ((R : ℝ) + 1) ^ a) (ha : (kg : ℝ) + 1 < a) (hν : ν < a) {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) :
    ∃ E : ℕ → ℝ, (∀ l, 0 ≤ E l) ∧ HasPowerDecay E ν ∧ (HasRapidDecay g → HasRapidDecay E) ∧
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
    obtain ⟨C₅, hC₅, hprop⟩ :=
        exists_norm_propagator_sub_regionExpectation_le.{uV, max uV uX, uV} Kg kg
      C₄ (by positivity : 0 < cg / 4) hα hα1
    have hE : HasStretchedRate (fun l : ℕ ↦ C₄ * (C₅ * Real.exp (-(cg / 4 * (l : ℝ) ^ α)))) α :=
      ((hasStretchedRate_exp_rpow (by positivity) α).const_mul C₅).const_mul C₄
    refine ⟨_, fun l ↦ by positivity,
      hasRapidDecay_iff_forall_hasPowerDecay.mp (hE.hasRapidDecay hα) ν,
      fun _ ↦ hE.hasRapidDecay hα, fun _ ↦ hE, ?_⟩
    intro V _ _ X _ _ G hG N Ω hΩh hΩc hΩ U hU0 hU S A hA l t ht
    refine (hprop G hG Ω (fun k ↦ g k.2) C₄ hC₄.le le_rfl hΩh hΩc hΩ ?_ U hU0 hU S A hA l t
      ht).trans_eq (by ring)
    simpa using hdec G hG 1 zero_le_one N (fun k ↦ g k.2) fun k ↦ by
      simpa using (le_abs_self _).trans (hgr k.2)
  · obtain ⟨φ, -, hφ0, hφs, hφ, hφr, -⟩ := exists_antitone_tail_of_sum_le
      (fun r ↦ mul_nonneg (by positivity) (hg0 r)) hg
    obtain ⟨B', hB', hφB⟩ := hφ.exists_nonneg_bound
    obtain ⟨C, hC, hprop⟩ :=
      exists_norm_propagator_sub_regionExpectation_le_of_tail.{uV, uX} Kg kg hB' ha
    obtain ⟨E, ρ, hE0, hE, hEr, hle⟩ := hφ.exists_cutoff_profile hφ0
      ((by positivity : (0 : ℝ) < kg + 1).trans ha) hν hC.le one_pos one_pos
    simp only [Real.rpow_one, one_mul] at hle
    refine ⟨E, hE0, hE, fun h ↦ hEr (hφr (h.pow_mul _)), fun h ↦ absurd h hr, ?_⟩
    intro V _ _ X _ _ G hG N Ω hΩh hΩc hΩ U hU0 hU S A hA l t ht
    exact (hprop G hG hg0 hφs (fun R ↦ (le_abs_self _).trans (hφB R)) N Ω hΩh hΩc hΩ U hU0 hU S A
      hA l (ρ l) t ht).trans (mul_le_mul_of_nonneg_left (hle l) (by positivity))

/-- A dyadic weight decays rapidly if the localization error does. -/
private theorem hasRapidDecay_dyadicWeight {h : ℕ → ℝ} (h0 : ∀ r, 0 ≤ h r) (hh : HasRapidDecay h) :
    HasRapidDecay (dyadicWeight h) :=
  (hh.half.const_mul 2).mono fun r ↦ by
    rw [abs_of_nonneg (dyadicWeight_nonneg h0 r)]
    exact (dyadicWeight_le h0 r).trans (le_abs_self _)

private theorem hasStretchedRate_dyadicWeight {h : ℕ → ℝ} (h0 : ∀ r, 0 ≤ h r) {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (hh : HasStretchedRate h α) : HasStretchedRate (dyadicWeight h) α :=
  ((hh.comp_of_le hα hα1 (φ := fun r ↦ r / 2) fun r ↦ by omega).const_mul 2).mono fun r ↦ by
    rw [abs_of_nonneg (dyadicWeight_nonneg h0 r)]
    exact (dyadicWeight_le h0 r).trans (le_abs_self _)

/-- **Locality of the flow of a perturbed Hamiltonian.** The propagator of the generator
`D(H₀ + s s₀ V, s₀ V)` moves an operator on `S` into the neighbourhoods of `S` up to an error
`‖A‖ |S| E l`, where `E` does not depend on the system. If the norms `f` of the terms of the
perturbation decay with the exponent `q > 3 (kg + 1) + 1`, then `E` decays with the given exponent
`ν < q - (2 kg + 3)`. It decays rapidly if `f` does. If `f` decays like a stretched exponential with
the exponent `α`, so does `E` with the exponent `α p / (p + 1)`. Michalakis and Zwolak,
arXiv:1109.1588, Lemma `lemma:local`. -/
theorem exists_norm_perturbedFlow_sub_regionExpectation_le {p : ℕ} (hp : 1 ≤ p) {δ : ℝ}
    (hδ : 0 < δ) (R vR : ℕ) (b₀ Kg : ℝ) (kg : ℕ) {f : ℕ → ℝ} {q ν : ℝ} (hf : HasPowerDecay f q)
    (hf0 : ∀ r, 0 ≤ f r) (hq : 3 * ((kg : ℝ) + 1) + 1 < q) (hν : ν < q - (2 * kg + 3)) {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ E : ℕ → ℝ, (∀ l, 0 ≤ E l) ∧ HasPowerDecay E ν ∧ (HasRapidDecay f → HasRapidDecay E) ∧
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
  have hkg : (0 : ℝ) ≤ kg := Nat.cast_nonneg _
  obtain ⟨μ, hμ, hμq⟩ : ∃ μ, max (ν + (kg + 1)) (2 * (kg + 1)) < μ ∧ μ < q - (kg + 2) :=
    exists_between (max_lt (by linarith) (by linarith))
  obtain ⟨hμ1, hμ2⟩ := max_lt_iff.mp hμ
  obtain ⟨h, hha, hh0, hh, hhr, hhs, hD⟩ := exists_norm_filtered_sitePart_sub_le.{uV, uX, uk} hp hδ
    R vR b₀ Kg kg hf hf0 hq (by linarith) hμq hα hα1
  generalize α * (p / (p + 1)) = α' at hα' hαα' hhs ⊢
  obtain ⟨B, -, hB⟩ := hh.exists_sum_dyadicWeight_le hh0 (k := kg + 1) (by push_cast; linarith)
  obtain ⟨E, hE0, hE, hEr, hEs, hprop⟩ :=
    exists_norm_ballPropagator_sub_regionExpectation_le.{uV, uX} Kg kg (dyadicWeight_nonneg hh0) hB
      (by push_cast; linarith) (ν := ν) (by push_cast; linarith) hα' (hαα'.trans hα1)
  refine ⟨E, hE0, hE, fun hr ↦ hEr (hasRapidDecay_dyadicWeight hh0 (hhr hr)),
    fun hr ↦ hEs (hasStretchedRate_dyadicWeight hh0 hα' (hαα'.trans hα1) (hhs hr)), ?_⟩
  intro V _ _ X _ _ ι _ T G Φ hΦ hΦh N Ψ J hJ hJ1 hΨh hΨ s₀ hs₀ U hU0 hU s hs S A hA l
  have hH (s : ℝ) := isHermitian_pertPath (s₀ := s₀) hΦh hΨh s
  -- the generator as an interaction on balls
  let D (s : ℝ) (u : V) := spectralFlowGenerator p δ (pertPath Ψ Φ s₀ s) ((s₀ : ℂ) • sitePart Ψ u)
  have hDb (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) (u : V) :=
    hD G Φ hΦ hΦh N Ψ J hJ hJ1 hΨh hΨ s₀ hs₀ s hs u (D s u) (Or.inl rfl)
  let Ω (s : ℝ) : Interaction X
      (fun k : V × Fin (2 * Fintype.card V + 1) ↦ graphBall G k.1 (k.2 : ℕ)) :=
    ⟨fun k ↦ dyadicShell G k.1 (D s k.1) k.2, fun k ↦ dyadicShell_mem_supportedOperators _ _ _ _⟩
  have hΩH (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) : (Ω s).hamiltonian =
      spectralFlowGenerator p δ (pertPath Ψ Φ s₀ s) ((s₀ : ℂ) • Ψ.hamiltonian) := by
    rw [← sum_smul_sitePart, spectralFlowGenerator_sum hp hδ (hH s), LocalInteraction.hamiltonian,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← sum_dyadicShell_eq_self (A := spectralFlowGenerator p δ _ _)
      ((hh.const_mul J).tendsto_zero (by linarith)) (hDb s hs u).2]
    exact Fin.sum_univ_eq_sum_range (fun r ↦ dyadicShell G u (D s u) r) _
  exact hprop G hΦ.card_sphere_le _ Ω
    (fun s hs k ↦ isHermitian_dyadicShell _ _ (isHermitian_spectralFlowGenerator p δ (hH s)
      (isHermitian_smul_sitePart Ψ hΨh s₀ k.1)) _)
    (fun k ↦ (continuous_dyadicShell _ _ _).comp_continuousOn (continuousOn_spectralFlowGenerator hp
      hδ (fun s _ ↦ hH s) continuous_pertPath.continuousOn continuousOn_const))
    (fun s hs k ↦ (norm_dyadicShell_le hJ hh0 hha (hDb s hs k.1).1 (hDb s hs k.1).2 _).trans
      (mul_le_of_le_one_left (dyadicWeight_nonneg hh0 _) hJ1))
    U hU0 (fun s hs ↦ by rw [hΩH s hs]; exact hU s hs) S A hA l s hs

/-- An integral over `[0, 1]` of operators with a uniform localization error has the same
localization error. -/
theorem norm_integral_sub_regionExpectation_le {V : Type*} [Fintype V] [DecidableEq V]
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
terms of norm at most `J f r`, where `J ≤ 1` and `f` decays with an exponent `q > 3 (kg + 1) + 1`.
If `H₀ + s V` has a continuous family of spectral patches `P(s)`, `0 ≤ s ≤ s₀`, with separation `δ`,
there is a unitary `U` with `P(s₀) = U P(0) Uᴴ` that transforms `H₀ + s₀ V` into `H₀ + ∑_u Y u`. The
Hermitian operator `Y u` commutes with `P(0)`, has norm at most `J g 0`, and is localized on the
balls `B_r(u)` up to `J g r`. The function `g` does not depend on the system. It decays with the
given exponent `ν < q - (2 kg + 3)`, and rapidly if `f` does. If `f` decays like a stretched
exponential with the exponent `α`, so does `g` with the exponent `α p / (p + 1)`. A matrix that
commutes with `H₀` and with every term of `V` commutes with every `Y u`. Michalakis and
Zwolak, arXiv:1109.1588, Section `sec:perturbation`. -/
theorem exists_quasilocal_transformation {p : ℕ} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ)
    (b₀ Kg : ℝ) (kg : ℕ) {f : ℕ → ℝ} {q ν : ℝ} (hf : HasPowerDecay f q) (hf0 : ∀ r, 0 ≤ f r)
    (hq : 3 * ((kg : ℝ) + 1) + 1 < q) (hν : ν < q - (2 * kg + 3)) {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) :
    ∃ g : ℕ → ℝ, Antitone g ∧ (∀ r, 0 ≤ g r) ∧ HasPowerDecay g ν ∧
      (HasRapidDecay f → HasRapidDecay g) ∧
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
        ∃ U ∈ unitaryGroup (Config X) ℂ, ∃ Y : V → Matrix (Config X) (Config X) ℂ,
          P s₀ = U * P 0 * Uᴴ ∧
          Uᴴ * (Φ.hamiltonian + (s₀ : ℂ) • Ψ.hamiltonian) * U = Φ.hamiltonian + ∑ u, Y u ∧
          (∀ M : Matrix (Config X) (Config X) ℂ, Commute M Φ.hamiltonian →
            (∀ k, Commute M (Ψ.term k)) → ∀ u, Commute M (Y u)) ∧
          ∀ u, (Y u).IsHermitian ∧ Commute (Y u) (P 0) ∧ ‖Y u‖ ≤ J * g 0 ∧
            ∀ r : ℕ, ‖Y u - regionExpectation (graphBall G u r) (Y u)‖ ≤ J * g r := by
  have hα' : 0 < α * (p / (p + 1)) := mul_pos hα (kernelExponent_pos hp)
  have hαα' : α * (p / (p + 1)) ≤ α := mul_le_of_le_one_right hα.le (kernelExponent_le_one p)
  have hkg : (0 : ℝ) ≤ kg := Nat.cast_nonneg _
  -- a nonnegative exponent
  set ν' := max ν 0
  have hν'0 : 0 ≤ ν' := le_max_right _ _
  have hν' : ν' < q - (2 * kg + 3) := max_lt hν (by linarith)
  obtain ⟨μ, hμ, hμq⟩ : ∃ μ, ν' + (kg + 1) < μ ∧ μ < q - (kg + 2) := exists_between (by linarith)
  obtain ⟨h, hha, hh0, hh, hhr, hhs, hW⟩ := exists_norm_filtered_sitePart_sub_le.{uV, uX, uk} hp hδ
    R vR b₀ Kg kg hf hf0 hq (by linarith) hμq hα hα1
  obtain ⟨E, hE0, hE, hEr, hEs, hflow⟩ :=
    exists_norm_perturbedFlow_sub_regionExpectation_le.{uV, uX, uk} hp hδ R vR b₀ Kg kg hf hf0 hq
      hν' hα hα1
  generalize α * (p / (p + 1)) = α' at hα' hαα' hhs hEs ⊢
  have hα'1 := hαα'.trans hα1
  obtain ⟨B, hB0, hB⟩ := hh.exists_sum_dyadicWeight_le hh0 (k := kg + 1) (by push_cast; linarith)
  obtain ⟨g, hga, hg0, -, hgle, hg, hgr, hgs⟩ :=
    ((((hE.comp_of_le (φ := fun r ↦ r / 2) (K := 2) hν'0 fun r ↦ by omega).const_mul
      (|Kg| * B)).add ((hh.of_le (q := ν') (by linarith)).comp_of_le (φ := fun r ↦ r / 4) (K := 4)
        hν'0 fun r ↦ by omega)).const_mul 2).exists_antitone_majorant hν'0
  refine ⟨g, hga, hg0, hg.of_le (le_max_left _ _), fun hr ↦ hgr (((((hEr hr).half.const_mul _).add
    ((hhr hr).div_two_pow 2)).const_mul 2)), fun hr ↦ hgs α' hα' ?_, ?_⟩
  · have h1 : HasStretchedRate (fun r ↦ h (r / 4)) α' := by
      simpa only [Nat.div_div_eq_div_mul] using
        ((hhs hr).comp_of_le hα' hα'1 (φ := fun r ↦ r / 2) fun r ↦ by omega).comp_of_le hα' hα'1
          (φ := fun r ↦ r / 2) fun r ↦ by omega
    exact ((((hEs hr).comp_of_le hα' hα'1 fun r ↦ by omega).const_mul _).add h1).const_mul 2
  have hgle' (r : ℕ) : 2 * (|Kg| * B * E (r / 2) + h (r / 4)) ≤ g r :=
    (le_abs_self _).trans (hgle r)
  intro V _ _ X _ _ ι _ T G Φ hΦ hΦh N Ψ J hJ hJ1 hΨh hΨ s₀ hs₀ P hPc hP
  have hHh (s : ℝ) := isHermitian_pertPath (s₀ := s₀) hΦh hΨh s
  have hmem (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) : s * s₀ ∈ Set.Icc (0 : ℝ) s₀ :=
    ⟨mul_nonneg hs.1 hs₀.1, mul_le_of_le_one_left hs₀.1 hs.2⟩
  have hP' (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      IsSpectralPatch (pertPath Ψ Φ s₀ s) (P (s * s₀)) δ := hP _ (hmem s hs)
  obtain ⟨U, hU0, hUu, hU, hPU⟩ := exists_spectralFlow hp hδ (fun s _ ↦ hHh s)
    (fun s _ ↦ hasDerivWithinAt_pertPath (Ψ := Ψ) (Φ := Φ) (s₀ := s₀) (Set.Icc 0 1) s)
    continuousOn_const hP' (hPc.comp (by fun_prop) hmem)
  have hUc : ContinuousOn U (Set.Icc 0 1) := fun s hs ↦ (hU s hs).continuousWithinAt
  obtain ⟨htrans, hcomm⟩ := conj_spectralFlow_eq_add_sum hp hδ
    (K := fun u _ ↦ (s₀ : ℂ) • sitePart Ψ u) (fun s _ ↦ hHh s)
    (fun s _ ↦ hasDerivWithinAt_pertPath (Ψ := Ψ) (Φ := Φ) (s₀ := s₀) (Set.Icc 0 1) s)
    (fun _ ↦ continuousOn_const) hP' hU0 hUu hU hPU
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.mpr zero_le_one
  refine ⟨U 1, hUu 1 h1, fun u ↦ ∫ s in (0 : ℝ)..1,
    (U s)ᴴ * filterIntegral p δ (pertPath Ψ Φ s₀ s) ((s₀ : ℂ) • sitePart Ψ u) * U s,
    by simpa using hPU 1 h1, by simpa [pertPath] using htrans, fun M hM hMΨ u ↦ ?_, fun u ↦
    ⟨isHermitian_integral_conj_filterIntegral p δ U (fun s _ ↦ hHh s)
      fun s _ ↦ isHermitian_smul_sitePart Ψ hΨh s₀ u, by simpa using hcomm u, ?_, fun r ↦ ?_⟩⟩
  · -- the symmetries
    have hMV : Commute M Ψ.hamiltonian := Commute.sum_right _ _ _ fun k _ ↦ hMΨ k
    exact commute_integral_conj_filterIntegral_of_commute hp hδ (fun s _ ↦ hHh s)
      (fun s _ ↦ hasDerivWithinAt_pertPath (Ψ := Ψ) (Φ := Φ) (s₀ := s₀) (Set.Icc 0 1) s)
      continuousOn_const continuousOn_const hU0 hUu hU
      (fun s _ ↦ hM.add_right (hMV.smul_right _))
      fun s _ ↦ (Commute.sum_right _ _ _ fun r _ ↦ hMΨ (u, r)).smul_right _
  · -- the norm
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := J * h 0)
      fun s hs ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le zero_le_one] at hs
      have hs' := Set.Ioc_subset_Icc_self hs
      rw [MatrixEvolution.norm_conjTranspose_mul_mul_eq (hUu s hs') (hUu s hs')]
      exact (hW G Φ hΦ hΦh N Ψ J hJ hJ1 hΨh hΨ s₀ hs₀ s hs' u _ (Or.inr rfl)).1
    · rw [sub_zero, abs_one, mul_one]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (hgle' 0)) hJ
      have h2 := mul_nonneg (mul_nonneg (abs_nonneg Kg) hB0) (hE0 0)
      have h3 := hh0 0
      simp only [Nat.zero_div]
      linarith
  · refine norm_integral_sub_regionExpectation_le (continuousOn_conj_filterIntegral hp hδ
      (fun s _ ↦ hHh s) continuous_pertPath.continuousOn continuousOn_const hUc) fun s hs ↦ ?_
    obtain ⟨h2, h3⟩ := hW G Φ hΦ hΦh N Ψ J hJ hJ1 hΨh hΨ s₀ hs₀ s hs u _ (Or.inr rfl)
    exact (norm_conj_sub_regionExpectation_graphBall_le hΦ.card_sphere_le (hUu s hs) hE0
      (fun S A hA l ↦ hflow G Φ hΦ hΦh N Ψ J hJ hJ1 hΨh hΨ s₀ hs₀ U hU0 (fun s hs ↦ by
        rw [← sum_smul_sitePart Ψ s₀]; exact hU s hs) s hs S A hA l) hJ hh0 hha h2 h3
      (fun N ↦ by simpa using hB 0 N) r).trans (mul_le_mul_of_nonneg_left (hgle' r) hJ)

end ManyBody
