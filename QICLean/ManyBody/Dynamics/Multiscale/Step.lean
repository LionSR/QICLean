/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Interaction
public import QICLean.ManyBody.Dynamics.InteractionOperations
public import QICLean.ManyBody.Sites.GraphBall
public import QICLean.ManyBody.Sites.RegionExpectation
public import QICLean.ManyBody.Dynamics.Multiscale.Localizing
public import QICLean.ManyBody.Dynamics.Multiscale.LengthDecay
import QICLean.ManyBody.Dynamics.DecayPropagation
import QICLean.ManyBody.Dynamics.DecayFunction.Neighborhoods
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Adding the terms of large radius in the interaction picture

Let `U` be the propagator of terms on balls of radius at most `R`, and `W` the one of the terms of
radius at most `ρ`, where `ρ` is much smaller than `R`. The product `Wᴴ U` is the propagator of the
terms `Wᴴ h_k W` with radius above `ρ`. If `W` is localizing at the length `8 (ρ + 1)`, these terms
are sums of terms on slightly larger balls. Their weight about each site is small when the
interaction decays with an exponent above the dimension. Hence the bound at one length applies with
the length `R + 1`, and the terms of small radius enter only through a numerical constant.

## Main definitions

* `ManyBody.IsBallPropagator`: the propagator of terms on balls, with its hypotheses.

## Main results

* `ManyBody.IsBallPropagator.isLocalizing_step`: the step from `ρ` to `R`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator Nat

namespace ManyBody

/-! ### The step from one radius to a larger one -/

/-- `U` is the propagator of the Hermitian interaction `Φ` on `[0, 1]`, whose terms act on the balls
`B_{r k}(a k)` and have norms at most `β k`. -/
structure IsBallPropagator {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {κ : Type*} [Fintype κ] {T : κ → Finset V}
    (G : SimpleGraph V) (a : κ → V) (r : κ → ℕ) (Φ : ℝ → Interaction X T) (β : κ → ℝ)
    (U : ℝ → Matrix (Config X) (Config X) ℂ) : Prop where
  subset : ∀ k, T k ⊆ graphBall G (a k) (r k)
  isHermitian : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian
  continuousOn : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Set.Icc 0 1)
  norm_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ‖(Φ t).term k‖ ≤ β k
  zero : U 0 = 1
  hasDeriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Set.Icc 0 1) t

section Step

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {κ : Type*} [Fintype κ] {T : κ → Finset V} {G : SimpleGraph V}
  {a : κ → V} {r : κ → ℕ} {Φ : ℝ → Interaction X T} {β : κ → ℝ}
  {U : ℝ → Matrix (Config X) (Config X) ℂ}

theorem IsBallPropagator.nonneg (h : IsBallPropagator G a r Φ β U) (k : κ) : 0 ≤ β k :=
  (norm_nonneg _).trans (h.norm_le 0 ⟨le_rfl, zero_le_one⟩ k)

theorem IsBallPropagator.mem_unitaryGroup (h : IsBallPropagator G a r Φ β U) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : U t ∈ unitaryGroup (Config X) ℂ :=
  MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc
    (fun s hs ↦ Interaction.isHermitian_hamiltonian (h.isHermitian s hs)) h.zero h.hasDeriv ht

/-- The propagator of the terms with a property. -/
theorem IsBallPropagator.exists_restrict (h : IsBallPropagator G a r Φ β U) (p : κ → Prop)
    [DecidablePred p] : ∃ W, IsBallPropagator G a r (fun t ↦ (Φ t).restrict p)
      (fun k ↦ if p k then β k else 0) W := by
  have hH (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) (k) : (((Φ s).restrict p).term k).IsHermitian :=
    LocalInteraction.isHermitian_restrict_term (h.isHermitian s hs k)
  have hc (k) : ContinuousOn (fun t ↦ ((Φ t).restrict p).term k) (Set.Icc 0 1) := by
    by_cases hk : p k
    · simpa [hk] using h.continuousOn k
    · simpa [hk] using continuousOn_const
  obtain ⟨W, hW0, hW, -⟩ := MatrixEvolution.exists_unitary_solution_Icc zero_le_one
    (G := fun t ↦ ((Φ t).restrict p).hamiltonian) (LocalInteraction.continuousOn_hamiltonian hc)
    fun s hs ↦ Interaction.isHermitian_hamiltonian (hH s hs)
  refine ⟨W, h.subset, hH, hc, fun s hs k ↦ ?_, hW0, hW⟩
  by_cases hk : p k
  · simpa [hk] using h.norm_le s hs k
  · simp [hk]

omit [Fintype κ] in
/-- **A generator that is a sum of localized operators.** Let `Y` be the propagator of `∑_u Z u`,
where `Z u` has norm at most `g` and is localized about `u` at the length `w / 16`. If
`g w^{kg + 1}` is small, `Y` is localizing at the length `2 w`. -/
private theorem isLocalizing_of_sum_localized {w kg : ℕ} (hw : 0 < w) {g C : ℝ} (hg0 : 0 ≤ g)
    (hM : ∀ ℓ : ℝ, 1 ≤ ℓ → ∀ u, ∑ v, lengthDecay ℓ (G.edist u v) ≤ C * ℓ ^ (kg + 1))
    (h3 : 2 * (8 * Real.exp 48 * g * (C * (w : ℝ) ^ (kg + 1))) ≤ 1)
    {Z : ℝ → V → Matrix (Config X) (Config X) ℂ}
    (hZh : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u, (Z s u).IsHermitian)
    (hZc : ∀ u, ContinuousOn (fun s ↦ Z s u) (Set.Icc 0 1))
    (hZn : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u, ‖Z s u‖ ≤ g)
    (hZloc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u, ∀ m : ℕ,
      ‖Z s u - regionExpectation (graphBall G u m) (Z s u)‖ ≤
        g * (2 * Real.exp 32 * Real.exp (-(16 * m / w))))
    {Y : ℝ → Matrix (Config X) (Config X) ℂ} (hY0 : Y 0 = 1)
    (hY : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt Y (Complex.I • ((∑ u, Z s u) * Y s)) (Set.Icc 0 1) s) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsLocalizing G (Y t) fun l ↦
      4 * (C * (2 * (w : ℝ)) ^ (kg + 1)) * Real.exp (-(l / (2 * (w : ℝ)))) := by
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hw0 : (0 : ℝ) < w := one_pos.trans_le hw1
  let Θ (t : ℝ) : Interaction X
      (fun k : V × Fin (Fintype.card V + 1) ↦ graphBall G k.1 (k.2 * w)) :=
    ⟨fun k ↦ spacedShell G k.1 w (Z t k.1) k.2, fun k ↦ spacedShell_mem _ _ _ _⟩
  have hZb (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) (u) :=
    spacedShell_bounds hw (hZn s hs u) (hZloc s hs u)
  have hΘH (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) : (Θ s).hamiltonian = ∑ u, Z s u := by
    rw [LocalInteraction.hamiltonian, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun u _ ↦
      (Fin.sum_univ_eq_sum_range (fun m ↦ spacedShell G u w (Z s u) m) _).trans (hZb s hs u).1
  intro S A hA l
  refine norm_propagator_sub_regionExpectation_le_of_length
    (κ := V × Fin (Fintype.card V + 1)) (Φ := Θ) (a := fun k ↦ k.1)
    (r := fun k ↦ (k.2 : ℕ) * w) (ℓ := (w : ℝ)) (b := 8 * Real.exp 48 * g)
    (β := fun k ↦ g * (4 * Real.exp 48 * Real.exp (-(16 * ((k.2 : ℕ) : ℝ)))))
    (fun k ↦ subset_rfl) hw0 (hM _ hw1) (hM _ (by linarith)) (by positivity) h3
    (fun s hs k ↦ isHermitian_spacedShell (hZh s hs k.1) _ _ _)
    (fun k ↦ (continuous_spacedShell _ _ _).comp_continuousOn (hZc k.1))
    (fun s hs k ↦ (hZb s hs k.1).2 k.2) (fun u ↦ ?_) hY0
    (fun s hs ↦ by rw [hΘH s hs]; exact hY s hs) hA l ht
  have h4 (m : ℕ) : Real.exp (-(16 * (m : ℝ))) * Real.exp (4 * ((m * w : ℕ) : ℝ) / w) ≤
      (1 / 2) ^ m := by
    have h5 : Real.exp (-12) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (12 : ℝ)])
    rw [← Real.exp_add, show -(16 * (m : ℝ)) + 4 * ((m * w : ℕ) : ℝ) / w = m * (-12) by
      push_cast; field_simp; ring, Real.exp_natCast_mul]
    gcongr
  have h6 : ∑ k : V × Fin (Fintype.card V + 1) with k.1 = u,
      g * (4 * Real.exp 48 * Real.exp (-(16 * ((k.2 : ℕ) : ℝ)))) *
        Real.exp (4 * ((k.2 * w : ℕ) : ℝ) / w) =
      ∑ m ∈ Finset.range (Fintype.card V + 1), g * (4 * Real.exp 48 *
        Real.exp (-(16 * (m : ℝ)))) * Real.exp (4 * ((m * w : ℕ) : ℝ) / w) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single u (fun v _ hv ↦ by simp [hv])
      (by simp), ← Fin.sum_univ_eq_sum_range fun m : ℕ ↦ g * (4 * Real.exp 48 *
        Real.exp (-(16 * (m : ℝ)))) * Real.exp (4 * ((m * w : ℕ) : ℝ) / w)]
    simp
  refine h6.trans_le ?_
  calc _ = 4 * Real.exp 48 * g * ∑ m ∈ Finset.range (Fintype.card V + 1),
        Real.exp (-(16 * (m : ℝ))) * Real.exp (4 * ((m * w : ℕ) : ℝ) / w) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
    _ ≤ 4 * Real.exp 48 * g * 2 := by
        gcongr
        exact (Finset.sum_le_sum fun m _ ↦ h4 m).trans (sum_geometric_two_le _)
    _ = _ := by ring

/-- **The terms of large radius in the interaction picture.** Let `W` be the propagator of the terms
of radius at most `ρ`, with the length `8 (ρ + 1) ≤ (R + 1) / 16`, and let the other terms have
radius at most `R` and total norm at most `g` about each site, with `g (R + 1)^{kg + 1}` small. Then
`Wᴴ U` is localizing at the length `2 (R + 1)`. -/
private theorem IsBallPropagator.isLocalizing_conjTranspose_mul (h : IsBallPropagator G a r Φ β U)
    {ρ R : ℕ} {W : ℝ → Matrix (Config X) (Config X) ℂ}
    (hW : IsBallPropagator G a r (fun t ↦ (Φ t).restrict fun k ↦ r k ≤ ρ)
      (fun k ↦ if r k ≤ ρ then β k else 0) W) {F₀ : ℝ} (hF₀ : 0 ≤ F₀)
    (hWloc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsLocalizing G (W t) fun l ↦ F₀ * Real.exp (-(l / (8 * ((ρ : ℝ) + 1)))))
    (hR : ∀ k, R < r k → β k = 0) {g C n : ℝ} {kg : ℕ} (hg0 : 0 ≤ g)
    (hg : ∀ u, ∑ k with a k = u ∧ ρ < r k, β k ≤ g) (hcard : ∀ u, ((graphBall G u R).card : ℝ) ≤ n)
    (hM : ∀ ℓ : ℝ, 1 ≤ ℓ → ∀ u, ∑ v, lengthDecay ℓ (G.edist u v) ≤ C * ℓ ^ (kg + 1))
    (h1 : 128 * ((ρ : ℝ) + 1) ≤ R + 1)
    (h2 : n * F₀ * Real.exp (-(R / (8 * ((ρ : ℝ) + 1)))) ≤ 1)
    (h3 : 2 * (8 * Real.exp 48 * g * (C * ((R : ℝ) + 1) ^ (kg + 1))) ≤ 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsLocalizing G ((W t)ᴴ * U t) fun l ↦
      4 * (C * (2 * ((R : ℝ) + 1)) ^ (kg + 1)) * Real.exp (-(l / (2 * ((R : ℝ) + 1)))) := by
  have hR1 : (1 : ℝ) ≤ (R : ℝ) + 1 := by simp
  have hρ0 : (0 : ℝ) < (ρ : ℝ) + 1 := by positivity
  -- the terms of large radius about a site
  let P (t : ℝ) (u : V) := ∑ k with a k = u ∧ ρ < r k, (Φ t).term k
  let Z (t : ℝ) (u : V) := (W t)ᴴ * P t u * W t
  have hzero (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) (k) (hk : R < r k) : (Φ s).term k = 0 :=
    norm_le_zero_iff.mp ((h.norm_le s hs k).trans_eq (hR k hk))
  have hPmem (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) (u) :
      P s u ∈ supportedOperators X (graphBall G u R) :=
    sum_mem fun k hk ↦ by
      obtain ⟨-, hku, -⟩ := Finset.mem_filter.mp hk
      by_cases hkR : r k ≤ R
      · exact supportedOperators_mono ((h.subset k).trans (hku ▸ graphBall_mono G _ hkR))
          ((Φ s).mem k)
      · rw [hzero s hs k (not_le.mp hkR)]
        exact zero_mem _
  have hPn (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) (u) : ‖P s u‖ ≤ g :=
    (norm_sum_le_of_le _ fun k _ ↦ h.norm_le s hs k).trans (hg u)
  have hPh (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) (u) : (P s u).IsHermitian :=
    (isSelfAdjoint_sum _ fun k _ ↦ (h.isHermitian s hs k).isSelfAdjoint).isHermitian
  have hZb (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) (u) :=
    (hWloc s hs).conj_ball_bounds hF₀ (hW.mem_unitaryGroup hs) (hPmem s hs u) (hPn s hs u)
      (hcard u) h1 h2
  have hWc : ContinuousOn W (Set.Icc 0 1) := fun s hs ↦ (hW.hasDeriv s hs).continuousWithinAt
  have hsum (s : ℝ) : (Φ s).hamiltonian =
      ((Φ s).restrict fun k ↦ r k ≤ ρ).hamiltonian + ∑ u, P s u := by
    rw [LocalInteraction.hamiltonian_restrict, LocalInteraction.hamiltonian,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ fun k ↦ r k ≤ ρ,
      ← Finset.sum_fiberwise (Finset.univ.filter fun k ↦ ¬ r k ≤ ρ) a]
    refine congrArg _ (Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl)
    ext k
    simp [and_comm]
  have hY (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) : HasDerivWithinAt (fun t ↦ (W t)ᴴ * U t)
      (Complex.I • ((∑ u, Z s u) * ((W s)ᴴ * U s))) (Set.Icc 0 1) s := by
    have h4 := MatrixEvolution.hasDerivWithinAt_conjTranspose_mul
      (G := fun s ↦ ((Φ s).restrict fun k ↦ r k ≤ ρ).hamiltonian)
      (H := fun s ↦ ∑ u, P s u) (Interaction.isHermitian_hamiltonian (hW.isHermitian s hs))
      (hW.mem_unitaryGroup hs) (hW.hasDeriv s hs)
      ((h.hasDeriv s hs).congr_deriv (by rw [hsum]))
    refine h4.congr_deriv ?_
    simp only [Z, Finset.mul_sum, Finset.sum_mul]
  have hZc (u : V) : ContinuousOn (fun s ↦ Z s u) (Set.Icc 0 1) :=
    (hWc.star.mul (continuousOn_finsetSum _ fun k _ ↦ h.continuousOn k)).mul hWc
  have hY0 : (W 0)ᴴ * U 0 = 1 := by simp [hW.zero, h.zero]
  have h5 := isLocalizing_of_sum_localized (G := G) (w := R + 1) (kg := kg) (Z := Z) R.succ_pos
    hg0 hM (by push_cast; exact h3) (fun s hs u ↦ isHermitian_conjTranspose_mul_mul _ (hPh s hs u))
    hZc (fun s hs u ↦ (hZb s hs u).1) (fun s hs u ↦ (hZb s hs u).2) hY0 hY ht
  simpa only [Nat.cast_add, Nat.cast_one] using h5

/-- **The step to a larger radius.** The conjugation by the propagator of all terms is the
conjugation by the propagator of the terms of radius at most `ρ`, followed by the one of the
interaction picture; each has one half of the distance. The length `8 (ρ + 1)` is replaced by
`8 (R + 1)`, and the prefactor `F₀` occurs with a numerical constant only. -/
theorem IsBallPropagator.isLocalizing_step (h : IsBallPropagator G a r Φ β U)
    {ρ R : ℕ} {W : ℝ → Matrix (Config X) (Config X) ℂ}
    (hW : IsBallPropagator G a r (fun t ↦ (Φ t).restrict fun k ↦ r k ≤ ρ)
      (fun k ↦ if r k ≤ ρ then β k else 0) W) {F₀ : ℝ} (hF₀ : 0 ≤ F₀)
    (hWloc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsLocalizing G (W t) fun l ↦ F₀ * Real.exp (-(l / (8 * ((ρ : ℝ) + 1)))))
    (hR : ∀ k, R < r k → β k = 0) {g C Kg : ℝ} {kg : ℕ} (hg0 : 0 ≤ g) (hC : 0 ≤ C)
    (hg : ∀ u, ∑ k with a k = u ∧ ρ < r k, β k ≤ g)
    (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg)
    (hM : ∀ ℓ : ℝ, 1 ≤ ℓ → ∀ u, ∑ v, lengthDecay ℓ (G.edist u v) ≤ C * ℓ ^ (kg + 1))
    (h1 : 128 * ((ρ : ℝ) + 1) ≤ R + 1)
    (h2 : |Kg| * ((R : ℝ) + 1) ^ (kg + 1) * F₀ * Real.exp (-(R / (8 * ((ρ : ℝ) + 1)))) ≤ 1)
    (h3 : 2 * (8 * Real.exp 48 * g * (C * ((R : ℝ) + 1) ^ (kg + 1))) ≤ 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsLocalizing G (U t) fun l ↦
      (6 * F₀ + 24 * |Kg| * C * 8 ^ (kg + 1) * (kg + 1) ! * ((R : ℝ) + 1) ^ (2 * (kg + 1))) *
        Real.exp (-(l / (8 * ((R : ℝ) + 1)))) := by
  have hY := h.isLocalizing_conjTranspose_mul hW hF₀ hWloc hR hg0 hg
    (fun u ↦ card_graphBall_le_of_card_sphere_le hG u R) hM h1 h2 h3 ht
  have hWu := hW.mem_unitaryGroup ht
  have hYu : (W t)ᴴ * U t ∈ unitaryGroup (Config X) ℂ :=
    mul_mem (Unitary.star_mem hWu) (h.mem_unitaryGroup ht)
  have hWW : W t * (W t)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hWu
  intro S A hA l
  set x := (R : ℝ) + 1 with hx
  have hρ0 : (0 : ℝ) < (ρ : ℝ) + 1 := by positivity
  have hx128 : 128 ≤ x := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) ρ]) h1
  have hx0 : 0 < x := by positivity
  set E := Real.exp (-(l / (8 * x))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have he3 := Real.exp_one_lt_three.le
  have hl1 : (l : ℝ) ≤ 2 * ((l / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : l ≤ 2 * (l / 2) + 1)
  have hl2 : 2 * ((l / 2 : ℕ) : ℝ) ≤ l := by exact_mod_cast (by omega : 2 * (l / 2) ≤ l)
  have hl3 : (l : ℝ) ≤ 2 * ((l - l / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : l ≤ 2 * (l - l / 2))
  -- the two factors
  have h4 : Real.exp (-(((l / 2 : ℕ) : ℝ) / (8 * ((ρ : ℝ) + 1)))) ≤ 3 * E := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he3 hE0.le)
    rw [hE, ← Real.exp_add, Real.exp_le_exp]
    have h5 : 16 * ((l / 2 : ℕ) : ℝ) / x ≤ ((l / 2 : ℕ) : ℝ) / (8 * ((ρ : ℝ) + 1)) := by
      rw [div_le_div_iff₀ hx0 (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) (l / 2)]
    have h6 : (l : ℝ) / (8 * x) ≤ 1 + 16 * ((l / 2 : ℕ) : ℝ) / x := by
      have h7 : 1 + 16 * ((l / 2 : ℕ) : ℝ) / x = (x + 16 * ((l / 2 : ℕ) : ℝ)) / x := by field_simp
      rw [h7, div_le_div_iff₀ (by positivity) hx0]
      nlinarith [Nat.cast_nonneg (α := ℝ) (l / 2)]
    linarith
  have h5 : (((l / 2 : ℕ) : ℝ) + 1) ^ (kg + 1) *
      Real.exp (-(((l - l / 2 : ℕ) : ℝ) / (2 * x))) ≤
        (kg + 1) ! * (4 * x) ^ (kg + 1) * (3 * E) := by
    have h6 := Real.pow_div_factorial_le_exp ((((l / 2 : ℕ) : ℝ) + 1) / (4 * x)) (by positivity)
      (kg + 1)
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h6
    have h7 : Real.exp ((((l / 2 : ℕ) : ℝ) + 1) / (4 * x)) *
        Real.exp (-(((l - l / 2 : ℕ) : ℝ) / (2 * x))) ≤ 3 * E := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right he3 hE0.le)
      rw [hE, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, ← sub_nonneg]
      have h8 : 1 + -((l : ℝ) / (8 * x)) - ((((l / 2 : ℕ) : ℝ) + 1) / (4 * x) +
          -(((l - l / 2 : ℕ) : ℝ) / (2 * x))) =
          (8 * x - l - 2 * (((l / 2 : ℕ) : ℝ) + 1) + 4 * ((l - l / 2 : ℕ) : ℝ)) / (8 * x) := by
        field_simp
        ring
      rw [h8]
      exact div_nonneg (by linarith) (by positivity)
    calc _ ≤ Real.exp ((((l / 2 : ℕ) : ℝ) + 1) / (4 * x)) * ((4 * x) ^ (kg + 1) * (kg + 1) !) *
          Real.exp (-(((l - l / 2 : ℕ) : ℝ) / (2 * x))) := by gcongr
      _ = (kg + 1) ! * (4 * x) ^ (kg + 1) * (Real.exp ((((l / 2 : ℕ) : ℝ) + 1) / (4 * x)) *
          Real.exp (-(((l - l / 2 : ℕ) : ℝ) / (2 * x)))) := by ring
      _ ≤ _ := by gcongr
  -- the two conjugations
  obtain ⟨A₁, hA₁, hA₁n, hA₁e⟩ := (hWloc t ht).exists_approx hWu (S := S) (m := 0) (l := l / 2)
    (B := A) (α := ‖A‖) (e := 0) (by rwa [graphNeighborhood_zero]) le_rfl (by simp) (by positivity)
  obtain ⟨A₂, hA₂, -, hA₂e⟩ := hY.exists_approx hYu (l := l - l / 2) hA₁ hA₁n hA₁e (by positivity)
  have hconj : ((W t)ᴴ * U t)ᴴ * ((W t)ᴴ * A * W t) * ((W t)ᴴ * U t) = (U t)ᴴ * A * U t := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    calc _ = (U t)ᴴ * (W t * (W t)ᴴ) * A * (W t * (W t)ᴴ) * U t := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWW, Matrix.mul_one, Matrix.mul_one]
  rw [hconj] at hA₂e
  rw [show 0 + l / 2 + (l - l / 2) = l by omega] at hA₂
  refine (norm_sub_regionExpectation_le_two_mul_norm_sub _ _ _ hA₂).trans ?_
  have hN := card_graphNeighborhood_le_of_card_sphere_le hG S (l / 2)
  simp only [zero_add, graphNeighborhood_zero] at hA₂e
  calc _ ≤ 2 * (‖A‖ * S.card * (F₀ * (3 * E)) +
        ‖A‖ * (S.card * (|Kg| * (((l / 2 : ℕ) : ℝ) + 1) ^ (kg + 1))) *
          (4 * (C * (2 * x) ^ (kg + 1)) * Real.exp (-(((l - l / 2 : ℕ) : ℝ) / (2 * x))))) := by
        refine mul_le_mul_of_nonneg_left (hA₂e.trans ?_) zero_le_two
        gcongr
    _ = ‖A‖ * S.card * (6 * F₀ * E + 8 * |Kg| * C * (2 * x) ^ (kg + 1) *
          ((((l / 2 : ℕ) : ℝ) + 1) ^ (kg + 1) *
            Real.exp (-(((l - l / 2 : ℕ) : ℝ) / (2 * x))))) := by ring
    _ ≤ ‖A‖ * S.card * (6 * F₀ * E + 8 * |Kg| * C * (2 * x) ^ (kg + 1) *
          ((kg + 1) ! * (4 * x) ^ (kg + 1) * (3 * E))) := by gcongr
    _ = _ := by
        rw [show (8 : ℝ) ^ (kg + 1) = 2 ^ (kg + 1) * 4 ^ (kg + 1) by
          rw [← mul_pow]; norm_num, mul_pow, mul_pow, two_mul (kg + 1), pow_add x]
        ring

end Step

end ManyBody
