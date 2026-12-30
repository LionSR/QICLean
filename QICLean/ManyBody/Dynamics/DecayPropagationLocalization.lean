/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.HeisenbergEvolution
public import QICLean.ManyBody.Sites.LocalExpectation
public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Sites.GraphBall
public import QICLean.ManyBody.Dynamics.Interaction
import QICLean.ManyBody.Dynamics.DecayPropagation
import QICLean.ManyBody.Dynamics.DecayFunction.PowerTail
import QICLean.ManyBody.Sites.Twirl

/-!
# Locality of the evolution by a decaying interaction

The propagator of a time-dependent interaction with a decay bound moves an operator supported on
`S` into a larger region `D`, up to an error given by the decay function between `S` and the
complement of `D`. For a stretched-exponential decay function and `D = N_l(S)`, the neighbourhood
of radius `l`, the error is `b ‖A‖ |S| C e^{-c l^α}`. It is proportional to the strength `b` of the
interaction, and it has the rate `c` of the interaction. The interaction belongs to an observable
net with localizing expectations `E_D`: the region expectations of a spin system, or the
expectations onto the even algebras of lattice fermions.

For power-law interactions with exponent above the volume growth degree,
we lose precisely that degree in summing the tail. The mixed estimate
also keeps the stretched exponential and is linear in the strength for bounded times.

## Main results

* `ManyBody.norm_propagator_sub_regionExpectation_le`: localization onto a region, for a general
  decay function.
* `ManyBody.exists_norm_propagator_sub_regionExpectation_le`: localization onto neighbourhoods for
  the stretched-exponential decay functions, with a constant independent of the system.
* `ManyBody.exists_norm_heisenbergEvolution_sub_graphNeighborhood_le`: the same for the Heisenberg
  evolution of a time-independent interaction at all times, with a velocity `v`.

## References

* Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, Theorem `thm:lrbpe`; Michalakis
  and Zwolak, arXiv:1109.1588, Lemma `lemma:local`.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

/-- `C⁻¹ (e^{2bCt} - 1) ≤ 2 b e^{2 b₁ C}` for `0 ≤ b ≤ b₁` and `0 ≤ t ≤ 1`: the growth factor of
the propagation bound is proportional to the strength `b`. -/
theorem exp_sub_one_div_le {b b₁ C t : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ b₁) (hC : 0 < C)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (Real.exp (2 * b * C * t) - 1) / C ≤ 2 * b * Real.exp (2 * b₁ * C) := by
  have h1 : Real.exp (2 * b * C * t) - 1 ≤ 2 * b * C * t * Real.exp (2 * b * C * t) := by
    have h := Real.add_one_le_exp (-(2 * b * C * t))
    have h2 := mul_le_mul_of_nonneg_right h (Real.exp_pos (2 * b * C * t)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith
  have hbC : 0 ≤ 2 * b * C := by positivity
  have h3 : 2 * b * C * t ≤ 2 * b * C := mul_le_of_le_one_right hbC ht.2
  have h4 : 2 * b * C ≤ 2 * b₁ * C := by gcongr
  rw [div_le_iff₀ hC]
  calc _ ≤ 2 * b * C * t * Real.exp (2 * b * C * t) := h1
    _ ≤ 2 * b * C * Real.exp (2 * b₁ * C) :=
        mul_le_mul h3 (Real.exp_le_exp.mpr (h3.trans h4)) (Real.exp_pos _).le hbC
    _ = _ := by ring

section General

variable {V : Type*} [Fintype V] [DecidableEq V] {n : Type*} [Fintype n]
  [DecidableEq n] {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)}
  {E : Finset V → Matrix n n ℂ → Matrix n n ℂ} [IsLocalExpectation 𝓡 𝓕 E]
  {κ : Type*} [Fintype κ] {T : κ → Finset V}

include 𝓡 𝓕 E

/-- The error of the expectation of an operator whose commutators with the operators at a site
`y ∉ D` have the propagation bound of an operator on `S` at time `t`. -/
private theorem norm_sub_regionExpectation_le_sum {G : SimpleGraph V} {F : ℕ∞ → ℝ} {N C b t : ℝ}
    (hF : IsDecayFunction G F N C) (hC : 0 < C) (hb0 : 0 ≤ b) (ht : 0 ≤ t) {S D : Finset V}
    {M A : Matrix n n ℂ}
    (h : ∀ y ∉ D, ∀ B ∈ 𝓕 {y}, ‖M * B - B * M‖ ≤
      2 * ‖A‖ * ‖B‖ * ((Real.exp (2 * b * C * t) - 1) / C) *
        ∑ x ∈ S, ∑ y ∈ {y}, F (G.edist x y)) :
    ‖M - E D M‖ ≤ 2 * ‖A‖ * ((Real.exp (2 * b * C * t) - 1) / C) *
      ∑ x ∈ S, ∑ y ∈ Dᶜ, F (G.edist x y) := by
  have hE : 0 ≤ (Real.exp (2 * b * C * t) - 1) / C :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) hC.le
  refine (IsLocalExpectation.norm_sub_le (region := 𝓡) D _
    (fun y ↦ 2 * ‖A‖ * ((Real.exp (2 * b * C * t) - 1) / C) * ∑ x ∈ S, F (G.edist x y))
    fun y hy B hB hBu ↦ ?_).trans_eq ?_
  · have h := h y hy B hB
    simp only [Finset.sum_singleton] at h
    refine h.trans ?_
    have hsum : 0 ≤ ∑ x ∈ S, F (G.edist x y) := Finset.sum_nonneg fun x _ ↦ hF.nonneg _
    have hB1 := CStarRing.norm_le_one_of_mem_unitary hBu
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hB1) hE) hsum
  · rw [← Finset.mul_sum, Finset.sum_comm]

/-- **Localization onto a region.** An operator on `S`, evolved by the propagator of an interaction
with an `F`-decay bound `b`, differs from its expectation onto `D ⊇ S` by at most
`2 ‖A‖ C⁻¹ (e^{2bCt} - 1) ∑_{x ∈ S} ∑_{y ∉ D} F(d(x, y))`. -/
theorem norm_propagator_sub_regionExpectation_le [IsObservableNet 𝓡 𝓕]
    (G : SimpleGraph V) {F : ℕ∞ → ℝ} {N C : ℝ}
    (hF : IsDecayFunction G F N C) (hC : 0 < C) (Φ : ℝ → LocalInteraction 𝓡 T) (β : κ → ℝ) {b : ℝ}
    (hb0 : 0 ≤ b) (hHerm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hcont : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Set.Icc 0 1))
    (hβ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ‖(Φ t).term k‖ ≤ β k) (hb : HasDecayBound G T β F b)
    (U : ℝ → Matrix n n ℂ) (hU0 : U 0 = 1)
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Set.Icc 0 1) t)
    {S D : Finset V} (hSD : S ⊆ D) {A : Matrix n n ℂ}
    (hA : A ∈ 𝓡 S) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(U t)ᴴ * A * U t - E D ((U t)ᴴ * A * U t)‖ ≤
      2 * ‖A‖ * ((Real.exp (2 * b * C * t) - 1) / C) *
        ∑ x ∈ S, ∑ y ∈ Dᶜ, F (G.edist x y) := by
  refine norm_sub_regionExpectation_le_sum (𝓡 := 𝓡) hF hC hb0 ht.1 fun y hy B hB ↦ ?_
  exact norm_commutator_propagator_le G hF hC Φ β hHerm hcont hβ hb U hU0 hU
    (Finset.disjoint_singleton_right.mpr fun h ↦ hy (hSD h)) hA hB ht

/-- **Localization of the Heisenberg evolution onto a region**, at all times. An operator on `S`
evolved by a time-independent interaction with an `F`-decay bound `b` differs from its
expectation onto `D ⊇ S` by at most `2 ‖A‖ C⁻¹ (e^{2bC|t|} - 1) ∑_{x ∈ S} ∑_{y ∉ D} F(d(x, y))`. -/
theorem norm_heisenbergEvolution_sub_regionExpectation_le [IsObservableNet 𝓡 𝓕]
    (G : SimpleGraph V) {F : ℕ∞ → ℝ}
    {N C : ℝ} (hF : IsDecayFunction G F N C) (hC : 0 < C) (Φ : LocalInteraction 𝓡 T) {b : ℝ}
    (hb0 : 0 ≤ b) (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (hb : HasDecayBound G T (fun k ↦ ‖Φ.term k‖) F b) {S D : Finset V} (hSD : S ⊆ D)
    {A : Matrix n n ℂ} (hA : A ∈ 𝓡 S) (t : ℝ) :
    ‖heisenbergEvolution Φ.hamiltonian t A -
        E D (heisenbergEvolution Φ.hamiltonian t A)‖ ≤
      2 * ‖A‖ * ((Real.exp (2 * b * C * |t|) - 1) / C) *
        ∑ x ∈ S, ∑ y ∈ Dᶜ, F (G.edist x y) := by
  refine (norm_sub_regionExpectation_le_sum (𝓡 := 𝓡) hF hC hb0 (abs_nonneg t) fun y hy B hB ↦ ?_)
  exact norm_commutator_heisenbergEvolution_le G hF hC Φ hHerm hb
    (Finset.disjoint_singleton_right.mpr fun h ↦ hy (hSD h)) hA hB t

end General

/-- The decay function summed over a region and the complement of its neighbourhood of radius
`l`. -/
theorem sum_stretchedDecayFunction_neighborhood_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {Kg : ℝ} {kg : ℕ} {c α : ℝ} (hc : 0 ≤ c) (hα : 0 ≤ α)
    (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg) (S : Finset V) (l : ℕ) :
    ∑ x ∈ S, ∑ y ∈ (graphNeighborhood G S l)ᶜ,
      stretchedDecayFunction c α (kg + 2) (G.edist x y) ≤
        S.card * (2 * |Kg| * Real.exp (-(c * (l : ℝ) ^ α))) := by
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun x hx ↦
    sum_stretchedDecayFunction_le_exp hc hα hG x fun y hy ↦
      (lt_edist_of_notMem_graphNeighborhood (Finset.mem_compl.mp hy) hx).le

universe uV un uk

/-- **Sharp power and mixed tails.** If spheres grow with exponent `kg` and the
interaction decays with power `p > kg+1`, retain the full real exponent `q = p-kg-1`.
Any additional stretched exponential keeps its rate. -/
theorem exists_norm_propagator_sub_regionExpectation_le_rpow (Kg : ℝ) (kg : ℕ) (b₁ : ℝ)
    {q p c α : ℝ} (hq : 0 < q) (hp : p = (kg : ℝ) + (q + 1))
    (hc : 0 ≤ c) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {n : Type un}
      [Fintype n] [DecidableEq n] {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)}
      {E : Finset V → Matrix n n ℂ → Matrix n n ℂ} [IsObservableNet 𝓡 𝓕]
      [IsLocalExpectation 𝓡 𝓕 E] {κ : Type uk} [Fintype κ] {T : κ → Finset V}
      (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ (Φ : ℝ → LocalInteraction 𝓡 T) (β : κ → ℝ) (b : ℝ), 0 ≤ b → b ≤ b₁ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian) →
      (∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Set.Icc 0 1)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ‖(Φ t).term k‖ ≤ β k) →
      HasDecayBound G T β (stretchedDecayFunction c α p) b →
      ∀ U : ℝ → Matrix n n ℂ, U 0 = 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Set.Icc 0 1) t) →
      ∀ (S : Finset V), ∀ A ∈ 𝓡 S, ∀ (l : ℕ), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖(U t)ᴴ * A * U t -
            E (graphNeighborhood G S l) ((U t)ᴴ * A * U t)‖ ≤
          b * ‖A‖ * S.card * (C * Real.exp (-(c * ((l : ℝ) + 1) ^ α)) / ((l : ℝ) + 1) ^ q) := by
  obtain ⟨N, C, -, hC, hF⟩ := exists_isDecayFunction_stretchedDecayFunction_of_lt.{uV} Kg
    (show (kg : ℝ) + 1 < p by linarith)
  refine ⟨4 * |Kg| * Real.exp (2 * b₁ * C) / q + 1, by positivity, ?_⟩
  intro V _ _ n _ _ 𝓡 𝓕 E _ _ κ _ T G hG Φ β b hb0 hb₁ hHerm hcont hβ hb U hU0 hU S A hA l t ht
  refine (norm_propagator_sub_regionExpectation_le G (hF G hG c α hc hα hα1).1 hC Φ β hb0
    hHerm hcont hβ hb U hU0 hU subset_graphNeighborhood hA ht).trans ?_
  let F := Real.exp (-(c * ((l : ℝ) + 1) ^ α))
  have hF0 : 0 < F := Real.exp_pos _
  calc _ ≤ 2 * ‖A‖ * (2 * b * Real.exp (2 * b₁ * C)) *
        (S.card * (|Kg| * F / (q * ((l : ℝ) + 1) ^ q))) := by
        gcongr
        · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            stretchedDecayFunction_nonneg _ _ _ _
        · exact exp_sub_one_div_le hb0 hb₁ hC ht
        · exact sum_decay_exterior_le hc hα.le hq hp hG S l
    _ = b * ‖A‖ * S.card *
        (4 * |Kg| * Real.exp (2 * b₁ * C) / q * F / ((l : ℝ) + 1) ^ q) := by ring
    _ ≤ _ := by
        unfold F
        gcongr
        linarith

/-- **Locality of the flow.** The evolution by a propagator with stretched-exponential decay moves
an operator on `S` into the neighbourhoods of `S`, up to a stretched-exponential error proportional
to the strength `b` of the interaction. The constant depends on the growth of the spheres, on the
bound `b₁` of the strengths, and not on the system. Bachmann, Michalakis, Nachtergaele and Sims,
arXiv:1102.0842, Theorem `thm:lrbpe`; Michalakis and Zwolak, arXiv:1109.1588,
Lemma `lemma:local`. -/
theorem exists_norm_propagator_sub_regionExpectation_le (Kg : ℝ) (kg : ℕ) (b₁ : ℝ) {c α : ℝ}
    (hc : 0 < c) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {n : Type un}
      [Fintype n] [DecidableEq n] {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)}
      {E : Finset V → Matrix n n ℂ → Matrix n n ℂ} [IsObservableNet 𝓡 𝓕]
      [IsLocalExpectation 𝓡 𝓕 E] {κ : Type uk} [Fintype κ] {T : κ → Finset V}
      (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ (Φ : ℝ → LocalInteraction 𝓡 T) (β : κ → ℝ) (b : ℝ), 0 ≤ b → b ≤ b₁ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian) →
      (∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Set.Icc 0 1)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ‖(Φ t).term k‖ ≤ β k) →
      HasDecayBound G T β (stretchedDecayFunction c α (kg + 2)) b →
      ∀ U : ℝ → Matrix n n ℂ, U 0 = 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Set.Icc 0 1) t) →
      ∀ (S : Finset V), ∀ A ∈ 𝓡 S, ∀ (l : ℕ), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖(U t)ᴴ * A * U t -
            E (graphNeighborhood G S l) ((U t)ᴴ * A * U t)‖ ≤
          b * ‖A‖ * S.card * (C * Real.exp (-(c * (l : ℝ) ^ α))) := by
  obtain ⟨C, hC, h⟩ := exists_norm_propagator_sub_regionExpectation_le_rpow.{uV, un, uk}
    Kg kg b₁ (q := 1) (p := kg + 2) one_pos (by norm_num) hc.le hα hα1
  refine ⟨C, hC, ?_⟩
  intro V _ _ n _ _ 𝓡 𝓕 E _ _ κ _ T G hG Φ β b hb0 hb₁ hHerm hcont hβ hb U hU0 hU S A hA l t ht
  refine (h G hG Φ β b hb0 hb₁ hHerm hcont hβ hb U hU0 hU S A hA l t ht).trans ?_
  rw [Real.rpow_one]
  refine mul_le_mul_of_nonneg_left
    ((div_le_self (by positivity) (by simp)).trans ?_) (by positivity)
  gcongr
  linarith

/-- **Locality of the flow for power decay.** If the interaction has a decay bound with the power
`(d + 1)^{-(kg + q + 2)}` of the distance, the evolution at the times in `[0, 1]` moves an operator
on `S` into the neighbourhood of radius `l` of `S` up to `‖A‖ |S| C (l + 1)^{-q}`. -/
theorem exists_norm_propagator_sub_regionExpectation_le_pow (Kg : ℝ) (kg q : ℕ) (b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {n : Type un}
      [Fintype n] [DecidableEq n] {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)}
      {E : Finset V → Matrix n n ℂ → Matrix n n ℂ} [IsObservableNet 𝓡 𝓕]
      [IsLocalExpectation 𝓡 𝓕 E] {κ : Type uk} [Fintype κ] {T : κ → Finset V}
      (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ (Φ : ℝ → LocalInteraction 𝓡 T) (β : κ → ℝ), 0 ≤ b →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian) →
      (∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Set.Icc 0 1)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ‖(Φ t).term k‖ ≤ β k) →
      HasDecayBound G T β (stretchedDecayFunction 0 1 (kg + q + 2)) b →
      ∀ U : ℝ → Matrix n n ℂ, U 0 = 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Set.Icc 0 1) t) →
      ∀ (S : Finset V), ∀ A ∈ 𝓡 S, ∀ (l : ℕ), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖(U t)ᴴ * A * U t -
            E (graphNeighborhood G S l) ((U t)ᴴ * A * U t)‖ ≤
          ‖A‖ * S.card * (C / ((l : ℝ) + 1) ^ q) := by
  obtain ⟨C, hC, h⟩ := exists_norm_propagator_sub_regionExpectation_le_rpow.{uV, un, uk}
    Kg kg b (q := q + 1) (p := kg + q + 2) (by positivity) (by ring) (c := 0) le_rfl
    (α := 1) one_pos le_rfl
  refine ⟨|b| * C + 1, by positivity, ?_⟩
  intro V _ _ n _ _ 𝓡 𝓕 E _ _ κ _ T G hG Φ β hb0 hHerm hcont hβ hb U hU0 hU S A hA l t ht
  refine (h G hG Φ β b hb0 le_rfl hHerm hcont hβ hb U hU0 hU S A hA l t ht).trans ?_
  rw [zero_mul, neg_zero, Real.exp_zero, mul_one, Real.rpow_add (by positivity),
    Real.rpow_natCast, Real.rpow_one, abs_of_nonneg hb0]
  calc
    _ = ‖A‖ * S.card * (b * C / ((l : ℝ) + 1) ^ (q + 1)) := by rw [pow_succ]; ring
    _ ≤ _ := by
      gcongr <;> linarith

/-- **Locality of the Heisenberg evolution at all times** for an interaction with a
stretched-exponential decay bound: `‖τ_t(A) - E_{N_l(S)} τ_t(A)‖ ≤ ‖A‖ |S| C e^{v|t| - c l^α}`. The
constants depend on the growth of the spheres and on the bound `b₁` of the strengths, and not on the
system or on the rate `c`. Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, Theorem
`thm:lrbtdints`. -/
theorem exists_norm_heisenbergEvolution_sub_graphNeighborhood_le (Kg : ℝ) (kg : ℕ) (b₁ : ℝ) :
    ∃ C v : ℝ, 0 < C ∧ 0 < v ∧ ∀ {c α : ℝ}, 0 < c → 0 < α → α ≤ 1 →
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {n : Type un}
      [Fintype n] [DecidableEq n] {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)}
      {E : Finset V → Matrix n n ℂ → Matrix n n ℂ} [IsObservableNet 𝓡 𝓕]
      [IsLocalExpectation 𝓡 𝓕 E] {κ : Type uk} [Fintype κ] {T : κ → Finset V}
      (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ (Φ : LocalInteraction 𝓡 T) (b : ℝ), 0 ≤ b → b ≤ b₁ → (∀ k, (Φ.term k).IsHermitian) →
      HasDecayBound G T (fun k ↦ ‖Φ.term k‖) (stretchedDecayFunction c α (kg + 2)) b →
      ∀ S : Finset V, ∀ A ∈ 𝓡 S, ∀ (l : ℕ) (t : ℝ),
        ‖heisenbergEvolution Φ.hamiltonian t A -
            E (graphNeighborhood G S l)
              (heisenbergEvolution Φ.hamiltonian t A)‖ ≤
          ‖A‖ * S.card * C * Real.exp (v * |t| - c * (l : ℝ) ^ α) := by
  obtain ⟨N, C, -, hC, hF⟩ := exists_isDecayFunction_stretchedDecayFunction.{uV} Kg kg
  refine ⟨4 * |Kg| / C + 1, 2 * |b₁| * C + 1, by positivity, by positivity, ?_⟩
  intro c α hc hα hα1 V _ _ n _ _ 𝓡 𝓕 E _ _ κ _ T G hG Φ b hb0 hb₁ hHerm hb S A hA l t
  refine (norm_heisenbergEvolution_sub_regionExpectation_le G (hF G hG c α hc.le hα hα1) hC Φ hb0
    hHerm hb subset_graphNeighborhood hA t).trans ?_
  have hE : (Real.exp (2 * b * C * |t|) - 1) / C ≤
      Real.exp ((2 * |b₁| * C + 1) * |t|) / C := by
    refine div_le_div_of_nonneg_right ((sub_le_self _ zero_le_one).trans ?_) hC.le
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (abs_nonneg t))
    have := mul_le_mul_of_nonneg_right (hb₁.trans (le_abs_self b₁)) hC.le
    linarith
  calc _ ≤ 2 * ‖A‖ * (Real.exp ((2 * |b₁| * C + 1) * |t|) / C) *
        (S.card * (2 * |Kg| * Real.exp (-(c * (l : ℝ) ^ α)))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hE (by positivity))
          (sum_stretchedDecayFunction_neighborhood_le hc.le hα.le hG S l)
          (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
            stretchedDecayFunction_nonneg _ _ _ _) (by positivity)
    _ = ‖A‖ * S.card * (4 * |Kg| / C) *
        Real.exp ((2 * |b₁| * C + 1) * |t| - c * (l : ℝ) ^ α) := by
        rw [sub_eq_add_neg, Real.exp_add]
        ring
    _ ≤ _ := by
        gcongr
        linarith

end ManyBody
