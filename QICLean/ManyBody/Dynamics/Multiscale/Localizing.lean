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
import QICLean.ManyBody.Dynamics.RegionShell
import QICLean.ManyBody.Dynamics.DyadicShell
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval

/-!
# Unitaries that keep operators near their support

A unitary `U` is localizing with the function `F` if `Uᴴ A U`, for an operator `A` on a region `S`,
is an operator on the neighbourhood of radius `l` of `S` up to `‖A‖ |S| F(l)`. Such bounds can be
composed. The conjugate of an operator on a ball is decomposed into the shells of radii
`w, 2 w, 3 w, …`, whose norms decay with `F`.

## Main definitions

* `ManyBody.IsLocalizing`
* `ManyBody.spacedShell`: the part of an operator between two of these radii.

## Main results

* `ManyBody.IsLocalizing.exists_approx`: the composition of two conjugations.
* `ManyBody.IsLocalizing.conj_ball_bounds`: the shells of a conjugated operator.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator Nat

namespace ManyBody

/-! ### Localizing unitaries -/

section Localizing

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {G : SimpleGraph V}

/-- The conjugation by `U` moves an operator `A` on `S` into the neighbourhood of radius `l` of `S`
up to `‖A‖ |S| F l`. -/
def IsLocalizing (G : SimpleGraph V) (U : Matrix (Config X) (Config X) ℂ) (F : ℕ → ℝ) :
    Prop :=
  ∀ S : Finset V, ∀ A ∈ supportedOperators X S, ∀ l : ℕ,
    ‖Uᴴ * A * U - regionExpectation (graphNeighborhood G S l) (Uᴴ * A * U)‖ ≤ ‖A‖ * S.card * F l

/-- One conjugation of an operator that is approximated by an operator on a neighbourhood. -/
theorem IsLocalizing.exists_approx {W : Matrix (Config X) (Config X) ℂ} {F : ℕ → ℝ}
    (hF : IsLocalizing G W F) (hW : W ∈ unitaryGroup (Config X) ℂ) {S : Finset V} {m l : ℕ}
    {B A₁ : Matrix (Config X) (Config X) ℂ} {α e : ℝ}
    (hA₁ : A₁ ∈ supportedOperators X (graphNeighborhood G S m)) (hα : ‖A₁‖ ≤ α)
    (he : ‖B - A₁‖ ≤ e) (hFl : 0 ≤ F l) :
    ∃ A₂ ∈ supportedOperators X (graphNeighborhood G S (m + l)), ‖A₂‖ ≤ α ∧
      ‖Wᴴ * B * W - A₂‖ ≤ e + α * (graphNeighborhood G S m).card * F l := by
  refine ⟨regionExpectation (graphNeighborhood G (graphNeighborhood G S m) l) (Wᴴ * A₁ * W),
    supportedOperators_mono graphNeighborhood_graphNeighborhood_subset
      (regionExpectation_mem_supportedOperators _ _), (norm_regionExpectation_le _).trans ?_, ?_⟩
  · rwa [MatrixEvolution.norm_conjTranspose_mul_mul_eq hW hW]
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (Wᴴ * A₁ * W) _).trans (add_le_add ?_ ?_)
    · rwa [← Matrix.sub_mul, ← Matrix.mul_sub,
        MatrixEvolution.norm_conjTranspose_mul_mul_eq hW hW]
    · exact (hF _ A₁ hA₁ l).trans (by gcongr)

/-- The differences of the region expectations of `A` on the balls about `u` whose radii are
consecutive multiples of `w`. -/
noncomputable def spacedShell (G : SimpleGraph V) (u : V) (w : ℕ)
    (A : Matrix (Config X) (Config X) ℂ) : ℕ → Matrix (Config X) (Config X) ℂ
  | 0 => regionExpectation (graphBall G u (0 * w)) A
  | m + 1 => regionExpectation (graphBall G u ((m + 1) * w)) A -
      regionExpectation (graphBall G u (m * w)) A

theorem spacedShell_mem (u : V) (w : ℕ) (A : Matrix (Config X) (Config X) ℂ) (m : ℕ) :
    spacedShell G u w A m ∈ supportedOperators X (graphBall G u (m * w)) := by
  cases m with
  | zero => exact regionExpectation_mem_supportedOperators _ _
  | succ m =>
    exact sub_mem (regionExpectation_mem_supportedOperators _ _)
      (supportedOperators_mono (graphBall_mono G u (Nat.mul_le_mul_right w m.le_succ))
        (regionExpectation_mem_supportedOperators _ _))

theorem sum_spacedShell (u : V) (w : ℕ) (A : Matrix (Config X) (Config X) ℂ) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), spacedShell G u w A m =
      regionExpectation (graphBall G u (N * w)) A := by
  induction N with
  | zero => simp [spacedShell]
  | succ N ih => rw [Finset.sum_range_succ, ih, spacedShell, add_sub_cancel]

theorem isHermitian_spacedShell {A : Matrix (Config X) (Config X) ℂ} (hA : A.IsHermitian)
    (u : V) (w m : ℕ) : (spacedShell G u w A m).IsHermitian := by
  cases m with
  | zero => exact isHermitian_regionExpectation hA
  | succ m => exact (isHermitian_regionExpectation hA).sub (isHermitian_regionExpectation hA)

theorem continuous_spacedShell (u : V) (w m : ℕ) :
    Continuous fun A : Matrix (Config X) (Config X) ℂ ↦ spacedShell G u w A m := by
  cases m with
  | zero => exact (regionExpectationCLM _).continuous
  | succ m => exact (regionExpectationCLM _).continuous.sub (regionExpectationCLM _).continuous

/-- An operator localized about `u` at the length `w / 16` is the sum of its spaced shells, and the
norms of the shells decay geometrically. -/
theorem spacedShell_bounds {u : V} {w : ℕ} (hw : 0 < w)
    {A : Matrix (Config X) (Config X) ℂ} {g : ℝ} (hA : ‖A‖ ≤ g)
    (hloc : ∀ s : ℕ, ‖A - regionExpectation (graphBall G u s) A‖ ≤
      g * (2 * Real.exp 32 * Real.exp (-(16 * s / w)))) :
    ∑ m ∈ Finset.range (Fintype.card V + 1), spacedShell G u w A m = A ∧
      ∀ m : ℕ, ‖spacedShell G u w A m‖ ≤ g * (4 * Real.exp 48 * Real.exp (-(16 * m))) := by
  have hg : 0 ≤ g := (norm_nonneg A).trans hA
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  constructor
  · rw [sum_spacedShell]
    simp only [← graphNeighborhood_singleton] at hloc ⊢
    refine regionExpectation_graphNeighborhood_eq_self (E := fun s ↦
      g * (2 * Real.exp 32 * Real.exp (-(16 * s / w)))) ?_ hloc (Nat.le_mul_of_pos_right _ hw)
    have h1 : Filter.Tendsto (fun s : ℕ ↦ 16 * (s : ℝ) / w) Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)).atTop_div_const hw'
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul
      (2 * Real.exp 32)).const_mul g
  · intro m
    cases m with
    | zero =>
      refine (norm_regionExpectation_le _).trans (hA.trans (le_mul_of_one_le_right hg ?_))
      have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 48)
      simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
      linarith
    | succ m =>
      have h (m : ℕ) := hloc (m * w)
      have h1 (m : ℕ) : 16 * ((m * w : ℕ) : ℝ) / w = 16 * m := by push_cast; field_simp
      simp only [h1] at h
      have h2 : Real.exp (-(16 * ((m + 1 : ℕ) : ℝ))) ≤ Real.exp (-(16 * (m : ℝ))) := by
        gcongr
        simp
      calc ‖spacedShell G u w A (m + 1)‖ ≤
            ‖A - regionExpectation (graphBall G u (m * w)) A‖ +
              ‖A - regionExpectation (graphBall G u ((m + 1) * w)) A‖ := by
            rw [spacedShell, ← sub_sub_sub_cancel_left _ _ A]
            exact norm_sub_le _ _
        _ ≤ g * (2 * Real.exp 32 * Real.exp (-(16 * (m : ℝ)))) +
              g * (2 * Real.exp 32 * Real.exp (-(16 * (m : ℝ)))) := by
            refine add_le_add (h m) ((h (m + 1)).trans ?_)
            gcongr
        _ = _ := by
            rw [show -(16 * (m : ℝ)) = 16 + -(16 * ((m + 1 : ℕ) : ℝ)) by push_cast; ring,
              Real.exp_add, show (48 : ℝ) = 32 + 16 by norm_num, Real.exp_add]
            ring

/-- An operator on `B_R(u)`, conjugated by a unitary that is localizing at the length
`8 (ρ + 1) ≤ (R + 1) / 16`, is localized about `u` at the length `(R + 1) / 16`. -/
theorem IsLocalizing.conj_ball_bounds {W : Matrix (Config X) (Config X) ℂ} {F₀ : ℝ}
    {ρ R : ℕ} (hWloc : IsLocalizing G W fun l ↦ F₀ * Real.exp (-(l / (8 * ((ρ : ℝ) + 1)))))
    (hF₀ : 0 ≤ F₀) (hW : W ∈ unitaryGroup (Config X) ℂ) {u : V}
    {P : Matrix (Config X) (Config X) ℂ} (hP : P ∈ supportedOperators X (graphBall G u R))
    {g n : ℝ} (hPn : ‖P‖ ≤ g) (hcard : ((graphBall G u R).card : ℝ) ≤ n)
    (h1 : 128 * ((ρ : ℝ) + 1) ≤ R + 1)
    (h2 : n * F₀ * Real.exp (-(R / (8 * ((ρ : ℝ) + 1)))) ≤ 1) :
    ‖Wᴴ * P * W‖ ≤ g ∧ ∀ m : ℕ,
      ‖Wᴴ * P * W - regionExpectation (graphBall G u m) (Wᴴ * P * W)‖ ≤
        g * (2 * Real.exp 32 * Real.exp (-(16 * m / (R + 1 : ℕ)))) := by
  have hg : 0 ≤ g := (norm_nonneg _).trans hPn
  have hn : 0 ≤ n := (Nat.cast_nonneg _).trans hcard
  have hZn : ‖Wᴴ * P * W‖ ≤ g := by
    rwa [MatrixEvolution.norm_conjTranspose_mul_mul_eq hW hW]
  refine ⟨hZn, fun m ↦ ?_⟩
  push_cast
  rcases le_total m (2 * R) with hm | hm
  · have hm' : (m : ℝ) ≤ 2 * R := by exact_mod_cast hm
    have h4 : 16 * (m : ℝ) / (R + 1) ≤ 32 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    calc _ ≤ g + g := (norm_sub_le _ _).trans
          (add_le_add hZn ((norm_regionExpectation_le _).trans hZn))
      _ = g * (2 * 1) := by ring
      _ ≤ _ := by
        rw [mul_assoc 2, ← Real.exp_add]
        gcongr
        exact Real.one_le_exp (by linarith)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h4 := hWloc (graphBall G u R) P hP (R + j)
    refine (norm_sub_regionExpectation_le_of_subset
      ((graphNeighborhood_graphBall_subset G u R (R + j)).trans
        (graphBall_mono G u (by omega))) _).trans ?_
    have h5 : Real.exp (-(((R + j : ℕ) : ℝ) / (8 * ((ρ : ℝ) + 1)))) ≤
        Real.exp (-(R / (8 * ((ρ : ℝ) + 1)))) * Real.exp (-(16 * j / (R + 1))) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h6 : 16 * (j : ℝ) / (R + 1) ≤ j / (8 * ((ρ : ℝ) + 1)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      push_cast
      rw [add_div]
      linarith
    have h7 : Real.exp (-(16 * (j : ℝ) / (R + 1))) ≤
        Real.exp 32 * Real.exp (-(16 * ((2 * R + j : ℕ) : ℝ) / (R + 1))) := by
      rw [← Real.exp_add, Real.exp_le_exp, ← sub_nonneg]
      have : 32 + -(16 * ((2 * R + j : ℕ) : ℝ) / (R + 1)) - -(16 * (j : ℝ) / (R + 1)) =
          32 / ((R : ℝ) + 1) := by push_cast; field_simp; ring
      rw [this]
      positivity
    set e := Real.exp (-(16 * (j : ℝ) / (R + 1)))
    calc _ ≤ 2 * (g * n * (F₀ * (Real.exp (-(R / (8 * ((ρ : ℝ) + 1)))) * e))) := by
          refine mul_le_mul_of_nonneg_left (h4.trans ?_) zero_le_two
          gcongr
          exact mul_le_mul_of_nonneg_left h5 hF₀
      _ = 2 * g * (n * F₀ * Real.exp (-(R / (8 * ((ρ : ℝ) + 1))))) * e := by ring
      _ ≤ 2 * g * 1 * e := by gcongr
      _ ≤ 2 * g * 1 *
          (Real.exp 32 * Real.exp (-(16 * ((2 * R + j : ℕ) : ℝ) / (R + 1)))) := by gcongr
      _ = _ := by push_cast; ring

end Localizing

end ManyBody
