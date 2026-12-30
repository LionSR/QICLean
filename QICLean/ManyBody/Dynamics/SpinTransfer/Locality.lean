/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.SpinTransfer.Exponential
public import QICLean.ManyBody.Dynamics.ConeTests
import QICLean.ManyBody.Dynamics.WeightedCommutator
import QICLean.Analysis.Norm.Commutator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp exponential speed for arbitrary spin observables

The regional estimate uses the smaller support and holds for any
choice of local spin observables, even those outside the real span of
the Clifford family. It includes the factor linear near time zero.
-/

@[expose] public section

open Matrix Finset SpinRotation
open scoped Matrix Matrix.Norms.L2Operator

namespace ManyBody.SpinTransfer

open Real

variable {n : ℕ}
local notation "Site" => Fin (n + 1)
local notation "Spins" => (fun _ : Site ↦ Bool)
local notation "Ω" => Config Spins
local notation "Op" => Matrix Ω Ω ℂ

variable {w : Fin n → ℝ} {S D : Finset (Fin (n + 1))}
  {q : Fin (n + 1) → ℝ} {K r J s : ℝ}
  {A B : Matrix (Config (fun _ : Fin (n + 1) ↦ Bool)) (Config (fun _ : Fin (n + 1) ↦ Bool)) ℂ}

open SimpleGraph Real.LinearCone

private theorem HasBudget.norm_commutator_right (hw : HasBudget w J) (hJ : 0 < J) (hs : 0 < s)
    (hSD : Disjoint S D) (hA : A ∈ supportedOperators Spins S)
    (hB : B ∈ supportedOperators Spins D) (l : ℕ)
    (hd : ∀ x ∈ S, ∀ y ∈ D, (l : ℕ∞) ≤ (pathGraph (n + 1)).edist x y) (t : ℝ) :
    let M := heisenbergEvolution (chain w).hamiltonian t A
    ‖M * B - B * M‖ ≤
      2 * ‖A‖ * ‖B‖ * D.card * amplification s (J * |t|) l := by
  have hsub : S ⊆ Dᶜ := fun _ hx ↦ mem_compl.mpr (disjoint_left.mp hSD hx)
  have ha := supportedOperators_mono hsub hA
  let M := heisenbergEvolution (chain w).hamiltonian t A
  let R := heisenbergEvolution ((chain w).partialHamiltonian
    (insideTerms (chainBond n) Dᶜ)) t A
  have hc : Commute R B := commute_of_mem_supportedOperators_of_disjoint
    (Interaction.heisenbergEvolution_inside_mem (chain w) ha _) hB disjoint_compl_left
  have he := norm_commutator_le (M - R) B
  rw [sub_mul, mul_sub, hc.eq, sub_sub_sub_cancel_right] at he
  have h₁ := hw.norm_sub_inside_le hJ hs hsub hA l (by rwa [compl_compl]) t
  have h₂ : cutNorm w Dᶜ / J ≤ D.card := (div_le_iff₀ hJ).mpr (hw.cutNorm_compl_le D)
  have h₃ := amplification_nonneg hs (mul_nonneg hJ.le (abs_nonneg t)) l
  refine he.trans ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)) h₃) (by positivity)).trans_eq ?_
  ring

/-- Regional commutator estimate before taking the minimum with the
trivial bound. Its time dependence vanishes exactly at the origin. -/
theorem HasBudget.norm_commutator_le (hw : HasBudget w J) (hJ : 0 < J) (hs : 0 < s)
    (hSD : Disjoint S D) (hA : A ∈ supportedOperators Spins S)
    (hB : B ∈ supportedOperators Spins D) (l : ℕ)
    (hd : ∀ x ∈ S, ∀ y ∈ D, (l : ℕ∞) ≤ (pathGraph (n + 1)).edist x y) (t : ℝ) :
    let M := heisenbergEvolution (chain w).hamiltonian t A
    ‖M * B - B * M‖ ≤
      2 * ‖A‖ * ‖B‖ * (min S.card D.card : ℕ) * amplification s (J * |t|) l := by
  dsimp only
  rcases le_total D.card S.card with h | h
  · rw [min_eq_right h]
    exact hw.norm_commutator_right hJ hs hSD hA hB l hd t
  have hH := Interaction.isHermitian_hamiltonian (isHermitian_chain w)
  rw [min_eq_left h, norm_commutator_heisenbergEvolution_neg hH]
  have hh := hw.norm_commutator_right hJ hs hSD.symm hB hA l
    (fun y hy x hx ↦ by rw [SimpleGraph.edist_comm]; exact hd x hx y hy) (-t)
  dsimp only at hh
  rw [abs_neg, mul_right_comm 2 ‖B‖ ‖A‖] at hh
  exact hh

/-- Choose the exponential tilt separately at each distance. The
trivial norm bound caps the estimate inside the front. -/
theorem HasBudget.linear_cone_of_amplification (hw : HasBudget w J) (hJ : 0 < J)
    {a α v C : ℝ} (hC : 0 ≤ C) (t : ℝ)
    (h : ∀ l : ℕ, ∃ s : ℝ, 0 < s ∧ min 1 (amplification s (J * |t|) l) ≤
      C * min 1 (J * |t|) * profile a α (v * (J * |t|)) l) :
    HasLinearCone (pathGraph (n + 1)) Spins (heisenbergEvolution (chain w).hamiltonian t)
      a α v (2 * C) (J * |t|) := by
  have hL := mul_nonneg hJ.le (abs_nonneg t)
  refine HasLinearCone.of_commutator hL (by positivity) ?_
  intro S D hSD A hA B hB l hd
  obtain ⟨s, hs, hs'⟩ := h l
  have h₁ := hw.norm_commutator_le hJ hs hSD hA hB l hd t
  dsimp only at h₁
  let k := min S.card D.card
  by_cases hk : k = 0
  · change min S.card D.card = 0 at hk
    simpa only [hk, Nat.cast_zero, mul_zero, zero_mul] using h₁
  have h₂ := _root_.norm_commutator_le (heisenbergEvolution (chain w).hamiltonian t A) B
  rw [norm_heisenbergEvolution (Interaction.isHermitian_hamiltonian (isHermitian_chain _)),
    mul_right_comm 2 ‖B‖ ‖A‖] at h₂
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  let R := 2 * ‖A‖ * ‖B‖ * k
  have hR : 0 ≤ R := by unfold R; positivity
  have h₃ : ‖heisenbergEvolution (chain w).hamiltonian t A * B -
      B * heisenbergEvolution (chain w).hamiltonian t A‖ ≤
      R * min 1 (amplification s (J * |t|) l) := by
    rw [mul_min_of_nonneg _ _ hR, mul_one]
    exact le_min (h₂.trans (le_mul_of_one_le_right (by positivity) hk')) h₁
  refine h₃.trans ((mul_le_mul_of_nonneg_left hs' hR).trans_eq ?_)
  unfold R k
  ring

/-- Linear cone with explicit sharp exponential velocity and constants
independent of the length and all signs of the couplings. -/
theorem HasBudget.linear_cone (hw : HasBudget w J) (hJ : 0 < J) (hs : 0 < s) (t : ℝ) :
    HasLinearCone (pathGraph (n + 1)) Spins (heisenbergEvolution (chain w).hamiltonian t)
      s 1 (speed s) (2 * coneConstant s) (J * |t|) := by
  refine hw.linear_cone_of_amplification hJ (zero_le_one.trans (one_le_coneConstant hs)) t
    fun l ↦ ⟨s, hs, ?_⟩
  exact min_amplification_le hs (mul_nonneg hJ.le (abs_nonneg _)) (Nat.cast_nonneg l)

end ManyBody.SpinTransfer
