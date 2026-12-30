/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.ProjectionDistance
public import QICLean.ManyBody.Thermal.CyclicBond
public import Mathlib.Data.ZMod.Basic
import QICLean.Entropy.Relative.BinaryLikelihood
import QICLean.Analysis.Exponential.Involution

/-!
# Optimal mutual information at fixed distance from independence

A general relative entropy has two freely chosen states. For mutual
information the reference must be the product of the first state's
own marginals. The same lower envelope remains sharp. Two classical
cyclic spins suffice up to an arbitrarily small information error,
with no error in the specified trace norm.
-/

@[expose] public section

open Matrix Finset ManyBody.GlobalMarkov
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace ManyBody

namespace SumBond

variable {V G : Type*} [Fintype V] [DecidableEq V] [AddCommGroup G] [Fintype G]
    [DecidableEq G] {x y : V} {A : Finset V}
local notation "Spins" => fun _ : V ↦ G
local notation "Ω" => Config (fun _ : V ↦ G)

/-- Joint evaluation of the trace norm and the mutual information. -/
theorem projection_statistics (hx : x ∈ A) (hy : y ∉ A) (T : Finset G) (w : ℝ) :
    let p : ℝ := T.card / (Fintype.card G : ℝ)
    let ρ := gibbsState (-w) (projection x y T)
    traceNorm (productOfMarginals (X := Spins) ρ A Aᶜ - ρ) =
        2 * |p * Real.exp w / Real.binaryPartition p w - p| ∧
    stateMutualInformation (X := Spins) ρ
      (gibbsState_isHermitian (-w) (projection_isHermitian x y T)) A Aᶜ =
        Real.binaryTiltInformation p w := by
  intro p ρ
  have hp : p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by unfold p; positivity, (div_le_one (by positivity)).mpr (Nat.cast_le.mpr T.card_le_univ)⟩
  have h := ne_of_mem_of_not_mem hx hy
  have ha : regionExpectation A (projection x y T) = p • (1 : Matrix Ω Ω ℂ) := by
    rw [projection_comm]
    exact regionExpectation_projection h.symm hy T
  have hb := regionExpectation_projection h (by simpa using hx : x ∉ Aᶜ) T
  have hh := projection_isHermitian x y T
  have hs := projection_mul_self x y T
  exact ⟨traceNorm_productOfMarginals_sub_projection hh hs hp ha hb w,
    stateMutualInformation_gibbsState_projection hh hs hp ha hb w⟩

end SumBond

/-- Two classical spins, faithful joint state, uniform marginals, exact
prescribed distance and information within any positive tolerance. -/
theorem exists_diagonal_near_vajda {d ε : ℝ}
    (hd : d ∈ Set.Ico (0 : ℝ) 2) (hε : 0 < ε) :
    ∃ (n : ℕ) (_ : NeZero n)
      (ρ : Matrix (Fin 2 → ZMod n) (Fin 2 → ZMod n) ℂ) (hr : ρ.PosDef),
      let A : Finset (Fin 2) := {0}
      let τ := productOfMarginals (X := fun _ : Fin 2 ↦ ZMod n) ρ A Aᶜ
      ρ.trace = 1 ∧ (∀ i j, i ≠ j → ρ i j = 0) ∧
      τ = (Fintype.card (Fin 2 → ZMod n) : ℝ)⁻¹ • (1 : Matrix _ _ ℂ) ∧
      traceNorm (τ - ρ) = d ∧
      stateMutualInformation (X := fun _ : Fin 2 ↦ ZMod n) ρ hr.isHermitian A Aᶜ <
        Real.vajda d + ε := by
  obtain ⟨n, m, hn, _, hm, w, hd', hv⟩ := exists_rational_binaryTilt d hd hε
  let inst : NeZero n := ⟨hn.ne'⟩
  obtain ⟨T, _, ht⟩ := exists_subset_card_eq (show m ≤ (univ : Finset (ZMod n)).card by
    rw [card_univ, ZMod.card]
    exact hm.le)
  let A : Finset (Fin 2) := {0}
  have hx : (0 : Fin 2) ∈ A := by simp [A]
  have hy : (1 : Fin 2) ∉ A := by simp [A]
  let P := SumBond.projection (0 : Fin 2) 1 T
  have hh := SumBond.projection_isHermitian (0 : Fin 2) 1 T
  have hs := SumBond.projection_mul_self (0 : Fin 2) 1 T
  obtain ⟨h1, h2⟩ := SumBond.projection_statistics hx hy T w
  rw [ht, ZMod.card] at h1 h2
  refine ⟨n, inst, gibbsState (-w) P, gibbsState_posDef _ hh, gibbsState_trace _ hh,
    ?_, ?_, h1.trans hd', h2.trans_lt hv⟩
  · intro i j hij
    unfold gibbsState P
    rw [neg_neg, hh.exp_smul_of_idempotent hs]
    simp [SumBond.projection, hij]
  have hp : (T.card : ℝ) / Fintype.card (ZMod n) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (Nat.cast_le.mpr T.card_le_univ)⟩
  refine productOfMarginals_eq_uniform (regionExpectation_gibbsState_projection hh hs hp ?_ w)
    (regionExpectation_gibbsState_projection hh hs hp ?_ w)
  · rw [SumBond.projection_comm]
    exact SumBond.regionExpectation_projection (by decide) hy T
  exact SumBond.regionExpectation_projection (by decide) (by simpa using hx : (0 : Fin 2) ∉ Aᶜ) T

/-- **Sharp mutual information at fixed distance from independence.**
Taking the product of the state's own marginals as the reference incurs
no loss in the best dimension-independent lower bound. -/
theorem stateMutualInformation_lower_bound_iff {d c : ℝ} (hd : d ∈ Set.Ico (0 : ℝ) 2) :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (X : V → Type)
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]
      (ρ : Matrix (Config X) (Config X) ℂ) (hr : ρ.PosSemidef),
      ρ.trace = 1 → ∀ A : Finset V, traceNorm (productOfMarginals ρ A Aᶜ - ρ) = d →
        c ≤ stateMutualInformation ρ hr.isHermitian A Aᶜ) ↔ c ≤ Real.vajda d := by
  constructor
  · intro h
    by_contra! hlt
    obtain ⟨n, _, ρ, hr, ht, _, _, he, hi⟩ :=
      exists_diagonal_near_vajda hd (sub_pos.mpr hlt)
    have hu := h (Fin 2) (fun _ ↦ ZMod n) ρ hr.posSemidef ht {0} he
    linarith only [hu, hi]
  rintro h V _ _ X _ _ _ ρ hr ht A rfl
  exact h.trans (vajda_le_stateMutualInformation hr ht A)

end ManyBody
