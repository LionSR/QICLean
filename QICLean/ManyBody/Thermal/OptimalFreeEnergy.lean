/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.SharpDecoupling
public import QICLean.Entropy.Relative.SharpTriangle

/-!
# Minimum free-energy error at a fixed correlation distance

The lower bound applies to arbitrary quantum interactions. Its
optimality uses only pairs of classical cyclic spins. The distance
is held exactly fixed while the local dimension varies.
-/

@[expose] public section

open Matrix Finset ManyBody.GlobalMarkov Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody

section Cut

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {A : Finset V}
    {L R H K ρ : Matrix (Config X) (Config X) ℂ} (hL : L ∈ supportedOperators X A)
    (hR : R ∈ supportedOperators X Aᶜ) (hH : H.IsHermitian)
    (he : H = L + K + R) (β : ℝ)
local notation "Op" => Matrix (Config X) (Config X) ℂ

variable (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) {c t : ℝ}
    (hK : |β| * ‖K - c • (1 : Matrix (Config X) (Config X) ℂ)‖ ≤ t)

include hL hR hH he hρ ht hK

/-- **Optimal free-energy inequality** for a cut, with the product
formed from the input's own marginals. -/
theorem tiltDivergence_productOfMarginals_le :
    tiltDivergence t (traceNorm (productOfMarginals ρ A Aᶜ - ρ)) ≤
      quantumRelativeEntropy ρ (gibbsState β H) := by
  have hu := le_trans (by positivity : 0 ≤ |β| * ‖K - c • (1 : Op)‖) hK
  obtain ⟨a, ha, heq⟩ := exists_tiltDivergence_slope hu
    (traceNorm_productOfMarginals_sub_lt_two hρ ht A)
  obtain ⟨q, hq, hb⟩ := exists_tiltPenalty_productOfMarginals hL hR hH he β hρ ht hK
  rw [heq]
  exact (sub_le_sub_left (tiltPenalty_le_tiltCost hq hu ha) _).trans (hb a ha)

end Cut

variable {t s d E : ℝ}

/-- A larger field budget admits all the original witnesses. -/
theorem IsThermalPair.mono (hp : IsThermalPair s d E) (h : s ≤ t) :
    IsThermalPair t d E := by
  cases hp with
  | cut hL hR hH he β hρ ht hK => exact .cut hL hR hH he β hρ ht (hK.trans h)

/-- The universal lower bound on the feasible set. -/
theorem IsThermalPair.lower (hp : IsThermalPair t d E) : tiltDivergence t d ≤ E := by
  cases hp with
  | cut hL hR hH he β hρ ht hK =>
    exact tiltDivergence_productOfMarginals_le hL hR hH he β hρ ht hK

/-- For any tolerance the thermal cost can be approached without
perturbing the prescribed trace distance. -/
theorem exists_thermalPair_lt (ht : 0 ≤ t) (hd : d ∈ Set.Ico (0 : ℝ) 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E : ℝ, IsThermalPair t d E ∧ E < tiltDivergence t d + ε := by
  obtain ⟨n, m, hn, _, hm, s, hs, w, he, hi⟩ := exists_rational_tiltDivergence ht hd hε
  let : NeZero n := ⟨hn.ne'⟩
  have h := (SumBond.thermalPair hs.1 w n m hm.le).mono hs.2
  rw [he] at h
  exact ⟨_, h, hi⟩

/-- **Exact infimum over thermal cuts.** Equality in the infimum
need not be assumed for finite spin multiplicities. -/
theorem isGLB_thermalPair (ht : 0 ≤ t) (hd : d ∈ Set.Ico (0 : ℝ) 2) :
    IsGLB {E : ℝ | IsThermalPair t d E} (tiltDivergence t d) := by
  refine ⟨fun _ hp ↦ IsThermalPair.lower hp, ?_⟩
  intro c hc
  by_contra! h
  obtain ⟨E, hp, he⟩ := exists_thermalPair_lt ht hd (sub_pos.mpr h)
  linarith only [hc hp, he]

end ManyBody
