/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.StripFlow
public import QICLean.ManyBody.Dynamics.Propagation.InfluenceTail
import QICLean.ManyBody.Dynamics.DecayPropagation
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval

/-!
# Cutting a charge-conserving drive

The two regional restrictions may share empty supports. Such
terms have zero incidence, so the two regional tails together
still fit within the full tail.
-/

public section

open Matrix Set Real
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {Γ D E S : Finset V}
  {R : ℕ} {x y : V} {W : ℕ → ℝ}

variable [Fintype V] {ι : Type*} {T : ι → Finset V} {i : ι}
  {X : V → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {q : V → Matrix (Config X) (Config X) ℂ} {m b : ℝ}

variable [Fintype ι] {Φ : ℝ → Interaction X T}
  {U Y Z : ℝ → Matrix (Config X) (Config X) ℂ} {t : ℝ}
local notation "Op" => Matrix (Config X) (Config X) ℂ
variable {Ψ : ℝ → Interaction X T} {K : ℕ} {M C η : ℝ}

open Finset

theorem IsChargeDrive.conj_total (hΦ : IsChargeDrive Φ q U) (ht : t ∈ Icc (0 : ℝ) 1) :
    (U t)ᴴ * regionCharge q Finset.univ * U t = regionCharge q Finset.univ := by
  have h := MatrixEvolution.commute_of_hasDerivWithinAt_Icc
    (G := fun s ↦ (Φ s).hamiltonian) (LocalInteraction.continuousOn_hamiltonian hΦ.continuous)
    hΦ.zero hΦ.deriv (W := regionCharge q Finset.univ)
    (fun s hs ↦ Commute.sum_right _ _ _ fun i _ ↦ (hΦ.conserves s hs i).symm) ht
  rw [mul_assoc, h.eq, ← mul_assoc, ← star_eq_conjTranspose,
    Unitary.star_mul_self_of_mem (hΦ.unitary ht), one_mul]

theorem IsChargeDrive.restrict (hΦ : IsChargeDrive Φ q U) (p : ι → Prop) [DecidablePred p]
    (hY₀ : Y 0 = 1) (hY : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Y
      (Complex.I • (((Φ s).restrict p).hamiltonian * Y s)) (Icc 0 1) s) :
    IsChargeDrive (fun s ↦ (Φ s).restrict p) q Y where
  charge := hΦ.charge
  hermitian _ hs i := LocalInteraction.isHermitian_restrict_term (hΦ.hermitian _ hs i)
  continuous := Interaction.continuousOn_restrict_term hΦ.continuous p
  conserves s hs i := by
    by_cases hi : p i
    · simpa [hi] using hΦ.conserves s hs i
    simp [hi]
  zero := hY₀
  deriv := hY

theorem IsRegionalFlow.isChargeDrive (hY : IsRegionalFlow Φ D Y) (hΦ : IsChargeDrive Φ q U) :
    IsChargeDrive (fun s ↦ (Φ s).restrict fun i ↦ T i ⊆ D) q Y :=
  hΦ.restrict _ hY.zero hY.deriv

theorem IsChargeDrive.exists_below (hΦ : IsChargeDrive Φ q U) (G : SimpleGraph V) (K : ℕ) :
    ∃ Y : ℝ → Op, IsChargeDrive (fun s ↦ (Φ s).below G K) q Y := by
  let p (i : ι) := supportDiameter G (T i) < (K : ℕ∞)
  obtain ⟨Y, hY, hY', -⟩ := MatrixEvolution.exists_unitary_solution_Icc
    (G := fun s ↦ ((Φ s).restrict p).hamiltonian) zero_le_one
    (LocalInteraction.continuousOn_hamiltonian (Φ := fun s ↦ (Φ s).restrict p)
      (Interaction.continuousOn_restrict_term hΦ.continuous p))
    (fun _ hs ↦ Interaction.isHermitian_hamiltonian fun i ↦
      LocalInteraction.isHermitian_restrict_term (hΦ.hermitian _ hs i))
  exact ⟨Y, hΦ.restrict p hY hY'⟩

/-- The two cuts can be made in either order. -/
theorem IsRegionalFlow.isChargeDrive_below (hY : IsRegionalFlow (fun s ↦ (Φ s).below G K) D Y)
    (hΦ : IsChargeDrive Φ q U) :
    IsChargeDrive (fun s ↦ Interaction.below ((Φ s).restrict fun i ↦ T i ⊆ D) G K) q Y := by
  obtain ⟨P, hP⟩ := hΦ.exists_below G K
  simp only [Interaction.below_restrict]
  exact hY.isChargeDrive hP

theorem IsChargeDrive.continuousOn_influenceTail (hΦ : IsChargeDrive Φ q U)
    (G : SimpleGraph V) (K : ℕ) (M t : ℝ) :
    ContinuousOn (fun s ↦ influenceTail G T (Φ s).multiWeight K M t) (Icc 0 1) := by
  exact continuousOn_finsetSum _ fun i _ ↦
    (Interaction.continuousOn_multiWeight hΦ.continuous i).mul continuousOn_const

end ManyBody
