/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Average.IndexScaling
import QICLean.ManyBody.Dynamics.DecayProducts
import QICLean.ManyBody.ChargeTransport.Average.PowerCut
import Mathlib.Tactic.Ring

/-!
# The usual half torus and its two boundary corrections

Only one observation radius is needed for the index. The two
neighbourhoods in the torus index theorem admit a common radius
`L / 32` inside the strips, including at odd side lengths.
-/

@[expose] public section

open Matrix Set Real
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace ManyBody

variable {d L w K : ℕ} {m b M t α δ ε η : ℝ} {j : Fin d}

variable [NeZero L] {X : (Fin d → ZMod L) → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {T : ι → Finset (Fin d → ZMod L)}
  {q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ}

variable {Φ : ℝ → Interaction X T} {U : ℝ → Matrix (Config X) (Config X) ℂ}
  {Ua : ZMod L → ℝ → Matrix (Config X) (Config X) ℂ}
variable {f g ν κ ζ : ℕ → ℝ} {r : ℕ → ℕ}

local notation "Op" => Matrix (Config X) (Config X) ℂ
local notation "Tn" => toEuclideanCLM (n := Config X) (𝕜 := ℂ)
variable {C c : ℝ}

/-- Enlargement of either boundary neighbourhood fits in the required
strip. Account for the shift by one at the far boundary. -/
theorem torus_index_neighborhoods (j : Fin d) (hL : 8 ≤ L) :
    graphNeighborhood (torusGraph d L)
      (graphNeighborhood (torusGraph d L) (torusStrip j 0 0) (L / 16)) (L / 32) ⊆
        torusStrip j 0 (L / 8) ∧
    graphNeighborhood (torusGraph d L) (graphNeighborhood (torusGraph d L)
      (torusStrip j ((L / 2 - 1 : ℕ) : ZMod L) 0) (L / 16)) (L / 32) ⊆
        torusStrip j ((L / 2 : ℕ) : ZMod L) (L / 8) := by
  have hhalf : (((L / 2 - 1 : ℕ) : ZMod L) - ((L / 2 : ℕ) : ZMod L)).valMinAbs.natAbs ≤ 1 := by
    rw [Nat.cast_sub (by omega), sub_right_comm, sub_self, zero_sub, ZMod.natAbs_valMinAbs_neg,
      ZMod.valMinAbs_natCast_of_le_half (by omega)]
    simp
  constructor
  · exact graphNeighborhood_graphNeighborhood_subset.trans
      ((graphNeighborhood_torusStrip_subset _ _ _ _).trans (torusStrip_subset (by simp; omega)))
  exact graphNeighborhood_graphNeighborhood_subset.trans
    ((graphNeighborhood_torusStrip_subset _ _ _ _).trans (torusStrip_subset (by omega)))

/-- The clustering coefficient between the two strips. -/
noncomputable def torusIndexClustering (d : ℕ) (C c : ℝ) (L : ℕ) : ℝ :=
  |C| * ((L : ℝ) ^ d * ((L : ℝ) ^ d * exp (-(c * (L / 4 : ℕ)))))

/-- Even after counting both strips the rate is exponential. -/
theorem stretched_torusIndexClustering (hc : 0 < c) (d : ℕ) (C : ℝ) :
    HasStretchedRate (torusIndexClustering d C c) 1 := by
  have h : HasStretchedRate (fun L : ℕ ↦ exp (-(c * (L / 4 : ℕ)))) 1 := by
    simpa only [one_mul, Real.rpow_one] using
      (hasStretchedRate_exp_rpow hc 1).comp_of_succ_rpow_le zero_lt_one
        (Nat.cast_pos.mpr (by decide : 0 < 4)) zero_le_one
        (radius_le_div_succ (by decide : 0 < 4))
  exact ((h.nat_pow_mul zero_lt_one d).nat_pow_mul zero_lt_one d).const_mul |C|

/-- The half-torus index under volume-averaged decay, in the geometry
of the two neighbourhoods and directional clustering of the usual
torus theorem. The full unitary need not satisfy a uniform locality
estimate at every radius. -/
theorem IsChargeDrive.halfTorus_index
    (hΦ : IsChargeDrive Φ q U) (j : Fin d) (hL : 8 ≤ L)
    (hm : ∀ v, ‖q v‖ ≤ m)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1,
      HasAveragedBound (torusGraph d L) T (Φ s).multiWeight f g)
    (hUa : ∀ a : ZMod L, a = 0 ∨ a = ((L / 2 : ℕ) : ZMod L) →
      IsRegionalFlow Φ (torusStrip j a (L / 8)) (Ua a))
    (ht : t ∈ Icc (0 : ℝ) 1)
    {Ω : EuclideanSpace ℂ (Config X)} (hΩ : ‖Ω‖ = 1)
    {K₁ K₂ : Op} (hK₁ : K₁.IsHermitian) (hK₂ : K₂.IsHermitian)
    (hK₁S : K₁ ∈ supportedOperators X
      (graphNeighborhood (torusGraph d L) (torusStrip j 0 0) (L / 16)))
    (hK₂S : K₂ ∈ supportedOperators X (graphNeighborhood (torusGraph d L)
      (torusStrip j ((L / 2 - 1 : ℕ) : ZMod L) 0) (L / 16)))
    (h₁ : ‖K₁‖ ≤ m * (L : ℝ) ^ d) (h₂ : ‖K₂‖ ≤ m * (L : ℝ) ^ d)
    (hν : 0 ≤ ν L) (hinv : vectorVariance Ω (U t) ≤ ν L ^ 2)
    (hκ : 0 ≤ κ L)
    (hK : vectorVariance Ω (regionCharge q (halfTorus j) - K₁ - K₂) ≤ κ L ^ 2)
    (hclus : ∀ S S', ∀ A ∈ supportedOperators X S, ∀ B ∈ supportedOperators X S', ∀ r : ℕ,
      (∀ x ∈ S, ∀ y ∈ S', r ≤ (y j - x j).valMinAbs.natAbs) →
      ‖⟪Ω, Tn (A * B) Ω⟫_ℂ - ⟪Ω, Tn A Ω⟫_ℂ * ⟪Ω, Tn B Ω⟫_ℂ‖ ≤
        C * ‖A‖ * ‖B‖ * S.card * S'.card * Real.exp (-(c * r))) :
    ∃ n : ℤ, ‖⟪Ω, Tn (chargeIncrement q (halfTorus j) (Ua 0 t)) Ω⟫_ℂ - n‖ ≤
      averagedIndexError d m t f g (· / 32) ν κ (torusIndexClustering d C c) L := by
  obtain ⟨hD, hE⟩ := torus_index_neighborhoods j hL
  refine hΦ.exists_int_of_averagedBound j (by omega) hm (by omega) hb hUa ht hΩ hK₁ hK₂
    hK₁S hK₂S hD hE h₁ h₂ hν hinv hκ hK (fun A hA B hB ↦ ?_)
  refine (hclus _ _ A hA B hB (L / 4) fun x hx y hy ↦
    le_trans (by omega) (le_natAbs_valMinAbs_sub_of_mem_torusStrip hx hy)).trans ?_
  have hv (S : Finset (Fin d → ZMod L)) : (S.card : ℝ) ≤ (L : ℝ) ^ d :=
    (Nat.cast_le.mpr (Finset.card_le_univ S)).trans_eq (card_torus_sites d L)
  calc _ ≤ |C| * ‖A‖ * ‖B‖ * (L : ℝ) ^ d * (L : ℝ) ^ d * exp (-(c * (L / 4 : ℕ))) := by
          gcongr
          · exact le_abs_self _
          · exact hv _
          · exact hv _
    _ = _ := by unfold torusIndexClustering; ring

end ManyBody
