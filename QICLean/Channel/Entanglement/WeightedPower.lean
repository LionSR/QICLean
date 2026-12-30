/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.WeightedCompletion
public import QICLean.Channel.Entanglement.InvariantTranspose
public import QICLean.Channel.Entanglement.FilteredPower
import QICLean.Channel.Entanglement.CoordinateEmbedding

/-!
# Obtaining powers from weighted products

The maximum of the two partial-transpose weights is adapted
from Tomás Correia, *A Rational IPT Quantum Channel in Dimension 10
with Entanglement-Breaking Index Three over Both Real and Complex
Scalars*, 2026, doi:10.5281/zenodo.25113569.
Successive changes of diagonal filters allow any fixed number of
steps. The zero-weight parts determine the limiting product. Its
failure to break entanglement persists at all sufficiently small
positive parameters, independently of quantitative witness bounds.
-/

@[expose] public section

open Matrix Filter
open scoped Matrix ComplexOrder MatrixOrder Topology

namespace ChoiRectangular

variable {d : ℕ}
local notation "Cell" => Fin d × Fin d
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "Joint" => Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ

variable {w : Fin d × Fin d → ℕ} {v : ℤ → Fin d × Fin d → ℕ} {m : ℕ → Fin d → ℕ}
  {H : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} {k : ℕ}

/-- Map corresponding to one rescaled Choi matrix. -/
noncomputable def weightedMap (w : Cell → ℕ) (t : ℝ) (H : Joint) : Module.End ℂ Mat :=
  mapOfChoiMatrix (weightMatrix w t H)

/-- For positive scale an entanglement-breaking power implies
entanglement breaking of the entire filtered product. -/
theorem isEntanglementBreaking_of_weighted_pow
    (he : ∀ r : ℕ, r < k → ∀ a i, w (a, i) + m r i = v r (a, i) + m (r + 1) a)
    {t : ℝ} (ht : t ≠ 0) (hb : IsEntanglementBreaking ((weightedMap w t H) ^ k)) :
    IsEntanglementBreaking (channelTimeWindow (fun r => weightedMap (v r) t H) 0 k) := by
  let V (r : ℕ) := weightDiagonal (m r) t
  have hn : (V k)⁻¹ * V k = 1 :=
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (weightDiagonal_isUnit _ ht))
  refine isEntanglementBreaking_window_of_intertwine (V := fun r => singleKrausMap (V r))
    ?_ (singleKrausMap_isCPMap _) (singleKrausMap_isCPMap _).isPositiveMap
      (singleKrausMap_retract hn) hb
  intro r hr
  rw [zero_add]
  exact weightMatrix_intertwine (he r hr) H t

/-- Any continuous realization suffices to transfer a nonbreaking product
to a power. The Choi matrix of each limiting step retains precisely those
rows and columns with zero weight for that step. -/
theorem eventually_nonbreaking_weighted_pow
    (he : ∀ r : ℕ, r < k → ∀ a i, w (a, i) + m r i = v r (a, i) + m (r + 1) a)
    {B : ℝ → Joint} (hc : Continuous B) (hz : B 0 = H)
    (hn : ¬ IsEntanglementBreaking (channelTimeWindow (fun r => weightedMap (v r) 0 H) 0 k)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ¬ IsEntanglementBreaking ((weightedMap w t (B t)) ^ k) := by
  let S := fun (t : ℝ) (r : ℤ) => weightedMap (v r) t (B t)
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, ¬ IsEntanglementBreaking (channelTimeWindow (S t) 0 k) := by
    apply eventually_not_isEntanglementBreaking hn
    intro X
    have h := continuous_channelTimeWindow (U := S) (fun i j r =>
      continuous_mapOfChoiMatrix (continuous_weightMatrix (v r) hc) continuous_const) 0 k X
    simpa only [S, hz] using (h.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  filter_upwards [ht, self_mem_nhdsWithin] with t ht ht'
  exact fun hb => ht (isEntanglementBreaking_of_weighted_pow he (show 0 < t from ht').ne' hb)

/-- A compatible PSD matrix with a nonbreaking product of its limiting
steps gives PPT maps of the very same dimension. The Choi matrix can
be chosen positive definite and invariant under output transpose. -/
theorem WeightCompatible.exists_ppt_nonbreaking_pow
    (hw : WeightCompatible w H) (hp : H.PosSemidef)
    (he : ∀ r : ℕ, r < k → ∀ a i, w (a, i) + m r i = v r (a, i) + m (r + 1) a)
    (hn : ¬ IsEntanglementBreaking (channelTimeWindow (fun r => weightedMap (v r) 0 H) 0 k)) :
    ∃ T : Module.End ℂ Mat, (choiMatrix T).PosDef ∧ OutputSymmetric (choiMatrix T) ∧
      IsCPMap T ∧ IsCompletelyCopositiveMap T ∧ ¬ IsEntanglementBreaking (T ^ k) := by
  obtain ⟨t, ht, hb⟩ := ((eventually_weightMatrix_posDef w hp).and
    (eventually_nonbreaking_weighted_pow he (continuous_completedMatrix w H)
      (completedMatrix_zero w H) hn)).exists
  let T := weightedMap w t (completedMatrix w H t)
  have hj : (choiMatrix T).PosDef := by
    unfold T weightedMap
    rw [choiMatrix_mapOfChoiMatrix]
    exact ht
  have hc := (isCPMap_iff_choiMatrix_posSemidef _).mpr hj.posSemidef
  have hs : OutputSymmetric (choiMatrix T) := by
    unfold T weightedMap
    rw [choiMatrix_mapOfChoiMatrix]
    exact hw.outputSymmetric t
  refine ⟨T, hj, hs, hc, isCompletelyCopositiveMap_iff_transpose_comp.mpr ?_, hb⟩
  convert hc using 1
  exact LinearMap.ext (hw.outputSymmetric t).transpose_mapOfChoiMatrix

/-- Symmetric data yield a single IPT map, with both partial transposes
and a positive definite Choi matrix. -/
theorem WeightCompatible.exists_ipt_nonbreaking_pow
    (hw : WeightCompatible w H) (hp : H.PosSemidef) (hs : Hᵀ = H)
    (he : ∀ r : ℕ, r < k → ∀ a i, w (a, i) + m r i = v r (a, i) + m (r + 1) a)
    (hn : ¬ IsEntanglementBreaking (channelTimeWindow (fun r => weightedMap (v r) 0 H) 0 k)) :
    ∃ T : Module.End ℂ Mat, (choiMatrix T).PosDef ∧ IsIPTMap T ∧
      ¬ IsEntanglementBreaking (T ^ k) := by
  obtain ⟨t, ht, hb⟩ := ((eventually_weightMatrix_posDef w hp).and
    (eventually_nonbreaking_weighted_pow he (continuous_completedMatrix w H)
      (completedMatrix_zero w H) hn)).exists
  refine ⟨_, ?_, isIPTMap_of_choiMatrix ht.posSemidef (hw.outputSymmetric t)
    (weightMatrix_completedMatrix_transpose _ hs _), hb⟩
  rw [choiMatrix_mapOfChoiMatrix]
  exact ht

/-- Two-step version with the initial filter equal to the identity.
The two limiting maps are independent principal masks of one matrix. -/
theorem WeightCompatible.exists_ipt_nonbreaking_square
    (hw : WeightCompatible w H) (hp : H.PosSemidef) (hs : Hᵀ = H)
    {p q : Cell → ℕ} {m n : Fin d → ℕ}
    (h₁ : ∀ a i, w (a, i) = p (a, i) + m a)
    (h₂ : ∀ a i, w (a, i) + m i = q (a, i) + n a)
    (hn : ¬ IsEntanglementBreaking ((weightedMap q 0 H).comp (weightedMap p 0 H))) :
    ∃ T : Module.End ℂ Mat, (choiMatrix T).PosDef ∧ IsIPTMap T ∧
      ¬ IsEntanglementBreaking (T ^ 2) := by
  let u := fun r : ℕ => if r = 0 then 0 else if r = 1 then m else n
  let v := fun r : ℤ => if r = 0 then p else q
  apply hw.exists_ipt_nonbreaking_pow (v := v) (m := u) hp hs
  · intro r hr a i
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · simpa [u, v] using h₁ a i
    · simpa [u, v] using h₂ a i
  · simpa [channelTimeWindow, v, Module.End.mul_eq_comp] using hn

end ChoiRectangular
