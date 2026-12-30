/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.PerronFilter
public import QICLean.Channel.Entanglement.EntanglementBreakingLimit
import QICLean.Channel.Entanglement.PPTChannelSquare

/-!
# Regularizing powers by a trace-and-prepare perturbation

Small unnormalized depolarizing admixtures make both the map and its
adjoint positivity improving. The open failure of entanglement breaking
then survives Perron normalization at the same dimension.
-/

@[expose] public section

open Matrix Filter
open scoped Matrix ComplexOrder MatrixOrder Topology

namespace Matrix

variable {d : ℕ} {T L : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- The trace times identity map is self-adjoint for the trace pairing. -/
theorem traceAdjointMap_tracePrepare_one (d : ℕ) :
    traceAdjointMap (tracePrepareMap (α := Fin d) (1 : Matrix (Fin d) (Fin d) ℂ)) =
      tracePrepareMap (1 : Matrix (Fin d) (Fin d) ℂ) := by
  apply LinearMap.ext
  intro X
  refine ext_iff_trace_mul_right.mpr fun Y => ?_
  rw [trace_traceAdjointMap_mul, tracePrepareMap_apply, tracePrepareMap_apply, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, trace_smul, trace_smul, smul_eq_mul,
    smul_eq_mul, mul_comm]

/-- Adding any positive amount of trace times identity makes a positive
map strictly positive on all nonzero positive operators. -/
theorem posDef_add_tracePrepare_one (hT : IsPositiveMap T) {t : ℝ} (ht : 0 < t)
    (X : Mat) (hx : X.PosSemidef) (hn : X ≠ 0) :
    ((T + (t : ℂ) • tracePrepareMap (α := Fin d) (1 : Mat)) X).PosDef := by
  have hp : 0 < X.trace := hx.trace_nonneg.lt_of_ne fun h => hn (hx.trace_eq_zero_iff.mp h.symm)
  rw [LinearMap.add_apply, LinearMap.smul_apply, tracePrepareMap_apply, add_comm]
  exact ((PosDef.one.smul hp).smul (show 0 < (t : ℂ) by positivity)).add_posSemidef (hT X hx)

/-- A common regularization for the PPT and IPT cases. Positivity improving
on both sides supplies a faithful left eigenmatrix. Only complete positivity
is used here, so the regularization is independent of the symmetry class. -/
theorem exists_strict_perturbation
    (hT : IsCPMap T) {k : ℕ} (hn : ¬ IsEntanglementBreaking (T ^ k)) :
    ∃ t : ℝ, 0 < t ∧
      let U := T + (t : ℂ) • tracePrepareMap (α := Fin d) (1 : Mat)
      ¬ IsEntanglementBreaking (U ^ k) ∧ (∀ X, X.PosSemidef → X ≠ 0 → (U X).PosDef) ∧
        ∃ (H : Mat) (r : ℝ), H.PosDef ∧ 0 < r ∧ traceAdjointMap U H = (r : ℂ) • H := by
  have : NeZero d := ⟨by
    rintro rfl
    apply hn
    rw [Subsingleton.elim (T ^ k) (0 : Module.End ℂ (Matrix (Fin 0) (Fin 0) ℂ))]
    exact isEntanglementBreaking_zero⟩
  let Δ := tracePrepareMap (α := Fin d) (1 : Mat)
  obtain ⟨t, hn', ht⟩ :=
    ((eventually_not_isEntanglementBreaking_pow hn Δ).and self_mem_nhdsWithin).exists
  change 0 < t at ht
  let U := T + (t : ℂ) • Δ
  have hu : IsCPMap U :=
    hT.add ((tracePrepareMap_isCPMap 1 PosSemidef.one).smul_nonneg ht.le)
  have hstrict : ∀ X, X.PosSemidef → X ≠ 0 → (traceAdjointMap U X).PosDef := by
    dsimp only [U, Δ]
    rw [traceAdjointMap_add, traceAdjointMap_smul, traceAdjointMap_tracePrepare_one]
    exact posDef_add_tracePrepare_one hT.traceAdjointMap.isPositiveMap ht
  exact ⟨t, ht, hn', posDef_add_tracePrepare_one hT.isPositiveMap ht,
    exists_posDef_eigenmatrix_of_strict hu.traceAdjointMap.isPositiveMap hstrict⟩

/-- Any failure at a fixed power occurs also for a positivity-improving
trace-preserving PPT channel, in the same dimension. -/
theorem exists_strict_pptChannel_not_entanglementBreaking_pow
    (hT : IsCPMap T) (hT' : IsCompletelyCopositiveMap T)
    {k : ℕ} (hn : ¬ IsEntanglementBreaking (T ^ k)) :
    ∃ L : Module.End ℂ Mat, IsChannel L ∧ IsCompletelyCopositiveMap L ∧
      (∀ X, X.PosSemidef → X ≠ 0 → (L X).PosDef) ∧ ¬ IsEntanglementBreaking (L ^ k) := by
  obtain ⟨t, ht, hn', hstrict, H, r, hH, hr, he⟩ := exists_strict_perturbation hT hn
  let U := T + (t : ℂ) • tracePrepareMap (α := Fin d) (1 : Mat)
  have hu : IsCPMap U :=
    hT.add ((tracePrepareMap_isCPMap 1 PosSemidef.one).smul_nonneg ht.le)
  have hu' : IsCompletelyCopositiveMap U :=
    hT'.add ((tracePrepareMap_isCompletelyCopositiveMap PosSemidef.one).smul_nonneg ht.le)
  obtain ⟨L, hl, hl', hpow, hs⟩ := exists_pptChannel_of_posDef_eigenmatrix hu hu' hH hr he
  exact ⟨L, hl, hl', hs hstrict, fun h => hn' ((hpow k).mp h)⟩

end Matrix
