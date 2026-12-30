/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.SchmidtNumberCompact

/-!
# Closed Schmidt-number cones without trace normalization

At a nonzero limit one normalizes by the real trace, uses compactness
of the trace-one slice and undoes the normalization. The zero limit
requires no lower trace bound and includes the case of an empty slice.
-/

@[expose] public section

open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius

namespace Matrix

variable {a b : ℕ}

local notation "Bi" => Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ

/-- The zero operator has a decomposition with no summands. -/
theorem hasSchmidtNumberLE_zero (n : ℕ) : HasSchmidtNumberLE n (0 : Bi) := by
  exact ⟨Empty, inferInstance, fun _ => 0, fun i => i.elim, by simp⟩

/-- A nonzero positive matrix has positive real trace. -/
theorem PosSemidef.trace_re_pos_of_ne_zero {ι : Type*} [Fintype ι]
    {X : Matrix ι ι ℂ} (hX : X.PosSemidef) (hne : X ≠ 0) : 0 < X.trace.re := by
  obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp hX.trace_nonneg
  exact hr.lt_of_ne fun he => hne (hX.trace_eq_zero_iff.mp (Complex.ext he.symm hi.symm))

/-- The cone of unnormalized positive operators of bounded Schmidt number
is closed for every bound, including zero. -/
theorem isClosed_setOf_hasSchmidtNumberLE (n : ℕ) :
    IsClosed {ρ : Bi | HasSchmidtNumberLE n ρ} := by
  refine isClosed_iff_frequently.mpr fun X hX => ?_
  have hp : X.PosSemidef :=
    (isClosed_iff_frequently.mp isClosed_setOfPred_posSemidef X)
      (hX.mono fun _ h => HasSchmidtNumberLE.posSemidef h)
  by_cases hx : X = 0
  · rw [hx]
    exact hasSchmidtNumberLE_zero n
  let t (Y : Bi) := Y.trace.re
  have htx : 0 < t X := hp.trace_re_pos_of_ne_zero hx
  have ht : ContinuousAt t X := (continuous_id.matrix_trace.re).continuousAt
  have hl : ContinuousAt (fun Y => (t Y)⁻¹ • Y) X :=
    (ht.inv₀ htx.ne').smul continuousAt_id
  have hn : HasSchmidtNumberLE n ((t X)⁻¹ • X) ∧ trace ((t X)⁻¹ • X) = 1 := by
    refine (isCompact_setOf_hasSchmidtNumberLE_trace_one n).isClosed.mem_of_frequently_of_tendsto
      ?_ hl.tendsto
    refine (hX.and_eventually (ht.eventually_ne htx.ne')).mono ?_
    rintro Y ⟨hY, hy⟩
    have h : HasSchmidtNumberLE n Y := hY
    obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp h.posSemidef.trace_nonneg
    have he : (t Y : ℂ) = trace Y := Complex.ext rfl hi
    refine ⟨h.smul (inv_nonneg.mpr hr), ?_⟩
    rw [trace_smul, Complex.real_smul, Complex.ofReal_inv, ← he,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hy)]
  change HasSchmidtNumberLE n X
  simpa only [smul_smul, mul_inv_cancel₀ htx.ne', one_smul] using hn.1.smul htx.le

/-- The separable cone is closed even without trace or dimension lower bounds. -/
theorem isClosed_setOf_isSeparable : IsClosed {ρ : Bi | ρ.IsSeparable} := by
  simp_rw [← hasSchmidtNumberLE_one_iff_isSeparable]
  exact isClosed_setOf_hasSchmidtNumberLE 1

end Matrix
