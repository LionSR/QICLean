/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.EntanglementBreakingLimit
public import QICLean.Channel.Positive.TraceMemoryPullback
import QICLean.Channel.KrausMap.DiagonalFilters

/-!
# Intertwining a time-dependent product with a power

Use different filters at each time. No hypothesis on the intermediate
filters is needed, provided they intertwine the steps. The initial
filter must be completely positive and the terminal filter must admit
a positive left inverse to transfer entanglement breaking.
-/

@[expose] public section

open Filter
open scoped Matrix ComplexOrder Topology

namespace Matrix

variable {d n : ℕ} {k : ℕ} {s : ℤ}
  {T : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)}
  {S : ℤ → Module.End ℂ (Matrix (Fin n) (Fin n) ℂ)}
  {V : ℕ → Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}

/-- Telescope the intertwining identities, including empty windows. -/
theorem pow_intertwine_channelTimeWindow
    (he : ∀ r : ℕ, r < k → T.comp (V r) = (V (r + 1)).comp (S (s + r))) :
    (T ^ k).comp (V 0) = (V k).comp (channelTimeWindow S s k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', channelTimeWindow]
    change T.comp ((T ^ k).comp (V 0)) = ((V (k + 1)).comp (S (s + k))).comp _
    rw [ih (fun r hr => he r (Nat.lt_succ_of_lt hr)), ← he k k.lt_succ_self]
    rfl

/-- A power that breaks entanglement forces every product obtainable by
these filters to break entanglement, even if its local dimension differs. -/
theorem isEntanglementBreaking_window_of_intertwine
    (he : ∀ r : ℕ, r < k → T.comp (V r) = (V (r + 1)).comp (S (s + r)))
    (hi : IsCPMap (V 0)) {W : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
    (hp : IsPositiveMap W) (hl : Function.LeftInverse W (V k))
    (ht : IsEntanglementBreaking (T ^ k)) : IsEntanglementBreaking (channelTimeWindow S s k) := by
  have h := hp.comp_isEntanglementBreaking (ht.comp_isCPMap hi)
  rw [pow_intertwine_channelTimeWindow he] at h
  convert h using 1
  exact LinearMap.ext fun X => (hl (channelTimeWindow S s k X)).symm

/-- Matrix-unit continuity suffices for joint continuity of every
finite chronological product against a fixed input. -/
theorem continuous_channelTimeWindow {α : Type*} [TopologicalSpace α]
    {U : α → ℤ → Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)}
    (h : ∀ i j r, Continuous fun t => U t r (Matrix.single i j 1))
    (s : ℤ) (k : ℕ) (X : Matrix (Fin d) (Fin d) ℂ) :
    Continuous fun t => channelTimeWindow (U t) s k X := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    have hc : Continuous fun t => ChoiRectangular.choiMatrix (U t (s + k)) := by
      apply continuous_matrix
      rintro ⟨a, i⟩ ⟨b, j⟩
      simp only [ChoiRectangular.choiMatrix_apply_single]
      exact continuous_const.mul ((h _ _ _).matrix_elem _ _)
    simp only [channelTimeWindow, mul_apply_eq_comp]
    simpa only [ChoiRectangular.mapOfChoiMatrix_choiMatrix] using
      ChoiRectangular.continuous_mapOfChoiMatrix hc ih

end Matrix
