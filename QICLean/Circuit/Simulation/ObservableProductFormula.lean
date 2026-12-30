/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Simulation.RegionalProductFormula
public import QICLean.ManyBody.Dynamics.ObservableError.ProductFormula
import QICLean.ManyBody.Sites.GraphBall

/-!
# Accuracy of local observables on product-formula circuits

For the full circuits, neither the lattice size nor the number of parallel
layers enters the error. For the regional circuit, choose the smaller step
count given by the local and extensive bounds. The buffer is unchanged, but
step count at fixed time is now `O(1 / √ε)` even for a growing region.
-/

@[expose] public section

open Matrix ManyBody ManyBody.LocalTerm SimpleGraph
open scoped Matrix.Norms.L2Operator

namespace QuantumCircuit

variable {S κ : Type} [Fintype S] [DecidableEq S] [Fintype κ] [DecidableEq κ]
  {X : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
  {T : κ → Finset S} {m : ℕ} (c : (overlapGraph T).Coloring (Fin m))
  {h : (k : κ) → Matrix (RegionConfig X (T k)) (RegionConfig X (T k)) ℂ}
  (hh : ∀ i, (h i).IsHermitian) (v : ℕ) (hv : ∀ i, (T i).card ≤ v)
  (b : ℝ) (hb : ∀ x, ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ T i), ‖place (T i) (h i)‖ ≤ b)
  {R : Finset S} {A : Matrix (Config X) (Config X) ℂ} (hA : A ∈ supportedOperators X R)

include hh hv hb hA

/-- **Full Trotter circuit.** The prefactor counts the sites on which
the observable is measured. -/
theorem norm_dual_trotterCircuit_sub_le_local (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖(trotterCircuit c h t n).dual KrausGate.ev A -
      heisenbergEvolution (∑ k, place (T k) (h k)) t A‖ ≤
      lieFactor * ‖A‖ * R.card * |b| * |t| * (Real.exp (2 * v * |b| * |t|) - 1) / n := by
  let Φ : Interaction X T := ⟨fun k ↦ place (T k) (h k), fun k ↦ place_mem_supportedOperators (h k)⟩
  rw [dual_trotterCircuit_eq]
  exact Φ.norm_lieEvolution_conj_sub_le_local (colourOrder_perm c)
    (fun x ↦ (hb x).trans (le_abs_self b)) (fun k ↦ isHermitian_place (hh k))
    v hv (abs_nonneg b) hA t hn

/-- **Full fused Strang circuit.** Quadratic convergence with no volume
or colouring factor in the error. -/
theorem norm_dual_strangCircuit_sub_le_local (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖(strangCircuit c h t n).dual KrausGate.ev A -
      heisenbergEvolution (∑ k, place (T k) (h k)) t A‖ ≤
      symmetricFactor * ‖A‖ * R.card * v * |b| ^ 2 * t ^ 2 *
        (Real.exp (2 * v * |b| * |t|) - 1) / n ^ 2 := by
  let Φ : Interaction X T := ⟨fun k ↦ place (T k) (h k), fun k ↦ place_mem_supportedOperators (h k)⟩
  rw [dual_strangCircuit_eq]
  exact Φ.norm_strangEvolution_conj_sub_le_local (colourOrder_perm c)
    (fun x ↦ (hb x).trans (le_abs_self b)) (fun k ↦ isHermitian_place (hh k))
    v hv (abs_nonneg b) hA t hn

/-- Sufficient step count at tolerance `ε` for a single observable of
norm at most `a` on `s` sites. -/
noncomputable def observableStrangSteps (v s : ℕ) (b a t ε : ℝ) : ℕ :=
  max 1 ⌈Real.sqrt (symmetricFactor * a * s * v * |b| ^ 2 * t ^ 2 *
    (Real.exp (2 * v * |b| * |t|) - 1) / ε)⌉₊

/-- Full-circuit accuracy for an explicit step count independent of
the number of sites. -/
theorem norm_dual_strangCircuit_sub_le_eps (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let n := observableStrangSteps v R.card b ‖A‖ t ε
    ‖(strangCircuit c h t n).dual KrausGate.ev A -
      heisenbergEvolution (∑ k, place (T k) (h k)) t A‖ ≤ ε := by
  let n := observableStrangSteps v R.card b ‖A‖ t ε
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  refine (norm_dual_strangCircuit_sub_le_local c hh v hv b hb hA t hn).trans ?_
  rw [div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ 2), mul_comm ε, ← div_le_iff₀ hε]
  exact (Real.sqrt_le_iff.mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))).2

variable (G : SimpleGraph S) (r : ℕ)
  (hr : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ r)
  {L : Finset S} (q : ℕ)
  (hd : ∀ x ∈ R, ∀ y ∉ L, (↑((q + 1) * r) : ℕ∞) < G.edist x y)

include hr hd in
/-- The same local error plus the factorial spatial tail controls the
circuit with outside gates removed. -/
theorem norm_dual_strangCircuitInside_sub_le_local (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖(strangCircuitInside c h L t n).dual KrausGate.ev A -
      heisenbergEvolution (∑ k, place (T k) (h k)) t A‖ ≤
      symmetricFactor * ‖A‖ * R.card * v * |b| ^ 2 * t ^ 2 *
        (Real.exp (2 * v * |b| * |t|) - 1) / n ^ 2 +
      2 * ‖A‖ * (|b| * R.card * (|b| * v) ^ q) *
        ((2 * |t|) ^ (q + 1) / (q + 1).factorial) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_
    (norm_heisenbergEvolution_inside_sub_le_factorial hh G r hr v hv b hb hA q hd t))
  have hloc := norm_dual_strangCircuit_sub_le_local (colouringInside c L)
    (h := fun k ↦ h k.val) (fun k ↦ hh k.val) v (fun k ↦ hv k.val) |b| (budget_inside h L hb)
    hA t hn
  simpa only [strangCircuitInside, abs_abs] using hloc

include hr in
/-- **Regional accuracy and resources.** The same circuit attains the
smaller of two sufficient step counts. The local option removes a square
root of the buffered volume. The extensive option is polynomial in time. -/
theorem strangCircuitInside_accuracy_and_cost (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let q := simulationBuffer v R.card b ‖A‖ t ε
    let L := graphNeighborhood G R ((q + 1) * r)
    let n := min (strangStepCount v L.card b ‖A‖ t ε)
      (observableStrangSteps v R.card b ‖A‖ t (ε / 2))
    let C := strangCircuitInside c h L t n
    ‖C.dual KrausGate.ev A - heisenbergEvolution (∑ k, place (T k) (h k)) t A‖ ≤ ε ∧
      C.depth ≤ 2 * n * (m - 1) + 1 ∧
      ((∀ k, (T k).Nonempty) → C.gateCount ≤ 2 * n * (m * L.card)) := by
  let q := simulationBuffer v R.card b ‖A‖ t ε
  let L := graphNeighborhood G R ((q + 1) * r)
  let n₁ := strangStepCount v L.card b ‖A‖ t ε
  let n₂ := observableStrangSteps v R.card b ‖A‖ t (ε / 2)
  refine ⟨?_, depth_strangCircuitInside_le c h L t (min n₁ n₂), fun hT ↦
    gateCount_strangCircuitInside_le_card c h L hT t (min n₁ n₂)⟩
  rcases le_total n₁ n₂ with hle | hle
  · rw [min_eq_left hle]
    exact norm_dual_strangCircuitInside_sub_le_eps c hh G r hr v hv b hb hA t hε
  rw [min_eq_right hle]
  have hh' := norm_dual_strangCircuit_sub_le_eps (colouringInside c L)
    (h := fun k ↦ h k.val) (fun k ↦ hh k.val) v (fun k ↦ hv k.val) |b| (budget_inside h L hb)
    hA t (half_pos hε)
  have hstep : observableStrangSteps v R.card |b| ‖A‖ t (ε / 2) = n₂ := by
    simp only [n₂, observableStrangSteps, abs_abs]
  rw [hstep] at hh'
  have hspace := norm_heisenbergEvolution_inside_sub_le_factorial (L := L) hh G r hr v hv b hb
    hA q (fun _ hx _ hy ↦ lt_edist_of_notMem_graphNeighborhood hy hx) t
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hh'
    (hspace.trans (spatial_error_le_half v R.card b ‖A‖ t (norm_nonneg _) hε))).trans_eq
    (add_halves ε))

end QuantumCircuit
