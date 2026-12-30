/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Simulation.ObservableProductFormula
public import QICLean.ManyBody.Dynamics.ObservableError.PolynomialProduct

/-!
# Polynomial cost of simulating local observables

Use the smaller certified number of steps for the full circuit. On a
buffered region a third bound is available from the global error of
the retained terms. Both the step count and the gate count are explicit
in time and accuracy, with no dependence on the full lattice volume.
-/

@[expose] public section

open Matrix ManyBody SimpleGraph
open scoped Matrix.Norms.L2Operator

namespace QuantumCircuit

/-- Step count from the polynomial propagation estimate. `W` is the
volume bound at one propagation radius, `a` the observable norm. -/
noncomputable def polynomialStrangSteps (v s : ℕ) (b a t W ε : ℝ) : ℕ :=
  max 1 ⌈Real.sqrt (4 * (1 + Real.sqrt (3 + 5 * W)) ^ 2 * a * s * (v : ℝ) ^ 2 *
    |b| ^ 3 * |t| ^ 3 / ε)⌉₊

variable {S κ : Type} [Fintype S] [DecidableEq S] [Fintype κ] [DecidableEq κ]
  {X : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
  {T : κ → Finset S} {m : ℕ} (c : (overlapGraph T).Coloring (Fin m))
  {h : (k : κ) → Matrix (RegionConfig X (T k)) (RegionConfig X (T k)) ℂ}
  (hh : ∀ i, (h i).IsHermitian) (v : ℕ) (hv : ∀ i, (T i).card ≤ v)
  (b : ℝ) (hb : ∀ x, ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ T i), ‖place (T i) (h i)‖ ≤ b)
  {R : Finset S} {A : Matrix (Config X) (Config X) ℂ} (hA : A ∈ supportedOperators X R)
  (G : SimpleGraph S) (r : ℕ) (hr : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ r)
  (t : ℝ) (d : ℕ) {K : ℕ} (hK : propagationSteps d (2 * v * |b| * |t|) ≤ K)
  {W : ℝ} (hW : 0 ≤ W) (hg : ∀ x ∈ R, BallGrowthAt G x (K * r) d W)

include hh hv hb hA hr hK hW hg

/-- **Full Trotter circuit.** The error grows at most quadratically in
time times the volume of a propagation ball. -/
theorem norm_dual_trotterCircuit_sub_le_polynomial {n : ℕ} (hn : 0 < n) :
    ‖(trotterCircuit c h t n).dual KrausGate.ev A -
      heisenbergEvolution (∑ k, place (T k) (h k)) t A‖ ≤
      5 * (2 + W) * ‖A‖ * R.card * v * |b| ^ 2 * t ^ 2 / n := by
  let Φ : Interaction X T := ⟨fun k ↦ place (T k) (h k), fun k ↦ place_mem_supportedOperators (h k)⟩
  rw [dual_trotterCircuit_eq]
  exact Φ.norm_lieEvolution_conj_sub_le_polynomial G (fun k ↦ isHermitian_place (hh k))
    r hr v hv (abs_nonneg b) (fun x ↦ (hb x).trans (le_abs_self b)) d hK hA hg hW
    (colourOrder_perm c) hn

/-- **Full fused Strang circuit.** The inverse square of the step count
is retained with polynomial growth in time. -/
theorem norm_dual_strangCircuit_sub_le_polynomial {n : ℕ} (hn : 0 < n) :
    ‖(strangCircuit c h t n).dual KrausGate.ev A -
      heisenbergEvolution (∑ k, place (T k) (h k)) t A‖ ≤
      4 * (1 + Real.sqrt (3 + 5 * W)) ^ 2 * ‖A‖ * R.card * (v : ℝ) ^ 2 *
        |b| ^ 3 * |t| ^ 3 / n ^ 2 := by
  let Φ : Interaction X T := ⟨fun k ↦ place (T k) (h k), fun k ↦ place_mem_supportedOperators (h k)⟩
  rw [dual_strangCircuit_eq]
  exact Φ.norm_strangEvolution_conj_sub_le_polynomial G (fun k ↦ isHermitian_place (hh k))
    r hr v hv (abs_nonneg b) (fun x ↦ (hb x).trans (le_abs_self b)) d hK hA hg hW
    (colourOrder_perm c) hn

/-- Pick the smaller of the geometry-free and polynomial step counts.
Either certificate proves the same absolute accuracy. -/
theorem norm_dual_strangCircuit_sub_le_eps_of_growth {ε : ℝ} (hε : 0 < ε) :
    let n := min (observableStrangSteps v R.card b ‖A‖ t ε)
      (polynomialStrangSteps v R.card b ‖A‖ t W ε)
    ‖(strangCircuit c h t n).dual KrausGate.ev A -
      heisenbergEvolution (∑ k, place (T k) (h k)) t A‖ ≤ ε := by
  let n := polynomialStrangSteps v R.card b ‖A‖ t W ε
  rcases le_total (observableStrangSteps v R.card b ‖A‖ t ε) n with hle | hle
  · rw [min_eq_left hle]
    exact norm_dual_strangCircuit_sub_le_eps c hh v hv b hb hA t hε
  rw [min_eq_right hle]
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  refine (norm_dual_strangCircuit_sub_le_polynomial c hh v hv b hb hA G r hr t d hK hW hg
    hn).trans ?_
  rw [div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ 2), mul_comm ε, ← div_le_iff₀ hε]
  exact (Real.sqrt_le_iff.mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))).2

/-- **Simultaneous accuracy, depth and gate count.** Take the least
of three certified step counts and count only sites in the factorial
buffer. The contribution of the full system size is zero. -/
theorem strangCircuitInside_polynomial_cost {ε : ℝ} (hε : 0 < ε) :
    let q := simulationBuffer v R.card b ‖A‖ t ε
    let L := graphNeighborhood G R ((q + 1) * r)
    let n := min (strangStepCount v L.card b ‖A‖ t ε)
      (min (observableStrangSteps v R.card b ‖A‖ t (ε / 2))
        (polynomialStrangSteps v R.card b ‖A‖ t W (ε / 2)))
    let C := strangCircuitInside c h L t n
    ‖C.dual KrausGate.ev A - heisenbergEvolution (∑ k, place (T k) (h k)) t A‖ ≤ ε ∧
      C.depth ≤ 2 * n * (m - 1) + 1 ∧
      ((∀ k, (T k).Nonempty) → (C.gateCount : ℝ) ≤
        2 * n * m * R.card * W * (↑(q / K) + 1 : ℝ) ^ d) := by
  let q := simulationBuffer v R.card b ‖A‖ t ε
  let L := graphNeighborhood G R ((q + 1) * r)
  let n₁ := strangStepCount v L.card b ‖A‖ t ε
  let n₂ := min (observableStrangSteps v R.card b ‖A‖ t (ε / 2))
    (polynomialStrangSteps v R.card b ‖A‖ t W (ε / 2))
  refine ⟨?_, depth_strangCircuitInside_le c h L t (min n₁ n₂), ?_⟩
  · rcases le_total n₁ n₂ with hle | hle
    · rw [min_eq_left hle]
      exact norm_dual_strangCircuitInside_sub_le_eps c hh G r hr v hv b hb hA t hε
    rw [min_eq_right hle]
    have hk : propagationSteps d (2 * v * |(|b|)| * |t|) ≤ K := by rwa [abs_abs]
    have hh' := norm_dual_strangCircuit_sub_le_eps_of_growth (colouringInside c L)
      (h := fun k ↦ h k.val) (fun k ↦ hh k.val) v (fun k ↦ hv k.val) |b| (budget_inside h L hb)
      hA G r (fun k ↦ hr k.val) t d hk hW hg (half_pos hε)
    simp only [observableStrangSteps, polynomialStrangSteps, abs_abs] at hh'
    have hspace := norm_heisenbergEvolution_inside_sub_le_factorial (L := L) hh G r hr v hv b hb
      hA q (fun _ hx _ hy ↦ lt_edist_of_notMem_graphNeighborhood hy hx) t
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hh'
      (hspace.trans (spatial_error_le_half v R.card b ‖A‖ t (norm_nonneg _) hε))).trans_eq
      (add_halves ε))
  · intro hT
    have hk : 0 < K := lt_of_lt_of_le (by decide : 0 < 2)
      ((two_le_propagationSteps d (by positivity)).trans hK)
    have hq : (q + 1) * r ≤ (q / K + 1) * (K * r) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hk).mp
        (Nat.lt_succ_self (q / K))))
    have hcount := Nat.cast_le (α := ℝ) |>.mpr
      (gateCount_strangCircuitInside_le_card c h L hT t (min n₁ n₂))
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hcount
    refine hcount.trans ?_
    have hb' := mul_le_mul_of_nonneg_left (BallGrowthAt.card_graphNeighborhood_le hg hq)
      (show 0 ≤ 2 * (min n₁ n₂ : ℕ) * (m : ℝ) by positivity)
    simpa only [L, mul_assoc] using hb'

end QuantumCircuit
