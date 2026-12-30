/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.FactorialPropagation
public import QICLean.ManyBody.Dynamics.LocalInteractionOperations
public import Mathlib.Combinatorics.SimpleGraph.Metric
import QICLean.Analysis.Exponential.CommutingTransport
import QICLean.Analysis.Exponential.ProjectedEvolution
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.Analysis.Exponential.UnitaryEvolution

/-!
# Factorial localization of a relative propagator

The cost of removing a set of interactions depends on their total norm,
even when the Hamiltonian itself is extensive. Truncate both evolutions
around the removed supports. The interaction-picture generator difference
is a sum of local observable errors. Integrating its power of time gains
one more factorial denominator.

For all terms incident on one site this gives an approximation by a
unitary in a single ball, with error at most `(2 v b |t|)^q / q!` at
radius `q R`. Here `v` bounds the support size, `b` the incident norm
sum and `R` the diameter.
-/

@[expose] public section

open Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The relative propagator `e^{itH} e^{-itK}`. -/
noncomputable def relativeUnitary (H K : Matrix n n ℂ) (t : ℝ) :=
  hermitianUnitaryPath H t * hermitianUnitaryPath K (-t)

theorem relativeUnitary_mem_unitary {H K : Matrix n n ℂ}
    (hH : H.IsHermitian) (hK : K.IsHermitian) (t : ℝ) :
    relativeUnitary H K t ∈ unitary (Matrix n n ℂ) :=
  mul_mem (hermitianUnitaryPath_mem_unitary hH _) (hermitianUnitaryPath_mem_unitary hK _)

/-- Relative propagation intertwines the two Heisenberg evolutions. -/
theorem relativeUnitary_mul_heisenbergEvolution (H K : Matrix n n ℂ) (t : ℝ)
    (A : Matrix n n ℂ) :
    relativeUnitary H K t * heisenbergEvolution K t A =
      heisenbergEvolution H t A * relativeUnitary H K t := by
  simp only [relativeUnitary, heisenbergEvolution, mul_assoc]
  rw [← mul_assoc (hermitianUnitaryPath K (-t)), hermitianUnitaryPath_neg_mul, one_mul,
    ← mul_assoc (hermitianUnitaryPath H (-t)), hermitianUnitaryPath_neg_mul, one_mul]

/-- For the same perturbation `B` of two Hamiltonians, it suffices to
compare the two Heisenberg evolutions of `B`. -/
theorem norm_relativeUnitary_sub_le {H K B : Matrix n n ℂ}
    (hH : H.IsHermitian) (hK : K.IsHermitian) (hB : B.IsHermitian)
    (m : ℕ) (t : ℝ) {C : ℝ}
    (he : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖heisenbergEvolution H (t * u) B -
      heisenbergEvolution K (t * u) B‖ ≤ C * |t * u| ^ m) :
    ‖relativeUnitary H (H - B) t - relativeUnitary K (K - B) t‖ ≤
      C * |t| ^ (m + 1) / (m + 1 : ℝ) := by
  have hh {L : Matrix n n ℂ} (hL : L.IsHermitian) (s : ℝ) :
      (heisenbergEvolution L s B).IsHermitian := by
    rw [heisenbergEvolution, ← hermitianUnitaryPath_conjTranspose hL]
    exact isHermitian_mul_mul_conjTranspose _ hB
  have hd (L : Matrix n n ℂ) (s : ℝ) :
      HasDerivAt (relativeUnitary L (L - B))
        ((Complex.I • heisenbergEvolution L s B) * relativeUnitary L (L - B) s) s := by
    have h := MatrixEvolution.hasDerivAt_hermitianUnitaryPath_mul_neg L (L - B) s
    rw [sub_sub_cancel] at h
    exact h
  exact MatrixEvolution.norm_sub_le_of_generator_pow (hh hH) (hh hK)
    (by simp [relativeUnitary]) (by simp [relativeUnitary]) (hd H) (hd K) m t he

namespace LocalInteraction

variable {V κ : Type*} [DecidableEq V] [Fintype κ]
  {𝓡 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} [IsLocalNet 𝓡] {T : κ → Finset V}
  (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T) (hHerm : ∀ j, (Φ.term j).IsHermitian)
  (R : ℕ) (hDiam : ∀ j, ∀ x ∈ T j, ∀ y ∈ T j, G.edist x y ≤ R)
  (v : ℕ) (hv : ∀ j, (T j).card ≤ v) {b : ℝ} (hb : 0 ≤ b)
  (hbudget : ∀ x, ∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ T j), ‖Φ.term j‖ ≤ b)

include hHerm hDiam hv hb hbudget in
/-- **Spatial truncation of a relative propagator.** If `L` contains
the `(m+1) R` neighbourhood of each removed term in `J`, truncate the
background Hamiltonian to `L` at a cost of order `|t|^(m+2)/(m+2)!`. -/
theorem norm_relativeUnitary_sub_truncation_le (J : Finset κ) (L : Finset V) (m : ℕ)
    (hd : ∀ j ∈ J, ∀ x ∈ T j, ∀ z ∉ L, (↑((m + 1) * R) : ℕ∞) < G.edist x z) (t : ℝ) :
    let B := Φ.partialHamiltonian J
    let K := Φ.partialHamiltonian (Finset.univ.filter (fun j ↦ T j ⊆ L))
    ‖relativeUnitary Φ.hamiltonian (Φ.hamiltonian - B) t - relativeUnitary K (K - B) t‖ ≤
      2 * (∑ j ∈ J, ‖Φ.term j‖) * (2 * v * b) ^ (m + 1) * |t| ^ (m + 2) /
        (m + 2).factorial := by
  intro B K
  let C := 2 * (2 * v * b) ^ (m + 1) / (m + 1).factorial
  have hK : K.IsHermitian := isHermitian_partialHamiltonian fun j _ ↦ hHerm j
  have hB : B.IsHermitian := isHermitian_partialHamiltonian fun j _ ↦ hHerm j
  have he (u : ℝ) (_ : u ∈ Set.Icc (0 : ℝ) 1) :
      ‖heisenbergEvolution Φ.hamiltonian (t * u) B - heisenbergEvolution K (t * u) B‖ ≤
        ((∑ j ∈ J, ‖Φ.term j‖) * C) * |t * u| ^ (m + 1) := by
    simp only [B, partialHamiltonian, heisenbergEvolution, Matrix.mul_sum,
      ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have h := norm_heisenbergEvolution_sub_spatial_truncation_le_factorial G Φ hHerm R
      hDiam v hv b hbudget L (T j) (Φ.mem j) m (hd j hj) (t * u)
    rw [abs_of_nonneg hb] at h
    refine h.trans ?_
    calc
      _ ≤ 2 * ‖Φ.term j‖ * (b * v * (b * v) ^ m) *
          ((2 * |t * u|) ^ (m + 1) / (m + 1).factorial) := by gcongr; exact hv j
      _ = _ := by unfold C; rw [pow_succ, pow_succ (2 * v * b), pow_succ |t * u|]; ring
  refine (norm_relativeUnitary_sub_le (isHermitian_hamiltonian hHerm) hK hB
    (m + 1) t he).trans_eq ?_
  rw [Nat.factorial_succ (m + 1)]
  unfold C
  push_cast
  field_simp

include hHerm hDiam hv hb hbudget in
/-- **Remove all interactions incident on one site.** At radius `q R`
the relative evolution has a unitary approximant with factorial error.
The estimate is uniform in the number of terms meeting the site. -/
theorem exists_relativeUnitary_site_approx (x : V) {q : ℕ} (hq : 2 ≤ q)
    (L : Finset V) (hL : ∀ y, G.edist x y ≤ ↑(q * R) → y ∈ L) (t : ℝ) :
    ∃ U ∈ 𝓡 L, U ∈ unitary (Matrix n n ℂ) ∧
      ‖relativeUnitary Φ.hamiltonian (Φ.restrict (fun j ↦ x ∉ T j)).hamiltonian t - U‖ ≤
        (2 * v * b * |t|) ^ q / q.factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq
  let J := Finset.univ.filter fun j ↦ x ∈ T j
  let B := Φ.partialHamiltonian J
  let K := Φ.partialHamiltonian (Finset.univ.filter fun j ↦ T j ⊆ L)
  have hK : K.IsHermitian := isHermitian_partialHamiltonian fun j _ ↦ hHerm j
  have hB : B.IsHermitian := isHermitian_partialHamiltonian fun j _ ↦ hHerm j
  have hKt : K ∈ 𝓡 L := Φ.partialHamiltonian_mem fun _ hi ↦ (Finset.mem_filter.mp hi).2
  have hR : R ≤ (m + 2) * R := Nat.le_mul_of_pos_left _ (by omega)
  have hBt : B ∈ 𝓡 L := Φ.partialHamiltonian_mem fun i hi y hy ↦ hL y <|
    (hDiam i x (Finset.mem_filter.mp hi).2 y hy).trans (Nat.cast_le.mpr hR)
  have hdis : ∀ i ∈ J, ∀ y ∈ T i, ∀ z ∉ L, (↑((m + 1) * R) : ℕ∞) < G.edist y z := by
    intro i hi y hy z hz
    apply lt_of_not_ge
    intro h
    apply hz
    refine hL _ ((G.edist_triangle (v := y)).trans ?_)
    rw [Nat.succ_mul (m + 1), Nat.cast_add, add_comm]
    exact add_le_add h (hDiam i x (Finset.mem_filter.mp hi).2 y hy)
  refine ⟨relativeUnitary K (K - B) t,
    mul_mem (hermitianUnitaryPath_mem _ hKt t) (hermitianUnitaryPath_mem _ (sub_mem hKt hBt) _),
    relativeUnitary_mem_unitary hK (hK.sub hB) _, ?_⟩
  have hdiff : (Φ.restrict (fun j ↦ x ∉ T j)).hamiltonian = Φ.hamiltonian - B := by
    rw [hamiltonian_restrict, eq_sub_iff_add_eq, add_comm]
    exact Φ.partialHamiltonian_filter_add_filter_not (fun j ↦ x ∈ T j)
  rw [hdiff]
  refine (Φ.norm_relativeUnitary_sub_truncation_le G hHerm R hDiam v hv hb hbudget J L m
    hdis t).trans ?_
  rw [mul_pow (2 * v * b), pow_succ' (2 * v * b) (m + 1)]
  by_cases hv0 : v = 0
  · simp [hv0]
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hv0
  have hs : 2 * (∑ i ∈ J, ‖Φ.term i‖) ≤ 2 * v * b := by
    calc
      _ ≤ 2 * b := mul_le_mul_of_nonneg_left (hbudget x) zero_le_two
      _ ≤ _ := by rw [mul_assoc]; gcongr; exact le_mul_of_one_le_left hb hv1
  gcongr

end LocalInteraction
end ManyBody
