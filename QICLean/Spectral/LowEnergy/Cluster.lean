/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Order.LowEnergyPerturbation
public import QICLean.Analysis.Subspace.ViableSubspace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import QICLean.Analysis.Subspace.ViableSubspaceTensor
import QICLean.Spectral.Perturbation.GroundEnergyResidual
import QICLean.Spectral.LowEnergy.ChebyshevViability.PolynomialFamily
import Mathlib.Algebra.Order.Star.Real
import QICLean.Analysis.TensorProduct.OperatorPower
import QICLean.Spectral.Filter.ChebyshevSpectralProjector
import QICLean.Spectral.LowEnergy.Coordinates

/-!
# A low-energy cluster from restricted residual estimates

Let two operators have complete orthonormal eigenbases with real eigenvalues.
Suppose the original spectrum consists of an energy `e` and eigenvalues at
least `e + γ`. Two small residual estimates, on the original low spectral
span and on a larger perturbed low spectral span, identify the perturbed low
cluster. Its dimension equals the full original ground-space dimension and
the two spaces approximate one another with squared projection loss `1 / 200`.

All cutoffs are absolute energies relative to `e`. No comparison of minimum
energies or physical truncation estimate is contained in this assertion. The
result is a finite-dimensional auxiliary to ALVV, arXiv:1602.08828v2,
`lem:hard-trunc`, lines 955–968, and the proof of `t:ais`, lines 1010–1024.

**Local fix (window count):** The perturbation estimate uses the corrected
count in `docs/paper-gaps/alvv16_hard_truncation_windows.tex`, rather than the
printed count involving an absolute ground energy.

Also includes the merged declarations for: Chebyshev viability for an actual spectral cluster.
-/

@[expose] public section

section ClusterSection

open scoped InnerProductSpace



/-- One common window bound for the two directions of the low-energy
comparison. The width is at most the original gap. Auxiliary to ALVV,
arXiv:1602.08828v2, lines 955–968. -/
private theorem low_cluster_window_bound {γ ξ w v : ℝ}
    (hγ : 0 < γ) (hξ : 0 ≤ ξ) (hξγ : ξ ≤ γ / 1000000)
    (hw : w ≤ γ) (hv : γ / 40 ≤ v) :
    (⌈w / (2 * (γ / 1000000))⌉₊ : ℝ) * (ξ + γ / 1000000) ^ 2 ≤
      (1 / 200 : ℝ) * (v + γ / 1000000) ^ 2 := by
  have hden : 0 < 2 * (γ / 1000000) := by positivity
  have hceil : ⌈w / (2 * (γ / 1000000))⌉₊ ≤ 500001 := by
    apply Nat.ceil_le.mpr
    norm_num only [Nat.cast_ofNat]
    apply (div_le_iff₀ hden).mpr
    linarith
  have hceilR : (⌈w / (2 * (γ / 1000000))⌉₊ : ℝ) ≤ 500001 := by
    exact_mod_cast hceil
  have hsquare : (ξ + γ / 1000000) ^ 2 ≤ (2 * γ / 1000000) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hsep : (γ / 40) ^ 2 ≤ (v + γ / 1000000) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  calc
    (⌈w / (2 * (γ / 1000000))⌉₊ : ℝ) * (ξ + γ / 1000000) ^ 2
        ≤ 500001 * (ξ + γ / 1000000) ^ 2 :=
      mul_le_mul_of_nonneg_right hceilR (sq_nonneg _)
    _ ≤ 500001 * (2 * γ / 1000000) ^ 2 := by gcongr
    _ ≤ (1 / 200 : ℝ) * (γ / 40) ^ 2 := by linarith [sq_nonneg γ]
    _ ≤ (1 / 200 : ℝ) * (v + γ / 1000000) ^ 2 := by gcongr

namespace Submodule

/-- A recorded eigenvector belongs to every closed spectral span whose
cutoff is at least its eigenvalue. Auxiliary to ALVV, arXiv:1602.08828v2,
lines 955–968. -/
private theorem basis_mem_spectralSpanLE
    {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype ι]
    (b : OrthonormalBasis ι ℂ F) (a : ι → ℝ) {c : ℝ} (j : ι) (hj : a j ≤ c) :
    b j ∈ spectralSpanLE b a c :=
  subset_span ⟨j, hj, rfl⟩

/-- Below an actual gap, the closed low-energy span is the full ground
space, with arbitrary degeneracy. Auxiliary to ALVV, arXiv:1602.08828v2,
proof of `t:ais`, lines 1010–1024. -/
private theorem spectralSpanLE_eq_ground_of_dichotomy
    {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype ι]
    (b : OrthonormalBasis ι ℂ F) (a : ι → ℝ) {e γ c : ℝ}
    (hspec : ∀ j, a j = e ∨ e + γ ≤ a j) (hec : e ≤ c) (hcg : c < e + γ) :
    spectralSpanLE b a c = spectralSpanLE b a e := by
  apply le_antisymm
  · intro x hx
    rw [mem_spectralSpanLE_iff] at hx ⊢
    intro j hj
    apply hx j
    rcases hspec j with h | h
    · exact False.elim ((ne_of_gt hj) h)
    · linarith
  · exact spectralSpanLE_mono_cutoff b a hec

/-- Two actual restricted residual bounds identify the whole perturbed low
cluster, preserve the ground-space dimension, and leave a spectral interval
empty. This is a finite-dimensional auxiliary to ALVV, arXiv:1602.08828v2,
`lem:hard-trunc`, lines 955–968, and `t:ais`, lines 1010–1024. No full operator
norm bound, one-dimensional ground space, eigenvalue attainment above the gap,
or shifted-minimum estimate is assumed or concluded. -/
theorem low_spectral_cluster_of_restricted_residuals
    {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] [Fintype ι]
    (H H' : F →L[ℂ] F) (b b' : OrthonormalBasis ι ℂ F) (a a' : ι → ℝ)
    (hH : ∀ j, H (b j) = (a j : ℂ) • b j)
    (hH' : ∀ j, H' (b' j) = (a' j : ℂ) • b' j)
    (e γ ξ : ℝ) (hγ : 0 < γ) (hξ : 0 ≤ ξ) (hξγ : ξ ≤ γ / 1000000)
    (hspec : ∀ j, a j = e ∨ e + γ ≤ a j)
    (hres : ‖(H - H').domRestrict (spectralSpanLE b a (e + γ / 40))‖ ≤ ξ)
    (hres' : ‖(H - H').domRestrict (spectralSpanLE b' a' (e + 19 * γ / 20))‖ ≤ ξ) :
    let G := spectralSpanLE b a e
    let U := spectralSpanLE b' a' (e + γ / 20)
    let V := spectralSpanLE b' a' (e + 19 * γ / 20)
    U = V ∧ Module.finrank ℂ U = Module.finrank ℂ G ∧
      IsCloseTo (1 / 200 : ℝ) U G ∧ IsCloseTo (1 / 200 : ℝ) G U ∧
      (∀ τ : ℝ, e + γ / 20 ≤ τ → τ ≤ e + 19 * γ / 20 →
        spectralSpanLE b' a' τ = U ∧
        IsCloseTo (1 / 200 : ℝ) (spectralSpanLE b' a' τ) G ∧
        IsCloseTo (1 / 200 : ℝ) G (spectralSpanLE b' a' τ)) ∧
      (∀ j, a' j ≤ e + γ / 10 ∨ e + 9 * γ / 10 ≤ a' j) := by
  classical
  dsimp only
  let G := spectralSpanLE b a e
  let U := spectralSpanLE b' a' (e + γ / 20)
  let V := spectralSpanLE b' a' (e + 19 * γ / 20)
  change U = V ∧ Module.finrank ℂ U = Module.finrank ℂ G ∧
    IsCloseTo (1 / 200 : ℝ) U G ∧ IsCloseTo (1 / 200 : ℝ) G U ∧
    (∀ τ : ℝ, e + γ / 20 ≤ τ → τ ≤ e + 19 * γ / 20 →
      spectralSpanLE b' a' τ = U ∧
      IsCloseTo (1 / 200 : ℝ) (spectralSpanLE b' a' τ) G ∧
      IsCloseTo (1 / 200 : ℝ) G (spectralSpanLE b' a' τ)) ∧
    (∀ j, a' j ≤ e + γ / 10 ∨ e + 9 * γ / 10 ≤ a' j)
  have hfloor (j : ι) : e ≤ a j := by
    rcases hspec j with h | h
    · exact h.ge
    · linarith
  have hlower (x : F) : e * ‖x‖ ^ 2 ≤ (inner ℂ x (H x)).re := by
    have hnorm : ‖x‖ ^ 2 = ∑ j, ‖b.repr x j‖ ^ 2 := by
      rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
    have hquad : (inner ℂ x (H x)).re = ∑ j, a j * ‖b.repr x j‖ ^ 2 :=
      b.re_inner_apply_eq_sum_of_eigen a H.toLinearMap hH x
    rw [hquad, hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hfloor j) (sq_nonneg _)
  have hvector (x : F) (hx : x ∈ spectralSpanLE b a (e + γ / 40)) :
      ‖H x - H' x‖ ≤ ξ * ‖x‖ := by
    have hxbound := ((H - H').domRestrict (spectralSpanLE b a (e + γ / 40))).le_of_opNorm_le
      hres ⟨x, hx⟩
    change ‖H x - H' x‖ ≤ ξ * ‖x‖ at hxbound
    exact hxbound
  have hvector' (x : F) (hx : x ∈ spectralSpanLE b' a' (e + 19 * γ / 20)) :
      ‖H x - H' x‖ ≤ ξ * ‖x‖ := by
    have hxbound :=
      ((H - H').domRestrict (spectralSpanLE b' a' (e + 19 * γ / 20))).le_of_opNorm_le
        hres' ⟨x, hx⟩
    change ‖H x - H' x‖ ≤ ξ * ‖x‖ at hxbound
    exact hxbound
  have hfloor' (j : ι) (hj : a' j ≤ e + 19 * γ / 20) : e - ξ ≤ a' j := by
    have hjmem := basis_mem_spectralSpanLE b' a' j hj
    have hjres : ‖H (b' j) - H' (b' j)‖ ≤ ξ := by
      simpa only [b'.norm_eq_one j, mul_one] using hvector' (b' j) hjmem
    exact real_eigenvalue_ge_of_unit_residual
      (fun x => H x) (fun x => H' x) (b' j) e (a' j) ξ
      (b'.norm_eq_one j) (hH' j) (hlower (b' j)) hjres
  have hα : spectralSpanLE b a (e + γ / 40) = G :=
    spectralSpanLE_eq_ground_of_dichotomy b a hspec (by linarith) (by linarith)
  have hω : spectralSpanLE b a (e + 39 * γ / 40) = G :=
    spectralSpanLE_eq_ground_of_dichotomy b a hspec (by linarith) (by linarith)
  have hUG : IsCloseTo (1 / 200 : ℝ) U G := by
    have hp := isCloseTo_spectralSpanLE_of_perturbation b b' a a'
      (H := H.toLinearMap) (H' := H'.toLinearMap) hH hH'
      (c := e + γ / 40) (c' := e + γ / 20) (ξ := ξ)
      (h := γ / 1000000) (m := e) (δ := 1 / 200)
      hvector (by positivity) (fun j _ => hfloor j) (by linarith) (by linarith)
      (low_cluster_window_bound hγ hξ hξγ (by linarith) (by linarith))
    simpa only [hα] using hp
  have hGV : IsCloseTo (1 / 200 : ℝ) G V := by
    have hreverse (x : F) (hx : x ∈ spectralSpanLE b' a' (e + 19 * γ / 20)) :
        ‖H' x - H x‖ ≤ ξ * ‖x‖ := by
      rw [norm_sub_rev]
      exact hvector' x hx
    have hp := isCloseTo_spectralSpanLE_of_perturbation b' b a' a
      (H := H'.toLinearMap) (H' := H.toLinearMap) hH' hH
      (c := e + 19 * γ / 20) (c' := e + 39 * γ / 40) (ξ := ξ)
      (h := γ / 1000000) (m := e - ξ) (δ := 1 / 200)
      hreverse (by positivity) hfloor' (by linarith) (by linarith)
      (low_cluster_window_bound hγ hξ hξγ (by linarith) (by linarith))
    simpa only [hω] using hp
  have hUV : U ≤ V := spectralSpanLE_mono_cutoff b' a' (by linarith)
  obtain ⟨hEq, hIntermediate⟩ := eq_and_isCloseTo_of_le hUV hUG hGV
    (by norm_num) (by norm_num)
  have hGU : IsCloseTo (1 / 200 : ℝ) G U := by simpa only [hEq] using hGV
  have hdim : Module.finrank ℂ U = Module.finrank ℂ G :=
    le_antisymm (hGU.finrank_le (by norm_num)) (hUG.finrank_le (by norm_num))
  refine ⟨hEq, hdim, hUG, hGU, ?_, ?_⟩
  · intro τ hτlo hτhi
    exact hIntermediate (spectralSpanLE b' a' τ)
      (spectralSpanLE_mono_cutoff b' a' hτlo)
      (spectralSpanLE_mono_cutoff b' a' hτhi)
  · intro j
    by_cases hj : a' j ≤ e + γ / 20
    · left; linarith
    · right
      have hlarge : e + 19 * γ / 20 < a' j := by
        by_contra hnot
        have hv : b' j ∈ V := basis_mem_spectralSpanLE b' a' j (le_of_not_gt hnot)
        have hu : b' j ∈ U := by rw [hEq]; exact hv
        have hz := (mem_spectralSpanLE_iff b' a' (e + γ / 20) (b' j)).mp hu j
          (lt_of_not_ge hj)
        simp at hz
      linarith

end Submodule


section

/-- Scaling the window half-width with the desired accuracy gives the same
low-cluster window estimate with proportionally smaller squared projection
loss. This numerical auxiliary supports ALVV, arXiv:1602.08828v2,
Lemma `lem:hard-trunc`, lines 955–968, with the corrected window count from
QICLean's `docs/paper-gaps/alvv16_hard_truncation_windows.tex`.
The width may be negative; no window or spectral assertion is made here. -/
private theorem low_cluster_scaled_window_bound {γ ξ w v tau : ℝ}
    (hγ : 0 < γ) (htau : 0 < tau) (htau1 : tau ≤ 1)
    (hξ : 0 ≤ ξ) (hξγ : ξ ≤ tau * γ / 1000000)
    (hw : w ≤ γ) (hv : γ / 40 ≤ v) :
    (⌈w / (2 * (tau * γ / 1000000))⌉₊ : ℝ) *
        (ξ + tau * γ / 1000000) ^ 2 ≤
      (tau / 200) * (v + tau * γ / 1000000) ^ 2 := by
  have hden : 0 < 2 * (tau * γ / 1000000) := by positivity
  have hratio : w / (2 * (tau * γ / 1000000)) ≤ 500000 / tau := by
    apply (div_le_iff₀ hden).mpr
    have hcancel : (500000 / tau) * (2 * (tau * γ / 1000000)) = γ := by
      (field_simp [ne_of_gt htau]; ring)
    rw [hcancel]
    exact hw
  have hround : 500000 / tau + 1 ≤ 500001 / tau := by
    apply (le_div_iff₀ htau).mpr
    calc
      (500000 / tau + 1) * tau = 500000 + tau := by
        field_simp [ne_of_gt htau]
      _ ≤ 500001 := by linarith
  have hceilR : (⌈w / (2 * (tau * γ / 1000000))⌉₊ : ℝ) ≤ 500001 / tau := by
    calc
      _ ≤ (⌈(500000 : ℝ) / tau⌉₊ : ℝ) := by
        exact_mod_cast Nat.ceil_mono hratio
      _ ≤ 500000 / tau + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ 500001 / tau := hround
  have hsquare : (ξ + tau * γ / 1000000) ^ 2 ≤
      (2 * tau * γ / 1000000) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hsep : (γ / 40) ^ 2 ≤ (v + tau * γ / 1000000) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    exact hv.trans (le_add_of_nonneg_right (by positivity))
  have hnum : 500001 * (2 * γ / 1000000) ^ 2 ≤
      (1 / 200 : ℝ) * (γ / 40) ^ 2 := by linarith [sq_nonneg γ]
  calc
    (⌈w / (2 * (tau * γ / 1000000))⌉₊ : ℝ) *
        (ξ + tau * γ / 1000000) ^ 2
        ≤ (500001 / tau) * (ξ + tau * γ / 1000000) ^ 2 :=
      mul_le_mul_of_nonneg_right hceilR (sq_nonneg _)
    _ ≤ (500001 / tau) * (2 * tau * γ / 1000000) ^ 2 := by gcongr
    _ = tau * (500001 * (2 * γ / 1000000) ^ 2) := by
      field_simp [ne_of_gt htau]
    _ ≤ tau * ((1 / 200 : ℝ) * (γ / 40) ^ 2) :=
      mul_le_mul_of_nonneg_left hnum htau.le
    _ = (tau / 200) * (γ / 40) ^ 2 := by ring
    _ ≤ (tau / 200) * (v + tau * γ / 1000000) ^ 2 := by gcongr
end

section

open scoped BigOperators InnerProductSpace

open scoped InnerProductSpace

namespace Submodule

/-- Two restricted residuals of size at most `tau * γ / 1000000` identify
an accuracy-scaled perturbed low cluster. Its full constant cutoff band and
ground-space dimension are unchanged, while both squared projection losses
are at most `tau / 200`. The endpoint `tau = 1` recovers the fixed-error
composition. Auxiliary to ALVV, arXiv:1602.08828v2, `lem:hard-trunc`,
lines 955–968, and the dimension comparison in `t:ais`, lines 1010–1024.
The window count is the corrected one documented by QICLean in
`docs/paper-gaps/alvv16_hard_truncation_windows.tex`. No physical residual,
full operator-norm, rank-one ground-space or nonempty-space premise is added. -/
theorem low_spectral_cluster_of_scaled_restricted_residuals
    {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] [Fintype ι]
    (H H' : F →L[ℂ] F) (b b' : OrthonormalBasis ι ℂ F) (a a' : ι → ℝ)
    (hH : ∀ j, H (b j) = (a j : ℂ) • b j)
    (hH' : ∀ j, H' (b' j) = (a' j : ℂ) • b' j)
    (e γ ξ tau : ℝ) (hγ : 0 < γ) (htau : 0 < tau) (htau1 : tau ≤ 1)
    (hξ : 0 ≤ ξ) (hξτ : ξ ≤ tau * γ / 1000000)
    (hspec : ∀ j, a j = e ∨ e + γ ≤ a j)
    (hres : ‖(H - H').domRestrict (spectralSpanLE b a (e + γ / 40))‖ ≤ ξ)
    (hres' : ‖(H - H').domRestrict (spectralSpanLE b' a' (e + 19 * γ / 20))‖ ≤ ξ) :
    let G := spectralSpanLE b a e
    let U := spectralSpanLE b' a' (e + γ / 20)
    let V := spectralSpanLE b' a' (e + 19 * γ / 20)
    U = V ∧ Module.finrank ℂ U = Module.finrank ℂ G ∧
      IsCloseTo (tau / 200 : ℝ) U G ∧ IsCloseTo (tau / 200 : ℝ) G U ∧
      (∀ τ : ℝ, e + γ / 20 ≤ τ → τ ≤ e + 19 * γ / 20 →
        spectralSpanLE b' a' τ = U ∧
        IsCloseTo (tau / 200 : ℝ) (spectralSpanLE b' a' τ) G ∧
        IsCloseTo (tau / 200 : ℝ) G (spectralSpanLE b' a' τ)) ∧
      (∀ j, a' j ≤ e + γ / 10 ∨ e + 9 * γ / 10 ≤ a' j) := by
  classical
  dsimp only
  let G := spectralSpanLE b a e
  let U := spectralSpanLE b' a' (e + γ / 20)
  let V := spectralSpanLE b' a' (e + 19 * γ / 20)
  change U = V ∧ Module.finrank ℂ U = Module.finrank ℂ G ∧
    IsCloseTo (tau / 200 : ℝ) U G ∧ IsCloseTo (tau / 200 : ℝ) G U ∧
    (∀ τ : ℝ, e + γ / 20 ≤ τ → τ ≤ e + 19 * γ / 20 →
      spectralSpanLE b' a' τ = U ∧
      IsCloseTo (tau / 200 : ℝ) (spectralSpanLE b' a' τ) G ∧
      IsCloseTo (tau / 200 : ℝ) G (spectralSpanLE b' a' τ)) ∧
    (∀ j, a' j ≤ e + γ / 10 ∨ e + 9 * γ / 10 ≤ a' j)
  have hξγ : ξ ≤ γ / 1000000 := by
    apply hξτ.trans
    linarith [mul_nonneg (sub_nonneg.mpr htau1) hγ.le]
  have herror : tau / 200 < 1 := by linarith
  have hfloor (j : ι) : e ≤ a j := by
    rcases hspec j with h | h
    · exact h.ge
    · linarith
  have hlower (x : F) : e * ‖x‖ ^ 2 ≤ (inner ℂ x (H x)).re := by
    have hnorm : ‖x‖ ^ 2 = ∑ j, ‖b.repr x j‖ ^ 2 := by
      rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
    have hquad : (inner ℂ x (H x)).re = ∑ j, a j * ‖b.repr x j‖ ^ 2 :=
      b.re_inner_apply_eq_sum_of_eigen a H.toLinearMap hH x
    rw [hquad, hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hfloor j) (sq_nonneg _)
  have hvector (x : F) (hx : x ∈ spectralSpanLE b a (e + γ / 40)) :
      ‖H x - H' x‖ ≤ ξ * ‖x‖ := by
    have hxbound := ((H - H').domRestrict (spectralSpanLE b a (e + γ / 40))).le_of_opNorm_le
      hres ⟨x, hx⟩
    change ‖H x - H' x‖ ≤ ξ * ‖x‖ at hxbound
    exact hxbound
  have hvector' (x : F) (hx : x ∈ spectralSpanLE b' a' (e + 19 * γ / 20)) :
      ‖H x - H' x‖ ≤ ξ * ‖x‖ := by
    have hxbound :=
      ((H - H').domRestrict (spectralSpanLE b' a' (e + 19 * γ / 20))).le_of_opNorm_le
        hres' ⟨x, hx⟩
    change ‖H x - H' x‖ ≤ ξ * ‖x‖ at hxbound
    exact hxbound
  have hfloor' (j : ι) (hj : a' j ≤ e + 19 * γ / 20) : e - ξ ≤ a' j := by
    have hjmem := basis_mem_spectralSpanLE b' a' j hj
    have hjres : ‖H (b' j) - H' (b' j)‖ ≤ ξ := by
      simpa only [b'.norm_eq_one j, mul_one] using hvector' (b' j) hjmem
    exact real_eigenvalue_ge_of_unit_residual
      (fun x => H x) (fun x => H' x) (b' j) e (a' j) ξ
      (b'.norm_eq_one j) (hH' j) (hlower (b' j)) hjres
  have hα : spectralSpanLE b a (e + γ / 40) = G :=
    spectralSpanLE_eq_ground_of_dichotomy b a hspec (by linarith) (by linarith)
  have hω : spectralSpanLE b a (e + 39 * γ / 40) = G :=
    spectralSpanLE_eq_ground_of_dichotomy b a hspec (by linarith) (by linarith)
  have hUG : IsCloseTo (tau / 200 : ℝ) U G := by
    have hp := isCloseTo_spectralSpanLE_of_perturbation b b' a a'
      (H := H.toLinearMap) (H' := H'.toLinearMap) hH hH'
      (c := e + γ / 40) (c' := e + γ / 20) (ξ := ξ)
      (h := tau * γ / 1000000) (m := e) (δ := tau / 200)
      hvector (by positivity) (fun j _ => hfloor j) (by linarith) (by linarith)
      (low_cluster_scaled_window_bound hγ htau htau1 hξ hξτ (by linarith) (by linarith))
    simpa only [hα] using hp
  have hGV : IsCloseTo (tau / 200 : ℝ) G V := by
    have hreverse (x : F) (hx : x ∈ spectralSpanLE b' a' (e + 19 * γ / 20)) :
        ‖H' x - H x‖ ≤ ξ * ‖x‖ := by
      rw [norm_sub_rev]
      exact hvector' x hx
    have hp := isCloseTo_spectralSpanLE_of_perturbation b' b a' a
      (H := H'.toLinearMap) (H' := H.toLinearMap) hH' hH
      (c := e + 19 * γ / 20) (c' := e + 39 * γ / 40) (ξ := ξ)
      (h := tau * γ / 1000000) (m := e - ξ) (δ := tau / 200)
      hreverse (by positivity) hfloor' (by linarith) (by linarith)
      (low_cluster_scaled_window_bound hγ htau htau1 hξ hξτ (by linarith) (by linarith))
    simpa only [hω] using hp
  have hUV : U ≤ V := spectralSpanLE_mono_cutoff b' a' (by linarith)
  obtain ⟨hEq, hIntermediate⟩ := eq_and_isCloseTo_of_le hUV hUG hGV
    herror herror
  have hGU : IsCloseTo (tau / 200 : ℝ) G U := by simpa only [hEq] using hGV
  have hdim : Module.finrank ℂ U = Module.finrank ℂ G :=
    le_antisymm (hGU.finrank_le herror) (hUG.finrank_le herror)
  refine ⟨hEq, hdim, hUG, hGU, ?_, ?_⟩
  · intro τ hτlo hτhi
    exact hIntermediate (spectralSpanLE b' a' τ)
      (spectralSpanLE_mono_cutoff b' a' hτlo)
      (spectralSpanLE_mono_cutoff b' a' hτhi)
  · intro j
    by_cases hj : a' j ≤ e + γ / 20
    · left; linarith
    · right
      have hlarge : e + 19 * γ / 20 < a' j := by
        by_contra hnot
        have hv : b' j ∈ V := basis_mem_spectralSpanLE b' a' j (le_of_not_gt hnot)
        have hu : b' j ∈ U := by rw [hEq]; exact hv
        have hz := (mem_spectralSpanLE_iff b' a' (e + γ / 20) (b' j)).mp hu j
          (lt_of_not_ge hj)
        simp at hz
      linarith
end Submodule
end

end ClusterSection

section ActualClusterSection

section

open scoped BigOperators TensorProduct InnerProductSpace Matrix.Norms.L2Operator

namespace Matrix

/-- An actual Hermitian matrix with equal source low spans gives Chebyshev
viability for their isometric image. Canonical symmetry, eigenvalue separation
and the canonical spectral upper bound are derived from the actual matrix data.
The polynomial family and its numerical cardinal bound remain explicit inputs.
Auxiliary to ALVV, arXiv:1602.08828v2, Theorem `thm:Cheby-AGSP`, lines 789–853,
Lemma `l:er`, lines 606–622, and Theorem `t:ais`, lines 1010–1024.

The closed spectral convention and `δ < 1` are those of the companion notes
https://sirui-lu.com/QICLean/paper-gaps/alvv16_spectral_projector_boundary.pdf
and https://sirui-lu.com/QICLean/paper-gaps/alvv16_chebyshev_filter_positivity.pdf.
This is an auxiliary composition, not the physical DG existence theorem. -/
theorem chebyshev_viability_of_actual_cluster_polynomial_family
    {σ ι m e : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype e] [DecidableEq e]
    {N k : ℕ}
    (B : Matrix σ σ ℂ) (hB : B.IsHermitian)
    (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ σ)) (lam : ι → ℝ)
    (hv : ∀ i, B.toEuclideanLin (v i) = (lam i : ℂ) • v i)
    (W : Fin N → Matrix m m ℂ)
    (Tm : EuclideanSpace ℂ σ ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e))
    (hdecomp : ∀ Q : Polynomial ℂ, Q.natDegree ≤ k →
      ∃ M : Fin N → Matrix e e ℂ,
        Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ) (Polynomial.aeval B Q) ∘L
            Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
          ∑ r, TensorProduct.mapL
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (W r))
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := e) (M r)))
    (C : ℕ) (hN : N ≤ C)
    (η₀ η₁ U : ℝ) (hsep : η₀ < η₁) (hupperEndpoint : η₁ ≤ U)
    (hcluster : Submodule.spectralSpanLE v lam η₀ =
      Submodule.spectralSpanLE v lam η₁)
    (hnorm : ‖B‖ ≤ U) :
    let A : Fin N → EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m := fun r ↦
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (W r)
    let grow : Submodule ℂ (EuclideanSpace ℂ m) → Submodule ℂ (EuclideanSpace ℂ m) :=
      fun S ↦ ⨆ r : Fin N, S.map (A r : EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ m)
    let G : Submodule ℂ (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) :=
      (Submodule.spectralSpanLE v lam η₀).map
        (Tm.toLinearEquiv : EuclideanSpace ℂ σ →ₗ[ℂ]
          (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e))
    let Δ : ℝ := (2 * Real.exp
      (-2 * (k : ℝ) * Real.sqrt ((η₁ - η₀) / (U - η₀)))) ^ (2 : ℕ)
    ∀ (S : Submodule ℂ (EuclideanSpace ℂ m)) (δ : ℝ),
      Submodule.IsViable (𝕜 := ℂ) (E := EuclideanSpace ℂ m)
        (F := EuclideanSpace ℂ e) δ S G → δ < 1 →
      Module.finrank ℂ (grow S) ≤ C * Module.finrank ℂ S ∧
        Submodule.IsViable (𝕜 := ℂ) (E := EuclideanSpace ℂ m)
          (F := EuclideanSpace ℂ e) (Δ / (1 - δ) ^ (2 : ℕ)) (grow S) G := by
  intro A grow G Δ
  obtain ⟨hK, hgap, hupper, hmap⟩ :=
    exists_canonical_isometric_spectral_data B hB v lam hv η₀ η₁ U hcluster hnorm Tm
  let Hm : (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) →L[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) :=
    Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ) B ∘L
      Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hHm : (Hm : (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) →ₗ[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e)).IsSymmetric := hK
  let d := Module.finrank ℂ (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e)
  have hG : G = Submodule.span ℂ
      (hHm.eigenvectorBasis (rfl : Module.finrank ℂ
        (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) = d) ''
        {j | hHm.eigenvalues rfl j ≤ η₀}) := hmap η₀
  clear_value G
  subst G
  intro S δ hS hδ
  exact chebyshev_viability_of_conjugated_polynomial_family_of_card_le
    B W Tm hdecomp C hN hHm d rfl η₀ η₁ U hsep hupperEndpoint hupper hgap S δ hS hδ
end Matrix
end

section ChebyshevWordPower

open scoped BigOperators TensorProduct Matrix.Norms.L2Operator

namespace Matrix

/-- A common actual polynomial decomposition supplies one filter and its
complementary tensor factors before all input spaces. The filter preserves
the actual low cluster, has minimum gain one there, and contracts its
orthogonal complement. It need not be the identity or scalar on the low
band. The same factors also give every ordered word-family bound.
Supporting ALVV, arXiv:1602.08828v2, `thm:Cheby-AGSP`, lines 789–853,
and `l:er`, lines 597–622. Physical construction of the polynomial
family and spectral data remains separate. -/
theorem exists_chebyshev_tensor_family_of_actual_cluster
    {sigma iota m e : Type*}
    [Fintype sigma] [DecidableEq sigma] [Fintype iota]
    [Fintype m] [DecidableEq m] [Fintype e] [DecidableEq e] {N degree : ℕ}
    (B : Matrix sigma sigma ℂ) (hB : B.IsHermitian)
    (v : OrthonormalBasis iota ℂ (EuclideanSpace ℂ sigma)) (lam : iota → ℝ)
    (hv : ∀ i, B.toEuclideanLin (v i) = (lam i : ℂ) • v i)
    (W : Fin N → Matrix m m ℂ)
    (Tm : EuclideanSpace ℂ sigma ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e))
    (hdecomp : ∀ Q : Polynomial ℂ, Q.natDegree ≤ degree →
      ∃ M : Fin N → Matrix e e ℂ,
        Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            Matrix.toEuclideanCLM (𝕜 := ℂ) (n := sigma) (Polynomial.aeval B Q) ∘L
            Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
          ∑ i, TensorProduct.mapL
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (W i))
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := e) (M i)))
    (C : ℕ) (hN : N ≤ C)
    (eta0 eta1 upper : ℝ) (hsep : eta0 < eta1) (hupperEndpoint : eta1 ≤ upper)
    (hcluster : Submodule.spectralSpanLE v lam eta0 =
      Submodule.spectralSpanLE v lam eta1) (hnorm : ‖B‖ ≤ upper) :
    let A : Fin N → EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m :=
      fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (W i)
    let T := (Submodule.spectralSpanLE v lam eta0).map Tm.toLinearEquiv.toLinearMap
    let Delta := (2 * Real.exp
      (-2 * (degree : ℝ) * Real.sqrt ((eta1 - eta0) / (upper - eta0)))) ^ 2
    ∃ (K : (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) →L[ℂ]
        (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e))
      (Rop : Fin N → EuclideanSpace ℂ e →L[ℂ] EuclideanSpace ℂ e),
      K = ∑ i, TensorProduct.mapL (A i) (Rop i) ∧
      (∀ t ∈ T, K t ∈ T) ∧ (∀ z ∈ Tᗮ, K z ∈ Tᗮ) ∧
      (∀ t ∈ T, ‖t‖ ≤ ‖K t‖) ∧
      (∀ z ∈ Tᗮ, ‖K z‖ ^ 2 ≤ Delta * ‖z‖ ^ 2) ∧
    ∀ (r : ℕ) (S : Submodule ℂ (EuclideanSpace ℂ m)) (delta : ℝ),
      Submodule.IsViable delta S T → delta < 1 →
      let grow := ⨆ w : Fin r → Fin N,
        S.map ((List.ofFn (fun j ↦ A (w j))).prod : _ →ₗ[ℂ] _)
      Module.finrank ℂ grow ≤ C ^ r * Module.finrank ℂ S ∧
        Submodule.IsViable (Delta ^ r / (1 - delta) ^ 2) grow T := by
  intro A T Delta
  obtain ⟨hH, hgap, hupper, hmap⟩ :=
    exists_canonical_isometric_spectral_data B hB v lam hv eta0 eta1 upper hcluster hnorm Tm
  let H : (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) →L[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) :=
    Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := sigma) B ∘L
      Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hH' : (H : (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) →ₗ[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e)).IsSymmetric := hH
  obtain ⟨p, hdegree, _hpoint, hprojector⟩ :=
    Submodule.exists_isSpectralProjector_chebyshev H hH' rfl degree
      hsep hupperEndpoint hupper
  let Q := p.map (algebraMap ℝ ℂ)
  have hQ : Q.natDegree ≤ degree := Polynomial.natDegree_map_le.trans hdegree.le
  obtain ⟨M, hdecomposition⟩ := hdecomp Q hQ
  let Rop := fun i : Fin N ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := e) (M i)
  have hfilter : Polynomial.aeval H Q =
      Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        Matrix.toEuclideanCLM (𝕜 := ℂ) (n := sigma) (Polynomial.aeval B Q) ∘L
        Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    exact aeval_conjEuclideanCLM Tm.toContinuousLinearEquiv B Q
  have hdec : Polynomial.aeval H Q = ∑ i, TensorProduct.mapL (A i) (Rop i) :=
    hfilter.trans hdecomposition
  have hT : T = Submodule.span ℂ
      (hH'.eigenvectorBasis rfl '' {j | hH'.eigenvalues rfl j ≤ eta0}) := hmap eta0
  obtain ⟨hKT, hKTo, hlow, hhigh⟩ := hprojector.contract hgap
  clear_value T
  subst T
  refine ⟨Polynomial.aeval H Q, Rop, hdec, hKT, hKTo, hlow, hhigh, ?_⟩
  intro r S delta hS hdelta grow
  obtain ⟨hdimension, hviable⟩ :=
    hprojector.viability_word_power hgap (sq_nonneg _) A Rop hdec r S delta hS hdelta
  refine ⟨?_, hviable⟩
  exact hdimension.trans (Nat.mul_le_mul_right (Module.finrank ℂ S)
    (by simpa only [Fintype.card_fin] using Nat.pow_le_pow_left hN r))

end Matrix

end ChebyshevWordPower

section ChebyshevWordPower

open scoped BigOperators TensorProduct Matrix.Norms.L2Operator

namespace Matrix

/-- A common polynomial decomposition gives the actual ordered-word family
for every power, with one fixed transported low target. The actual matrix
cluster determines the symmetry, eigenbasis and filter. Supporting ALVV,
arXiv:1602.08828v2, `thm:Cheby-AGSP`, lines 789–853, and `l:er`, lines 597–622.
The polynomial decomposition is an input here; physical applications derive it. -/
lemma chebyshev_word_power_viability_of_actual_cluster_polynomial_family
    {sigma iota m e : Type*}
    [Fintype sigma] [DecidableEq sigma] [Fintype iota]
    [Fintype m] [DecidableEq m] [Fintype e] [DecidableEq e] {N degree : ℕ}
    (B : Matrix sigma sigma ℂ) (hB : B.IsHermitian)
    (v : OrthonormalBasis iota ℂ (EuclideanSpace ℂ sigma)) (lam : iota → ℝ)
    (hv : ∀ i, B.toEuclideanLin (v i) = (lam i : ℂ) • v i)
    (W : Fin N → Matrix m m ℂ)
    (Tm : EuclideanSpace ℂ sigma ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e))
    (hdecomp : ∀ Q : Polynomial ℂ, Q.natDegree ≤ degree →
      ∃ M : Fin N → Matrix e e ℂ,
        Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            Matrix.toEuclideanCLM (𝕜 := ℂ) (n := sigma) (Polynomial.aeval B Q) ∘L
            Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
          ∑ i, TensorProduct.mapL
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (W i))
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := e) (M i)))
    (C : ℕ) (hN : N ≤ C)
    (eta0 eta1 upper : ℝ) (hsep : eta0 < eta1) (hupperEndpoint : eta1 ≤ upper)
    (hcluster : Submodule.spectralSpanLE v lam eta0 =
      Submodule.spectralSpanLE v lam eta1) (hnorm : ‖B‖ ≤ upper) :
    let A : Fin N → EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m :=
      fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (W i)
    let T := (Submodule.spectralSpanLE v lam eta0).map Tm.toLinearEquiv.toLinearMap
    let Delta := (2 * Real.exp
      (-2 * (degree : ℝ) * Real.sqrt ((eta1 - eta0) / (upper - eta0)))) ^ 2
    ∀ (r : ℕ) (S : Submodule ℂ (EuclideanSpace ℂ m)) (delta : ℝ),
      Submodule.IsViable delta S T → delta < 1 →
      let grow := ⨆ w : Fin r → Fin N,
        S.map ((List.ofFn (fun j ↦ A (w j))).prod : _ →ₗ[ℂ] _)
      Module.finrank ℂ grow ≤ C ^ r * Module.finrank ℂ S ∧
        Submodule.IsViable (Delta ^ r / (1 - delta) ^ 2) grow T := by
  obtain ⟨_K, _Rop, _hdec, _hKT, _hKTo, _hlow, _hhigh, hwords⟩ :=
    exists_chebyshev_tensor_family_of_actual_cluster B hB v lam hv W Tm
      hdecomp C hN eta0 eta1 upper hsep hupperEndpoint hcluster hnorm
  exact hwords

end Matrix

end ChebyshevWordPower

end ActualClusterSection
