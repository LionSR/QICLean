/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.IntervalGrowth
import QICLean.Algebra.Combinatorics.ZModCyclicSums

/-!
# A trial state on concentric intervals

On a length-`m` interval, project the eigenvector away from the kernel on each centered
interval of length `m, m - 2, …`. Give successive orthogonal increments weights `f n`.
By summation by parts the resulting vector is `f m` times the outermost excitation plus
`interior`, a sum of smaller excitations with weights `f n - f (n + 2)`.

The increments are orthogonal in the norm. In the energy form the excitations themselves
have simple cross terms, because every two successive intervals are separated at both ends.
The outermost term is evaluated with the local Hamiltonian and has exactly the original
local energy. This avoids estimating its two missing neighbors.
-/

@[expose] public section

open scoped InnerProductSpace
open LinearMap Submodule

namespace ProjectionGeometry.IntervalGap

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {N : ℕ} {h : ZMod N → E →ₗ[ℂ] E} {v : E} {f : ℕ → ℝ}

/-- Contribution from all strictly interior concentric intervals. -/
def interior (h : ZMod N → E →ₗ[ℂ] E) (v : E) (f : ℕ → ℝ) : ℕ → ZMod N → E
  | 0, _ => 0
  | 1, _ => 0
  | n + 2, s => ((f n - f (n + 2) : ℝ) : ℂ) • excitation h v n (s + 1) +
      interior h v f n (s + 1)

/-- Weighted sum of orthogonal increments on concentric intervals. -/
def trial (h : ZMod N → E →ₗ[ℂ] E) (v : E) (f : ℕ → ℝ) (n : ℕ) (s : ZMod N) : E :=
  (f n : ℂ) • excitation h v n s + interior h v f n s

variable [NeZero N]

/-- Sum of squared norms of the trial vectors. -/
def trialMass (h : ZMod N → E →ₗ[ℂ] E) (v : E) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ s, ‖trial h v f n s‖ ^ 2

/-- Sum of the full Hamiltonian energies of the interior contributions. -/
def interiorEnergy (h : ZMod N → E →ₗ[ℂ] E) (v : E) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ s, form (∑ i, h i) (interior h v f n s) (interior h v f n s)

/-- Overlap of the interior contribution with the original vector, summed over shifts. -/
def overlap (h : ZMod N → E →ₗ[ℂ] E) (v : E) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ s, (⟪interior h v f n s, v⟫_ℂ).re

theorem trialMass_zero (h : ZMod N → E →ₗ[ℂ] E) (v : E) (f : ℕ → ℝ) :
    trialMass h v f 0 = 0 := by simp [trialMass, trial, interior, excitation_zero]

theorem trialMass_one (h : ZMod N → E →ₗ[ℂ] E) (v : E) (f : ℕ → ℝ) :
    trialMass h v f 1 = f 1 ^ 2 * mass h v 1 := by
  simp only [trialMass, trial, interior, add_zero, mass, Finset.mul_sum, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem overlap_step (h : ZMod N → E →ₗ[ℂ] E) (v : E) (f : ℕ → ℝ) (n : ℕ) :
    overlap h v f (n + 2) = (f n - f (n + 2)) * mass h v n + overlap h v f n := by
  have hs (s : ZMod N) : (⟪excitation h v n s, v⟫_ℂ).re = ‖excitation h v n s‖ ^ 2 := by
    rw [← inner_excitation (excitation_mem h v n s)]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  simp only [overlap, interior, inner_add_left, inner_smul_left, Complex.conj_ofReal,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    hs, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [ZModCyclicSums.sum_comp_addRight (fun s ↦ ‖excitation h v n s‖ ^ 2) _,
    ZModCyclicSums.sum_comp_addRight (fun s ↦ (⟪interior h v f n s, v⟫_ℂ).re) _]
  rfl

namespace IsChain

variable (hc : IsChain h)
include hc

omit [NeZero N] in
theorem interior_mem (v : E) (f : ℕ → ℝ) (n : ℕ) (s : ZMod N) :
    interior h v f n s ∈ (ker (cyclicWindowSum h n s))ᗮ := by
  induction n using Nat.twoStepInduction generalizing s with
  | zero => exact Submodule.zero_mem _
  | one => exact Submodule.zero_mem _
  | more n ih _ =>
    apply orthogonal_le ((hc.ker_tail (n + 1) s).trans (hc.ker_mono (Nat.le_succ n)))
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (excitation_mem _ _ _ _)) (ih (s + 1))

theorem sum_interior_mem (v : E) (f : ℕ → ℝ) {n : ℕ} (hn : n ≤ N) (s : ZMod N) :
    (∑ i, h i) (interior h v f n s) ∈ (ker (cyclicWindowSum h n s))ᗮ := by
  match n with
  | 0 | 1 => simp [interior]
  | n + 2 =>
    apply hc.sum_mem_enlargement hn
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (excitation_mem _ _ _ _))
      (hc.interior_mem _ _ _ _)

omit [NeZero N] in
private theorem norm_sq_step (v : E) (f : ℕ → ℝ) (n : ℕ) (s : ZMod N) :
    ‖trial h v f (n + 2) s‖ ^ 2 = ‖trial h v f n (s + 1)‖ ^ 2 +
      f (n + 2) ^ 2 * (‖excitation h v (n + 2) s‖ ^ 2 - ‖excitation h v n (s + 1)‖ ^ 2) := by
  have hsub := orthogonal_le ((hc.ker_tail (n + 1) s).trans (hc.ker_mono (Nat.le_succ n)))
  have hx := excitation_mem h v n (s + 1)
  have hi := hc.interior_mem v f n (s + 1)
  have hi₁ := form_excitation (p := LinearMap.id) (x := interior h v f n (s + 1)) (hsub hi) v
  have hi₂ := form_excitation (p := LinearMap.id) (x := interior h v f n (s + 1)) hi v
  have hx₁ := form_excitation (p := LinearMap.id) (x := excitation h v n (s + 1)) (hsub hx) v
  have hx₂ := form_excitation (p := LinearMap.id) (x := excitation h v n (s + 1)) hx v
  rw [form_id] at hx₂
  rw [trial, trial, interior, ← form_id, ← form_id ((f n : ℂ) • _ + _),
    form_smul_add IsSymmetric.id, form_smul_add IsSymmetric.id, form_smul_add IsSymmetric.id,
    form_smul_add_left, hi₁, hi₂, hx₁, ← hx₂, form_id, form_id]
  ring

/-- The norm is an exact weighted sum of the two-step mass increments. -/
theorem trialMass_step (v : E) (f : ℕ → ℝ) (n : ℕ) :
    trialMass h v f (n + 2) = trialMass h v f n +
      f (n + 2) ^ 2 * (mass h v (n + 2) - mass h v n) := by
  simp only [trialMass, hc.norm_sq_step v f n, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, mass]
  rw [ZModCyclicSums.sum_comp_addRight (fun s ↦ ‖trial h v f n s‖ ^ 2) _,
    ZModCyclicSums.sum_comp_addRight (fun s ↦ ‖excitation h v n s‖ ^ 2) _]

/-- The cross terms in the interior energy reduce to eigenvector overlaps. -/
theorem interiorEnergy_step {lam : ℝ} (hv : (∑ i, h i) v = (lam : ℂ) • v)
    (f : ℕ → ℝ) {n : ℕ} (hn : n ≤ N) :
    let d := f n - f (n + 2)
    interiorEnergy h v f (n + 2) = d ^ 2 * diagonal h v n + interiorEnergy h v f n +
      2 * d * lam * overlap h v f n := by
  have hcross (s : ZMod N) :
      form (∑ i, h i) (interior h v f n s) (excitation h v n s) =
        lam * (⟪interior h v f n s, v⟫_ℂ).re := by
    rw [form_excitation (hc.sum_interior_mem v f hn s), form_eigenvector hc.sum_pos.isSymmetric hv]
  dsimp only
  simp only [interiorEnergy, interior]
  rw [ZModCyclicSums.sum_comp_addRight (fun s ↦
    form (∑ i, h i) (((f n - f (n + 2) : ℝ) : ℂ) • excitation h v n s + interior h v f n s)
      (((f n - f (n + 2) : ℝ) : ℂ) • excitation h v n s + interior h v f n s)) 1]
  simp only [form_smul_add hc.sum_pos.isSymmetric, Finset.sum_add_distrib, ← Finset.mul_sum,
    hcross, diagonal, overlap, mul_assoc]

end IsChain

omit [NeZero N] in
/-- An exterior operator that commutes with every interior term contributes a
nonnegative overlap. This is needed to compare the local and global mixed energies. -/
private theorem interior_mixed_nonneg {K : E →ₗ[ℂ] E} (hk : K.IsPositive)
    (v : E) {n : ℕ} (hf : ∀ r, r + 2 ≤ n → 0 ≤ f r - f (r + 2)) (s : ZMod N)
    (hcomm : ∀ j : ℕ, j + 2 < n → Commute (h (s + 1 + j)) K) :
    0 ≤ form K (interior h v f n s) v := by
  induction n using Nat.twoStepInduction generalizing s with
  | zero => simp [interior, form]
  | one => simp [interior, form]
  | more n ih _ =>
    rw [interior, form_smul_add_left]
    have hc : Commute (cyclicWindowSum h n (s + 1)) K :=
      Commute.sum_left _ _ _ fun i _ ↦ hcomm i.val (by omega)
    have hm := map_mem_of_commute hc (excitation_mem h v n (s + 1)) hk.isSymmetric
    refine add_nonneg (mul_nonneg (hf _ le_rfl) ?_) (ih (fun j hj ↦ hf j (by omega)) _ ?_)
    · rw [← form_excitation hm v]
      exact hk.re_inner_nonneg_left _
    · intro j hj
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hcomm (1 + j) (by omega)

namespace IsChain

variable (hc : IsChain h)
include hc

/-- Removing the exterior can only decrease the mixed energy on the interior vector. -/
private theorem mixed_le {m : ℕ} (hm : m ≤ N) (hf : ∀ r, r + 2 ≤ m → 0 ≤ f r - f (r + 2))
    (v : E) (s : ZMod N) :
    form (cyclicWindowSum h m s) (interior h v f m s) (excitation h v m s) ≤
      form (∑ i, h i) (interior h v f m s) v := by
  have he := window_add h m (N - m) s
  rw [Nat.add_sub_of_le hm, window_full] at he
  rw [he, form_add, form, (hc.window_pos _ _).isSymmetric, window_excitation,
    ← (hc.window_pos _ _).isSymmetric]
  apply le_add_of_nonneg_right
  refine interior_mixed_nonneg (hc.window_pos _ _) v hf s ?_
  intro j hj
  refine Commute.sum_right _ _ _ fun i _ ↦ ?_
  have hcomm := hc.commute_offsets s (i := 1 + j) (j := m + i.val) (by omega) (by omega)
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hcomm

/-- Rayleigh bound for the trial vector. Only its strict interior uses the full
Hamiltonian. The boundary is evaluated in the original window. -/
theorem gap_mul_trialMass_le {lam γ : ℝ} (hv : (∑ i, h i) v = (lam : ℂ) • v)
    {m : ℕ} (hm : m ≤ N) (hf : ∀ r, r + 2 ≤ m → 0 ≤ f r - f (r + 2)) (hfm : 0 ≤ f m)
    (hg : ∀ s x, x ∈ (ker (cyclicWindowSum h m s))ᗮ →
      γ * ‖x‖ ^ 2 ≤ form (cyclicWindowSum h m s) x x) :
    γ * trialMass h v f m ≤ f m ^ 2 * (m * form (∑ i, h i) v v) + interiorEnergy h v f m +
      2 * f m * lam * overlap h v f m := by
  rw [trialMass, Finset.mul_sum, ← form_windows, Finset.mul_sum, interiorEnergy,
    ← Finset.sum_add_distrib, overlap, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hx : trial h v f m s ∈ (ker (cyclicWindowSum h m s))ᗮ :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (excitation_mem _ _ _ _)) (hc.interior_mem _ _ _ _)
  refine (hg s _ hx).trans ?_
  rw [trial, form_smul_add (hc.window_pos _ _).isSymmetric,
    window_form_excitation h v m s (hc.window_pos _ _).isSymmetric, mul_assoc (2 * f m),
    ← form_eigenvector hc.sum_pos.isSymmetric hv]
  exact add_le_add (add_le_add le_rfl (hc.window_le_sum hm s _))
    (mul_le_mul_of_nonneg_left (hc.mixed_le hm hf v s) (by positivity))

end IsChain

end
end ProjectionGeometry.IntervalGap
