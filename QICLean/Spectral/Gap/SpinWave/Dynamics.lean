/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Spectral.Gap.SpinWave.Endpoint
import QICLean.Algebra.Combinatorics.ZModCyclicSums
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# Effective one-particle dynamics at the threshold

Write `w i = h i x` for the local excitations of a low-energy vector. The
endpoint identities at all translates force the full Hamiltonian to act
on these vectors as the discrete Laplacian divided by two, up to an error
controlled by the energy and the local gap deficit.
-/

@[expose] public section

open scoped InnerProductSpace
open LinearMap Finset ZModCyclicSums

namespace ProjectionGeometry.SpinWave

variable {N : ℕ} [NeZero N] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {h : ZMod N → E →ₗ[ℂ] E} {x : E} {ε μ : ℝ} {F : ZMod N → ℝ} {k K : ℕ}

private theorem Moments.translate (w : Moments h x 1 μ F) (s : ZMod N) :
    Moments (fun i ↦ h (s + i)) x 1 μ F := by
  refine ⟨⟨fun _ ↦ w.nonneg _, fun _ ↦ w.le_one _, ?_⟩, ?_, fun _ ↦ w.mean _, ?_⟩
  · intro d hd hdN i
    rw [← add_assoc]
    exact w.far d hd hdN _
  · rw [sum_congr rfl (fun i _ ↦ congrArg h (add_comm s i)), sum_comp_addRight]
    exact w.eigen
  · intro i d
    rw [← add_assoc, w.pair]

private theorem Chain.commute_of_ne (p : Chain h) (i j : ZMod N) (hl : j ≠ i - 1)
    (hr : j ≠ i + 1) : Commute (h i) (h j) := by
  by_cases hi : j = i
  · rw [hi]
  let d := (j - i).val
  have he : i + d = j := by simp [d]
  have h0 : d ≠ 0 := by intro h0; simp [h0] at he; exact hi he.symm
  have h1 : d ≠ 1 := by intro h1; apply hr; simpa [h1] using he.symm
  have h2 : d + 1 ≠ N := by
    intro h2
    apply hl
    rw [eq_sub_iff_add_eq, ← he, add_assoc, ← Nat.cast_one (R := ZMod N), ← Nat.cast_add,
      h2, ZMod.natCast_self, add_zero]
  have h3 : d < N := ZMod.val_lt _
  simpa only [he] using p.far d (by omega) (by omega) i

/-- The commutator of a single bond with the Hamiltonian involves only its two neighbors. -/
theorem Chain.local_action (p : Chain h) (hN : 3 ≤ N) (i : ZMod N)
    (hx : (∑ j, h j) x = (μ : ℂ) • x) :
    (∑ j, h j) (h i x) = (μ : ℂ) • h i x +
      (h (i - 1) (h i x) - h i (h (i - 1) x)) +
      (h (i + 1) (h i x) - h i (h (i + 1) x)) := by
  have hne : i - 1 ≠ i + 1 := by
    intro he
    have h2 : ((2 : ℕ) : ZMod N) = 0 := by
      have h1 := (sub_eq_iff_eq_add.mp he).symm
      rw [add_assoc] at h1
      simpa only [Nat.cast_ofNat, one_add_one_eq_two] using add_left_cancel
        (h1.trans (add_zero i).symm)
    have hv := congrArg ZMod.val h2
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  let f (j : ZMod N) := h j (h i x) - h i (h j x)
  have hsum : ∑ j, f j = ∑ j ∈ ({i - 1, i + 1} : Finset _), f j := by
    symm
    apply sum_subset (subset_univ _)
    intro j _ hj
    simp only [mem_insert, mem_singleton, not_or] at hj
    exact sub_eq_zero.mpr (DFunLike.congr_fun (p.commute_of_ne i j hj.1 hj.2).symm.eq x)
  rw [sum_pair hne] at hsum
  unfold f at hsum
  rw [sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, ← LinearMap.sum_apply, hx,
    map_smul] at hsum
  rw [sub_eq_iff_eq_add.mp hsum]
  abel

/-- A family of bond excitations with an approximately tridiagonal action. -/
structure ApproximateMode (h : ZMod N → E →ₗ[ℂ] E) (x : E) (K : ℕ) (ρ : ℝ) : Prop
    extends Dilute h x K ρ where
  neighbor : ∀ i j : ZMod N, j = i - 1 ∨ j = i + 1 →
    ‖h i (h j x) + (1 / 2 : ℂ) • h i x‖ ≤ ρ
  laplacian : ∀ i : ZMod N,
    ‖(∑ j, h j) (h i x) - (h i x - (1 / 2 : ℂ) • (h (i - 1) x + h (i + 1) x))‖ ≤ ρ

private theorem Dilute.mode {ρ B : ℝ} (p : Dilute h x K ε) (hN : 3 ≤ N)
    (hμ : 0 ≤ μ) (hρ : ε ≤ ρ) (hB : μ + 2 * B ≤ ρ)
    (hx : (∑ j, h j) x = (μ : ℂ) • x)
    (he : ∀ i j : ZMod N, j = i - 1 ∨ j = i + 1 → ‖h i x + (2 : ℂ) • h i (h j x)‖ ≤ B) :
    ApproximateMode h x K ρ := by
  have hε := p.error_nonneg
  have he' (i j : ZMod N) (hj : j = i - 1 ∨ j = i + 1) :
      ‖h i (h j x) + (1 / 2 : ℂ) • h i x‖ ≤ B / 2 := by
    rw [show h i (h j x) + (1 / 2 : ℂ) • h i x =
      (1 / 2 : ℂ) • (h i x + (2 : ℂ) • h i (h j x)) by module, norm_smul]
    norm_num
    linarith only [he i j hj]
  refine ⟨⟨p.toChain, hε.trans hρ, p.norm_le, fun i ↦ ?_, fun i ↦ (p.defect i).trans hρ,
    fun i j hi hj hij ↦ (p.separated i j hi hj hij).trans hρ⟩,
    fun i j hj ↦ (he' i j hj).trans (by linarith), fun i ↦ ?_⟩
  · exact (sub_le_sub_left (pow_le_pow_left₀ hε hρ 2) 1).trans (p.norm_lower i)
  let d (i j : ZMod N) := h i (h j x) + (1 / 2 : ℂ) • h i x
  rw [p.local_action hN i hx, show
    (μ : ℂ) • h i x + (h (i - 1) (h i x) - h i (h (i - 1) x)) +
        (h (i + 1) (h i x) - h i (h (i + 1) x)) -
        (h i x - (1 / 2 : ℂ) • (h (i - 1) x + h (i + 1) x)) =
      (μ : ℂ) • h i x + ((d (i - 1) i - d i (i - 1)) + (d (i + 1) i - d i (i + 1))) by
        unfold d; module]
  refine (norm_add_le _ _).trans ((add_le_add (show _ ≤ μ from ?_) ((norm_add_le _ _).trans
    (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)))).trans ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ]
    exact mul_le_of_le_one_right hμ (p.norm_le _)
  · unfold d
    linarith only [hB, he' (i - 1) i (.inr (sub_add_cancel _ _).symm),
      he' i (i - 1) (.inl rfl), he' (i + 1) i (.inl (add_sub_cancel_right _ _).symm),
      he' i (i + 1) (.inr rfl)]

/-- A nearly critical family with a low-energy vector carries approximate
spin-wave modes. `K` is any desired observation length up to half the ring. -/
theorem Moments.approximateMode [FiniteDimensional ℂ E] (w : Moments h x 1 μ F)
    (hk : 2 ≤ k) (hK : k ≤ K) (hN : 2 * K ≤ N) (hμ : 0 ≤ μ) {η ρ : ℝ} (hη : μ ≤ η)
    (hε : η ≤ ε) (hsmall : 8 * η ≤ threshold k)
    (herr : 6 * k * (k + 1 : ℝ) ^ 4 * η ≤ threshold k ^ 2 * ε ^ 2)
    (hρ : (1 + 2 * (k : ℝ) ^ 2 * (k + 1)) * ε ≤ ρ)
    (gap : ∀ s y, (threshold k - η) * (⟪cyclicWindowSum h k s y, y⟫_ℂ).re ≤
      (⟪cyclicWindowSum h k s y, cyclicWindowSum h k s y⟫_ℂ).re) :
    ApproximateMode h x K ρ := by
  have hε0 := (hμ.trans hη).trans hε
  have p := (w.endpoint hk hK hN hμ hη hε0 hsmall herr (gap 0)).1
  have hleft (s : ZMod N) := ((w.translate s).endpoint hk hK hN hμ hη hε0 hsmall herr
    (by simpa only [cyclicWindowSum, zero_add] using gap s)).2
  refine p.mode (B := (k : ℝ) ^ 2 * (k + 1) * ε) (by omega) hμ (by
    linarith only [hρ, show 0 ≤ 2 * (k : ℝ) ^ 2 * (k + 1) * ε by positivity])
    (by linarith only [hη, hε, hρ]) w.eigen (fun i j hj ↦ ?_)
  rcases hj with rfl | rfl
  · have h' := hleft (i - ↑(k - 1)) (k - 1) (k - 2) (.inr ⟨by omega, by omega⟩)
    have he : i - ↑(k - 1) + ↑(k - 2) = i - (1 : ZMod N) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub hk, Nat.cast_one, Nat.cast_ofNat]
      ring
    rwa [he, sub_add_cancel] at h'
  simpa only [Nat.cast_zero, add_zero, Nat.cast_one] using hleft i 0 1 (.inl ⟨rfl, rfl⟩)

end ProjectionGeometry.SpinWave
