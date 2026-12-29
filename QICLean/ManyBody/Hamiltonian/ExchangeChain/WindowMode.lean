/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.ExchangeChain.OneMagnon
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The first cosine mode of the open exchange chain

The scalar mode on the sites `0,…,k` is `cos ((j + 1/2) π / (k+1))`. The
two endpoint equations are the interior equation with a reflected neighbor.
The vector vanishes outside the window.
-/

@[expose] public section

noncomputable section

open ProjectionGeometry Real Finset LinearMap

namespace ManyBody.ExchangeChain

variable {k N : ℕ} [NeZero N]

private theorem cosine_mode (hk : 1 ≤ k) :
    ∃ u : ℝ → ℝ, u 0 ≠ 0 ∧ u (0 - 1) = u 0 ∧ u (k + 1) = u k ∧
      ∀ r, (u r - u (r + 1)) / 2 + (u r - u (r - 1)) / 2 =
        (1 - cos (π / (k + 1))) * u r := by
  let θ := π / (k + 1)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ht : (k + 1 : ℝ) * θ = π := by unfold θ; field_simp
  refine ⟨fun r ↦ cos ((r + 1 / 2) * θ), ?_, ?_, ?_, ?_⟩
  · have ht' : 0 < θ := by unfold θ; positivity
    exact (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by nlinarith⟩).ne'
  · dsimp only
    rw [show (0 - 1 + 1 / 2) * θ = -((0 + 1 / 2) * θ) by ring, cos_neg]
  · dsimp only
    rw [show (k + 1 + 1 / 2 : ℝ) * θ = π + θ / 2 by linarith,
      show (k + 1 / 2 : ℝ) * θ = π - θ / 2 by linarith, cos_add, cos_sub, sin_pi]
    ring
  · intro r
    have h := cos_add_cos ((r + 1 + 1 / 2) * θ) ((r - 1 + 1 / 2) * θ)
    rw [show ((r + 1 + 1 / 2) * θ + (r - 1 + 1 / 2) * θ) / 2 = (r + 1 / 2) * θ by ring,
      show ((r + 1 + 1 / 2) * θ - (r - 1 + 1 / 2) * θ) / 2 = θ by ring] at h
    change _ = (1 - cos θ) * _
    linarith

private def edges (k : ℕ) (s : ZMod N) : Finset (ZMod N) :=
  (range k).image (fun i : ℕ ↦ s + (i : ZMod N))

omit [NeZero N] in
private theorem window_eq_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (h : ZMod N → E →ₗ[ℂ] E) (hN : k + 1 ≤ N) (s : ZMod N) :
    cyclicWindowSum h k s = ∑ i ∈ edges k s, h i := by
  rw [cyclicWindowSum_eq_sum_range, edges, sum_image]
  intro i hi j hj he
  have h' := congrArg ZMod.val (add_left_cancel he)
  rw [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le (by omega)),
    ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le (by omega))] at h'
  exact h'

private theorem scalar_window_mode (hk : 1 ≤ k) (hN : k + 1 ≤ N) (s : ZMod N) :
    ∃ f : ZMod N → ℂ, f s ≠ 0 ∧
      laplacian (edges k s) f = ((1 - cos (π / (k + 1)) : ℝ) : ℂ) • f := by
  obtain ⟨u, hu, h0, hlast, hrec⟩ := cosine_mode hk
  let f (j : ZMod N) : ℂ := if (j - s).val ≤ k then (u (j - s).val : ℂ) else 0
  have he (i : ℕ) (hi : i ≤ k) : f (s + i) = (u i : ℂ) := by
    unfold f
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega : i < N), ite_eq_left hi]
  refine ⟨f, by simpa [f] using hu, ?_⟩
  funext j
  let r := (j - s).val
  have hj : j = s + r := by rw [show (r : ZMod N) = j - s from ZMod.natCast_zmod_val _]; abel
  have hrN : r < N := ZMod.val_lt _
  have hmem : j ∈ edges k s ↔ r < k := by
    refine ⟨fun h ↦ ?_, fun h ↦ mem_image.mpr ⟨r, mem_range.mpr h, hj.symm⟩⟩
    obtain ⟨i, hi, hi'⟩ := mem_image.mp h
    have hi'' := mem_range.mp hi
    unfold r
    rw [← hi', add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega : i < N)]
    exact hi''
  have hmem' : j - 1 ∈ edges k s ↔ 1 ≤ r ∧ r ≤ k := by
    constructor
    · intro h
      obtain ⟨i, hi, hi'⟩ := mem_image.mp h
      have hi'' := mem_range.mp hi
      have hji : j = s + ((i + 1 : ℕ) : ZMod N) := by
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hi', sub_add_cancel]
      unfold r
      rw [hji, add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega : i + 1 < N)]
      omega
    · rintro ⟨h1, h2⟩
      refine mem_image.mpr ⟨r - 1, mem_range.mpr (by omega), ?_⟩
      rw [Nat.cast_sub h1, Nat.cast_one, ← add_sub_assoc, ← hj]
  rw [laplacian, Pi.smul_apply, smul_eq_mul]
  by_cases hr : r ≤ k
  · have hjr : f j = (u r : ℂ) := hj.symm ▸ he r hr
    have hf : (if j ∈ edges k s then (f j - f (j + 1)) / 2 else 0) =
        (((u r - u (r + 1)) / 2 : ℝ) : ℂ) := by
      rcases hr.eq_or_lt with heq | hlt
      · rw [ite_eq_right (mt hmem.mp (by omega)), heq, hlast, sub_self, zero_div,
          Complex.ofReal_zero]
      rw [ite_eq_left (hmem.mpr hlt), hjr,
        show j + 1 = s + ((r + 1 : ℕ) : ZMod N) by rw [Nat.cast_add, Nat.cast_one,
          ← add_assoc, ← hj], he _ hlt]
      push_cast
      rfl
    have hb : (if j - 1 ∈ edges k s then (f j - f (j - 1)) / 2 else 0) =
        (((u r - u (r - 1)) / 2 : ℝ) : ℂ) := by
      by_cases h1 : 1 ≤ r
      · rw [ite_eq_left (hmem'.mpr ⟨h1, hr⟩), hjr,
          show j - 1 = s + ((r - 1 : ℕ) : ZMod N) by rw [Nat.cast_sub h1, Nat.cast_one,
            ← add_sub_assoc, ← hj], he _ (by omega), Nat.cast_sub h1]
        push_cast
        rfl
      rw [ite_eq_right (mt hmem'.mp (by omega)), show r = 0 by omega, Nat.cast_zero, h0,
        sub_self, zero_div, Complex.ofReal_zero]
    rw [hf, hb, ← Complex.ofReal_add, hrec, Complex.ofReal_mul, hjr]
  · rw [ite_eq_right (mt hmem.mp (by omega)), ite_eq_right (mt hmem'.mp (by omega)),
      show f j = 0 from ite_eq_right hr, mul_zero, add_zero]

/-- **Matching eigenvalue on every open window.** Together with `window_gap`,
this gives the exact first nonzero eigenvalue for all local dimensions at least two. -/
theorem window_eigenvector {X : Type*} [Fintype X] {a b : X} (hab : a ≠ b)
    (hk : 2 ≤ k) (hN : k + 1 ≤ N) (s : ZMod N) :
    ∃ v : Space N X, v ≠ 0 ∧
      cyclicWindowSum (bond X) k s v = ((1 - cos (π / (k + 1)) : ℝ) : ℂ) • v := by
  classical
  obtain ⟨f, hf, he⟩ := scalar_window_mode (by omega : 1 ≤ k) hN s
  refine ⟨oneMagnon a b f, oneMagnon_ne_zero hab hf, ?_⟩
  rw [window_eq_sum _ hN, sum_bond_oneMagnon, he, map_smul]

end ManyBody.ExchangeChain
