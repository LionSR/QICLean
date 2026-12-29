/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.IntervalBoundary
import QICLean.Algebra.Combinatorics.ZModCyclicSums

/-!
# Orthogonal increments averaged over all intervals

Let `v` be an eigenvector of a nearest-neighbor sum `H`. Denote by `A n` the total squared
norm of its length-`n` excitations, and by `D n` their total energy for `H`. Summing the
two boundary inequalities gives a lower bound on adjacent increments of `A`. The slack in
the bound for equal weights also controls `D`. The eigenvalue only occurs in errors of
order `λ * A n`, since the exterior of an enlarged interval contributes a nonnegative form.
-/

@[expose] public section

open scoped InnerProductSpace
open LinearMap Submodule

namespace ProjectionGeometry.IntervalGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {N : ℕ} [NeZero N]
  {h : ZMod N → E →ₗ[ℂ] E} {v : E} {lam : ℝ}

theorem form_eigenvector {p : E →ₗ[ℂ] E} (hp : p.IsSymmetric)
    (hv : p v = (lam : ℂ) • v) (x : E) : form p x v = lam * (⟪x, v⟫_ℂ).re := by
  rw [form, hp, hv, inner_smul_right]
  simp

theorem form_sum (h : ZMod N → E →ₗ[ℂ] E) (v : E) :
    ∑ i, form (h i) v v = form (∑ i, h i) v v := by
  simp only [form, LinearMap.sum_apply, sum_inner, Complex.re_sum]

theorem form_windows (h : ZMod N → E →ₗ[ℂ] E) (n : ℕ) (v : E) :
    ∑ s, form (cyclicWindowSum h n s) v v = n * form (∑ i, h i) v v :=
  re_inner_cyclicWindowSum_sum_apply h n v

variable [FiniteDimensional ℂ E]

/-- Total squared norm of the excitation, summed over cyclic shifts. -/
noncomputable def mass (h : ZMod N → E →ₗ[ℂ] E) (v : E) (n : ℕ) : ℝ :=
  ∑ s, ‖excitation h v n s‖ ^ 2

/-- Total energy of the excitation for the full Hamiltonian. -/
noncomputable def diagonal (h : ZMod N → E →ₗ[ℂ] E) (v : E) (n : ℕ) : ℝ :=
  ∑ s, form (∑ i, h i) (excitation h v n s) (excitation h v n s)

theorem mass_zero (h : ZMod N → E →ₗ[ℂ] E) (v : E) : mass h v 0 = 0 := by
  simp [mass, excitation_zero]

theorem mass_nonneg (h : ZMod N → E →ₗ[ℂ] E) (v : E) (n : ℕ) : 0 ≤ mass h v n :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

namespace IsChain

variable (hc : IsChain h)
include hc

theorem mass_mono (v : E) : Monotone (mass h v) := by
  intro n r hnr
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hx := excitation_mem h v n s
  have he := sq_nonneg ‖excitation h v r s - excitation h v n s‖
  rw [norm_sub_sq (𝕜 := ℂ), inner_re_symm, inner_excitation (orthogonal_le (hc.ker_mono hnr) hx),
    ← inner_excitation hx, inner_self_eq_norm_sq] at he
  linarith only [he]

theorem energy_le_mass_one (v : E) : form (∑ i, h i) v v ≤ mass h v 1 := by
  rw [← form_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have he := window_form_excitation h v 1 s (hc.window_pos _ _).isSymmetric
  rw [window_one] at he
  rw [← he]
  exact hc.bounded _ _

/-- The gap on each interval provides an upper bound on the total projected mass. -/
theorem gap_mul_mass_le {m : ℕ} {γ : ℝ}
    (hg : ∀ s x, x ∈ (ker (cyclicWindowSum h m s))ᗮ →
      γ * ‖x‖ ^ 2 ≤ form (cyclicWindowSum h m s) x x) (v : E) :
    γ * mass h v m ≤ m * form (∑ i, h i) v v := by
  rw [mass, Finset.mul_sum, ← form_windows]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  exact (hg s _ (excitation_mem h v m s)).trans_eq
    (window_form_excitation h v m s (hc.window_pos _ _).isSymmetric)

/-- Only the two neighboring terms can distinguish the diagonal from the mixed form.
All more distant terms contribute a nonnegative amount to the mixed form. -/
theorem exterior (hv : (∑ i, h i) v = (lam : ℂ) • v)
    {n : ℕ} (hn : n + 2 ≤ N) (s : ZMod N) :
    let y := excitation h v n (s + 1)
    let p := h s
    let q := h (s + 1 + n)
    form p y v + form q y v ≤ lam * ‖y‖ ^ 2 - form (cyclicWindowSum h n (s + 1)) v v ∧
    form (∑ i, h i) y y - lam * ‖y‖ ^ 2 =
      form p y y + form q y y - (form p y v + form q y v) := by
  let y := excitation h v n (s + 1)
  let K := cyclicWindowSum h (N - (n + 2)) (s + (n + 2 : ℕ))
  have hk : K.IsPositive := hc.window_pos _ _
  have hm : form K y y = form K y v :=
    form_excitation (map_mem_of_commute (hc.commute_exterior n s)
      (excitation_mem h v n (s + 1)) hk.isSymmetric) v
  have hpos : 0 ≤ form K y y := hk.re_inner_nonneg_left y
  have he := window_add h (n + 2) (N - (n + 2)) s
  rw [Nat.add_sub_of_le hn, window_full, window_enlarge] at he
  have heig := form_eigenvector hc.sum_pos.isSymmetric hv y
  rw [← inner_excitation (excitation_mem h v n (s + 1)),
    ← RCLike.re_to_complex, inner_self_eq_norm_sq] at heig
  have hw : form (cyclicWindowSum h n (s + 1)) y v = form (cyclicWindowSum h n (s + 1)) v v := by
    rw [form, show cyclicWindowSum h n (s + 1) y = _ from window_excitation h v n (s + 1), form]
  have hw' := window_form_excitation h v n (s + 1) (hc.window_pos _ _).isSymmetric
  rw [he, form_add, form_add, form_add, hw] at heig
  dsimp only
  rw [he, form_add, form_add, form_add, hw']
  constructor <;> linarith only [heig, hm, hpos]

/-- Average a single-end estimate, first over both ends and then over all starts. -/
private theorem average_at (hv : (∑ i, h i) v = (lam : ℂ) • v)
    {n : ℕ} (hn : 1 ≤ n) (hN : n + 2 ≤ N) {a b c : ℝ} (hb : 0 ≤ b)
    (hbd : ∀ {p : E →ₗ[ℂ] E} {x y z : E}, BoundaryData p v x y z →
      a * form p v v - b * form p y v + c * (form p y y - form p y v) ≤ ‖z‖ ^ 2 - ‖x‖ ^ 2)
    (s : ZMod N) :
    let y := excitation h v n (s + 1)
    a *
        (form (h s) v v + form (h (s + 1 + n)) v v) +
      b * (form (cyclicWindowSum h n (s + 1)) v v - lam * ‖y‖ ^ 2) +
      c * (form (∑ i, h i) y y - lam * ‖y‖ ^ 2) ≤
      ‖excitation h v (n + 1) s‖ ^ 2 + ‖excitation h v (n + 1) (s + 1)‖ ^ 2 -
      ‖excitation h v (n - 1) (s + 1 + 1)‖ ^ 2 - ‖excitation h v (n - 1) (s + 1)‖ ^ 2 := by
  obtain ⟨h₁, h₂⟩ := hc.exterior hv hN s
  have h₃ := mul_le_mul_of_nonneg_left h₁ hb
  have h₄ := congrArg (fun x : ℝ ↦ c * x) h₂
  obtain _ | n := n
  · omega
  have hL := hbd (hc.boundary_left v s hN)
  have hR := hbd (hc.boundary_right v (s + 1) hN)
  dsimp only at hL hR h₄ ⊢
  rw [Nat.add_sub_cancel]
  linear_combination hL + hR + h₃ + h₄

private theorem average (hv : (∑ i, h i) v = (lam : ℂ) • v)
    {n : ℕ} (hn : 1 ≤ n) (hN : n + 2 ≤ N) {a b c : ℝ} (hb : 0 ≤ b)
    (hbd : ∀ {p : E →ₗ[ℂ] E} {x y z : E}, BoundaryData p v x y z →
      a * form p v v - b * form p y v + c * (form p y y - form p y v) ≤ ‖z‖ ^ 2 - ‖x‖ ^ 2) :
    (2 * a + b * n) * form (∑ i, h i) v v +
      c * diagonal h v n - (b + c) * lam * mass h v n ≤
      2 * (mass h v (n + 1) - mass h v (n - 1)) := by
  have he := Finset.sum_le_sum (s := Finset.univ)
    (fun s _ ↦ hc.average_at hv hn hN hb hbd s)
  have hs (r : ℕ) (u : ZMod N) :
      ∑ s, ‖excitation h v r (s + u)‖ ^ 2 = mass h v r :=
    ZModCyclicSums.sum_comp_addRight (fun i ↦ ‖excitation h v r i‖ ^ 2) u
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at he
  simp only [add_assoc (a := (_ : ZMod N)), hs] at he
  rw [ZModCyclicSums.sum_comp_addRight (fun s ↦ form (h s) v v) _,
    ZModCyclicSums.sum_comp_addRight (fun s ↦ form (cyclicWindowSum h n s) v v) _,
    ZModCyclicSums.sum_comp_addRight (fun s ↦
      form (∑ i, h i) (excitation h v n s) (excitation h v n s)) _, form_sum, form_windows] at he
  unfold mass diagonal at *
  linarith only [he]

/-- A family of lower bounds on the growth of the projected mass. -/
theorem growth (hv : (∑ i, h i) v = (lam : ℂ) • v)
    {n : ℕ} (hN : n + 2 ≤ N) {a : ℝ} (ha : 0 ≤ a) :
    (2 * a * (n + 1) - a ^ 2) * form (∑ i, h i) v v - 2 * a * lam * mass h v n ≤
      mass h v (n + 1) - mass h v (n - 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hpos : 0 ≤ form (∑ i, h i) v v := hc.sum_pos.re_inner_nonneg_left v
    simp only [Nat.zero_add, Nat.zero_sub, mass_zero, Nat.cast_zero]
    linarith only [hc.energy_le_mass_one v, mul_nonneg (sq_nonneg (a - 1)) hpos]
  have he := hc.average hv (n := n) (by omega) hN (by positivity : 0 ≤ 4 * 1 * a)
    (fun hd ↦ hd.growth a 1 zero_le_one (by nlinarith))
  linarith only [he]

/-- The full energy above the eigenvalue is a boundary contribution. -/
theorem diagonal_sub_le (hv : (∑ i, h i) v = (lam : ℂ) • v)
    {n : ℕ} (hN : n + 2 ≤ N) :
    2 * (diagonal h v n - lam * mass h v n) ≤ mass h v (n + 1) - mass h v (n - 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hd : diagonal h v 0 = 0 := by simp [diagonal, form, excitation_zero]
    simp only [Nat.zero_sub, mass_zero, hd]
    linarith only [mass_nonneg h v 1]
  have he := hc.average hv (n := n) (by omega) hN (a := 0) (c := 4) (le_refl 0)
    (fun hd ↦ by simpa only [zero_mul, sub_zero, zero_add] using hd.diagonal_le)
  linarith only [he]

/-- Extra mass beyond quadratic growth pays for the diagonal energy. -/
theorem shell_bounds (hv : (∑ i, h i) v = (lam : ℂ) • v)
    {n : ℕ} (hn : n + 2 ≤ N) :
    let e := form (∑ i, h i) v v
    let u := mass h v (n + 1) - mass h v (n - 1) - (n + 1 : ℝ) ^ 2 * e +
      2 * (n + 1) * lam * mass h v n
    0 ≤ u ∧ diagonal h v n ≤ n * (n + 2 : ℝ) / 2 * e + 9 / 16 * u - n * lam * mass h v n := by
  rcases eq_or_ne n 0 with rfl | hn₀
  · have hd : diagonal h v 0 = 0 := by simp [diagonal, form, excitation_zero]
    simp only [Nat.zero_sub, mass_zero, hd, Nat.cast_zero]
    constructor <;> linarith only [hc.energy_le_mass_one v]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast show 1 ≤ n by omega
  have h₀ := hc.growth hv hn (by positivity : (0 : ℝ) ≤ n + 1)
  have h₁ := hc.average hv (n := n) (by omega) hn
    (by positivity : (0 : ℝ) ≤ 4 * (1 / 9) * (n + 1))
    (fun hd ↦ hd.growth (n + 1) (1 / 9) (by norm_num) (by nlinarith))
  dsimp only
  constructor <;> linarith only [h₀, h₁]

end IsChain

end ProjectionGeometry.IntervalGap
