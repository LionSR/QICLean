/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Convergence of the two-dimensional `U(1)` Wilson-loop bootstrap

On the square lattice the `U(1)` lattice gauge theory with action
`S = -(2/λ) ∑_P cos θ_P` (arXiv:2404.17071, eq. `U1action`, tex line 308) reduces, in temporal
gauge, to independent plaquette angles with density proportional to `e^{(2/λ) cos θ}`
(tex lines 655–671). Every Wilson loop is then a product of the moments
`w_m = ⟨𝒲_{P^m}⟩ = I_m(2/λ)/I_0(2/λ)` of a single plaquette traversed `m` times
(tex line 719, and eq. `wlthetap`, tex line 663). The printed eq. `factorize` (tex line 715)
has the exponent `|m_i|` on each factor `I_{m_i}/I_0`, which contradicts line 719 and eq.
`wlthetap`; the factors carry no exponent. The source's two-dimensional bootstrap (Section 4.2)
has one unknown, `w_1`, and the constraints

* the loop equations `w_m - w_{m-2} + (m-1) λ w_{m-1} = 0` for `m ≥ 2`, `w_0 = 1`
  (eq. `lpeq2d`, tex line 729), here imposed for `m ≤ n`;
* the Toeplitz matrix `[w_{|i-j|}]_{i,j ≤ n}` is positive semidefinite (eq. `sqmatrix2d`,
  tex line 751). The loop `P^m` has length `4m`, so the cutoff `L_max` corresponds to `n = L_max/4`.

`U1PlaneBootstrap.wstar` is the exact solution, defined as the moment
`∫_0^{2π} e^{(2/λ) cos θ} cos (mθ) dθ / ∫_0^{2π} e^{(2/λ) cos θ} dθ` of the plaquette law. The
reduction of the infinite two-dimensional lattice to this one-plaquette law (temporal gauge,
unit Jacobian, independence of the plaquettes) is the source's and is taken here as the
definition; it is not formalized.

* `U1PlaneBootstrap.isFeasible_wstar`: the exact solution is feasible at every cutoff.
* `U1PlaneBootstrap.abs_sub_le`: any two feasible points at cutoff `n ≥ 1` have
  `|w_1 - v_1| ≤ 2 / ((n-1)! λ^{n-1})`. Hence the feasible interval for `w_1` contains `w*_1`
  and has width at most `4 / ((n-1)! λ^{n-1})`: for each fixed `λ > 0` the two-sided bounds
  converge superexponentially in `n` (`U1PlaneBootstrap.abs_sub_wstar_le`).

The bound is not uniform in `λ`: at weak coupling it is vacuous at the source's cutoffs (for
`λ = 0.1`, `n = 15`, i.e. `L_max = 60`, the width bound is about `4.6 · 10³`). It proves
convergence for each fixed coupling but does not explain the precision the source reports
there; the source's exponential law in `L_max` concerns the maximum of the width over `λ`.

The mechanism: the difference of two solutions of the recursion is `(w_1 - v_1) d_m` with
`(-1)^{m-1} d_m ≥ (m-1)! λ^{m-1}`, while the `2 × 2` principal minors of the Toeplitz matrix give
`|w_n| ≤ 1`.
-/

@[expose] public section

open Finset Real intervalIntegral

namespace U1PlaneBootstrap

/-- **The loop equations** `w_m - w_{m-2} + (m-1) λ w_{m-1} = 0`, `w_0 = 1`, for `2 ≤ m ≤ n`
(arXiv:2404.17071, eq. `lpeq2d`, tex line 729). -/
def IsLoopSolution (lam : ℝ) (n : ℕ) (w : ℕ → ℝ) : Prop :=
  w 0 = 1 ∧ ∀ m, m + 2 ≤ n → w (m + 2) - w m + ((m : ℝ) + 1) * lam * w (m + 1) = 0

/-- **Square positivity**: the Toeplitz matrix `[w_{|i-j|}]_{i,j ≤ n}` is positive semidefinite
(arXiv:2404.17071, eq. `sqmatrix2d`, tex line 751). -/
def IsToeplitzPSD (n : ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ c : Fin (n + 1) → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * w ((i : ℕ).dist j)

/-- A feasible point of the two-dimensional bootstrap at cutoff `n`. -/
def IsFeasible (lam : ℝ) (n : ℕ) (w : ℕ → ℝ) : Prop := IsLoopSolution lam n w ∧ IsToeplitzPSD n w

/-! ### The growing solution -/

/-- `e_m = (-1)^{m-1} d_m`, where `d` solves the recursion with `d_0 = 0`, `d_1 = 1`. -/
def growth (lam : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | m + 2 => growth lam m + ((m : ℝ) + 1) * lam * growth lam (m + 1)

theorem growth_nonneg {lam : ℝ} (hlam : 0 ≤ lam) : ∀ m, 0 ≤ growth lam m
  | 0 => le_refl 0
  | 1 => zero_le_one
  | m + 2 => by
    have := growth_nonneg hlam m
    have := growth_nonneg hlam (m + 1)
    simp only [growth]
    positivity

theorem factorial_mul_pow_le_growth {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ m : ℕ, (m.factorial : ℝ) * lam ^ m ≤ growth lam (m + 1)
  | 0 => by simp [growth]
  | m + 1 => by
    have ih := factorial_mul_pow_le_growth hlam m
    have h0 := growth_nonneg hlam m
    simp only [growth, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) * lam)]

/-- Two solutions of the loop equations with `w_0 = v_0 = 1` differ by
`(w_1 - v_1) (-1)^{m-1} e_m`. -/
theorem sub_eq_growth {lam : ℝ} {n : ℕ} {w v : ℕ → ℝ} (hw : IsLoopSolution lam n w)
    (hv : IsLoopSolution lam n v) :
    ∀ m, m ≤ n → w m - v m = (-1) ^ (m + 1) * growth lam m * (w 1 - v 1) := by
  have key : ∀ m, m + 1 ≤ n →
      (w m - v m = (-1) ^ (m + 1) * growth lam m * (w 1 - v 1)) ∧
      (w (m + 1) - v (m + 1) = (-1) ^ (m + 2) * growth lam (m + 1) * (w 1 - v 1)) := by
    intro m
    induction m with
    | zero => intro _; simp [growth, hw.1, hv.1]
    | succ m ih =>
      intro hm
      obtain ⟨h1, h2⟩ := ih (by omega)
      refine ⟨h2, ?_⟩
      have ew := hw.2 m (by omega)
      have ev := hv.2 m (by omega)
      have : w (m + 2) - v (m + 2) =
          (w m - v m) - ((m : ℝ) + 1) * lam * (w (m + 1) - v (m + 1)) := by linarith
      rw [this, h1, h2]
      simp only [growth, pow_succ]
      ring
  intro m hm
  rcases m with _ | m
  · simp [growth, hw.1, hv.1]
  · exact (key m hm).2

/-! ### Positivity gives `|w_m| ≤ 1` -/

theorem abs_le_one {n : ℕ} {w : ℕ → ℝ} (h0 : w 0 = 1) (hT : IsToeplitzPSD n w) {m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n) : |w m| ≤ 1 := by
  have hval : ∀ s : ℝ, 0 ≤ 1 + s ^ 2 + 2 * s * w m := by
    intro s
    set a : Fin (n + 1) := ⟨0, by omega⟩
    set b : Fin (n + 1) := ⟨m, by omega⟩
    have hab : a ≠ b := fun h ↦ by
      have := congrArg Fin.val h; simp [a, b] at this; omega
    let c : Fin (n + 1) → ℝ := fun i ↦ if i = a then 1 else if i = b then s else 0
    have hc_out : ∀ i, i ≠ a → i ≠ b → c i = 0 := fun i ha hb ↦ by simp [c, ha, hb]
    have h := hT c
    have hinner : ∀ i, ∑ j, c i * c j * w ((i : ℕ).dist j) =
        c i * c a * w ((i : ℕ).dist a) + c i * c b * w ((i : ℕ).dist b) := fun i ↦
      Fintype.sum_eq_add a b hab fun j ⟨hja, hjb⟩ ↦ by rw [hc_out j hja hjb]; ring
    simp only [hinner] at h
    rw [Fintype.sum_eq_add a b hab fun i ⟨hia, hib⟩ ↦ by rw [hc_out i hia hib]; ring] at h
    have hca : c a = 1 := by simp [c]
    have hcb : c b = s := by simp [c, hab.symm]
    have hdab : ((a : ℕ).dist b) = m := by simp [a, b, Nat.dist]
    have hdba : ((b : ℕ).dist a) = m := by simp [a, b, Nat.dist]
    rw [hca, hcb, Nat.dist_self, Nat.dist_self, hdab, hdba, h0] at h
    linarith
  rw [abs_le]
  constructor
  · nlinarith [hval 1]
  · nlinarith [hval (-1)]

/-! ### The width of the feasible interval -/

/-- **Any two feasible points are close.** At cutoff `n ≥ 1`,
`|w_1 - v_1| ≤ 2 / ((n-1)! λ^{n-1})`. -/
theorem abs_sub_le {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) {w v : ℕ → ℝ}
    (hw : IsFeasible lam n w) (hv : IsFeasible lam n v) :
    |w 1 - v 1| ≤ 2 / ((n - 1).factorial * lam ^ (n - 1)) := by
  have hd := sub_eq_growth hw.1 hv.1 n le_rfl
  have hwn := abs_le_one hw.1.1 hw.2 hn le_rfl
  have hvn := abs_le_one hv.1.1 hv.2 hn le_rfl
  have hg := factorial_mul_pow_le_growth hlam.le (n - 1)
  rw [Nat.sub_add_cancel hn] at hg
  have hpos : 0 < ((n - 1).factorial : ℝ) * lam ^ (n - 1) := by positivity
  have habs : |w n - v n| = growth lam n * |w 1 - v 1| := by
    rw [hd, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (growth_nonneg hlam.le n)]
  have h2 : growth lam n * |w 1 - v 1| ≤ 2 := by
    rw [← habs]
    calc |w n - v n| ≤ |w n| + |v n| := abs_sub _ _
      _ ≤ 2 := by linarith
  rw [le_div_iff₀ hpos]
  calc |w 1 - v 1| * ((n - 1).factorial * lam ^ (n - 1))
      ≤ |w 1 - v 1| * growth lam n := mul_le_mul_of_nonneg_left hg (abs_nonneg _)
    _ ≤ 2 := by linarith

/-! ### The exact solution -/

/-- The plaquette weight `e^{(2/λ) cos θ}`. -/
noncomputable def rho (lam θ : ℝ) : ℝ := exp (2 / lam * cos θ)

/-- `∫_0^{2π} e^{(2/λ) cos θ} cos (mθ) dθ`, the source's `I_m(2/λ)` (tex line 667). -/
noncomputable def moment (lam : ℝ) (m : ℕ) : ℝ := ∫ θ in (0)..(2 * π), rho lam θ * cos (m * θ)

/-- The exact solution `w*_m = I_m(2/λ)/I_0(2/λ)` (arXiv:2404.17071, eq. `plaquette2D` and tex
line 719). -/
noncomputable def wstar (lam : ℝ) (m : ℕ) : ℝ := moment lam m / moment lam 0

@[fun_prop]
theorem continuous_rho (lam : ℝ) : Continuous (rho lam) := by
  unfold rho; fun_prop

theorem moment_zero_pos (lam : ℝ) : 0 < moment lam 0 := by
  simp only [moment, Nat.cast_zero, zero_mul, cos_zero, mul_one]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_rho lam).intervalIntegrable _ _) (fun θ _ ↦ exp_pos _) (by positivity)

theorem wstar_zero (lam : ℝ) : wstar lam 0 = 1 := div_self (moment_zero_pos lam).ne'

/-- Integration by parts: `k I_k = (2/λ) ∫ e^{(2/λ) cos θ} sin θ sin (kθ) dθ`. -/
theorem nat_mul_moment (lam : ℝ) (k : ℕ) :
    (k : ℝ) * moment lam k =
      2 / lam * ∫ θ in (0)..(2 * π), rho lam θ * (sin θ * sin (k * θ)) := by
  have hu : ∀ θ ∈ Set.uIcc 0 (2 * π), HasDerivAt (rho lam)
      (rho lam θ * (2 / lam * -sin θ)) θ := fun θ _ ↦ by
    change HasDerivAt (fun θ ↦ exp (2 / lam * cos θ)) _ θ
    convert ((hasDerivAt_cos θ).const_mul (2 / lam)).exp using 1
    simp only [rho]
  have hv : ∀ θ ∈ Set.uIcc 0 (2 * π), HasDerivAt (fun θ ↦ sin (k * θ))
      (cos (k * θ) * k) θ := fun θ _ ↦ by
    have := ((hasDerivAt_id θ).const_mul (k : ℝ)).sin
    simp only [id, mul_one] at this
    exact this
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    ((by fun_prop : Continuous fun θ ↦ rho lam θ * (2 / lam * -sin θ)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ ↦ cos ((k : ℝ) * θ) * k).intervalIntegrable _ _)
  have hsin : sin (k * (2 * π)) = 0 := by
    rw [show (k : ℝ) * (2 * π) = ((2 * k : ℕ) : ℝ) * π by push_cast; ring]
    exact sin_nat_mul_pi _
  simp only [mul_zero, sin_zero, hsin] at hparts
  rw [moment, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  have e1 : (∫ θ in (0)..(2 * π), (k : ℝ) * (rho lam θ * cos (k * θ))) =
      ∫ θ in (0)..(2 * π), rho lam θ * (cos (k * θ) * k) := by
    congr 1; funext θ; ring
  have e2 : (∫ θ in (0)..(2 * π), 2 / lam * (rho lam θ * (sin θ * sin (k * θ)))) =
      -∫ θ in (0)..(2 * π), rho lam θ * (2 / lam * -sin θ) * sin (k * θ) := by
    rw [← intervalIntegral.integral_neg]
    congr 1; funext θ; ring
  rw [e1, e2, hparts]
  ring

theorem moment_sub_moment {lam : ℝ} (hlam : lam ≠ 0) (m : ℕ) :
    moment lam m - moment lam (m + 2) = ((m : ℝ) + 1) * lam * moment lam (m + 1) := by
  have h := nat_mul_moment lam (m + 1)
  have htrig : ∀ θ, cos (m * θ) - cos (((m + 2 : ℕ) : ℝ) * θ) =
      2 * (sin θ * sin (((m + 1 : ℕ) : ℝ) * θ)) := fun θ ↦ by
    have h1 : (m : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    have h2 : ((m + 2 : ℕ) : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    rw [h1, h2, cos_sub, cos_add]; ring
  have hsub : moment lam m - moment lam (m + 2) =
      2 * ∫ θ in (0)..(2 * π), rho lam θ * (sin θ * sin (((m + 1 : ℕ) : ℝ) * θ)) := by
    rw [moment, moment, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun θ ↦ rho lam θ * cos ((m : ℝ) * θ)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ ↦ rho lam θ * cos (((m + 2 : ℕ) : ℝ) * θ)).intervalIntegrable
        _ _), ← intervalIntegral.integral_const_mul]
    congr 1; funext θ
    rw [← mul_sub, htrig]; ring
  rw [hsub]
  push_cast at h ⊢
  field_simp at h ⊢
  linarith

theorem isLoopSolution_wstar {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) :
    IsLoopSolution lam n (wstar lam) := by
  refine ⟨wstar_zero lam, fun m _ ↦ ?_⟩
  have h := moment_sub_moment hlam m
  have hZ := (moment_zero_pos lam).ne'
  simp only [wstar]
  field_simp
  linarith

theorem cos_dist_mul (i j : ℕ) (θ : ℝ) :
    cos (((i.dist j : ℕ) : ℝ) * θ) = cos (i * θ) * cos (j * θ) + sin (i * θ) * sin (j * θ) := by
  rw [← cos_sub, ← sub_mul]
  rcases le_total i j with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, ← cos_neg]; congr 1; ring
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]

theorem isToeplitzPSD_wstar (lam : ℝ) (n : ℕ) : IsToeplitzPSD n (wstar lam) := by
  intro c
  have hZ := moment_zero_pos lam
  have hint : ∀ i j : Fin (n + 1),
      IntervalIntegrable (fun θ ↦ c i * c j * (rho lam θ * cos (((i : ℕ).dist j : ℕ) * θ)))
        MeasureTheory.volume 0 (2 * π) := fun i j ↦
    (by fun_prop : Continuous fun θ ↦ c i * c j *
      (rho lam θ * cos ((((i : ℕ).dist j : ℕ) : ℝ) * θ))).intervalIntegrable _ _
  have hsum : ∑ i, ∑ j, c i * c j * wstar lam ((i : ℕ).dist j) =
      (∫ θ in (0)..(2 * π), rho lam θ * ((∑ i, c i * cos ((i : ℕ) * θ)) ^ 2 +
        (∑ i, c i * sin ((i : ℕ) * θ)) ^ 2)) / moment lam 0 := by
    have hq : ∀ θ, rho lam θ * ((∑ i, c i * cos ((i : ℕ) * θ)) ^ 2 +
        (∑ i, c i * sin ((i : ℕ) * θ)) ^ 2) =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          c i * c j * (rho lam θ * cos ((((i : ℕ).dist j : ℕ) : ℝ) * θ)) := fun θ ↦ by
      rw [sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [cos_dist_mul]; ring
    simp only [hq]
    rw [intervalIntegral.integral_finsetSum (f := fun i θ ↦ ∑ j : Fin (n + 1),
      c i * c j * (rho lam θ * cos ((((i : ℕ).dist j : ℕ) : ℝ) * θ))) fun i _ ↦
      (by fun_prop : Continuous fun θ ↦ ∑ j : Fin (n + 1),
        c i * c j * (rho lam θ * cos ((((i : ℕ).dist j : ℕ) : ℝ) * θ))).intervalIntegrable _ _,
      sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum (f := fun j θ ↦
      c i * c j * (rho lam θ * cos ((((i : ℕ).dist j : ℕ) : ℝ) * θ))) fun j _ ↦ hint i j, sum_div]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, wstar, moment, mul_div_assoc]
  rw [hsum]
  refine div_nonneg (intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦ ?_) hZ.le
  exact mul_nonneg (exp_pos _).le (by positivity)

/-- **The exact solution is feasible at every cutoff.** -/
theorem isFeasible_wstar {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) : IsFeasible lam n (wstar lam) :=
  ⟨isLoopSolution_wstar hlam n, isToeplitzPSD_wstar lam n⟩

/-- **For fixed `λ`, the bootstrap bounds converge superexponentially.** Every feasible point at
cutoff `n ≥ 1` has `|w_1 - w*_1| ≤ 2 / ((n-1)! λ^{n-1})`; the feasible interval for `w_1`
contains `w*_1` and has width at most `4 / ((n-1)! λ^{n-1})`. -/
theorem abs_sub_wstar_le {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) {w : ℕ → ℝ}
    (hw : IsFeasible lam n w) :
    |w 1 - wstar lam 1| ≤ 2 / ((n - 1).factorial * lam ^ (n - 1)) :=
  abs_sub_le hlam hn hw (isFeasible_wstar hlam.ne' n)

end U1PlaneBootstrap
