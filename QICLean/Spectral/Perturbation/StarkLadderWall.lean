/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Perturbation.Continuant
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push

/-!
# The Wannier–Stark ladder with a hard wall: the level shift near `j`

Bounds on continuants whose entries grow like `k + 1`, used for the ladder
`2h n ψ_n + 2g cos K (ψ_{n-1} + ψ_{n+1}) = E ψ_n`, `ψ_0 = 0`
(arXiv:1911.07877, supplement, eq. `eq:single_string`, line 542).
-/

@[expose] public section

open Continuant

namespace StarkLadder

variable {s : ℝ}

/-- Entries admissible from `i`: `a k ≥ i + k - 1/4`. -/
def Adm (i : ℝ) (a : ℕ → ℝ) : Prop := ∀ k : ℕ, i + k - 1 / 4 ≤ a k

theorem Adm.sh {i : ℝ} {a : ℕ → ℝ} (h : Adm i a) : Adm (i + 1) (sh a 1) := by
  intro k; have := h (k + 1); simp only [sh_apply]; push_cast at this; linarith

/-- The ratio `R a n = C (sh a 1) n / C a (n+1)`, the corner entry of the resolvent. -/
noncomputable def R (s : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ := C s (sh a 1) n / C s a (n + 1)

/-- **Positivity and the ratio bound.** For `0 ≤ s ≤ 1/16` and entries admissible from
`i ≥ 1`, every continuant is positive and `0 < R a n ≤ 1/(i - 1/2)`. -/
theorem pos_and_R_le (hs0 : 0 ≤ s) (hs : s ≤ 1 / 16) : ∀ (n : ℕ) (i : ℝ) (a : ℕ → ℝ),
    1 ≤ i → Adm i a → 0 < C s a (n + 1) ∧ 0 < C s (sh a 1) n ∧
      0 < R s a n ∧ R s a n ≤ 1 / (i - 1 / 2)
  | 0, i, a, hi, ha => by
    have h0 := ha 0
    simp only [Nat.cast_zero, add_zero] at h0
    refine ⟨show 0 < a 0 by linarith, by simp, ?_, ?_⟩
    · change 0 < 1 / a 0; exact div_pos one_pos (by linarith)
    · change 1 / a 0 ≤ _
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
  | n + 1, i, a, hi, ha => by
    obtain ⟨hC1, -, hR1, hR2⟩ := pos_and_R_le hs0 hs n (i + 1) (sh a 1) (by linarith) ha.sh
    have h0 := ha 0
    simp only [Nat.cast_zero, add_zero] at h0
    have hden : i - 1 / 2 ≤ a 0 - s * R s (sh a 1) n := by
      have : s * R s (sh a 1) n ≤ 1 / 16 * (1 / (i + 1 - 1 / 2)) :=
        mul_le_mul hs hR2 hR1.le (by norm_num)
      have : 1 / 16 * (1 / (i + 1 - 1 / 2)) ≤ 1 / 16 := by
        rw [mul_le_iff_le_one_right (by norm_num)]
        rw [div_le_one (by linarith)]; linarith
      linarith
    have hCeq : C s a (n + 1 + 1) = C s (sh a 1) (n + 1) * (a 0 - s * R s (sh a 1) n) := by
      rw [C_succ_succ, R, sh_sh, show (1 : ℕ) + 1 = 2 from rfl]
      field_simp
    have hpos : 0 < a 0 - s * R s (sh a 1) n := by linarith
    have hC : 0 < C s a (n + 1 + 1) := by rw [hCeq]; positivity
    refine ⟨hC, hC1, ?_, ?_⟩
    · exact div_pos hC1 hC
    · rw [R, hCeq, div_mul_eq_div_div, div_self hC1.ne']
      exact one_div_le_one_div_of_le (by linarith) hden

/-- The recursion `R a (n+1) = 1 / (a_0 - s R (sh a 1) n)`. -/
theorem R_succ (a : ℕ → ℝ) (n : ℕ) (hC : C s (sh a 1) (n + 1) ≠ 0) :
    R s a (n + 1) = 1 / (a 0 - s * R s (sh a 1) n) := by
  rw [R, C_succ_succ, R, sh_sh, show (1 : ℕ) + 1 = 2 from rfl]
  have : a 0 * C s (sh a 1) (n + 1) - s * C s (sh a 2) n =
      C s (sh a 1) (n + 1) * (a 0 - s * (C s (sh a 2) n / C s (sh a 1) (n + 1))) := by
    field_simp
  rw [this]
  field_simp

theorem den_ge (hs0 : 0 ≤ s) (hs : s ≤ 1 / 16) {n : ℕ} {i : ℝ} {a : ℕ → ℝ} (hi : 1 ≤ i)
    (ha : Adm i a) : i - 1 / 2 ≤ a 0 - s * R s (sh a 1) n := by
  obtain ⟨-, -, hR1, hR2⟩ := pos_and_R_le hs0 hs n (i + 1) (sh a 1) (by linarith) ha.sh
  have h0 := ha 0
  simp only [Nat.cast_zero, add_zero] at h0
  have : s * R s (sh a 1) n ≤ 1 / 16 * (1 / (i + 1 - 1 / 2)) :=
    mul_le_mul hs hR2 hR1.le (by norm_num)
  have : 1 / 16 * (1 / (i + 1 - 1 / 2)) ≤ 1 / 16 := by
    rw [mul_le_iff_le_one_right (by norm_num), div_le_one (by linarith)]; linarith
  linarith

theorem R_succ' (hs0 : 0 ≤ s) (hs : s ≤ 1 / 16) {n : ℕ} {i : ℝ} {a : ℕ → ℝ} (hi : 1 ≤ i)
    (ha : Adm i a) : R s a (n + 1) = 1 / (a 0 - s * R s (sh a 1) n) :=
  R_succ a n (pos_and_R_le hs0 hs n (i + 1) (sh a 1) (by linarith) ha.sh).1.ne'

/-- **Monotonicity**: the ratio decreases when the entries increase. -/
theorem R_antitone (hs0 : 0 ≤ s) (hs : s ≤ 1 / 16) : ∀ (n : ℕ) (i : ℝ) (a b : ℕ → ℝ),
    1 ≤ i → Adm i a → Adm i b → (∀ k, a k ≤ b k) → R s b n ≤ R s a n
  | 0, i, a, b, hi, ha, hb, hab => by
    have h0 := ha 0
    simp only [Nat.cast_zero, add_zero] at h0
    change 1 / b 0 ≤ 1 / a 0
    exact one_div_le_one_div_of_le (by linarith) (hab 0)
  | n + 1, i, a, b, hi, ha, hb, hab => by
    have ih := R_antitone hs0 hs n (i + 1) (sh a 1) (sh b 1) (by linarith) ha.sh hb.sh
      fun k ↦ hab (k + 1)
    rw [R_succ' hs0 hs hi ha, R_succ' hs0 hs hi hb]
    have hda := den_ge hs0 hs (n := n) hi ha
    exact one_div_le_one_div_of_le (by linarith)
      (by nlinarith [hab 0, mul_le_mul_of_nonneg_left ih hs0])

theorem Adm.add {i : ℝ} {a : ℕ → ℝ} (ha : Adm i a) {ε : ℝ} (hε : 0 ≤ ε) :
    Adm i fun k ↦ a k + ε := fun k ↦ by have := ha k; linarith

/-- **Lipschitz bound**: raising every entry by `ε ≥ 0` lowers the ratio by at most
`2ε/(i - 1/2)²`. -/
theorem R_sub_le (hs0 : 0 ≤ s) (hs : s ≤ 1 / 16) : ∀ (n : ℕ) (i : ℝ) (a : ℕ → ℝ) (ε : ℝ),
    1 ≤ i → 0 ≤ ε → Adm i a →
      R s a n - R s (fun k ↦ a k + ε) n ≤ 2 * ε / (i - 1 / 2) ^ 2
  | 0, i, a, ε, hi, hε, ha => by
    have h0 := ha 0
    simp only [Nat.cast_zero, add_zero] at h0
    change 1 / a 0 - 1 / (a 0 + ε) ≤ _
    have ha0 : 0 < a 0 := by linarith
    have hb0 : 0 < a 0 + ε := by linarith
    have hp : 0 < (i - 1 / 2) ^ 2 := by nlinarith
    have hprod : (i - 1 / 2) ^ 2 ≤ a 0 * (a 0 + ε) := by nlinarith
    have : 1 / a 0 - 1 / (a 0 + ε) = ε / (a 0 * (a 0 + ε)) := by field_simp; ring
    rw [this]
    calc ε / (a 0 * (a 0 + ε)) ≤ ε / (i - 1 / 2) ^ 2 :=
          div_le_div_of_nonneg_left hε hp hprod
      _ ≤ 2 * ε / (i - 1 / 2) ^ 2 := by gcongr; linarith
  | n + 1, i, a, ε, hi, hε, ha => by
    have hb := ha.add hε
    have ih := R_sub_le hs0 hs n (i + 1) (sh a 1) ε (by linarith) hε ha.sh
    rw [R_succ' hs0 hs hi ha, R_succ' hs0 hs hi hb]
    have hda := den_ge hs0 hs (n := n) hi ha
    have hdb := den_ge hs0 hs (n := n) hi hb
    have hRb : R s (sh (fun k ↦ a k + ε) 1) n = R s (fun k ↦ sh a 1 k + ε) n := rfl
    rw [hRb] at hdb ⊢
    set Ra := R s (sh a 1) n
    set Rb := R s (fun k ↦ sh a 1 k + ε) n
    have hsmall : s * (2 * ε / (i + 1 - 1 / 2) ^ 2) ≤ ε := by
      have h2 : 2 / (i + 1 - 1 / 2) ^ 2 ≤ 1 := by
        rw [div_le_one (by nlinarith)]; nlinarith
      calc s * (2 * ε / (i + 1 - 1 / 2) ^ 2) = s * ε * (2 / (i + 1 - 1 / 2) ^ 2) := by ring
        _ ≤ s * ε * 1 := by gcongr
        _ ≤ ε := by nlinarith
    have hdd : (a 0 + ε - s * Rb) - (a 0 - s * Ra) ≤ 2 * ε := by
      have := mul_le_mul_of_nonneg_left ih hs0
      nlinarith
    have hp : 0 < (i - 1 / 2) ^ 2 := by nlinarith
    have hda0 : 0 < a 0 - s * Ra := by linarith
    have hdb0 : 0 < a 0 + ε - s * Rb := by linarith
    have hprod : (i - 1 / 2) ^ 2 ≤ (a 0 - s * Ra) * (a 0 + ε - s * Rb) := by nlinarith
    have : 1 / (a 0 - s * Ra) - 1 / (a 0 + ε - s * Rb) =
        ((a 0 + ε - s * Rb) - (a 0 - s * Ra)) / ((a 0 - s * Ra) * (a 0 + ε - s * Rb)) := by
      field_simp
    rw [this]
    calc ((a 0 + ε - s * Rb) - (a 0 - s * Ra)) / ((a 0 - s * Ra) * (a 0 + ε - s * Rb))
        ≤ 2 * ε / ((a 0 - s * Ra) * (a 0 + ε - s * Rb)) := by gcongr
      _ ≤ 2 * ε / (i - 1 / 2) ^ 2 := div_le_div_of_nonneg_left (by linarith) hp hprod

/-- The entries `k + 1` of the ladder at the level, `a k = k + 1`. -/
def nat1 : ℕ → ℝ := fun k ↦ (k : ℝ) + 1

theorem adm_nat1_sh (j : ℕ) : Adm ((j : ℝ) + 1) (sh nat1 j) := fun k ↦ by
  simp only [sh_apply, nat1]; push_cast; linarith

theorem factorial_step {s x F c0 c1 : ℝ} (hs0 : 0 ≤ s) (hx : 1 ≤ x) (hF : 0 < F)
    (hc0 : c0 ≤ F) (hc1 : (x + 1) * F * (1 - 2 * s + 2 * s / (x + 2)) ≤ c1) :
    (x + 2) * (x + 1) * F * (1 - 2 * s + 2 * s / (x + 3)) ≤ (x + 2) * c1 - s * c0 := by
  have key : (x + 2) * ((x + 1) * F * (1 - 2 * s + 2 * s / (x + 2))) - s * F -
      (x + 2) * (x + 1) * F * (1 - 2 * s + 2 * s / (x + 3)) = s * F * (x - 1) / (x + 3) := by
    field_simp; ring
  have hk : 0 ≤ s * F * (x - 1) / (x + 3) := by
    apply div_nonneg _ (by linarith); exact mul_nonneg (mul_nonneg hs0 hF.le) (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hc1 (by linarith : (0 : ℝ) ≤ x + 2)
  have h2 := mul_le_mul_of_nonneg_left hc0 hs0
  linarith

/-- **Factorial bounds**: `m! (1 - 2s + 2s/(m+1)) ≤ C nat1 m ≤ m!`. -/
theorem C_nat1_bounds (hs0 : 0 ≤ s) (hs : s ≤ 1 / 16) : ∀ m : ℕ,
    C s nat1 m ≤ m.factorial ∧ (m.factorial : ℝ) * (1 - 2 * s + 2 * s / (m + 1)) ≤ C s nat1 m
  | 0 => by simp
  | 1 => by simp [nat1]; nlinarith
  | 2 => by
    rw [show (2 : ℕ) = 0 + 2 from rfl, C_succ_succ_back]
    simp [nat1, Nat.factorial]
    constructor <;> nlinarith
  | m + 3 => by
    obtain ⟨u1, l1⟩ := C_nat1_bounds hs0 hs (m + 2)
    obtain ⟨u0, l0⟩ := C_nat1_bounds hs0 hs (m + 1)
    have hf0 : (0 : ℝ) < (m + 1).factorial := by exact_mod_cast Nat.factorial_pos _
    have hC0 : 0 ≤ C s nat1 (m + 1) := by
      refine le_trans ?_ l0
      apply mul_nonneg hf0.le
      have : 2 * s / ((m + 1 : ℕ) + 1 : ℝ) ≥ 0 := by positivity
      linarith
    rw [show m + 3 = (m + 1) + 2 from rfl, C_succ_succ_back]
    have e1 : nat1 (m + 1 + 1) = ((m + 1 : ℕ) : ℝ) + 2 := by simp [nat1]; ring
    rw [e1]
    have hfs : ((m + 1 + 2).factorial : ℝ) =
        (((m + 1 : ℕ) : ℝ) + 2) * (((m + 1 : ℕ) : ℝ) + 1) * (m + 1).factorial := by
      rw [show m + 1 + 2 = (m + 1 + 1) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfs1 : ((m + 2).factorial : ℝ) = (((m + 1 : ℕ) : ℝ) + 1) * (m + 1).factorial := by
      rw [show m + 2 = (m + 1) + 1 from rfl, Nat.factorial_succ]; push_cast; ring
    rw [hfs1] at u1 l1
    rw [hfs]
    have hx : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    constructor
    · nlinarith
    · have hcast : ((m + 1 + 2 : ℕ) : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) + 3 := by push_cast; ring
      have hcast2 : ((m + 2 : ℕ) : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      rw [hcast2] at l1
      exact factorial_step hs0 hx hf0 u0 l1

/-- The continuant of shifted entries is continuous in the shift. -/
theorem continuous_C (c : ℝ) : ∀ (n : ℕ) (f : ℕ → ℝ),
    Continuous fun ε : ℝ ↦ C s (fun k ↦ f k + c * ε) n
  | 0, _ => continuous_const
  | 1, f => by simp only [C_one]; fun_prop
  | n + 2, f => by
    have h1 := continuous_C c (n + 1) (sh f 1)
    have h2 := continuous_C c n (sh f 2)
    simp only [C_succ_succ]
    exact ((continuous_const.add (continuous_const.mul continuous_id)).mul h1).sub
      (continuous_const.mul h2)

/-! ### The level near `j = m + 1` -/

/-- The left block reversed, `k + 1 - ε`. -/
def xrev (ε : ℝ) : ℕ → ℝ := fun k ↦ (k : ℝ) + 1 - ε

/-- The right block with the sign removed, `k + 1 + ε`. -/
def ypos (ε : ℝ) : ℕ → ℝ := fun k ↦ (k : ℝ) + 1 + ε

/-- The entries `λ - (k + 1)` of `λ - T` at `λ = m + 1 - ε`. -/
def lad (m : ℕ) (ε : ℝ) : ℕ → ℝ := fun k ↦ ((m : ℝ) + 1 - ε) - ((k : ℝ) + 1)

/-- The left resolvent entry, `0` when the left block is empty. -/
noncomputable def leftR (s ε : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => R s (xrev ε) m

/-- The Schur complement at the entry `m`, divided by the two outer blocks. -/
noncomputable def gfun (s : ℝ) (m n : ℕ) (ε : ℝ) : ℝ :=
  -ε - s * leftR s ε m + s * R s (ypos ε) n

theorem xrev_zero : xrev 0 = nat1 := funext fun k ↦ by simp [xrev, nat1]
theorem ypos_zero : ypos 0 = nat1 := funext fun k ↦ by simp [ypos, nat1]

theorem adm_xrev {ε : ℝ} (hε : ε ≤ 1 / 4) : Adm 1 (xrev ε) := fun k ↦ by
  simp only [xrev]; linarith

theorem adm_ypos {ε : ℝ} (hε : 0 ≤ ε) : Adm 1 (ypos ε) := fun k ↦ by
  simp only [ypos]; linarith

theorem adm_nat1 : Adm 1 nat1 := fun k ↦ by simp only [nat1]; linarith

/-- **The determinant through the Schur complement at the entry `m`.** -/
theorem C_lad_eq (hs0 : 0 ≤ s) (hs : s ≤ 1 / 16) (m n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) :
    C s (lad m ε) (m + 1 + (n + 1)) =
      C s (xrev ε) m * ((-1) ^ (n + 1) * C s (ypos ε) (n + 1)) * gfun s m n ε := by
  rw [C_split]
  have h_am : lad m ε m = -ε := by simp only [lad]; ring
  have h_left : C s (lad m ε) m = C s (xrev ε) m := by
    rw [← C_reverse m (lad m ε)]
    refine C_congr fun k hk ↦ ?_
    simp only [lad, xrev]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have h_P : P (s := s) (lad m ε) m = leftR s ε m * C s (xrev ε) m := by
    cases m with
    | zero => simp [P, leftR]
    | succ m =>
      have hpos := (pos_and_R_le hs0 hs m 1 (xrev ε) le_rfl (adm_xrev hε)).1
      simp only [P, leftR, R]
      rw [div_mul_cancel₀ _ hpos.ne', ← C_reverse m (lad (m + 1) ε)]
      refine C_congr fun k hk ↦ ?_
      simp only [lad, xrev, sh_apply]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hsh : sh (lad m ε) (m + 1) = fun k ↦ -ypos ε k := funext fun k ↦ by
    simp only [sh_apply, lad, ypos]; push_cast; ring
  have h_right : C s (sh (lad m ε) (m + 1)) (n + 1) = (-1) ^ (n + 1) * C s (ypos ε) (n + 1) := by
    rw [hsh, C_neg]
  have h_Q : Q (s := s) (sh (lad m ε) (m + 1)) (n + 1) =
      (-1) ^ n * (R s (ypos ε) n * C s (ypos ε) (n + 1)) := by
    have hpos := (pos_and_R_le hs0 hs n 1 (ypos ε) le_rfl (adm_ypos hε0)).1
    simp only [Q, R]
    rw [div_mul_cancel₀ _ hpos.ne', hsh]
    have : sh (fun k ↦ -ypos ε k) 1 = fun k ↦ -(sh (ypos ε) 1 k) := rfl
    rw [this, C_neg]
  rw [h_am, h_left, h_P, h_right, h_Q, gfun]
  ring

/-- **The Schur complement at `ε = 0`**, by the Cassini identity. -/
theorem gfun_zero (hs0 : 0 ≤ s) (hs : s ≤ 1 / 16) (m p : ℕ) :
    gfun s m (m + p) 0 =
      s ^ (m + 1) * C s (sh nat1 (m + 1)) p / (C s nat1 (m + 1 + p) * C s nat1 m) := by
  have hA : 0 < C s nat1 (m + 1 + p) := by
    have := (pos_and_R_le hs0 hs (m + p) 1 nat1 le_rfl adm_nat1).1
    rwa [show m + p + 1 = m + 1 + p by omega] at this
  rw [gfun, ypos_zero, neg_zero, zero_sub]
  cases m with
  | zero =>
    simp only [leftR, mul_zero, neg_zero, zero_add, R, C_zero, mul_one, pow_one]
    rw [show 1 + p = p + 1 by omega]; ring
  | succ m =>
    have hB : 0 < C s nat1 (m + 1) := (pos_and_R_le hs0 hs m 1 nat1 le_rfl adm_nat1).1
    have key := cassini (s := s) (m + 1) nat1 p (by omega)
    simp only [leftR, xrev_zero, R, show m + 1 - 1 = m by omega] at key ⊢
    rw [show m + 1 + p + 1 = m + 1 + 1 + p by omega]
    field_simp
    linear_combination s * key

/-- The continuant split at a block boundary. -/
theorem C_split' (a : ℕ → ℝ) (m n : ℕ) :
    C s a (m + 1 + n) = C s a (m + 1) * C s (sh a (m + 1)) n -
      s * C s a m * Q (s := s) (sh a (m + 1)) n := by
  rw [C_split, C_succ]; ring

/-- The tail continuant is at most `2/3` of the continuant from the entry `m + 2` on. -/
theorem Q_nat1_le (hs0 : 0 ≤ s) (hs : s ≤ 1 / 16) (m : ℕ) : ∀ p : ℕ,
    0 < C s (sh nat1 (m + 1)) p ∧ 0 ≤ Q (s := s) (sh nat1 (m + 1)) p ∧
      Q (s := s) (sh nat1 (m + 1)) p ≤ 2 / 3 * C s (sh nat1 (m + 1)) p
  | 0 => by norm_num [Q]
  | p + 1 => by
    have ha := adm_nat1_sh (m + 1)
    have hi : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    obtain ⟨hC, -, hR, hRle⟩ := pos_and_R_le hs0 hs p _ _ hi ha
    have hQ : Q (s := s) (sh nat1 (m + 1)) (p + 1) =
        R s (sh nat1 (m + 1)) p * C s (sh nat1 (m + 1)) (p + 1) := by
      simp only [Q, R]; rw [div_mul_cancel₀ _ hC.ne']
    rw [hQ]
    refine ⟨hC, by positivity, ?_⟩
    have : 1 / (((m + 1 : ℕ) : ℝ) + 1 - 1 / 2) ≤ 2 / 3 := by
      rw [div_le_iff₀ (by push_cast; linarith)]; push_cast; linarith
    exact mul_le_mul_of_nonneg_right (hRle.trans this) hC.le

/-- The main term `M = s^(m+1) / ((m+1)! m!)`. -/
noncomputable def mainTerm (s : ℝ) (m : ℕ) : ℝ := s ^ (m + 1) / ((m + 1).factorial * m.factorial)

/-- **Bounds on the Schur complement at `ε = 0`**: `M ≤ g(0) ≤ (1 + 16 s) M`. -/
theorem mainTerm_le_gfun_zero (hs0 : 0 ≤ s) (hs : s ≤ 1 / 16) (m p : ℕ) :
    mainTerm s m ≤ gfun s m (m + p) 0 ∧ gfun s m (m + p) 0 ≤ (1 + 16 * s) * mainTerm s m := by
  rw [gfun_zero hs0 hs, mainTerm]
  obtain ⟨hC', hQ0, hQ⟩ := Q_nat1_le hs0 hs m p
  obtain ⟨uA, lA⟩ := C_nat1_bounds hs0 hs m
  obtain ⟨uB, lB⟩ := C_nat1_bounds hs0 hs (m + 1)
  have hsplit := C_split' (s := s) nat1 m p
  set A := C s nat1 m
  set B := C s nat1 (m + 1)
  set C' := C s (sh nat1 (m + 1)) p
  set Q' := Q (s := s) (sh nat1 (m + 1)) p
  set F : ℝ := (m.factorial : ℝ)
  have hF : 0 < F := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hG : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * F := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hG] at uB lB ⊢
  push_cast at lB lA
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have lA' : F * (1 - 2 * s) ≤ A := le_trans (by
    apply mul_le_mul_of_nonneg_left _ hF.le
    have : 0 ≤ 2 * s / ((m : ℝ) + 1) := by positivity
    linarith) lA
  have lB' : ((m : ℝ) + 1) * F * (1 - 2 * s) ≤ B := le_trans (by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : 0 ≤ 2 * s / ((m : ℝ) + 1 + 1) := by positivity
    linarith) lB
  have hA0 : 0 < A := by nlinarith
  have hCn : 0 < C s nat1 (m + 1 + p) := by
    have := (pos_and_R_le hs0 hs (m + p) 1 nat1 le_rfl adm_nat1).1
    rwa [show m + p + 1 = m + 1 + p by omega] at this
  have hsp : 0 ≤ s ^ (m + 1) := by positivity
  constructor
  · -- `C nat1 (m+1+p) * A ≤ (m+1)! m! C'`
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : C s nat1 (m + 1 + p) ≤ ((m : ℝ) + 1) * F * C' := by
      rw [hsplit]; nlinarith [mul_nonneg (mul_nonneg hs0 hA0.le) hQ0]
    have h2 : C s nat1 (m + 1 + p) * A ≤ ((m : ℝ) + 1) * F * C' * F :=
      mul_le_mul h1 uA hA0.le (by positivity)
    calc s ^ (m + 1) * (C s nat1 (m + 1 + p) * A) ≤ s ^ (m + 1) * (((m : ℝ) + 1) * F * C' * F) :=
          mul_le_mul_of_nonneg_left h2 hsp
      _ = s ^ (m + 1) * C' * (((m : ℝ) + 1) * F * F) := by ring
  · -- `C nat1 (m+1+p) * A ≥ (m+1)! m! C' / (1 + 16 s)`
    have hB1 : ((m : ℝ) + 1) * F * (1 - 8 * s / 3) ≤ B - 2 * s / 3 * A := by
      have : A ≤ ((m : ℝ) + 1) * F := by nlinarith
      nlinarith
    have h1 : (B - 2 * s / 3 * A) * C' ≤ C s nat1 (m + 1 + p) := by
      rw [hsplit]; nlinarith [mul_le_mul_of_nonneg_left hQ (mul_nonneg hs0 hA0.le)]
    have hpoly : 1 ≤ (1 - 8 * s / 3) * (1 - 2 * s) * (1 + 16 * s) := by
      have : 0 ≤ s * (34 - 208 * s) := mul_nonneg hs0 (by linarith)
      nlinarith [pow_nonneg hs0 3]
    have h2 : ((m : ℝ) + 1) * F * F * C' ≤
        C s nat1 (m + 1 + p) * A * (1 + 16 * s) := by
      have e1 : ((m : ℝ) + 1) * F * (1 - 8 * s / 3) * C' ≤ C s nat1 (m + 1 + p) :=
        le_trans (mul_le_mul_of_nonneg_right hB1 hC'.le) h1
      have e2 := mul_le_mul e1 lA' (by nlinarith) hCn.le
      have hpos : 0 ≤ ((m : ℝ) + 1) * F * F * C' := by positivity
      nlinarith
    rw [div_le_iff₀ (by positivity),
      show (1 + 16 * s) * (s ^ (m + 1) / (((m : ℝ) + 1) * F * F)) * (C s nat1 (m + 1 + p) * A) =
        s ^ (m + 1) * (C s nat1 (m + 1 + p) * A * (1 + 16 * s)) / (((m : ℝ) + 1) * F * F) by
        ring,
      le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hsp]

/-- Every continuant with entries admissible from `1` is positive. -/
theorem C_pos (hs0 : 0 ≤ s) (hs : s ≤ 1 / 16) {a : ℕ → ℝ} (ha : Adm 1 a) : ∀ k, 0 < C s a k
  | 0 => by simp
  | k + 1 => (pos_and_R_le hs0 hs k 1 a le_rfl ha).1

/-- **Two-sided bounds on the Schur complement**:
`g(0) - (1 + 16 s) ε ≤ g(ε) ≤ g(0) - ε` for `0 ≤ ε ≤ 1/4`. -/
theorem gfun_bounds (hs0 : 0 ≤ s) (hs : s ≤ 1 / 16) (m n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 4) :
    gfun s m n 0 - (1 + 16 * s) * ε ≤ gfun s m n ε ∧ gfun s m n ε ≤ gfun s m n 0 - ε := by
  have hL : leftR s 0 m ≤ leftR s ε m ∧ leftR s ε m - leftR s 0 m ≤ 8 * ε := by
    cases m with
    | zero => simp only [leftR]; constructor <;> linarith
    | succ m =>
      simp only [leftR]
      refine ⟨R_antitone hs0 hs m 1 _ _ le_rfl (adm_xrev hε) (adm_xrev (by norm_num))
        fun k ↦ by simp only [xrev]; linarith, ?_⟩
      have h := R_sub_le hs0 hs m 1 (xrev ε) ε le_rfl hε0 (adm_xrev hε)
      have e : (fun k ↦ xrev ε k + ε) = xrev 0 := funext fun k ↦ by simp only [xrev]; ring
      rw [e] at h; norm_num at h; linarith
  have hR1 : R s (ypos ε) n ≤ R s (ypos 0) n :=
    R_antitone hs0 hs n 1 _ _ le_rfl (adm_ypos le_rfl) (adm_ypos hε0)
      fun k ↦ by simp only [ypos]; linarith
  have hR2 : R s (ypos 0) n - R s (ypos ε) n ≤ 8 * ε := by
    have h := R_sub_le hs0 hs n 1 (ypos 0) ε le_rfl hε0 (adm_ypos le_rfl)
    have e : (fun k ↦ ypos 0 k + ε) = ypos ε := funext fun k ↦ by simp only [ypos]; ring
    rw [e] at h; norm_num at h; linarith
  simp only [gfun]
  have a1 := mul_le_mul_of_nonneg_left hL.1 hs0
  have a2 := mul_le_mul_of_nonneg_left hL.2 hs0
  have a3 := mul_le_mul_of_nonneg_left hR1 hs0
  have a4 := mul_le_mul_of_nonneg_left hR2 hs0
  constructor <;> nlinarith

theorem continuous_C_lad (m N : ℕ) : Continuous fun ε ↦ C s (lad m ε) N := by
  have h := continuous_C (s := s) (-1) N fun k ↦ (m : ℝ) - k
  convert h using 3 with ε
  funext k; simp only [lad]; ring

theorem mainTerm_nonneg (hs0 : 0 ≤ s) (m : ℕ) : 0 ≤ mainTerm s m := by
  unfold mainTerm; positivity

theorem mainTerm_le (hs0 : 0 ≤ s) (hs : s ≤ 1 / 16) (m : ℕ) : mainTerm s m ≤ s := by
  unfold mainTerm
  have h1 : (1 : ℝ) ≤ (m + 1).factorial * m.factorial :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (Nat.factorial_pos _))
      (Nat.one_le_cast.mpr (Nat.factorial_pos _))
  calc s ^ (m + 1) / ((m + 1).factorial * m.factorial) ≤ s ^ (m + 1) :=
        div_le_self (by positivity) h1
    _ ≤ s := pow_le_of_le_one hs0 (by linarith) (by omega)

/-- **The level near `j = m + 1`** in scaled units: the determinant of `λ - T` on
`N = 2(m + 1) + p` sites vanishes at `λ = m + 1 - ε` with
`M / (1 + 16 s) ≤ ε ≤ (1 + 16 s) M`, `M = s^(m+1)/((m+1)! m!)`. -/
theorem exists_root (hs0 : 0 ≤ s) (hs : s ≤ 1 / 16) (m p : ℕ) :
    ∃ ε, C s (lad m ε) (m + 1 + (m + p + 1)) = 0 ∧
      mainTerm s m / (1 + 16 * s) ≤ ε ∧ ε ≤ (1 + 16 * s) * mainTerm s m := by
  obtain ⟨hM1, hM2⟩ := mainTerm_le_gfun_zero hs0 hs m p
  have hM0 := mainTerm_nonneg hs0 m
  have hMs := mainTerm_le hs0 hs m
  set g0 := gfun s m (m + p) 0
  have h16 : 0 < 1 + 16 * s := by linarith
  have hg0 : g0 ≤ 1 / 4 := by nlinarith
  have hε1 : 0 ≤ g0 / (1 + 16 * s) := div_nonneg (by linarith) h16.le
  have hε12 : g0 / (1 + 16 * s) ≤ g0 := div_le_self (by linarith) (by linarith)
  set G : ℝ → ℝ := fun ε ↦ (-1) ^ (m + p + 1) * C s (lad m ε) (m + 1 + (m + p + 1))
  have hG : ∀ ε, 0 ≤ ε → ε ≤ 1 / 4 →
      G ε = C s (xrev ε) m * C s (ypos ε) (m + p + 1) * gfun s m (m + p) ε := by
    intro ε h0 h1
    simp only [G]
    rw [C_lad_eq hs0 hs m (m + p) h0 h1]
    have : ((-1 : ℝ) ^ (m + p + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linear_combination (C s (xrev ε) m * C s (ypos ε) (m + p + 1) * gfun s m (m + p) ε) * this
  have hfac : ∀ ε, 0 ≤ ε → ε ≤ 1 / 4 → 0 < C s (xrev ε) m * C s (ypos ε) (m + p + 1) :=
    fun ε h0 h1 ↦ mul_pos (C_pos hs0 hs (adm_xrev h1) m) (C_pos hs0 hs (adm_ypos h0) _)
  have hGa : 0 ≤ G (g0 / (1 + 16 * s)) := by
    rw [hG _ hε1 (by linarith)]
    have := (gfun_bounds hs0 hs m (m + p) hε1 (by linarith)).1
    rw [mul_div_cancel₀ _ h16.ne'] at this
    exact mul_nonneg (hfac _ hε1 (by linarith)).le (by linarith)
  have hGb : G g0 ≤ 0 := by
    rw [hG _ (by linarith) hg0]
    have := (gfun_bounds hs0 hs m (m + p) (by linarith) hg0).2
    exact mul_nonpos_of_nonneg_of_nonpos (hfac _ (by linarith) hg0).le (by linarith)
  have hcont : Continuous G := continuous_const.mul (continuous_C_lad m _)
  obtain ⟨ε, ⟨hεa, hεb⟩, hGε⟩ :=
    intermediate_value_Icc' hε12 hcont.continuousOn ⟨hGb, hGa⟩
  refine ⟨ε, ?_, le_trans (div_le_div_of_nonneg_right hM1 h16.le) hεa, hεb.trans hM2⟩
  simpa [G] using hGε

/-! ### The ladder operator and its eigenvector -/

/-- The ladder `2h n ψ_n + 2t (ψ_{n-1} + ψ_{n+1})` on `n = 1, …, N` with `ψ_0 = ψ_{N+1} = 0`,
the site `n` stored at the index `k = n - 1` (arXiv:1911.07877, supplement, line 542, with
`t = g cos K`). -/
def starkMatrix (N : ℕ) (h t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k l ↦ (if k = l then 2 * h * ((k : ℝ) + 1) else 0) +
    (if (l : ℕ) = k + 1 then 2 * t else 0) + (if (k : ℕ) = l + 1 then 2 * t else 0)

theorem starkMatrix_mulVec (N : ℕ) (h t : ℝ) (f : ℕ → ℝ) (k : Fin N) :
    (starkMatrix N h t *ᵥ fun l ↦ f l) k = 2 * h * ((k : ℝ) + 1) * f k +
      (if (k : ℕ) + 1 < N then 2 * t * f (k + 1) else 0) +
      (if (k : ℕ) = 0 then 0 else 2 * t * f (k - 1)) := by
  obtain ⟨k, hk⟩ := k
  simp only [Matrix.mulVec, dotProduct, starkMatrix, Matrix.of_apply, add_mul, ite_mul,
    zero_mul, Finset.sum_add_distrib]
  congr 1
  congr 1
  · simp [Fin.ext_iff]
  · rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i = k + 1 then 2 * t * f i else 0) N,
      Finset.sum_ite_eq', Finset.mem_range]
  · cases k with
    | zero => simp
    | succ k =>
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ if k + 1 = i + 1 then 2 * t * f i else 0) N]
      simp only [Nat.add_right_cancel_iff, Finset.sum_ite_eq, Finset.mem_range,
        show k < N by omega, ↓reduceIte, Nat.add_one_ne_zero, add_tsub_cancel_right]

/-- The eigenvector `ψ_k = C(λ - 1, …, λ - k) / τ^k` of the continuants. -/
theorem lad_recursion {τ : ℝ} (hτ : τ ≠ 0) (m : ℕ) (ε : ℝ) (k : ℕ) :
    τ * (C (τ ^ 2) (lad m ε) (k + 1) / τ ^ (k + 1)) +
      (if k = 0 then 0 else τ * (C (τ ^ 2) (lad m ε) (k - 1) / τ ^ (k - 1))) =
      lad m ε k * (C (τ ^ 2) (lad m ε) k / τ ^ k) := by
  rw [C_succ]
  cases k with
  | zero => simp [P]; field_simp
  | succ k =>
    simp only [P, Nat.add_one_ne_zero, ↓reduceIte, add_tsub_cancel_right]
    field_simp
    ring

/-- **The level near `j`, scaled form.** For `|τ| ≤ 1/4`, `1 ≤ j` and `2j ≤ N`, the
tridiagonal matrix with diagonal `2h(k+1)` and off-diagonal `2hτ` has an eigenvector with
eigenvalue `2h(j - ε)`, `M/(1 + 16τ²) ≤ ε ≤ (1 + 16τ²) M`, `M = τ^{2j}/(j!(j-1)!)`. -/
theorem exists_eigen_scaled (h τ : ℝ) (hτ : τ ^ 2 ≤ 1 / 16) (m p : ℕ) :
    ∃ ε : ℝ, ∃ ψ : Fin (m + 1 + (m + p + 1)) → ℝ, ψ ≠ 0 ∧
      starkMatrix _ h (h * τ) *ᵥ ψ = (2 * h * ((m : ℝ) + 1 - ε)) • ψ ∧
      mainTerm (τ ^ 2) m / (1 + 16 * τ ^ 2) ≤ ε ∧ ε ≤ (1 + 16 * τ ^ 2) * mainTerm (τ ^ 2) m := by
  set N := m + 1 + (m + p + 1)
  rcases eq_or_ne τ 0 with rfl | hτ0
  · -- No hopping: the basis vector at `k = m`.
    refine ⟨0, fun l ↦ if (l : ℕ) = m then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro h0
      have := congrFun h0 ⟨m, by omega⟩
      simp at this
    · funext k
      have := starkMatrix_mulVec N h (h * 0) (fun l ↦ if l = m then 1 else 0) k
      simp only at this
      rw [this]
      by_cases hk : (k : ℕ) = m <;> simp [hk]
    · simp [mainTerm]
    · simp [mainTerm]
  · obtain ⟨ε, hroot, h1, h2⟩ := exists_root (sq_nonneg τ) hτ m p
    set f : ℕ → ℝ := fun k ↦ C (τ ^ 2) (lad m ε) k / τ ^ k
    refine ⟨ε, fun l ↦ f l, ?_, ?_, h1, h2⟩
    · intro h0
      have := congrFun h0 ⟨0, by omega⟩
      simp [f] at this
    · funext k
      rw [starkMatrix_mulVec]
      have hrec := lad_recursion hτ0 m ε k
      have hN : (if (k : ℕ) + 1 < N then 2 * (h * τ) * f (k + 1) else 0) =
          2 * (h * τ) * f (k + 1) := by
        split_ifs with hlt
        · rfl
        · have : (k : ℕ) + 1 = N := by have := k.isLt; omega
          simp only [f, this, hroot, zero_div, mul_zero]
      rw [hN]
      have e : lad m ε k = (m : ℝ) + 1 - ε - ((k : ℝ) + 1) := rfl
      simp only [Pi.smul_apply, smul_eq_mul]
      split_ifs at hrec ⊢ with hk0
      · simp only [f] at hrec ⊢; rw [e] at hrec; linear_combination 2 * h * hrec
      · simp only [f] at hrec ⊢; rw [e] at hrec; linear_combination 2 * h * hrec

end StarkLadder
