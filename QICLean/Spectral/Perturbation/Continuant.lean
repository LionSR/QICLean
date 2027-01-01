/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Continuants of a tridiagonal matrix with constant off-diagonal

For entries `a_0, a_1, …` and a coupling `s`, the continuant
`C s a n = det (tridiag (a_0, …, a_{n-1}; off-diagonal products s))` satisfies
`C a (n+2) = a_0 C (a ∘ succ) (n+1) - s C (a ∘ succ ∘ succ) n`. With `s = τ²` it is the
characteristic polynomial `det (λ - T)` of the tridiagonal matrix `T` with diagonal `d_k`,
off-diagonal `τ` and `a_k = λ - d_k`.

* `Continuant.C_succ_succ_back`: the recursion from the end,
  `C a (n+2) = a_{n+1} C a (n+1) - s C a n`.
* `Continuant.C_split`: splitting at an inner entry,
  `C a (m+1+n) = a_m C a m C b n - s C a (m-1) C b n - s C a m C (b ∘ succ) (n-1)`,
  `b = a ∘ (· + m + 1)`.
* `Continuant.C_reverse`, `Continuant.C_neg`: reversal and sign.
* `Continuant.cassini`:
  `C a m C (a ∘ succ) (m+p) - C (a ∘ succ) (m-1) C a (m+1+p) = s^m C (a ∘ (· + m + 1)) p`.
-/

@[expose] public section

namespace Continuant

variable (s : ℝ)

/-- The shift `k ↦ a (k + i)`. -/
def sh (a : ℕ → ℝ) (i : ℕ) : ℕ → ℝ := fun k ↦ a (k + i)

/-- The continuant of the first `n` entries of `a`, with off-diagonal products `s`. -/
def C : (ℕ → ℝ) → ℕ → ℝ
  | _, 0 => 1
  | a, 1 => a 0
  | a, n + 2 => a 0 * C (sh a 1) (n + 1) - s * C (sh a 2) n

variable {s}

@[simp] theorem C_zero (a : ℕ → ℝ) : C s a 0 = 1 := rfl
@[simp] theorem C_one (a : ℕ → ℝ) : C s a 1 = a 0 := rfl
theorem C_succ_succ (a : ℕ → ℝ) (n : ℕ) :
    C s a (n + 2) = a 0 * C s (sh a 1) (n + 1) - s * C s (sh a 2) n := rfl

@[simp] theorem sh_zero (a : ℕ → ℝ) : sh a 0 = a := rfl
theorem sh_sh (a : ℕ → ℝ) (i j : ℕ) : sh (sh a i) j = sh a (j + i) := by
  funext k; simp [sh, Nat.add_assoc]
@[simp] theorem sh_apply (a : ℕ → ℝ) (i k : ℕ) : sh a i k = a (k + i) := rfl

/-- The continuant depends only on the first `n` entries. -/
theorem C_congr {a b : ℕ → ℝ} : ∀ {n : ℕ}, (∀ k < n, a k = b k) → C s a n = C s b n
  | 0, _ => rfl
  | 1, h => by simp [h 0 (by omega)]
  | n + 2, h => by
    rw [C_succ_succ, C_succ_succ, h 0 (by omega),
      C_congr (a := sh a 1) (b := sh b 1) fun k hk ↦ h _ (by omega),
      C_congr (a := sh a 2) (b := sh b 2) fun k hk ↦ h _ (by omega)]

/-- The recursion from the end. -/
theorem C_succ_succ_back : ∀ (a : ℕ → ℝ) (n : ℕ),
    C s a (n + 2) = a (n + 1) * C s a (n + 1) - s * C s a n
  | a, 0 => by simp [C_succ_succ, sh]; ring
  | a, 1 => by
    simp only [C_succ_succ, C_one, C_zero, sh_apply]
    rw [show (1 : ℕ) + 1 = 2 from rfl]; simp [sh]; ring
  | a, n + 2 => by
    rw [C_succ_succ a (n + 2), C_succ_succ_back (sh a 1) (n + 1), C_succ_succ_back (sh a 2) n,
      C_succ_succ a (n + 1), C_succ_succ a n]
    simp only [sh_apply]
    have e1 : n + 1 + 1 = n + 2 := rfl
    have e2 : n + 2 = n + 2 := rfl
    simp only [Nat.add_assoc] at *
    ring_nf

/-- The continuant one entry shorter, `0` for the empty one: `P a (m+1) = C a m`. -/
def P (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => C s a m

/-- The back recursion in the form `C a (m+1) = a_m C a m - s P a m`. -/
theorem C_succ (a : ℕ → ℝ) : ∀ m, C s a (m + 1) = a m * C s a m - s * P (s := s) a m
  | 0 => by simp [P]
  | m + 1 => by rw [C_succ_succ_back]; rfl

/-- The tail continuant `Q b (n+1) = C (b ∘ succ) n`, `0` for `n = 0`. -/
def Q (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => C s (sh b 1) n

theorem Q_succ_succ (b : ℕ → ℝ) (n : ℕ) :
    Q (s := s) b (n + 2) = b (n + 1) * Q (s := s) b (n + 1) - s * Q (s := s) b n := by
  cases n with
  | zero => simp [Q, sh]
  | succ n => simp only [Q]; rw [C_succ_succ_back]; simp [sh]

/-- **Splitting at an inner entry.** -/
theorem C_split (a : ℕ → ℝ) (m : ℕ) : ∀ n,
    C s a (m + 1 + n) = a m * C s a m * C s (sh a (m + 1)) n -
      s * P (s := s) a m * C s (sh a (m + 1)) n - s * C s a m * Q (s := s) (sh a (m + 1)) n
  | 0 => by simp [Q, C_succ]
  | 1 => by
    rw [show m + 1 + 1 = m + 2 from rfl, C_succ_succ_back, C_succ]
    simp [Q, sh]; ring
  | n + 2 => by
    rw [show m + 1 + (n + 2) = (m + 1 + n) + 2 by omega, C_succ_succ_back,
      show m + 1 + n + 1 = m + 1 + (n + 1) by omega, C_split a m (n + 1), C_split a m n,
      C_succ_succ_back (sh a (m + 1)) n, Q_succ_succ]
    simp only [sh_apply, show n + 1 + (m + 1) = m + 1 + n + 1 by omega]
    ring_nf

/-- **Reversal.** -/
theorem C_reverse : ∀ (m : ℕ) (a : ℕ → ℝ), C s (fun k ↦ a (m - 1 - k)) m = C s a m
  | 0, _ => rfl
  | 1, _ => rfl
  | m + 2, a => by
    rw [C_succ_succ, C_succ_succ_back]
    have h1 : C s (sh (fun k ↦ a (m + 2 - 1 - k)) 1) (m + 1) = C s a (m + 1) := by
      rw [← C_reverse (m + 1) a]
      exact C_congr fun k hk ↦ by simp only [sh_apply]; congr 1; omega
    have h2 : C s (sh (fun k ↦ a (m + 2 - 1 - k)) 2) m = C s a m := by
      rw [← C_reverse m a]
      exact C_congr fun k hk ↦ by simp only [sh_apply]; congr 1; omega
    rw [h1, h2]
    simp

/-- **Sign.** -/
theorem C_neg : ∀ (n : ℕ) (a : ℕ → ℝ), C s (fun k ↦ -a k) n = (-1) ^ n * C s a n
  | 0, _ => by simp
  | 1, _ => by simp
  | n + 2, a => by
    rw [C_succ_succ, C_succ_succ]
    have h1 : C s (sh (fun k ↦ -a k) 1) (n + 1) = (-1) ^ (n + 1) * C s (sh a 1) (n + 1) :=
      C_neg (n + 1) (sh a 1)
    have h2 : C s (sh (fun k ↦ -a k) 2) n = (-1) ^ n * C s (sh a 2) n := C_neg n (sh a 2)
    rw [h1, h2]
    ring

/-- **The Cassini identity of continuants.** -/
theorem cassini : ∀ (m : ℕ) (a : ℕ → ℝ) (p : ℕ), 1 ≤ m →
    C s a m * C s (sh a 1) (m + p) - C s (sh a 1) (m - 1) * C s a (m + 1 + p) =
      s ^ m * C s (sh a (m + 1)) p
  | 0, _, _, h => absurd h (by omega)
  | 1, a, p, _ => by
    rw [show 1 + 1 + p = p + 2 by omega, C_succ_succ, show 1 + p = p + 1 by omega]
    simp
  | m + 2, a, p, _ => by
    have ih := cassini (m + 1) (sh a 1) p (by omega)
    rw [show m + 2 = m + 2 from rfl, C_succ_succ a m,
      show m + 2 + 1 + p = (m + 1 + p) + 2 by omega, C_succ_succ a (m + 1 + p)]
    simp only [sh_sh] at ih
    rw [show m + 2 + p = m + 1 + 1 + p by omega, show m + 2 - 1 = m + 1 by omega]
    rw [show m + 1 + 1 + p = m + 1 + 1 + p from rfl] at ih
    simp only [show m + 1 - 1 = m by omega, show (1 : ℕ) + 1 = 2 from rfl,
      show m + 1 + 1 + 1 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega] at ih ⊢
    rw [show m + 1 + p + 1 = m + 2 + p by omega] at *
    rw [pow_succ]
    linear_combination s * ih

end Continuant
