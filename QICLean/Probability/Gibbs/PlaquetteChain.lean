/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Probability.Gibbs.FlipEquations
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Flip equations for a chain of plaquettes

A chain of `n` plaquette signs `q_0, …, q_{n-1} ∈ {±1}` with the independent weight
`ν(q) = exp (J ∑_k q_k)`. Flipping the link shared by the plaquettes `k` and `k+1` of a strip on
the square lattice flips `q_k` and `q_{k+1}` and multiplies the weight by
`exp (-2J (q_k + q_{k+1}))` (arXiv:2404.17071, eq. `flipeq`, tex line 381, where
`σ_ℓ w_ℓ = q_k + q_{k+1}` in two dimensions).
These moves preserve the parity `Y = ∏_k q_k`, which they cannot change.

`PlaquetteChain.abs_sub_tanh_pow_le`: a linear functional `ω` on functions of the chain with
`ω 1 = 1`, the flip equations of the adjacent pairs, and `|ω(Y)| ≤ 1` satisfies
`|ω(∏_{k ∈ A} q_k) - tanh(J)^{|A|}| ≤ |tanh J|^{n-|A|} / (1 - |tanh J|^n)`.

**Scope (`ℤ₂`, square lattice):** this is the core of the two-dimensional `ℤ₂` bootstrap argument
recorded in `docs/conjectures/lattice_bootstrap.md`, stated for the plaquette signs of a strip.
The passage from the Wilson-loop bootstrap on the square lattice to this functional (the
plaquette characters of a strip as Wilson loops of length at most `6n`, and
`σ_ℓ w_ℓ = q_k + q_{k+1}`) is not formalized here.

The proof: the moves connect any two chains of equal parity, so by the argument of
`FlipEquations.eq_smul_gibbs` the density of `ω` with respect to `ν` is constant on each parity
class; `ω` is then a combination `a_+ ν(·|Y=1) + a_- ν(·|Y=-1)` with `a_± = (1 ± ω(Y))/2 ≥ 0`, and
`ν(∏_A q | Y = y) = (u^{|A|} + y u^{n-|A|}) / (1 + y u^n)` with `u = tanh J`.
-/

@[expose] public section

open Finset

namespace PlaquetteChain

open FlipEquations (signReal signReal_one signReal_neg_one signReal_mul_self signReal_neg
  signReal_eq_one_or)

variable {n : ℕ}

theorem sum_units (f : ℤˣ → ℝ) : ∑ x : ℤˣ, f x = f 1 + f (-1) := by
  refine Fintype.sum_eq_add 1 (-1) (by decide) fun x ⟨h1, h2⟩ ↦ ?_
  rcases Int.units_eq_one_or x with h | h <;> simp_all

/-- The flip of the adjacent plaquettes `k` and `k+1`. -/
def pairFlip (k : ℕ) : (Fin n → ℤˣ) ≃ (Fin n → ℤˣ) where
  toFun q j := if (j : ℕ) = k ∨ (j : ℕ) = k + 1 then -q j else q j
  invFun q j := if (j : ℕ) = k ∨ (j : ℕ) = k + 1 then -q j else q j
  left_inv q := by funext j; dsimp only; split_ifs <;> simp
  right_inv q := by funext j; dsimp only; split_ifs <;> simp

theorem pairFlip_apply (k : ℕ) (q : Fin n → ℤˣ) (j : Fin n) :
    pairFlip k q j = if (j : ℕ) = k ∨ (j : ℕ) = k + 1 then -q j else q j := rfl

theorem pairFlip_succ_cons (k : ℕ) (a : ℤˣ) (r : Fin n → ℤˣ) :
    pairFlip (n := n + 1) (k + 1) (Fin.cons a r) = Fin.cons a (pairFlip k r) := by
  funext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp [pairFlip_apply]
  · simp [pairFlip_apply, Fin.cons_succ]

/-- The parity `∏_k q_k`. -/
def parity (q : Fin n → ℤˣ) : ℤˣ := ∏ k, q k

theorem parity_pairFlip {k : ℕ} (hk : k + 1 < n) (q : Fin n → ℤˣ) :
    parity (pairFlip k q) = parity q := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction k generalizing m with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    simp only [parity, Fin.prod_univ_succ, pairFlip_apply]
    simp
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    rw [← Fin.cons_self_tail q, pairFlip_succ_cons]
    unfold parity
    rw [Fin.prod_cons, Fin.prod_cons]
    congr 1
    exact ih m (by omega) (Fin.tail q)

/-- **The adjacent pair flips connect any two chains of equal parity.** -/
theorem reflTransGen_pairFlip : ∀ {n : ℕ} (q q' : Fin n → ℤˣ), parity q = parity q' →
    Relation.ReflTransGen (fun a b ↦ ∃ k, k + 1 < n ∧ pairFlip k a = b) q q'
  | 0, q, q', _ => by
    have : q = q' := funext fun j ↦ j.elim0
    subst this; exact .refl
  | 1, q, q', h => by
    have : q = q' := by
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      simpa [parity] using h
    subst this; exact .refl
  | m + 2, q, q', h => by
    -- first make the leading plaquettes agree, then recurse on the tail
    have lift : ∀ (a : ℤˣ) (r r' : Fin (m + 1) → ℤˣ),
        Relation.ReflTransGen (fun a b ↦ ∃ k, k + 1 < m + 1 ∧ pairFlip k a = b) r r' →
        Relation.ReflTransGen (fun a b ↦ ∃ k, k + 1 < m + 2 ∧ pairFlip k a = b)
          (Fin.cons a r : Fin (m + 2) → ℤˣ) (Fin.cons a r') := by
      intro a r r' hr
      induction hr with
      | refl => exact .refl
      | tail _ hbc ih =>
        obtain ⟨k, hk, rfl⟩ := hbc
        exact .tail ih ⟨k + 1, by omega, pairFlip_succ_cons k a _⟩
    have hpar : ∀ (a : ℤˣ) (r : Fin (m + 1) → ℤˣ),
        parity (Fin.cons a r : Fin (m + 2) → ℤˣ) = a * parity r := fun a r ↦ by
      simp [parity, Fin.prod_univ_succ]
    -- the case of equal leading plaquettes
    have same : ∀ q q' : Fin (m + 2) → ℤˣ, q 0 = q' 0 → parity q = parity q' →
        Relation.ReflTransGen (fun a b ↦ ∃ k, k + 1 < m + 2 ∧ pairFlip k a = b) q q' := by
      intro q q' h0 h
      rw [← Fin.cons_self_tail q, ← Fin.cons_self_tail q'] at h ⊢
      rw [hpar, hpar, h0] at h
      rw [h0]
      exact lift _ _ _ (reflTransGen_pairFlip _ _ (mul_left_cancel h))
    by_cases h0 : q 0 = q' 0
    · exact same q q' h0 h
    · have hq0 : q' 0 = -q 0 := by
        rcases Int.units_eq_one_or (q 0) with h1 | h1 <;>
          rcases Int.units_eq_one_or (q' 0) with h2 | h2 <;> simp_all
      refine .head ⟨0, by omega, rfl⟩ (same _ _ ?_ ?_)
      · simp [pairFlip_apply, hq0]
      · rw [parity_pairFlip (by omega), h]

/-! ### The weight and the parity classes -/

/-- The independent weight `ν(q) = exp (J ∑_k q_k)`. -/
noncomputable def weight (J : ℝ) (q : Fin n → ℤˣ) : ℝ := Real.exp (J * ∑ k, signReal (q k))

theorem weight_pos (J : ℝ) (q : Fin n → ℤˣ) : 0 < weight J q := Real.exp_pos _

/-- The character `χ_A(q) = ∏_{k ∈ A} q_k`. -/
def chi (A : Finset (Fin n)) (q : Fin n → ℤˣ) : ℝ := ∏ k ∈ A, signReal (q k)

theorem signReal_parity (q : Fin n → ℤˣ) : signReal (parity q) = ∏ k, signReal (q k) := by
  simp [signReal, parity]

/-- The indicator `(1 + y Y(q))/2` of the parity class `Y = y`. -/
noncomputable def ind (y : ℤˣ) (q : Fin n → ℤˣ) : ℝ := (1 + signReal y * signReal (parity q)) / 2

theorem ind_eq (y : ℤˣ) (q : Fin n → ℤˣ) : ind y q = if parity q = y then 1 else 0 := by
  unfold ind
  rcases Int.units_eq_one_or y with h | h <;> rcases Int.units_eq_one_or (parity q) with h' | h' <;>
    simp [h, h', signReal]

theorem ind_nonneg (y : ℤˣ) (q : Fin n → ℤˣ) : 0 ≤ ind y q := by
  rw [ind_eq]; split_ifs <;> norm_num

theorem sum_ind (q : Fin n → ℤˣ) : ∑ y : ℤˣ, ind y q = 1 := by
  rw [sum_units]
  rcases Int.units_eq_one_or (parity q) with h | h <;> simp [ind_eq, h]

theorem ind_mul_signReal_parity (y : ℤˣ) (q : Fin n → ℤˣ) :
    ind y q * signReal (parity q) = ind y q * signReal y := by
  rw [ind_eq]; split_ifs with h <;> simp [h]

/-- The product formula `∑_q ν(q) ∏_k f_k(q_k) = ∏_k ∑_x e^{J x} f_k(x)`. -/
theorem sum_weight_mul_prod (J : ℝ) (f : Fin n → ℤˣ → ℝ) :
    ∑ q : Fin n → ℤˣ, weight J q * ∏ k, f k (q k) =
      ∏ k, ∑ x : ℤˣ, Real.exp (J * signReal x) * f k x := by
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [weight, mul_sum, Real.exp_sum, ← prod_mul_distrib]

theorem sum_exp_signReal (J : ℝ) : ∑ x : ℤˣ, Real.exp (J * signReal x) = 2 * Real.cosh J := by
  rw [sum_units, Real.cosh_eq]; simp [signReal]; ring

theorem sum_exp_signReal_mul_signReal (J : ℝ) :
    ∑ x : ℤˣ, Real.exp (J * signReal x) * signReal x = 2 * Real.sinh J := by
  rw [sum_units, Real.sinh_eq]; simp [signReal]; ring

theorem prod_ite_card (A : Finset (Fin n)) (a b : ℝ) :
    ∏ k, (if k ∈ A then a else b) = a ^ A.card * b ^ (n - A.card) := by
  rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter]
  congr 2
  rw [show (univ.filter fun k ↦ k ∉ A) = Aᶜ by ext; simp, card_compl, Fintype.card_fin]

theorem sum_weight_chi (J : ℝ) (A : Finset (Fin n)) :
    ∑ q, weight J q * chi A q = (2 * Real.sinh J) ^ A.card * (2 * Real.cosh J) ^ (n - A.card) := by
  have : ∀ q : Fin n → ℤˣ, chi A q = ∏ k, (if k ∈ A then signReal (q k) else 1) := fun q ↦ by
    rw [chi, ← Finset.prod_filter, Finset.filter_mem_eq_inter, univ_inter]
  simp only [this]
  have hp := sum_weight_mul_prod J (fun k x ↦ if k ∈ A then signReal x else 1)
  rw [hp]
  have h : ∀ k : Fin n, ∑ x : ℤˣ, Real.exp (J * signReal x) * (if k ∈ A then signReal x else 1) =
      if k ∈ A then 2 * Real.sinh J else 2 * Real.cosh J := fun k ↦ by
    split_ifs
    · exact sum_exp_signReal_mul_signReal J
    · simpa using sum_exp_signReal J
  simp only [h, prod_ite_card]

theorem sum_weight_chi_mul_parity (J : ℝ) (A : Finset (Fin n)) :
    ∑ q, weight J q * (chi A q * signReal (parity q)) =
      (2 * Real.cosh J) ^ A.card * (2 * Real.sinh J) ^ (n - A.card) := by
  have : ∀ q : Fin n → ℤˣ, chi A q * signReal (parity q) = ∏ k,
        (if k ∈ A then 1 else signReal (q k)) :=
    fun q ↦ by
      have hA : ∏ k ∈ A, signReal (q k) = ∏ k, (if k ∈ A then signReal (q k) else 1) := by
        rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, univ_inter]
      rw [chi, signReal_parity, hA, ← prod_mul_distrib]
      refine prod_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp [signReal_mul_self]
  simp only [this]
  have hp := sum_weight_mul_prod J (fun k x ↦ if k ∈ A then 1 else signReal x)
  rw [hp]
  have h : ∀ k : Fin n, ∑ x : ℤˣ, Real.exp (J * signReal x) * (if k ∈ A then 1 else signReal x) =
      if k ∈ A then 2 * Real.cosh J else 2 * Real.sinh J := fun k ↦ by
    split_ifs
    · simpa using sum_exp_signReal J
    · exact sum_exp_signReal_mul_signReal J
  simp only [h, prod_ite_card]

theorem sum_ind_mul (q : Fin n → ℤˣ) (G : ℤˣ → ℝ) : ∑ y, ind y q * G y = G (parity q) := by
  rw [sum_units]
  rcases Int.units_eq_one_or (parity q) with h | h <;> simp [ind_eq, h]


/-- The class sums `∑_q [Y(q) = y] ν(q) χ_A(q)`, with `u = tanh J`. -/
theorem sum_ind_weight_chi (J : ℝ) (y : ℤˣ) (A : Finset (Fin n)) (hA : A.card ≤ n) :
    ∑ q, ind y q * weight J q * chi A q =
      (2 * Real.cosh J) ^ n / 2 * (Real.tanh J ^ A.card +
        signReal y * Real.tanh J ^ (n - A.card)) := by
  have h1 := sum_weight_chi J A
  have h2 := sum_weight_chi_mul_parity J A
  have hc : Real.cosh J ≠ 0 := (Real.cosh_pos J).ne'
  have hs : Real.sinh J = Real.tanh J * Real.cosh J := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp
  have : ∑ q, ind y q * weight J q * chi A q =
      ((∑ q, weight J q * chi A q) +
          signReal y * ∑ q, weight J q * (chi A q * signReal (parity q))) / 2 := by
    rw [mul_sum, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun q _ ↦ ?_
    simp only [ind]; ring
  rw [this, h1, h2, hs]
  have hn : (2 * Real.cosh J) ^ n =
      (2 * Real.cosh J) ^ A.card * (2 * Real.cosh J) ^ (n - A.card) := by
    rw [← pow_add, Nat.add_sub_cancel' hA]
  rw [hn]
  ring

/-- **The plaquette chain.** A linear functional on functions of a chain of `n ≥ 1` plaquettes
with `ω 1 = 1`, the flip equations of the adjacent pairs (arXiv:2404.17071, eq. `flipeq`,
tex line 381) and `|ω(∏_k q_k)| ≤ 1` (square positivity, eq. `sqmatrix`, tex line 459) satisfies
`|ω(∏_{k ∈ A} q_k) - tanh(J)^{|A|}| ≤ |tanh J|^{n-|A|} / (1 - |tanh J|^n)`. -/
theorem abs_sub_tanh_pow_le (hn : 1 ≤ n) (J : ℝ) (ω : ((Fin n → ℤˣ) → ℝ) →ₗ[ℝ] ℝ)
    (h1 : ω 1 = 1)
    (hflip : ∀ k, k + 1 < n → FlipEquations.SatisfiesFlip (weight J) (pairFlip k) ω)
    (hY : |ω fun q ↦ signReal (parity q)| ≤ 1) (A : Finset (Fin n)) :
    |ω (chi A) - Real.tanh J ^ A.card| ≤
      |Real.tanh J| ^ (n - A.card) / (1 - |Real.tanh J| ^ n) := by
  classical
  set u := Real.tanh J
  set m : (Fin n → ℤˣ) → ℝ := fun q ↦ ω (Pi.single q 1)
  have hw := weight_pos (n := n) J
  -- the density is constant on parity classes
  have hg : ∀ q q', parity q = parity q' → m q / weight J q = m q' / weight J q' := by
    intro q q' h
    exact FlipEquations.single_div_eq_of_reflTransGen hw
      (R := fun a b ↦ ∃ k, k + 1 < n ∧ pairFlip k a = b)
      (fun a b ⟨k, hk, hab⟩ ↦ ⟨pairFlip k, hflip k hk, hab⟩)
      (reflTransGen_pairFlip q' q h.symm)
  set Z : ℤˣ → ℝ := fun y ↦ ∑ q, ind y q * weight J q
  set a : ℤˣ → ℝ := fun y ↦ ∑ q, ind y q * m q
  have hZpos : ∀ q, 0 < Z (parity q) := fun q ↦ by
    have hle := single_le_sum (f := fun q' ↦ ind (parity q) q' * weight J q')
      (fun q' _ ↦ mul_nonneg (ind_nonneg _ _) (hw q').le) (mem_univ q)
    have h1q : ind (parity q) q = 1 := by simp [ind_eq]
    rw [h1q, one_mul] at hle
    exact lt_of_lt_of_le (hw q) hle
  have hm : ∀ q, m q = a (parity q) / Z (parity q) * weight J q := by
    intro q
    have ha : a (parity q) = m q / weight J q * Z (parity q) := by
      simp only [a, Z, mul_sum]
      refine sum_congr rfl fun q' _ ↦ ?_
      rw [ind_eq]
      split_ifs with h
      · rw [one_mul, one_mul, ← hg q' q h]
        have := (hw q').ne'
        field_simp
      · simp
    rw [ha]
    have := (hZpos q).ne'; have := (hw q).ne'
    field_simp
  -- `ω` is a combination of the two class expectations
  set E : ℤˣ → ((Fin n → ℤˣ) → ℝ) → ℝ := fun y F ↦ (∑ q, ind y q * weight J q * F q) / Z y
  have hω : ∀ F, ω F = ∑ y, a y * E y F := by
    intro F
    rw [FlipEquations.apply_eq_sum]
    change ∑ q, F q * m q = _
    have : ∀ q, F q * m q = ∑ y, ind y q * (a y / Z y * weight J q * F q) := fun q ↦ by
      rw [sum_ind_mul q (fun y ↦ a y / Z y * weight J q * F q), hm q]; ring
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun y _ ↦ ?_
    simp only [E, mul_div_assoc', mul_sum, sum_div]
    refine sum_congr rfl fun q _ ↦ ?_
    ring
  -- the class sums
  have hZ : ∀ y, Z y = (2 * Real.cosh J) ^ n / 2 * (1 + signReal y * u ^ n) := fun y ↦ by
    have := sum_ind_weight_chi J y ∅ (Nat.zero_le n)
    simpa [chi, Z] using this
  have hu1 : |u| < 1 := Real.abs_tanh_lt_one J
  have hun : |u| ^ n < 1 := pow_lt_one₀ (abs_nonneg u) hu1 (by omega)
  have hden : ∀ y, 1 - |u| ^ n ≤ 1 + signReal y * u ^ n := fun y ↦ by
    have : |signReal y * u ^ n| = |u| ^ n := by
      rcases signReal_eq_one_or y with h | h <;> simp [h, abs_pow]
    have := neg_abs_le (signReal y * u ^ n)
    linarith
  have hZne : ∀ y, Z y ≠ 0 := fun y ↦ by
    rw [hZ]
    have : 0 < 1 + signReal y * u ^ n := lt_of_lt_of_le (by linarith) (hden y)
    positivity
  have hE1 : ∀ y, E y 1 = 1 := fun y ↦ by
    simp only [E, Pi.one_apply, mul_one]; exact div_self (hZne y)
  have hEY : ∀ y, E y (fun q ↦ signReal (parity q)) = signReal y := fun y ↦ by
    simp only [E]
    have : ∑ q : Fin n → ℤˣ, ind y q * weight J q * signReal (parity q) = signReal y * Z y := by
      simp only [Z, mul_sum]
      refine sum_congr rfl fun q _ ↦ ?_
      rw [mul_right_comm, ind_mul_signReal_parity]; ring
    rw [this, mul_div_assoc, div_self (hZne y), mul_one]
  have hEA : ∀ y, E y (chi A) = (u ^ A.card + signReal y * u ^ (n - A.card)) /
        (1 + signReal y * u ^ n) :=
    fun y ↦ by
      simp only [E]
      rw [sum_ind_weight_chi J y A (by simpa using card_le_univ A), hZ]
      have hc : (2 * Real.cosh J) ^ n ≠ 0 := pow_ne_zero _ (by positivity)
      have : 1 + signReal y * u ^ n ≠ 0 := (lt_of_lt_of_le (by linarith) (hden y)).ne'
      field_simp
      ring
  -- the class masses
  have ha1 : a 1 + a (-1) = 1 := by
    have := hω 1; rw [h1, sum_units, hE1, hE1] at this; linarith
  have hat : a 1 - a (-1) = ω fun q ↦ signReal (parity q) := by
    rw [hω, sum_units, hEY, hEY, signReal_one, signReal_neg_one]; ring
  rw [abs_le] at hY
  have ha1n : 0 ≤ a 1 := by linarith [hY.2]
  have ha2n : 0 ≤ a (-1) := by linarith [hY.1]
  -- the error in each class
  have herr : ∀ y, |E y (chi A) - u ^ A.card| ≤ |u| ^ (n - A.card) / (1 - |u| ^ n) := by
    intro y
    have hpos : 0 < 1 + signReal y * u ^ n := lt_of_lt_of_le (by linarith) (hden y)
    have hk : A.card ≤ n := by simpa using card_le_univ A
    rw [hEA, div_sub' hpos.ne', abs_div, abs_of_pos hpos]
    have hnum : u ^ A.card + signReal y * u ^ (n - A.card) - (1 + signReal y * u ^ n) * u ^ A.card =
        signReal y * u ^ (n - A.card) * (1 - u ^ (2 * A.card)) := by
      have : u ^ n = u ^ (n - A.card) * u ^ A.card := by rw [← pow_add, Nat.sub_add_cancel hk]
      rw [this]; ring_nf
    rw [hnum]
    have hv : |signReal y| = 1 := by rcases signReal_eq_one_or y with h | h <;> simp [h]
    have h2k : |1 - u ^ (2 * A.card)| ≤ 1 := by
      have h0 : 0 ≤ u ^ (2 * A.card) := by rw [pow_mul]; positivity
      have h1' : u ^ (2 * A.card) ≤ 1 := by
        rw [pow_mul]; exact pow_le_one₀ (sq_nonneg u) (by nlinarith [abs_lt.mp hu1])
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_mul, hv, one_mul, abs_pow]
    calc |u| ^ (n - A.card) * |1 - u ^ (2 * A.card)| / (1 + signReal y * u ^ n)
        ≤ |u| ^ (n - A.card) * 1 / (1 - |u| ^ n) := by
          apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h2k (by positivity))
            (by linarith) (hden y)
      _ = _ := by rw [mul_one]
  rw [hω, sum_units]
  calc |a 1 * E 1 (chi A) + a (-1) * E (-1) (chi A) - u ^ A.card|
      = |a 1 * (E 1 (chi A) - u ^ A.card) + a (-1) * (E (-1) (chi A) - u ^ A.card)| := by
        congr 1; linear_combination (u ^ A.card) * ha1
    _ ≤ a 1 * |E 1 (chi A) - u ^ A.card| + a (-1) * |E (-1) (chi A) - u ^ A.card| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg ha1n, abs_of_nonneg ha2n]
    _ ≤ a 1 * (|u| ^ (n - A.card) / (1 - |u| ^ n)) +
          a (-1) * (|u| ^ (n - A.card) / (1 - |u| ^ n)) := by
        gcongr
        · exact herr 1
        · exact herr (-1)
    _ = |u| ^ (n - A.card) / (1 - |u| ^ n) := by rw [← add_mul, ha1, one_mul]

/-! ### Characters span all functions of the chain -/

theorem sum_chi_mul_chi (q q' : Fin n → ℤˣ) :
    ∑ A : Finset (Fin n), chi A q * chi A q' = if q = q' then 2 ^ n else 0 := by
  have hprod : ∑ A : Finset (Fin n), chi A q * chi A q' =
      ∏ k, (signReal (q k) * signReal (q' k) + 1) := by
    rw [Finset.prod_add, ← Finset.powerset_univ]
    refine sum_congr rfl fun A _ ↦ ?_
    simp [chi, prod_mul_distrib]
  rw [hprod]
  split_ifs with h
  · subst h
    simp only [signReal_mul_self]
    norm_num [prod_const, card_univ]
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    refine prod_eq_zero (mem_univ k) ?_
    rcases Int.units_eq_one_or (q k) with h1 | h1 <;>
      rcases Int.units_eq_one_or (q' k) with h2 | h2 <;> simp_all [signReal]

/-- The character coefficient `Ĝ(A) = 2^{-n} ∑_q G(q) χ_A(q)`. -/
noncomputable def coeff (G : (Fin n → ℤˣ) → ℝ) (A : Finset (Fin n)) : ℝ :=
  (∑ q, G q * chi A q) / 2 ^ n

theorem eq_sum_coeff_smul_chi (G : (Fin n → ℤˣ) → ℝ) : G = ∑ A, coeff G A • chi A := by
  funext q'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coeff, div_mul_eq_mul_div, ← sum_div,
    sum_mul]
  rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, sum_chi_mul_chi, mul_ite, mul_zero]
  rw [sum_ite_eq' univ q']
  simp only [mem_univ, ↓reduceIte]
  field_simp

/-- Flipping the pair `k, k+1` multiplies the weight by `exp (-2J (q_k + q_{k+1}))`. -/
theorem weight_pairFlip (J : ℝ) {k : ℕ} (hk : k + 1 < n) (q : Fin n → ℤˣ) :
    weight J (pairFlip k q) / weight J q =
      Real.exp (-2 * J * (signReal (q ⟨k, by omega⟩) + signReal (q ⟨k + 1, hk⟩))) := by
  rw [weight, weight, ← Real.exp_sub]
  congr 1
  have : ∑ j, signReal (pairFlip k q j) =
      ∑ j, signReal (q j) - 2 * (signReal (q ⟨k, by omega⟩) + signReal (q ⟨k + 1, hk⟩)) := by
    have hsplit : ∀ j : Fin n, signReal (pairFlip k q j) = signReal (q j) -
        2 * ((if (j : ℕ) = k then signReal (q j) else 0) +
            (if (j : ℕ) = k + 1 then signReal (q j) else 0)) := by
      intro j
      rw [pairFlip_apply]
      by_cases h1 : (j : ℕ) = k
      · have : (j : ℕ) ≠ k + 1 := by omega
        simp [h1, signReal_neg]; ring
      · by_cases h2 : (j : ℕ) = k + 1
        · simp [h2, signReal_neg]; ring
        · simp [h1, h2]
    have hk1 : ∑ j : Fin n, (if (j : ℕ) = k then signReal (q j) else 0) =
        signReal (q ⟨k, by omega⟩) := by
      rw [sum_eq_single ⟨k, by omega⟩ (fun j _ hj ↦ by
        exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj) (by simp)]
      simp
    have hk2 : ∑ j : Fin n, (if (j : ℕ) = k + 1 then signReal (q j) else 0) =
        signReal (q ⟨k + 1, hk⟩) := by
      rw [sum_eq_single ⟨k + 1, hk⟩ (fun j _ hj ↦ by
        exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj) (by simp)]
      simp
    simp only [hsplit, sum_sub_distrib, ← mul_sum, sum_add_distrib, hk1, hk2]
  rw [this]; ring

end PlaquetteChain
