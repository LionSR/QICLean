/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Basic
public import QICLean.Init.EmptyIndex
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Analysis.Matrix.Order

/-!
# Telescoping bounds for perturbed ordered products

In a normed ring, uniformly bounded contiguous reference products give a perturbation bound
for ordered products with varying reference factors. In particular, if every power of `E` has
norm at most `c` and `X_0, X_1, …` are `δ`-close to `E`, then
`‖X_0 ⋯ X_{M-1} - E^M‖ ≤ c((1 + cδ)^M - 1)`, and in particular
`‖X^M - E^M‖ ≤ c((1 + cδ)^M - 1)`. For an idempotent `E` it suffices that `c` bound `‖E‖` and
`‖1‖`. This is the iteration of
arXiv:2103.13367, Supplemental Material, eqs. `eq:final_eq` to `eq:finished`. The file also
records the elementary real bounds that turn `(1 + y)^M - 1` into `M y e^{M y}` and a bound of
the form `C y e^{C y}` into a linear bound.

Moved from TNLean, `TNLean/Algebra/NormedRingTelescoping.lean` at commit `49b78ed821`
(Apache-2.0).

## Main declarations

* `prod_range_sub_prod_range_eq_sum_mul_sub_mul` — the telescoping identity for two products.
* `norm_prod_range_sub_prod_range_le_of_forall_norm_prod_le` — the perturbation bound for
  uniformly bounded contiguous reference products.
* `prod_range_sub_pow_eq_sum_mul_sub_mul` — the telescoping identity for ordered products.
* `norm_prod_range_sub_pow_le_of_forall_norm_pow_le` — the telescoping bound near an element
  whose powers are bounded.
* `norm_prod_range_sub_pow_le_of_isIdempotentElem`, `norm_pow_sub_pow_le_of_isIdempotentElem` —
  the telescoping bound near an idempotent, for ordered products and for powers.
* `one_add_pow_sub_one_le_mul_exp` — `(1 + y)^M - 1 ≤ M y e^{M y}`.
* `le_mul_of_le_mul_exp_of_le` — `v ≤ C y e^{C y}` and `v ≤ B` give `v ≤ (C e^C + B) y`.
* `ContinuousLinearMap.norm_comp_three_sub_le`,
  `ContinuousLinearMap.tendsto_norm_comp_three_sub_zero_of_bounds`: perturbing a product of three
  bounded operators.

## References

* arXiv:2103.13367, Supplemental Material, proof of the classification theorem.
* arXiv:2307.01696, Supplemental Material, eq. (S9) and Lemma 1'(i).

Moved from TNLean, `TNLean/MPS/Preparation/BlockSum/OverlappingBlockStates.lean` at commit
`021ba0bd19` (Apache-2.0).
-/

@[expose] public section

section NormedRingTelescoping

/-- The telescoping identity for two ordered products in a ring:
`X_0 ⋯ X_{n-1} - Y_0 ⋯ Y_{n-1}` is the sum of products with one factor `X_k - Y_k`,
the preceding factors from `X`, and the following factors from `Y`. -/
theorem prod_range_sub_prod_range_eq_sum_mul_sub_mul {R : Type*} [Ring R]
    (X Y : ℕ → R) (n : ℕ) :
    ((List.range n).map X).prod - ((List.range n).map Y).prod =
      ∑ k ∈ Finset.range n, ((List.range k).map X).prod * (X k - Y k) *
        ((List.range (n - 1 - k)).map (fun j => Y (k + 1 + j))).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, List.range_zero, List.map_nil,
      List.prod_nil, mul_one]
    have h : ∑ k ∈ Finset.range n, ((List.range k).map X).prod * (X k - Y k) *
          ((List.range (n - k)).map (fun j => Y (k + 1 + j))).prod =
        (((List.range n).map X).prod - ((List.range n).map Y).prod) * Y n := by
      rw [ih, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk := Finset.mem_range.1 hk
      rw [show n - k = (n - 1 - k) + 1 by omega, List.range_succ, List.map_append,
        List.prod_append, List.map_singleton, List.prod_singleton]
      rw [show k + 1 + (n - 1 - k) = n by omega]
      simp only [mul_assoc]
    rw [h, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
    noncomm_ring

/-- The telescoping identity for ordered products:
`X_0 ⋯ X_{n-1} - E^n = ∑_{k<n} (X_0 ⋯ X_{k-1}) (X_k - E) E^{n-1-k}` in a ring.

arXiv:2103.13367, eq. `eq:final_eq` (second line), with a different factor at each step. -/
theorem prod_range_sub_pow_eq_sum_mul_sub_mul {R : Type*} [Ring R] (X : ℕ → R) (E : R)
    (n : ℕ) :
    ((List.range n).map X).prod - E ^ n =
      ∑ k ∈ Finset.range n, ((List.range k).map X).prod * (X k - E) * E ^ (n - 1 - k) := by
  simpa [List.map_const', List.prod_replicate] using
    prod_range_sub_prod_range_eq_sum_mul_sub_mul X (fun _ => E) n

/-- **Telescoping bound for two ordered products.** If every contiguous product of the
reference factors `Y`, including the empty product, has norm at most `c`, and
`‖X_k - Y_k‖ ≤ δ` for every `k`, then
`‖X_0 ⋯ X_{M-1} - Y_0 ⋯ Y_{M-1}‖ ≤ c ((1 + cδ)^M - 1)`.

The proof feeds the prefix bound `‖X_0 ⋯ X_{k-1}‖ ≤ c + ‖X_0 ⋯ X_{k-1} - Y_0 ⋯ Y_{k-1}‖`
back into the telescoping sum. This extends the constant-reference iteration in
arXiv:2103.13367, eqs. `eq:final_eq` to `eq:finished`. -/
theorem norm_prod_range_sub_prod_range_le_of_forall_norm_prod_le {R : Type*} [NormedRing R]
    {X Y : ℕ → R} {c δ : ℝ}
    (hY : ∀ a n : ℕ, ‖((List.range n).map (fun j => Y (a + j))).prod‖ ≤ c)
    (hδ : ∀ k, ‖X k - Y k‖ ≤ δ) (M : ℕ) :
    ‖((List.range M).map X).prod - ((List.range M).map Y).prod‖ ≤
      c * ((1 + c * δ) ^ M - 1) := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hY 0 0)
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0)
  -- The closed form `b n = c ((1 + cδ)^n - 1)` solves `b n = ∑_{k<n} (c + b k) c δ`.
  have hclosed : ∀ n : ℕ, ∑ k ∈ Finset.range n, (c + c * ((1 + c * δ) ^ k - 1)) * δ * c =
      c * ((1 + c * δ) ^ n - 1) := fun n => by
    have hg := geom_sum_mul (1 + c * δ) n
    simp only [add_sub_cancel_left] at hg
    calc ∑ k ∈ Finset.range n, (c + c * ((1 + c * δ) ^ k - 1)) * δ * c
        = c * ((∑ k ∈ Finset.range n, (1 + c * δ) ^ k) * (c * δ)) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
      _ = c * ((1 + c * δ) ^ n - 1) := by rw [hg]
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    rw [prod_range_sub_prod_range_eq_sum_mul_sub_mul, ← hclosed M]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk := Finset.mem_range.1 hk
    set P := ((List.range k).map X).prod
    have hXk : ‖P‖ ≤ c + c * ((1 + c * δ) ^ k - 1) := by
      calc ‖P‖ = ‖((List.range k).map Y).prod + (P - ((List.range k).map Y).prod)‖ := by
            rw [add_sub_cancel]
        _ ≤ ‖((List.range k).map Y).prod‖ + ‖P - ((List.range k).map Y).prod‖ :=
            norm_add_le _ _
        _ ≤ c + c * ((1 + c * δ) ^ k - 1) := add_le_add (by simpa using hY 0 k) (ih k hk)
    calc ‖P * (X k - Y k) * ((List.range (M - 1 - k)).map (fun j => Y (k + 1 + j))).prod‖
        ≤ ‖P‖ * ‖X k - Y k‖ *
            ‖((List.range (M - 1 - k)).map (fun j => Y (k + 1 + j))).prod‖ := by
          refine (norm_mul_le _ _).trans ?_
          gcongr
          exact norm_mul_le _ _
      _ ≤ (c + c * ((1 + c * δ) ^ k - 1)) * δ * c :=
          mul_le_mul (mul_le_mul hXk (hδ k) (norm_nonneg _) ((norm_nonneg _).trans hXk))
            (hY _ _) (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hXk) hδ0)

/-- **Telescoping bound for ordered products near a power-bounded element.** In a normed ring,
let `‖E^k‖ ≤ c` for every `k ≥ 0` and `‖X_k - E‖ ≤ δ` for every `k`. Then
`‖X_0 ⋯ X_{M-1} - E^M‖ ≤ c ((1 + cδ)^M - 1)`.

This is the constant-reference case of
`norm_prod_range_sub_prod_range_le_of_forall_norm_prod_le`, and the iteration of
arXiv:2103.13367, eqs. `eq:final_eq`, `eq:inequality`, `eq:almost_done`, and `eq:finished`. -/
theorem norm_prod_range_sub_pow_le_of_forall_norm_pow_le {R : Type*} [NormedRing R] {E : R}
    {X : ℕ → R} {c δ : ℝ} (hEpow : ∀ k : ℕ, ‖E ^ k‖ ≤ c) (hδ : ∀ k, ‖X k - E‖ ≤ δ) (M : ℕ) :
    ‖((List.range M).map X).prod - E ^ M‖ ≤ c * ((1 + c * δ) ^ M - 1) := by
  simpa [List.map_const', List.prod_replicate] using
    norm_prod_range_sub_prod_range_le_of_forall_norm_prod_le (Y := fun _ => E)
      (fun _ n => by simpa [List.map_const', List.prod_replicate] using hEpow n) hδ M

/-- **Telescoping bound for ordered products near an idempotent.** In a normed ring, let `E` be
idempotent with `‖E‖ ≤ c` and `‖1‖ ≤ c`, and let `‖X_k - E‖ ≤ δ` for every `k`. Then
`‖X_0 ⋯ X_{M-1} - E^M‖ ≤ c ((1 + cδ)^M - 1)`.

This is `norm_prod_range_sub_pow_le_of_forall_norm_pow_le`: `E^k = E` for `k ≥ 1` bounds every
factor `E^k` by `c`. -/
theorem norm_prod_range_sub_pow_le_of_isIdempotentElem {R : Type*} [NormedRing R] {E : R}
    (hE : IsIdempotentElem E) {X : ℕ → R} {c δ : ℝ} (hEc : ‖E‖ ≤ c) (h1c : ‖(1 : R)‖ ≤ c)
    (hδ : ∀ k, ‖X k - E‖ ≤ δ) (M : ℕ) :
    ‖((List.range M).map X).prod - E ^ M‖ ≤ c * ((1 + c * δ) ^ M - 1) := by
  refine norm_prod_range_sub_pow_le_of_forall_norm_pow_le (fun k => ?_) hδ M
  rcases k with _ | k
  · simpa using h1c
  · rw [hE.pow_succ_eq]; exact hEc

/-- **Telescoping bound for a perturbed idempotent.** In a normed ring, let `E` be idempotent
with `‖E‖ ≤ c` and `‖1‖ ≤ c`, and let `‖X - E‖ ≤ δ`. Then
`‖X^M - E^M‖ ≤ c ((1 + cδ)^M - 1)`.

This is the iteration of arXiv:2103.13367, eqs. `eq:final_eq`, `eq:inequality`,
`eq:almost_done`, and `eq:finished`: `E^k = E` for `k ≥ 1` bounds every factor `E^k` by `c`, and
`‖X^k‖ ≤ c + ‖X^k - E^k‖` feeds the bound back into the telescoping sum. -/
theorem norm_pow_sub_pow_le_of_isIdempotentElem {R : Type*} [NormedRing R] {E X : R}
    (hE : IsIdempotentElem E) {c δ : ℝ} (hEc : ‖E‖ ≤ c) (h1c : ‖(1 : R)‖ ≤ c)
    (hδ : ‖X - E‖ ≤ δ) (M : ℕ) :
    ‖X ^ M - E ^ M‖ ≤ c * ((1 + c * δ) ^ M - 1) := by
  simpa [List.map_const', List.prod_replicate] using
    norm_prod_range_sub_pow_le_of_isIdempotentElem hE (X := fun _ => X) hEc h1c (fun _ => hδ) M

/-- `(1 + y)^M - 1 ≤ M y e^{M y}` for `y ≥ 0`: the last step of arXiv:2103.13367, eq.
`eq:finished`, `ε_q + ε_q² (1 + ε_q/M)^{M-2} = ε_q + ε_q² e^{ε_q} (1 + O(ε_q/M))`. -/
theorem one_add_pow_sub_one_le_mul_exp {y : ℝ} (hy : 0 ≤ y) (M : ℕ) :
    (1 + y) ^ M - 1 ≤ M * y * Real.exp (M * y) := by
  have ht : 0 ≤ (M : ℝ) * y := mul_nonneg M.cast_nonneg hy
  have h1 : (1 + y) ^ M ≤ Real.exp (M * y) := by
    calc (1 + y) ^ M ≤ Real.exp y ^ M := by
          gcongr
          linarith [Real.add_one_le_exp y]
      _ = Real.exp (M * y) := (Real.exp_natCast_mul M y).symm
  have h2 : Real.exp (M * y) - 1 ≤ M * y * Real.exp (M * y) := by
    have := Real.add_one_le_exp (-((M : ℝ) * y))
    have hprod : Real.exp (M * y) * Real.exp (-(M * y)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos ((M : ℝ) * y)]
  linarith

/-- A quantity bounded both by `C y e^{C y}` and by a constant `B` is at most `(C e^C + B) y`:
for `y ≤ 1` use the first bound, and for `y > 1` the second. This turns the explicit bounds of
arXiv:2307.01696, eq. (S9) and Lemma 1'(i), into their `O((N/q) e^{-γ q/ξ})` form. -/
theorem le_mul_of_le_mul_exp_of_le {C B v y : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hy : 0 ≤ y)
    (h₁ : v ≤ C * y * Real.exp (C * y)) (h₂ : v ≤ B) : v ≤ (C * Real.exp C + B) * y := by
  rcases le_or_gt y 1 with hy1 | hy1
  · have hexp : Real.exp (C * y) ≤ Real.exp C := Real.exp_le_exp.2 (by nlinarith only [hC, hy1])
    calc v ≤ C * y * Real.exp (C * y) := h₁
      _ ≤ C * y * Real.exp C := by gcongr
      _ ≤ (C * Real.exp C + B) * y := by nlinarith only [hB, hy]
  · have : 0 ≤ C * Real.exp C * y := by positivity
    nlinarith

section

open scoped Matrix Kronecker ComplexOrder MatrixOrder BigOperators InnerProductSpace

open Matrix


open scoped Matrix.Norms.L2Operator in
/-- **Telescoping for the trace of a product.** For a finite index type there is `K ≥ 0` such
that for every matrix `E` whose powers have norm at most `c` and all matrices `X_0, …, X_{M-1}`
within `δ` of `E`, `|Tr(X_0 ⋯ X_{M-1}) - Tr E^M| ≤ K c² (M δ) e^{c M δ}`.

arXiv:2103.13367, Supplemental Material, eqs. `final_eq` to `finished`, for a product of
different matrices (`norm_prod_range_sub_pow_le_of_forall_norm_pow_le`). -/
theorem Matrix.exists_norm_trace_prod_ofFn_sub_trace_pow_le (κ : Type*) [Fintype κ]
    [DecidableEq κ] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (E : Matrix κ κ ℂ) (c : ℝ), (∀ n : ℕ, ‖E ^ n‖ ≤ c) →
      ∀ (M : ℕ) (X : Fin M → Matrix κ κ ℂ) (δ : ℝ), (∀ k, ‖X k - E‖ ≤ δ) →
        ‖Matrix.trace (List.ofFn X).prod - Matrix.trace (E ^ M)‖ ≤
          K * c ^ 2 * (M * δ) * Real.exp (c * (M * δ)) := by
  set trL := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap κ ℂ ℂ)
  refine ⟨‖trL‖, norm_nonneg _, fun E c hE M X δ hX => ?_⟩
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hc : 0 ≤ c := (norm_nonneg _).trans (hE 0)
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hX ⟨0, hM⟩)
  set Y : ℕ → Matrix κ κ ℂ := fun n => if h : n < M then X ⟨n, h⟩ else E
  have hY : ∀ n, ‖Y n - E‖ ≤ δ := fun n => by
    simp only [Y]
    split_ifs with h
    · exact hX _
    · rw [sub_self, norm_zero]; exact hδ
  have hprod : List.ofFn X = (List.range M).map Y := by
    refine List.ext_getElem (by simp) fun i h1 _ => ?_
    have hi : i < M := by simpa using h1
    simp [Y, hi]
  have htel := norm_prod_range_sub_pow_le_of_forall_norm_pow_le hE hY M
  have hgeom := one_add_pow_sub_one_le_mul_exp (mul_nonneg hc hδ) M
  have htr : ‖Matrix.trace (List.ofFn X).prod - Matrix.trace (E ^ M)‖ ≤
      ‖trL‖ * ‖(List.ofFn X).prod - E ^ M‖ := by
    rw [← Matrix.trace_sub]
    exact trL.le_opNorm _
  rw [hprod] at htr ⊢
  calc _ ≤ ‖trL‖ * ‖((List.range M).map Y).prod - E ^ M‖ := htr
    _ ≤ ‖trL‖ * (c * ((1 + c * δ) ^ M - 1)) := by gcongr
    _ ≤ ‖trL‖ * (c * (M * (c * δ) * Real.exp (M * (c * δ)))) := by gcongr
    _ = ‖trL‖ * c ^ 2 * (M * δ) * Real.exp (c * (M * δ)) := by ring_nf

end

end NormedRingTelescoping

section ThreeOperatorPerturbation

/-!
## Perturbing a product of three bounded operators

Replacing three composable operators one at a time gives a norm estimate
for the difference of their products, as used in Nachtergaele,
arXiv:cond-mat/9410110, Lemma `commutation` (i), lines 2442--2531.

Moved from TNLean, `TNLean/Algebra/ThreeOperatorPerturbation.lean` at commit `49b78ed821`
(Apache-2.0).
-/

namespace ContinuousLinearMap
variable {𝕜 E F G W : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]
/-- Telescoping three composable operators bounds their product difference
by the three individual differences. This estimate applies without finite
dimension or completeness hypotheses. -/
theorem norm_comp_three_sub_le
    (A a : G →L[𝕜] W) (B b : F →L[𝕜] G) (C c : E →L[𝕜] F) :
    ‖A.comp (B.comp C) - a.comp (b.comp c)‖ ≤
      ‖A - a‖ * ‖B‖ * ‖C‖ + ‖a‖ * ‖B - b‖ * ‖C‖ +
        ‖a‖ * ‖b‖ * ‖C - c‖ := by
  have hId : A.comp (B.comp C) - a.comp (b.comp c) =
      (A - a).comp (B.comp C) + a.comp ((B - b).comp C) +
        a.comp (b.comp (C - c)) := by
    simp only [sub_comp, comp_sub]
    abel
  have hBound (f : G →L[𝕜] W) (g : F →L[𝕜] G) (h : E →L[𝕜] F) :
      ‖f.comp (g.comp h)‖ ≤ ‖f‖ * ‖g‖ * ‖h‖ := by
    calc
      _ ≤ ‖f‖ * (‖g‖ * ‖h‖) := (opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg f))
      _ = _ := (mul_assoc _ _ _).symm
  rw [hId]
  calc
    _ ≤ ‖(A - a).comp (B.comp C)‖ + ‖a.comp ((B - b).comp C)‖ +
        ‖a.comp (b.comp (C - c))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add (hBound _ _ _) (hBound _ _ _)) (hBound _ _ _)
end ContinuousLinearMap

namespace ContinuousLinearMap
/-- Three vanishing operator differences and bounded remaining products give
a vanishing product difference. The normed spaces may vary with the index,
and the filter is arbitrary. -/
theorem tendsto_norm_comp_three_sub_zero_of_bounds
    {ι : Type*} {l : Filter ι} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F G W : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace 𝕜 (G i)]
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace 𝕜 (W i)]
    (A a : (i : ι) → G i →L[𝕜] W i)
    (B b : (i : ι) → F i →L[𝕜] G i)
    (C c : (i : ι) → E i →L[𝕜] F i) {K : ℝ}
    (hBound : ∀ᶠ i in l, ‖B i‖ * ‖C i‖ ≤ K ∧
      ‖a i‖ * ‖C i‖ ≤ K ∧ ‖a i‖ * ‖b i‖ ≤ K)
    (hA : Filter.Tendsto (fun i => ‖A i - a i‖) l (nhds 0))
    (hB : Filter.Tendsto (fun i => ‖B i - b i‖) l (nhds 0))
    (hC : Filter.Tendsto (fun i => ‖C i - c i‖) l (nhds 0)) :
    Filter.Tendsto (fun i => ‖(A i).comp ((B i).comp (C i)) -
      (a i).comp ((b i).comp (c i))‖) l (nhds 0) := by
  have hUpper : Filter.Tendsto
      (fun i => K * (‖A i - a i‖ + ‖B i - b i‖ + ‖C i - c i‖)) l (nhds 0) := by
    simpa only [add_zero, mul_zero] using (hA.add hB |>.add hC).const_mul K
  refine squeeze_zero' (Filter.Eventually.of_forall fun i => norm_nonneg _) ?_ hUpper
  filter_upwards [hBound] with i hi
  refine (norm_comp_three_sub_le (A i) (a i) (B i) (b i) (C i) (c i)).trans ?_
  linarith [mul_le_mul_of_nonneg_left hi.1 (norm_nonneg (A i - a i)),
    mul_le_mul_of_nonneg_left hi.2.1 (norm_nonneg (B i - b i)),
    mul_le_mul_of_nonneg_right hi.2.2 (norm_nonneg (C i - c i))]
end ContinuousLinearMap

end ThreeOperatorPerturbation
