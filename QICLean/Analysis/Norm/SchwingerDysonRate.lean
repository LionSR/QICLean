/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Module.SchwingerDysonTelescoping
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# The rate in the Schwinger–Dyson telescoping

If the functional `ω` is bounded by a submultiplicative function `ν`, the boundary term in
`SchwingerDyson.truncatedWeight_derivation` is at most `ν S ^ K / K! · ν (f D S)`. This gives
the rate of convergence of the lattice bootstrap on a finite lattice
(`docs/conjectures/lattice_bootstrap.md`).

The series `ω' f = ∑ₖ (-1)^k/k! ω (f S^k)` then converges (`SchwingerDyson.weight`). It vanishes
on derivatives when `ω` satisfies all Schwinger–Dyson equations
(`SchwingerDyson.weight_derivation`), and `ω f = ∑ₖ ω' (f S^k) / k!`
(`SchwingerDyson.eq_tsum_weight`): formally `ω' = ω(· e^{-S})` and `ω = ω'(· e^{S})`.
-/

@[expose] public section

namespace SchwingerDyson

variable {𝕜 A : Type*} [RCLike 𝕜] [CommRing A] [Algebra 𝕜 A]

theorem le_pow_mul_of_submultiplicative (ν : A → ℝ) (hν0 : ∀ a, 0 ≤ ν a)
    (hνmul : ∀ a b, ν (a * b) ≤ ν a * ν b) (S g : A) (k : ℕ) :
    ν (S ^ k * g) ≤ ν S ^ k * ν g := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc ν (S ^ (k + 1) * g) = ν (S * (S ^ k * g)) := by rw [pow_succ', mul_assoc]
      _ ≤ ν S * ν (S ^ k * g) := hνmul _ _
      _ ≤ ν S * (ν S ^ k * ν g) := mul_le_mul_of_nonneg_left ih (hν0 S)
      _ = ν S ^ (k + 1) * ν g := by ring

/-- **The rate.** If `‖ω a‖ ≤ ν a` for a nonnegative submultiplicative `ν`, and the
Schwinger–Dyson equations hold for `g = S^k f`, `k ≤ K`, then
`‖ω'_K (D f)‖ ≤ ν S ^ K / K! · ν (f D S)`. -/
theorem norm_truncatedWeight_derivation_le (ω : A →ₗ[𝕜] 𝕜) (D : Derivation 𝕜 A A) (S f : A)
    (K : ℕ) (ν : A → ℝ) (hω : ∀ a, ‖ω a‖ ≤ ν a) (hν0 : ∀ a, 0 ≤ ν a)
    (hνmul : ∀ a b, ν (a * b) ≤ ν a * ν b)
    (hSD : ∀ k ≤ K, ω (D (S ^ k * f) + S ^ k * f * D S) = 0) :
    ‖truncatedWeight ω S K (D f)‖ ≤ ν S ^ K / K.factorial * ν (f * D S) := by
  rw [truncatedWeight_derivation ω D S f K hSD, norm_mul, norm_neg, norm_div, norm_pow, norm_neg,
    norm_one, one_pow, RCLike.norm_natCast, div_mul_eq_mul_div, div_mul_eq_mul_div]
  have hK : (0 : ℝ) < K.factorial := by exact_mod_cast Nat.factorial_pos K
  rw [div_le_div_iff_of_pos_right hK, one_mul, mul_assoc]
  calc ‖ω (S ^ K * (f * D S))‖ ≤ ν (S ^ K * (f * D S)) := hω _
    _ ≤ ν S ^ K * ν (f * D S) := le_pow_mul_of_submultiplicative ν hν0 hνmul S _ K

/-! ### The full weight -/

theorem norm_apply_mul_pow_le (ω : A →ₗ[𝕜] 𝕜) (S : A) (ν : A → ℝ) (hω : ∀ a, ‖ω a‖ ≤ ν a)
    (hν0 : ∀ a, 0 ≤ ν a) (hνmul : ∀ a b, ν (a * b) ≤ ν a * ν b) (f : A) (k : ℕ) :
    ‖ω (f * S ^ k)‖ ≤ ν f * ν S ^ k := by
  calc ‖ω (f * S ^ k)‖ ≤ ν (S ^ k * f) := by rw [mul_comm]; exact hω _
    _ ≤ ν S ^ k * ν f := le_pow_mul_of_submultiplicative ν hν0 hνmul S f k
    _ = ν f * ν S ^ k := mul_comm _ _

section Weight

/-! The weight converges as soon as `ω (f S^k)` grows at most exponentially in `k`:
`‖ω (f S^k)‖ ≤ C f · R^k`. A bound by a submultiplicative `ν` gives this with `C = ν`,
`R = ν S` (`SchwingerDyson.norm_apply_mul_pow_le`). -/

variable (ω : A →ₗ[𝕜] 𝕜) (S : A) (R : ℝ) (C : A → ℝ) (hR : 0 ≤ R)
  (hC : ∀ f k, ‖ω (f * S ^ k)‖ ≤ C f * R ^ k)
include hC

theorem summable_weight (f : A) :
    Summable fun k : ℕ ↦ ((-1) ^ k / k.factorial : 𝕜) * ω (f * S ^ k) := by
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial R).mul_left (C f))
    fun k ↦ ?_
  rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, RCLike.norm_natCast]
  calc 1 / (k.factorial : ℝ) * ‖ω (f * S ^ k)‖ ≤ 1 / k.factorial * (C f * R ^ k) :=
        mul_le_mul_of_nonneg_left (hC f k) (by positivity)
    _ = C f * (R ^ k / k.factorial) := by ring

omit hC in
/-- The weight `ω' f = ∑ₖ (-1)^k/k! ω (f S^k)`, formally `ω (f e^{-S})`. -/
noncomputable def weight (f : A) : 𝕜 := ∑' k : ℕ, ((-1) ^ k / k.factorial : 𝕜) * ω (f * S ^ k)

/-- The weight as a linear functional, when `ω (f S^k)` grows at most exponentially in `k`. -/
noncomputable def weightLinear : A →ₗ[𝕜] 𝕜 where
  toFun := weight ω S
  map_add' f g := by
    simp only [weight, add_mul, map_add, mul_add]
    exact (summable_weight ω S R C hC f).tsum_add (summable_weight ω S R C hC g)
  map_smul' c f := by
    simp only [weight, smul_mul_assoc, map_smul, smul_eq_mul, RingHom.id_apply]
    rw [← tsum_mul_left]; congr 1; funext k; ring

theorem weightLinear_apply (f : A) : weightLinear ω S R C hC f = weight ω S f := rfl

/-- **The weight vanishes on derivatives** when `ω` satisfies every Schwinger–Dyson equation
`ω (D g + g D S) = 0`: the boundary term `ω (S^K f D S) / K!` of
`SchwingerDyson.truncatedWeight_derivation` is at most `C (f D S) R^K / K!`. -/
theorem weight_derivation (D : Derivation 𝕜 A A) (hSD : ∀ g, ω (D g + g * D S) = 0) (f : A) :
    weight ω S (D f) = 0 := by
  have hsum := (summable_weight ω S R C hC (D f)).hasSum.tendsto_sum_nat
  have hlim : Filter.Tendsto (fun K ↦ truncatedWeight ω S K (D f)) Filter.atTop
      (nhds (weight ω S (D f))) := (hsum.comp (Filter.tendsto_add_atTop_nat 1))
  have hbound (K : ℕ) : ‖truncatedWeight ω S K (D f)‖ ≤ C (f * D S) * (R ^ K / K.factorial) := by
    rw [truncatedWeight_derivation ω D S f K fun k _ ↦ hSD _, norm_mul, norm_neg, norm_div,
      norm_pow, norm_neg, norm_one, one_pow, RCLike.norm_natCast,
      show S ^ K * f * D S = f * D S * S ^ K by ring]
    calc 1 / (K.factorial : ℝ) * ‖ω (f * D S * S ^ K)‖
        ≤ 1 / K.factorial * (C (f * D S) * R ^ K) :=
          mul_le_mul_of_nonneg_left (hC _ K) (by positivity)
      _ = C (f * D S) * (R ^ K / K.factorial) := by ring
  have hzero : Filter.Tendsto (fun K ↦ truncatedWeight ω S K (D f)) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm hbound ?_
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop R).const_mul (C (f * D S))
  exact tendsto_nhds_unique hlim hzero

include hR in
/-- **Inversion:** `ω f = ∑ₖ ω' (f S^k) / k!`, formally `ω f = ω' (f e^{S})`. -/
theorem eq_tsum_weight (f : A) :
    ω f = ∑' k : ℕ, (1 / k.factorial : 𝕜) * weight ω S (f * S ^ k) := by
  set a : ℕ → ℕ → 𝕜 := fun j k ↦
    ((-1) ^ j / j.factorial : 𝕜) * (1 / k.factorial) * ω (f * S ^ (j + k)) with ha
  have hnorm : Summable fun j : ℕ ↦ ‖R ^ j / (j.factorial : ℝ)‖ :=
    (Real.summable_pow_div_factorial R).congr fun j ↦
      (Real.norm_of_nonneg (div_nonneg (pow_nonneg hR j) (Nat.cast_nonneg _))).symm
  have hbound : Summable fun p : ℕ × ℕ ↦ C f * ((R ^ p.1 / p.1.factorial) *
      (R ^ p.2 / p.2.factorial)) :=
    (summable_mul_of_summable_norm (R := ℝ) hnorm hnorm).mul_left (C f)
  have hsum : Summable (Function.uncurry a) := by
    refine Summable.of_norm_bounded hbound fun p ↦ ?_
    simp only [Function.uncurry, ha, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
      RCLike.norm_natCast]
    calc 1 / (p.1.factorial : ℝ) * (1 / p.2.factorial) * ‖ω (f * S ^ (p.1 + p.2))‖
        ≤ 1 / p.1.factorial * (1 / p.2.factorial) * (C f * R ^ (p.1 + p.2)) :=
          mul_le_mul_of_nonneg_left (hC f _) (by positivity)
      _ = C f * ((R ^ p.1 / p.1.factorial) * (R ^ p.2 / p.2.factorial)) := by
          rw [pow_add]; ring
  -- sum over `k` first
  have h1 : ∑' k : ℕ, (1 / k.factorial : 𝕜) * weight ω S (f * S ^ k) = ∑' k, ∑' j, a j k := by
    congr 1; funext k
    rw [weight, ← tsum_mul_left]; congr 1; funext j
    rw [ha]; simp only [mul_assoc, ← pow_add, add_comm k j]; ring
  -- sum along the antidiagonals
  have h2 : ∑' p : ℕ × ℕ, Function.uncurry a p = ω f := by
    have hs' : Summable fun c ↦
        Function.uncurry a (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ) c) :=
      (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).summable_iff.mpr hsum
    rw [← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq, hs'.tsum_sigma]
    have hm (m : ℕ) : ∑' x : Finset.antidiagonal m,
        Function.uncurry a (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd ⟨m, x⟩) =
        if m = 0 then ω f else 0 := by
      simp only [Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
      rw [Finset.tsum_subtype (Finset.antidiagonal m) (fun x ↦ Function.uncurry a x)]
      rw [show (∑ x ∈ Finset.antidiagonal m, Function.uncurry a x) =
          ∑ x ∈ Finset.antidiagonal m, a x.1 x.2 from rfl,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k ↦ a j k)]
      have hjk : ∀ j ∈ Finset.range (m + 1), a j (m - j) =
          ((-1) ^ j / j.factorial : 𝕜) * (1 / (m - j).factorial) * ω (f * S ^ m) := by
        intro j hj
        rw [ha]; simp only; rw [Nat.add_sub_cancel' (Finset.mem_range_succ_iff.mp hj)]
      rw [Finset.sum_congr rfl hjk, ← Finset.sum_mul, sum_neg_one_pow_div_factorial]
      split_ifs with h <;> simp [h]
    simp_rw [hm]
    rw [tsum_ite_eq]
  rw [h1, hsum.tsum_comm, ← h2]; exact hsum.tsum_prod

end Weight

end SchwingerDyson
