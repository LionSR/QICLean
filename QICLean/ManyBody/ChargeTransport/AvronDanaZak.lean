/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.CircleIndex
import QICLean.Analysis.Exponential.AlmostInvariantProjection
import QICLean.ManyBody.Dynamics.RapidDecay

/-!
# The Avron–Dana–Zak relation: the algebraic part

Let `Θ` be a translation along a circle, `P(Φ)` the ground state projections of a family `H_Φ`
with `H_{Φ + 2π} = H_Φ` and `Θᴴ H_Φ Θ = H_{Φ + φ}`, `φ = 2πm/n`, and `F(Φ, Φ')` the parallel
transport between them. Then `U = Θ F(φ, 0)` commutes with `P(0)`, `U^n = Θ^n F(nφ, 0)`, and the
index of `U^n` is `n` times the index of `U`. With compatible choices of the transported charges,
`T_Θ` for `Θ^n` and `T_F` for `F = F(nφ, 0)`, so that `Fᴴ T_Θ F + T_F` is the charge
`∑_{j < n} (U^j)ᴴ T_U U^j` transported by `U^n`, the index theorem for `U` shows that
`tr(P T_Θ) + tr(P T_F)` is close to an integer multiple of `n`. This is
`(p/n)(Ind_P(Θ^n) + Ind_P(F)) ∈ ℤ` in the notation of the source.

This file proves the algebraic identities of the source (the composition of the translation and the
parallel transport) from the cocycle and covariance relations, and the estimate on the traces from
the index theorem. The construction of the parallel transport, its covariance and its locality are
not proved here: see `docs/paper-gaps/bbdf_charge_transport_spin_systems.tex`, section on the
Avron–Dana–Zak relation.

## Main results

* `ManyBody.AvronDanaZak.pow_eq`, `ManyBody.AvronDanaZak.commute_pow` — Lemma `lma:Commuting TF`.
* `ManyBody.norm_trace_add_trace_sub_le` — the traces of compatible transported charges.
* `ManyBody.exists_hasRapidDecay_trace_add_trace_circle` — the Avron–Dana–Zak relation for given
  charge transports along a circle.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Section `sec: general framework`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

namespace AvronDanaZak

variable {M : Type*} [Monoid M] {Θ : M} {F : ℝ → ℝ → M} {φ : ℝ}

/-- **Covariance of the parallel transport.** If `F(a, b) Θ = Θ F(a + φ, b + φ)`, then
`F(a, b) Θ^k = Θ^k F(a + kφ, b + kφ)`. arXiv:2001.06458, Lemma `lma:covariance`, from its
one-step form. -/
theorem mul_pow_eq (hcov : ∀ a b, F a b * Θ = Θ * F (a + φ) (b + φ)) (a b : ℝ) (k : ℕ) :
    F a b * Θ ^ k = Θ ^ k * F (a + k * φ) (b + k * φ) := by
  induction k generalizing a b with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mul_assoc, hcov, mul_assoc, ih, ← mul_assoc, ← pow_succ']
    congr 2 <;> push_cast <;> ring

/-- arXiv:2001.06458, Lemma `lma:Commuting TF`, eq. `U^k`: for the parallel transport `F` with
`F(a, a) = 1`, the cocycle relation `F(a, b) F(b, c) = F(a, c)` (eq. `cocycle`) and the covariance,
`(Θ F(Φ + φ, Φ))^k = Θ^k F(Φ + kφ, Φ)`. -/
theorem pow_eq (hone : ∀ a, F a a = 1) (hcocycle : ∀ a b c, F a b * F b c = F a c)
    (hcov : ∀ a b, F a b * Θ = Θ * F (a + φ) (b + φ)) (Φ : ℝ) (k : ℕ) :
    (Θ * F (Φ + φ) Φ) ^ k = Θ ^ k * F (Φ + k * φ) Φ := by
  induction k with
  | zero => simp [hone]
  | succ k ih =>
    rw [pow_succ', ih, mul_assoc, ← mul_assoc (F _ _), mul_pow_eq hcov, mul_assoc, hcocycle,
      ← mul_assoc, ← pow_succ']
    congr 2; push_cast; ring

variable {P : ℝ → M}

/-- arXiv:2001.06458, Lemma `lma:Commuting TF`, eq. `jointU`: if `Θ P(Φ + φ) = P(Φ) Θ` and `F`
intertwines the projections, `P(a) F(a, b) = F(a, b) P(b)` (eq. `Parallel transport`), then
`U(Φ) = Θ F(Φ + φ, Φ)` commutes with `P(Φ)`. -/
theorem commute_mul (hTP : ∀ a, Θ * P (a + φ) = P a * Θ) (hFP : ∀ a b, P a * F a b = F a b * P b)
    (Φ : ℝ) : Commute (Θ * F (Φ + φ) Φ) (P Φ) := by
  change _ * _ * _ = _ * (_ * _)
  rw [mul_assoc, ← hFP, ← mul_assoc, hTP, mul_assoc]

/-- arXiv:2001.06458, proof of Theorem `thm:Covariant Index`: if `P` has period `2π` and
`nφ = 2πm`, the parallel transport `F(Φ + nφ, Φ)` commutes with `P(Φ)` (eq. `P Gauge
Invariance`). -/
theorem commute_parallelTransport (hFP : ∀ a b, P a * F a b = F a b * P b) {n : ℕ} {m : ℤ}
    (hper : ∀ a, P (a + 2 * Real.pi) = P a) (hφ : n * φ = 2 * Real.pi * m) (Φ : ℝ) :
    Commute (F (Φ + n * φ) Φ) (P Φ) := by
  have hP : P (Φ + n * φ) = P Φ := by
    rw [hφ, mul_comm]; exact (Function.Periodic.int_mul (f := P) hper m) Φ
  change _ = _
  rw [← hFP, hP]

/-- arXiv:2001.06458, proof of Theorem `thm:Covariant Index`: under the same assumptions the
translation `Θ^n` commutes with `P(Φ)`. -/
theorem commute_pow (hone : ∀ a, F a a = 1) (hcocycle : ∀ a b c, F a b * F b c = F a c)
    (hcov : ∀ a b, F a b * Θ = Θ * F (a + φ) (b + φ)) (hTP : ∀ a, Θ * P (a + φ) = P a * Θ)
    (hFP : ∀ a b, P a * F a b = F a b * P b) {n : ℕ} {m : ℤ}
    (hper : ∀ a, P (a + 2 * Real.pi) = P a) (hφ : n * φ = 2 * Real.pi * m) (Φ : ℝ) :
    Commute (Θ ^ n) (P Φ) := by
  have hU := ((commute_mul hTP hFP Φ).pow_left n)
  rw [pow_eq hone hcocycle hcov] at hU
  have hF := commute_parallelTransport hFP hper hφ Φ
  have hinv : F (Φ + n * φ) Φ * F Φ (Φ + n * φ) = 1 := by rw [hcocycle, hone]
  calc Θ ^ n * P Φ = Θ ^ n * F (Φ + n * φ) Φ * P Φ * F Φ (Φ + n * φ) := by
        rw [mul_assoc (Θ ^ n), hF.eq, mul_assoc, mul_assoc, hinv, mul_one]
    _ = P Φ * Θ ^ n := by
        rw [hU.eq, mul_assoc, mul_assoc, hinv, mul_one]

end AvronDanaZak

section Algebra

variable {n : Type*} [Fintype n] [DecidableEq n] {P U : Matrix n n ℂ} {p : ℕ} {κ : ℝ}

/-- If `U` is unitary and almost commutes with `P`, so do its powers. -/
theorem norm_pow_mul_sub_mul_pow_le (hU : U ∈ unitaryGroup n ℂ) (h : ‖U * P - P * U‖ ≤ κ)
    (j : ℕ) : ‖U ^ j * P - P * U ^ j‖ ≤ j * κ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h3 : U ^ (j + 1) * P - P * U ^ (j + 1) =
        U ^ j * (U * P - P * U) + (U ^ j * P - P * U ^ j) * U := by
      simp only [pow_succ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [CStarRing.norm_mem_unitary_mul _ (pow_mem hU j), CStarRing.norm_mul_mem_unitary _ hU]
    push_cast; linarith

/-- The trace against `P` of a conjugate `Wᴴ T W` is close to that of `T` when `W` almost commutes
with `P`. -/
theorem norm_trace_conj_sub_le (hP : IsStarProjection P) (hp : P.trace = p) {W : Matrix n n ℂ}
    (hW : W ∈ unitaryGroup n ℂ) (h : ‖W * P - P * W‖ ≤ κ) (T : Matrix n n ℂ) :
    ‖(P * (Wᴴ * T * W)).trace - (P * T).trace‖ ≤ 2 * p * κ * ‖T‖ := by
  have h3 := norm_trace_mul_commutator_le hP hp h (Wᴴ * T)
  rwa [← Matrix.mul_assoc W, show W * Wᴴ = 1 from mem_unitaryGroup_iff.mp hW,
    Matrix.one_mul, show ‖Wᴴ * T‖ = ‖T‖ from
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hW), Matrix.mul_sub,
    Matrix.trace_sub] at h3

/-- The trace against `P` of the sum of the conjugates of `T` by `U^j`, `j < k`, is close to
`k tr(P T)` when `U` almost commutes with `P`. -/
theorem norm_trace_sum_conj_pow_sub_le (hP : IsStarProjection P) (hp : P.trace = p)
    (hU : U ∈ unitaryGroup n ℂ) (h : ‖U * P - P * U‖ ≤ κ) (T : Matrix n n ℂ) (k : ℕ) :
    ‖(P * ∑ j ∈ Finset.range k, (U ^ j)ᴴ * T * U ^ j).trace - k * (P * T).trace‖ ≤
      2 * p * k ^ 2 * κ * ‖T‖ := by
  have hk : (k : ℂ) * (P * T).trace = ∑ _j ∈ Finset.range k, (P * T).trace := by simp
  rw [Matrix.mul_sum, Matrix.trace_sum, hk, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦
    norm_trace_conj_sub_le hP hp (pow_mem hU j) (norm_pow_mul_sub_mul_pow_le hU h j) T).trans ?_)
  have hκ : 0 ≤ κ := (norm_nonneg _).trans h
  have hj : ∑ j ∈ Finset.range k, (j : ℝ) ≤ k ^ 2 := by
    calc ∑ j ∈ Finset.range k, (j : ℝ) ≤ ∑ _j ∈ Finset.range k, (k : ℝ) :=
          Finset.sum_le_sum fun j hj ↦ by exact_mod_cast (Finset.mem_range.mp hj).le
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
  calc ∑ j ∈ Finset.range k, 2 * p * (j * κ) * ‖T‖
      = 2 * p * κ * ‖T‖ * ∑ j ∈ Finset.range k, (j : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ 2 * p * κ * ‖T‖ * k ^ 2 := by gcongr
    _ = _ := by ring

/-- **The traces of compatible transported charges.** Let `U` and `F` be unitary and almost
commute with a projection `P` of trace `p`, and let `Fᴴ T_Θ F + T_F` be within `ε` of
`∑_{j < N} (U^j)ᴴ T_U U^j`. Then `tr(P T_Θ) + tr(P T_F)` is close to `N tr(P T_U)`.
arXiv:2001.06458, proof of Theorem `thm:Covariant Index`, by Proposition `Prop:Additivity`. -/
theorem norm_trace_add_trace_sub_le (hP : IsStarProjection P) (hp : P.trace = p)
    (hU : U ∈ unitaryGroup n ℂ) (hUP : ‖U * P - P * U‖ ≤ κ) {F TU TΘ TF : Matrix n n ℂ}
    (hF : F ∈ unitaryGroup n ℂ) (hFP : ‖F * P - P * F‖ ≤ κ) {m : ℕ} {ε : ℝ}
    (hcompat : ‖Fᴴ * TΘ * F + TF - ∑ j ∈ Finset.range m, (U ^ j)ᴴ * TU * U ^ j‖ ≤ ε) :
    ‖(P * TΘ).trace + (P * TF).trace - m * (P * TU).trace‖ ≤
      p * ε + 2 * p * κ * ‖TΘ‖ + 2 * p * m ^ 2 * κ * ‖TU‖ := by
  have h1 := (norm_trace_projection_mul_le hP hp
    (Fᴴ * TΘ * F + TF - ∑ j ∈ Finset.range m, (U ^ j)ᴴ * TU * U ^ j)).trans
      (mul_le_mul_of_nonneg_left hcompat (Nat.cast_nonneg p))
  have h2 := norm_trace_sum_conj_pow_sub_le hP hp hU hUP TU m
  have h3 := norm_trace_conj_sub_le hP hp hF hFP TΘ
  have heq : (P * TΘ).trace + (P * TF).trace - m * (P * TU).trace =
      (P * (Fᴴ * TΘ * F + TF - ∑ j ∈ Finset.range m, (U ^ j)ᴴ * TU * U ^ j)).trace -
        ((P * (Fᴴ * TΘ * F)).trace - (P * TΘ).trace) +
        ((P * ∑ j ∈ Finset.range m, (U ^ j)ᴴ * TU * U ^ j).trace - m * (P * TU).trace) := by
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub]; ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  linarith [norm_sub_le
    ((P * (Fᴴ * TΘ * F + TF - ∑ j ∈ Finset.range m, (U ^ j)ᴴ * TU * U ^ j)).trace)
    ((P * (Fᴴ * TΘ * F)).trace - (P * TΘ).trace)]

end Algebra

/-- **The Avron–Dana–Zak relation for given charge transports.** Fix the parameters of the index
theorem on a circle and a number `N` of steps. There is a function `g` of rapid decay with the
following property. Let `U`, `Θ` and `F` transport the charge of the half circle through strips of
half width `L / 8`, see `IsChargeTransport`, by `T_U`, `T_Θ` and `T_F`, and let the choices be
compatible: `Fᴴ T_Θ F + T_F` is within `f(L)` of the charge `∑_{j < N} (U^j)ᴴ T_U U^j`
transported by `U^N`. Then `tr(P T_Θ) + tr(P T_F)` is within `g(L)` of `N k` for an integer `k`.

arXiv:2001.06458, proof of Theorem `thm:Covariant Index`, for `Θ` the translation to the power `n`,
`F = F(nφ, 0)` and `U = Θ F(φ, 0)`, so that `U^n = Θ^n F` by `AvronDanaZak.pow_eq`. The source
writes `Ind_P(Θ^n) + Ind_P(F) = Ind_P(Θ^n F) = Ind_P(U^n) = n Ind_P(U)`; the middle equality
holds only when the operators `T` of `Θ^n F` and of `U^n` are the same choice, which is the
compatibility assumed here (`Prop:Additivity` with eq. `restriction of product`).

**Scope restriction (given transports):** the source derives the charge transports of `Θ^n` and of
`F` and the compatibility of their charges from the covariance of the family `H_Φ`; here they are
hypotheses. The terms of the Hamiltonian commute with the total charge, as in
`exists_hasRapidDecay_trace_transportedCharge_circle`. See
`docs/paper-gaps/bbdf_charge_transport_spin_systems.tex`. -/
theorem exists_hasRapidDecay_trace_add_trace_circle {w γ : ℝ} (hγ0 : 0 < γ)
    (hγ : 2 * w < γ) {p : ℕ} (hp1 : 1 ≤ p) (R vR : ℕ) (b₀ Kg m : ℝ) (kg Rq : ℕ)
    {f : ℕ → ℝ} (hf : HasRapidDecay f) (C C₁ : ℝ) (D N : ℕ) :
    ∃ g : ℕ → ℝ, HasRapidDecay g ∧ ∀ (L : ℕ) [NeZero L] {V : Type*} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} {π : V → ZMod L}
      {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {ι : Type*} [Fintype ι] {T : ι → Finset V} {Φ : Interaction X T}
      {q : Finset V → Matrix (Config X) (Config X) ℂ}
      {P U Θ F TU TU' TΘ TΘ' TF TF' : Matrix (Config X) (Config X) ℂ},
      (∀ x y, ((π y - π x).valMinAbs.natAbs : ℕ∞) ≤ G.edist x y) →
      (Fintype.card V : ℝ) ≤ C * (1 + L) ^ D →
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      IsLocalCharge (supportedOperators X) q → HasChargeRange G q Rq →
      (∀ Z, ‖q Z‖ ≤ m) → (∀ i, Commute (Φ.term i) (totalCharge q Finset.univ)) →
      IsLowEnergyPatch Φ.hamiltonian P w γ → P.trace = p →
      IsChargeTransport G (totalCharge q (circleHalf π 0)) (circleStrip π 0 (L / 8))
        (circleStrip π ((L / 2 : ℕ) : ZMod L) (L / 8)) f L C₁ P U TU TU' →
      IsChargeTransport G (totalCharge q (circleHalf π 0)) (circleStrip π 0 (L / 8))
        (circleStrip π ((L / 2 : ℕ) : ZMod L) (L / 8)) f L C₁ P Θ TΘ TΘ' →
      IsChargeTransport G (totalCharge q (circleHalf π 0)) (circleStrip π 0 (L / 8))
        (circleStrip π ((L / 2 : ℕ) : ZMod L) (L / 8)) f L C₁ P F TF TF' →
      ‖Fᴴ * TΘ * F + TF - ∑ j ∈ Finset.range N, (U ^ j)ᴴ * TU * U ^ j‖ ≤ f L →
      ∃ k : ℤ, ‖(P * TΘ).trace + (P * TF).trace - N * k‖ ≤ g L := by
  obtain ⟨g, hg, h⟩ := exists_hasRapidDecay_trace_transportedCharge_circle hγ0 hγ hp1 R vR b₀ Kg m
    kg Rq hf C C₁ D
  set K : ℝ := 2 * p * (1 + N ^ 2) * (|C₁| * |C|) with hK
  refine ⟨fun L ↦ p * |f L| + K * (((L : ℝ) + 1) ^ D * |f L|) + N * |g L|,
    ((hf.abs.const_mul _).add ((hf.abs.pow_mul D).const_mul K)).add (hg.abs.const_mul _), ?_⟩
  intro L _ V _ _ G π X _ _ ι _ T Φ q P U Θ F TU TU' TΘ TΘ' TF TF' hπ hV hΦ hHerm hq hqR hm hcons hP
    hp hU hΘ hF hcompat
  obtain ⟨k, hk⟩ := h L hπ hV hΦ hHerm hq hqR hm hcons hP hp hU
  refine ⟨k, ?_⟩
  have hPs := hP.isStarProjection
  have hκ : ‖U * P - P * U‖ ≤ |f L| := hU.norm_commutator_le.trans (le_abs_self _)
  have hκF : ‖F * P - P * F‖ ≤ |f L| := hF.norm_commutator_le.trans (le_abs_self _)
  have hVC : |C₁| * Fintype.card V ≤ |C₁| * (|C| * (1 + L) ^ D) :=
    mul_le_mul_of_nonneg_left (hV.trans (by gcongr; exact le_abs_self C)) (abs_nonneg _)
  have hTΘ : ‖TΘ‖ ≤ |C₁| * (|C| * (1 + L) ^ D) :=
    (hΘ.norm_minus_le.trans (by gcongr; exact le_abs_self C₁)).trans hVC
  have hTU : ‖TU‖ ≤ |C₁| * (|C| * (1 + L) ^ D) :=
    (hU.norm_minus_le.trans (by gcongr; exact le_abs_self C₁)).trans hVC
  have halg := norm_trace_add_trace_sub_le hPs hp hU.mem_unitaryGroup hκ hF.mem_unitaryGroup hκF
    (hcompat.trans (le_abs_self _))
  have heq : (P * TΘ).trace + (P * TF).trace - N * k =
      ((P * TΘ).trace + (P * TF).trace - N * (P * TU).trace) + N * ((P * TU).trace - k) := by ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_natCast]
  have hfa := abs_nonneg (f L)
  have hB : |C₁| * (|C| * (1 + (L : ℝ)) ^ D) = |C₁| * |C| * (((L : ℝ) + 1) ^ D) := by ring
  have h1 : 2 * p * |f L| * ‖TΘ‖ + 2 * p * N ^ 2 * |f L| * ‖TU‖ ≤
      K * (((L : ℝ) + 1) ^ D * |f L|) := by
    rw [hB] at hTΘ hTU
    calc 2 * p * |f L| * ‖TΘ‖ + 2 * p * N ^ 2 * |f L| * ‖TU‖
        ≤ 2 * p * |f L| * (|C₁| * |C| * (((L : ℝ) + 1) ^ D)) +
            2 * p * N ^ 2 * |f L| * (|C₁| * |C| * (((L : ℝ) + 1) ^ D)) := by gcongr
      _ = _ := by rw [hK]; ring
  have h2 : (N : ℝ) * ‖(P * TU).trace - k‖ ≤ N * |g L| := by
    gcongr; exact hk.trans (le_abs_self _)
  linarith

end ManyBody
