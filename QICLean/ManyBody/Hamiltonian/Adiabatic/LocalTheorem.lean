/-
Copyright (c) 2027 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.AlmostLocal.SiteChain
public import QICLean.ManyBody.Hamiltonian.Adiabatic.Expansion
import QICLean.Analysis.Calculus.PowerRemainder
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval
import QICLean.Analysis.Real.StretchedExponential
import QICLean.ManyBody.Dynamics.DecayFunction.Stretched
import QICLean.ManyBody.Dynamics.DecayPropagationLocalization
import QICLean.ManyBody.Hamiltonian.Adiabatic.Step
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The adiabatic theorem for local observables

Let `H(s) = ∑_k Ψ(s)_k`, `s ∈ [0, 1]`, be a smooth path of gapped Hamiltonians of a lattice system
whose terms and their derivatives decay, and let `i ε U' = H U`. For a large system the evolved
state is far in norm from the instantaneous spectral patch. Its expectation values of a local
observable are nevertheless those of a state in the patch, up to `C |X|² ‖O‖ ε`, where the constant
does not depend on the size of the system. At a time at which the derivatives of `H` vanish the
error is `C_m |X|² ‖O‖ ε^m`.

The superadiabatic expansion gives an evolution that follows the patch exactly and whose generator
differs from that of `U` by `ε^N` times an extensive operator. By the Lieb–Robinson bound only the
terms within a distance of order `ε^{-1/α}` of the observable contribute to the difference of its
two evolutions, which costs `ε^{-D/α}` in dimension `D`.

## Main results

* `ManyBody.norm_conj_sub_conj_le_of_commutator` — comparison of two evolutions of one observable.
* `ManyBody.LatticeSystem.AdiabaticPath.exists_intertwining` — the theorem for a path of chains.
* `ManyBody.LatticeSystem.exists_adiabatic_intertwining` — the theorem for a path of interactions,
  as a comparison of two evolutions of an observable.
* `ManyBody.LatticeSystem.exists_adiabatic_expectation` — the same for the expectation values in a
  state.

## References

* Bachmann, De Roeck and Fraas, arXiv:1705.02838, Theorem `thm:mainVector`.
-/

@[expose] public section

open Matrix MeasureTheory Set SpectralFilter
open scoped Matrix.Norms.L2Operator

namespace ManyBody

section Comparison

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Comparison of two evolutions of one observable.** The difference is controlled by the
commutators of the difference of the generators with the observable evolved by the first evolution
from `s` back to `r`. Bachmann, De Roeck and Fraas, arXiv:1705.02838, eq. `Duhamel 1`. -/
theorem norm_conj_sub_conj_le_of_commutator {G K U V : ℝ → Matrix n n ℂ}
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, (G t).IsHermitian) (hK : ∀ t ∈ Icc (0 : ℝ) 1, (K t).IsHermitian)
    (hU0 : U 0 = 1) (hV0 : V 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt U (Complex.I • (G t * U t)) (Icc 0 1) t)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt V (Complex.I • (K t * V t)) (Icc 0 1) t)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (O : Matrix n n ℂ) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ r ∈ Icc (0 : ℝ) 1, ‖(K r - G r) * ((U s * (U r)ᴴ)ᴴ * O * (U s * (U r)ᴴ)) -
      ((U s * (U r)ᴴ)ᴴ * O * (U s * (U r)ᴴ)) * (K r - G r)‖ ≤ c) :
    ‖(U s)ᴴ * O * U s - (V s)ᴴ * O * V s‖ ≤ c := by
  have hUu {t} (ht : t ∈ Icc (0 : ℝ) 1) :=
    MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc hG hU0 hU ht
  have hVu {t} (ht : t ∈ Icc (0 : ℝ) 1) :=
    MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc hK hV0 hV ht
  have hUU {t} (ht : t ∈ Icc (0 : ℝ) 1) : U t * (U t)ᴴ = 1 := mem_unitaryGroup_iff.mp (hUu ht)
  have hUU' {t} (ht : t ∈ Icc (0 : ℝ) 1) : (U t)ᴴ * U t = 1 := mem_unitaryGroup_iff'.mp (hUu ht)
  set C := (U s)ᴴ * O * U s with hC
  set W : ℝ → Matrix n n ℂ := fun r ↦ (U r)ᴴ * 1 * V r with hW
  set L : ℝ → Matrix n n ℂ := fun r ↦ (U r)ᴴ * (K r - G r) * U r with hL
  have hLh {r} (hr : r ∈ Icc (0 : ℝ) 1) : (L r).IsHermitian :=
    isHermitian_conjTranspose_mul_mul _ ((hK r hr).sub (hG r hr))
  have hWd {r} (hr : r ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt W (Complex.I • (L r * W r)) (Icc 0 1) r := by
    refine (MatrixEvolution.hasDerivWithinAt_conjTranspose_mul_mul (hG r hr) (hU r hr)
      (hasDerivWithinAt_const r _ 1) (hV r hr)).congr_deriv ?_
    have h1 : L r * W r = (U r)ᴴ * (K r - G r) * (U r * (U r)ᴴ) * V r := by
      simp only [hL, hW, mul_one, mul_assoc]
    rw [h1, hUU hr, mul_one, one_mul, mul_one, add_zero, mul_smul_comm, smul_mul_assoc]
  have hWu {r} (hr : r ∈ Icc (0 : ℝ) 1) : W r ∈ unitaryGroup n ℂ := by
    rw [hW]
    have h1 : (U r)ᴴ * V r ∈ unitaryGroup n ℂ := mul_mem (Unitary.star_mem (hUu hr)) (hVu hr)
    simpa only [mul_one] using h1
  have hd (r) (hr : r ∈ Icc (0 : ℝ) 1) := MatrixEvolution.hasDerivWithinAt_conjTranspose_mul_mul
    (hLh hr) (hWd hr) (hasDerivWithinAt_const r _ C) (hWd hr)
  have h := norm_sub_le_integral_of_hasDerivWithinAt_Icc (φ := fun _ ↦ c) hd continuous_const
    (fun r hr ↦ ?_) hs
  · have h1 : (W s)ᴴ * C * W s = (V s)ᴴ * O * V s := by
      calc (W s)ᴴ * C * W s = (V s)ᴴ * (U s * (U s)ᴴ) * O * (U s * (U s)ᴴ) * V s := by
            simp only [hW, hC, mul_one, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
        _ = _ := by rw [hUU hs, mul_one, mul_one]
    rw [h1, show (W 0)ᴴ * C * W 0 = C by simp [hW, hU0, hV0], norm_sub_rev] at h
    refine h.trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    exact mul_le_of_le_one_left hc0 hs.2
  · rw [MatrixEvolution.norm_conjTranspose_mul_mul_eq (hWu hr) (hWu hr), add_zero, norm_smul,
      Complex.norm_I, one_mul, norm_sub_rev]
    refine le_trans (le_of_eq ?_) (hc r hr)
    refine Eq.trans (congrArg norm ?_)
      (MatrixEvolution.norm_conjTranspose_mul_mul_eq (hUu hr) (hUu hr) _)
    calc L r * C - C * L r
        = (U r)ᴴ * (K r - G r) * U r * C * ((U r)ᴴ * U r) -
          ((U r)ᴴ * U r) * C * ((U r)ᴴ * (K r - G r) * U r) := by
            rw [hUU' hr, one_mul, mul_one]
      _ = _ := by
            simp only [hC, conjTranspose_mul, conjTranspose_conjTranspose, mul_sub, sub_mul,
              mul_assoc]

end Comparison

/-- **The radius of the light cone in the time `1 / ε`.** Beyond the radius `L` the stretched
exponential beats the growth `e^{v / ε}`, and a power of `ε` beats the number of sites within the
distance `2 L + 1`. -/
theorem exists_lightCone_radius {C v c α : ℝ} (hC : 0 ≤ C) (hv : 0 ≤ v) (hc : 0 < c) (hα : 0 < α)
    (hα1 : α ≤ 1) (D q : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∃ L : ℕ,
      (∀ l, L ≤ l → C * Real.exp (v / ε - c * (l : ℝ) ^ α) ≤ K / ((l : ℝ) + 1) ^ q) ∧
      ∀ N m : ℕ, (D : ℝ) ≤ α * (N - m) → ε ^ N * (2 * (L : ℝ) + 2) ^ D ≤ K * ε ^ m := by
  obtain ⟨M, hM, hMl⟩ := Real.exists_pow_mul_exp_neg_rpow_le (half_pos hc) hα hα1 q
  set a := 2 * (2 * v / c) ^ α⁻¹ + 4 with ha
  have ha0 : 0 ≤ a := by positivity
  refine ⟨C * M + a ^ D, by positivity, fun ε hε ↦ ?_⟩
  have hε0 := hε.1
  refine ⟨⌈(2 * v / c / ε) ^ α⁻¹⌉₊, fun l hl ↦ ?_, fun N m hN ↦ ?_⟩
  · have h1 : 2 * v / c / ε ≤ (l : ℝ) ^ α := by
      have h2 : (2 * v / c / ε) ^ α⁻¹ ≤ (l : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hl)
      have h3 := Real.rpow_le_rpow (by positivity) h2 hα.le
      rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα.ne', Real.rpow_one] at h3
    have h2 : v / ε - c * (l : ℝ) ^ α ≤ -(c / 2 * (l : ℝ) ^ α) := by
      have h3 := mul_le_mul_of_nonneg_left h1 (half_pos hc).le
      have h4 : c / 2 * (2 * v / c / ε) = v / ε := by field_simp
      linarith
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ C * Real.exp (-(c / 2 * (l : ℝ) ^ α)) * ((l : ℝ) + 1) ^ q := by gcongr
      _ = C * (((l : ℝ) + 1) ^ q * Real.exp (-(c / 2 * (l : ℝ) ^ α))) := by ring
      _ ≤ C * M := by gcongr; exact hMl l
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · set x := ε ^ (-α⁻¹) with hx
    have hx1 : 1 ≤ x := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε0 hε.2
      (neg_nonpos.mpr (inv_nonneg.mpr hα.le))
    have h1 : 2 * (⌈(2 * v / c / ε) ^ α⁻¹⌉₊ : ℝ) + 2 ≤ a * x := by
      have h2 := (Nat.ceil_lt_add_one (show 0 ≤ (2 * v / c / ε) ^ α⁻¹ by positivity)).le
      have h3 : (2 * v / c / ε) ^ α⁻¹ = (2 * v / c) ^ α⁻¹ * x := by
        rw [div_eq_mul_inv _ ε, Real.mul_rpow (by positivity) (by positivity), hx,
          Real.rpow_neg hε0.le, Real.inv_rpow hε0.le]
      rw [ha]
      linarith
    have h4 : ε ^ N * x ^ D ≤ ε ^ m := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul hε0.le, ← Real.rpow_add hε0]
      refine Real.rpow_le_rpow_of_exponent_ge hε0 hε.2 ?_
      have h5 : α⁻¹ * (D : ℝ) ≤ N - m := by
        rw [inv_mul_le_iff₀ hα]; exact hN
      linarith
    calc _ ≤ ε ^ N * (a * x) ^ D := by gcongr
      _ = a ^ D * (ε ^ N * x ^ D) := by rw [mul_pow]; ring
      _ ≤ a ^ D * ε ^ m := by gcongr
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact le_add_of_nonneg_left (by positivity)

namespace LatticeSystem

universe uJ uV un uk

/-- **The spread of an observable between two times.** The evolution from `r` to `s` of an
interaction with decay constant `b` spreads an observable as `e^{2 C b - c l^α}`. -/
theorem exists_norm_propagator_between_sub_le (κ : ℝ) (D : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {c α : ℝ}, 0 < c → 0 < α → α ≤ 1 → ∀ {S : LatticeSystem.{uV, un}}, S.HasBallGrowth κ D →
      ∀ {ι : Type uk} [Fintype ι] {T : ι → Finset S.V} (Φ : ℝ → LocalInteraction S.region T)
        (β : ι → ℝ) {b : ℝ}, 0 ≤ b →
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian) →
        (∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1)) →
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ‖(Φ t).term k‖ ≤ β k) →
        HasDecayBound S.graph T β (stretchedDecayFunction c α (D + 2)) b →
        ∀ {U : ℝ → S.Op}, U 0 = 1 →
        (∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t) →
        ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ X : Finset S.V, ∀ A ∈ S.region X, ∀ l : ℕ,
          ‖(U s * (U r)ᴴ)ᴴ * A * (U s * (U r)ᴴ) - S.expect (graphNeighborhood S.graph X l)
            ((U s * (U r)ᴴ)ᴴ * A * (U s * (U r)ᴴ))‖ ≤
              ‖A‖ * X.card * (C * Real.exp (C * b - c * (l : ℝ) ^ α)) := by
  obtain ⟨N, C, -, hC, hF⟩ := exists_isDecayFunction_stretchedDecayFunction.{uV} κ D
  refine ⟨4 * |κ| / C + 2 * C, by positivity, ?_⟩
  intro c α hc hα hα1 S hS ι _ T Φ β b hb hh hcont hβ hdec U hU0 hU r hr s hs X A hA l
  have hHh (t) (ht : t ∈ Icc (0 : ℝ) 1) : (Φ t).hamiltonian.IsHermitian := by
    rw [LocalInteraction.hamiltonian, Matrix.IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (hh t ht k).eq
  have hUr : U r * (U r)ᴴ = 1 := mem_unitaryGroup_iff.mp
    (MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc hHh hU0 hU hr)
  have hpath (t) (ht : t ∈ Icc (0 : ℝ) 1) : r + t * (s - r) ∈ Icc (0 : ℝ) 1 := by
    have h1 : r + t * (s - r) = (1 - t) * r + t * s := by ring
    rw [h1]
    constructor
    · have := mul_nonneg (sub_nonneg.mpr ht.2) hr.1
      have := mul_nonneg ht.1 hs.1
      linarith
    · have := mul_le_mul_of_nonneg_left hr.2 (sub_nonneg.mpr ht.2)
      have := mul_le_mul_of_nonneg_left hs.2 ht.1
      linarith
  have hsr : |s - r| ≤ 1 := abs_le.mpr ⟨by linarith [hr.2, hs.1], by linarith [hr.1, hs.2]⟩
  let Φ' : ℝ → LocalInteraction S.region T := fun t ↦
    { term := fun k ↦ ((s - r : ℝ) : ℂ) • (Φ (r + t * (s - r))).term k
      mem := fun k ↦ (S.region (T k)).smul_mem ((Φ _).mem k) _ }
  have hΦ' (t) : (Φ' t).hamiltonian = ((s - r : ℝ) : ℂ) • (Φ (r + t * (s - r))).hamiltonian :=
    Finset.smul_sum.symm
  have h := norm_propagator_sub_regionExpectation_le (𝓡 := S.region) (𝓕 := S.field)
    (E := S.expect) S.graph (hF S.graph hS.card_sphere_le c α hc.le hα hα1) hC Φ' β hb
    (fun t ht k ↦ ?_) (fun k ↦ ?_) (fun t ht k ↦ ?_) hdec
    (fun t ↦ U (r + t * (s - r)) * (U r)ᴴ) (by simpa using hUr) (fun t ht ↦ ?_)
    (D := graphNeighborhood S.graph X l) subset_graphNeighborhood hA (right_mem_Icc.mpr zero_le_one)
  · simp only [one_mul, mul_one, add_sub_cancel] at h
    refine h.trans ?_
    have hE : (Real.exp (2 * b * C) - 1) / C ≤ Real.exp (2 * b * C) / C :=
      div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hC.le
    calc _ ≤ 2 * ‖A‖ * (Real.exp (2 * b * C) / C) *
          (X.card * (2 * |κ| * Real.exp (-(c * (l : ℝ) ^ α)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hE (by positivity))
            (sum_stretchedDecayFunction_neighborhood_le hc.le hα.le hS.card_sphere_le X l)
            (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
              stretchedDecayFunction_nonneg _ _ _ _) (by positivity)
      _ = ‖A‖ * X.card * (4 * |κ| / C * Real.exp (2 * C * b - c * (l : ℝ) ^ α)) := by
          rw [sub_eq_add_neg, Real.exp_add, show 2 * b * C = 2 * C * b by ring]
          ring
      _ ≤ _ := by
          gcongr
          · exact le_add_of_nonneg_right (by positivity)
          · exact le_add_of_nonneg_left (by positivity)
  · exact (hh _ (hpath t ht) k).smul (Complex.conj_ofReal (s - r))
  · exact ((hcont k).comp (by fun_prop) fun t ht ↦ hpath t ht).fun_const_smul ((s - r : ℝ) : ℂ)
  · change ‖((s - r : ℝ) : ℂ) • (Φ (r + t * (s - r))).term k‖ ≤ β k
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hsr).trans (hβ _ (hpath t ht) k)
  · have hg : HasDerivWithinAt (fun t : ℝ ↦ r + t * (s - r)) (s - r) (Icc 0 1) t := by
      simpa using (((hasDerivAt_id t).mul_const (s - r)).const_add r).hasDerivWithinAt
    refine ((HasDerivWithinAt.scomp t (hU _ (hpath t ht)) hg fun t ht ↦ hpath t ht).mul_const
      (U r)ᴴ).congr_deriv ?_
    rw [hΦ', ← Complex.coe_smul]
    simp only [smul_mul_assoc, mul_assoc]
    rw [smul_comm]

namespace AdiabaticPath

variable {J : Type uJ} {S : J → LatticeSystem.{uV, un}} {κ : ℝ} {D : ℕ} {δ : ℝ} {Z : Set ℝ} {N : ℕ}
  {G G' : Chain S Unit} {P : (j : J) → ℝ → (S j).Op}

/-- **The adiabatic theorem for local observables, for a path of chains.** The evolution `U` of the
Hamiltonian is assumed to spread a local observable in the time `1 / ε` by at most
`C₀ e^{v / ε - c l^α}`. There is a unitary `W(s)` carrying the patch at time `0` to the patch at
time `s` such that the evolutions of a local observable by `U(s)` and `W(s)` are close. -/
theorem exists_intertwining (h : AdiabaticPath S κ D δ Z N G G' P) (h0 : (0 : ℝ) ∈ Z) {ε : J → ℝ}
    (hε : ∀ j, ε j ∈ Ioc (0 : ℝ) 1) {U : (j : J) → ℝ → (S j).Op} (hU0 : ∀ j, U j 0 = 1)
    (hU : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (U j)
      (Complex.I • ((((-(ε j)⁻¹ : ℝ) : ℂ) • chainSum G j s) * U j s)) (Icc 0 1) s)
    {C₀ v c α : ℝ} (hC₀ : 0 ≤ C₀) (hv : 0 ≤ v) (hc : 0 < c) (hα : 0 < α) (hα1 : α ≤ 1)
    (hsp : ∀ j, ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ X : Finset (S j).V,
      ∀ A ∈ (S j).region X, ∀ l : ℕ, ‖(U j s * (U j r)ᴴ)ᴴ * A * (U j s * (U j r)ᴴ) -
        (S j).expect (graphNeighborhood (S j).graph X l)
          ((U j s * (U j r)ᴴ)ᴴ * A * (U j s * (U j r)ᴴ))‖ ≤
            ‖A‖ * X.card * (C₀ * Real.exp (v / ε j - c * (l : ℝ) ^ α)))
    {m : ℕ} (hm : 1 ≤ m) (hN : (D : ℝ) ≤ α * (N - m)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ∃ W : ℝ → (S j).Op, ∀ s ∈ Icc (0 : ℝ) 1, W s ∈ unitaryGroup (S j).n ℂ ∧
      W s * P j 0 = P j s * W s ∧ ∀ X : Finset (S j).V, ∀ O ∈ (S j).region X,
        ‖(U j s)ᴴ * O * U j s - (W s)ᴴ * O * W s‖ ≤ C * (X.card : ℝ) ^ 2 * ‖O‖ * ε j ∧
        (s ∈ Z → ‖(U j s)ᴴ * O * U j s - (W s)ᴴ * O * W s‖ ≤
          C * (X.card : ℝ) ^ 2 * ‖O‖ * ε j ^ m) := by
  obtain ⟨t, z, V, V', hst⟩ := h.exists_isStage hε le_rfl
  -- the remainder in the original frame
  set R : Chain S Unit := fun j p s x ↦ V j s * t j p s x * (V j s)ᴴ with hR
  have hRl : IsLocalChain S (fun _ ↦ 1) R := hst.conj t hst.smooth_t.isLocalChain
  have hRh : IsHermitianChain R := fun j p s hs x ↦
    isHermitian_mul_mul_conjTranspose _ (hst.hermitian_t j p s hs x)
  have hRsum (j s) : chainSum R j s = V j s * chainSum t j s * (V j s)ᴴ := by
    simp only [chainSum, hR, Finset.mul_sum, Finset.sum_mul]
  obtain ⟨CR, mR, hCR, hRb⟩ := hRl.bound (D + 2)
  simp only [one_pow, mul_one] at hRb
  obtain ⟨K, hK, hKε⟩ := exists_lightCone_radius hC₀ hv hc hα hα1 D (D + 2)
  obtain ⟨C₁, hC₁, hclose⟩ := hst.close
  set C₂ := CR * (2 * |κ| * K + 4 * |κ| * 3 ^ (D + 2) * (1 + K)) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨C₂ + C₁, by positivity, fun j ↦ ?_⟩
  have hεj := (hε j).1
  have hεc : (ε j : ℂ) ≠ 0 := by exact_mod_cast hεj.ne'
  have hGh (s) (hs : s ∈ Icc (0 : ℝ) 1) := h.isHermitianChain.chainSum j hs
  set F₁ : ℝ → (S j).Op := fun s ↦ ((-(ε j)⁻¹ : ℝ) : ℂ) • chainSum G j s with hF₁
  set F₂ : ℝ → (S j).Op := fun s ↦ ((-(ε j)⁻¹ : ℝ) : ℂ) •
    (chainSum G j s + (ε j : ℂ) ^ (N + 1) • chainSum R j s) with hF₂
  have hF₁h (s) (hs : s ∈ Icc (0 : ℝ) 1) : (F₁ s).IsHermitian :=
    (hGh s hs).smul (Complex.conj_ofReal _)
  have hF₂h (s) (hs : s ∈ Icc (0 : ℝ) 1) : (F₂ s).IsHermitian := by
    refine ((hGh s hs).add ((hRh.chainSum j hs).smul ?_)).smul (Complex.conj_ofReal _)
    rw [← Complex.ofReal_pow]
    exact Complex.conj_ofReal _
  have hcont {L : Chain S Unit} (hL : IsLocalChain S (fun _ ↦ 1) L) :
      ContinuousOn (chainSum L j) (Icc 0 1) :=
    (hL.continuousOn_sum j).comp (f := fun s : ℝ ↦ ((), s)) (by fun_prop) fun s hs ↦
      ⟨mem_univ _, hs⟩
  have hF₁c : ContinuousOn F₁ (Icc 0 1) :=
    (hcont h.isLocalChain).fun_const_smul ((-(ε j)⁻¹ : ℝ) : ℂ)
  have hF₂c : ContinuousOn F₂ (Icc 0 1) := ((hcont h.isLocalChain).add
    ((hcont hRl).fun_const_smul ((ε j : ℂ) ^ (N + 1)))).fun_const_smul ((-(ε j)⁻¹ : ℝ) : ℂ)
  have hUj (s) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (U j) (Complex.I • (F₁ s * U j s)) (Icc 0 1) s := hU j s hs
  obtain ⟨Y, hY0, hY, hYu⟩ := MatrixEvolution.exists_unitary_solution_Icc zero_le_one hF₂c hF₂h
  have hVV (s) (hs : s ∈ Icc (0 : ℝ) 1) : (V j s)ᴴ * V j s = 1 :=
    mem_unitaryGroup_iff'.mp (hst.unitary j s hs)
  have hVV' (s) (hs : s ∈ Icc (0 : ℝ) 1) : V j s * (V j s)ᴴ = 1 :=
    mem_unitaryGroup_iff.mp (hst.unitary j s hs)
  -- the evolution `Y` carries the dressed patch
  have hcarry (s) (hs : s ∈ Icc (0 : ℝ) 1) :
      (Y s)ᴴ * (V j s * P j s * (V j s)ᴴ) * Y s = P j 0 := by
    have hVd (r) (hr : r ∈ Icc (0 : ℝ) 1) := hst.hasDerivWithinAt j r hr
    have hVs (r) (hr : r ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt (fun r ↦ (V j r)ᴴ) (V' j r)ᴴ (Icc 0 1) r := (hVd r hr).star
    have hPd (r) (hr : r ∈ Icc (0 : ℝ) 1) := hasDerivWithinAt_of_isSpectralPatch le_rfl h.gap_pos
      hGh (fun r hr ↦ hasDerivWithinAt_chainSum h.hasDerivWithinAt j hr) (h.isSpectralPatch j)
        (h.continuousOn j) hr
    have hVP (r) (hr : r ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt (fun r ↦ V j r * P j r * (V j r)ᴴ)
          (-(Complex.I • ((V j r * P j r * (V j r)ᴴ) * F₂ r - F₂ r * (V j r * P j r * (V j r)ᴴ))))
            (Icc 0 1) r := by
      refine (((hVd r hr).mul (hPd r hr)).mul (hVs r hr)).congr_deriv ?_
      have hV' : (V' j r)ᴴ * V j r + (V j r)ᴴ * V' j r = 0 := by
        have h1 : HasDerivWithinAt (fun r ↦ (V j r)ᴴ * V j r)
            ((V' j r)ᴴ * V j r + (V j r)ᴴ * V' j r) (Icc 0 1) r := (hVs r hr).mul (hVd r hr)
        have h2 : HasDerivWithinAt (fun r ↦ (V j r)ᴴ * V j r) 0 (Icc 0 1) r :=
          (hasDerivWithinAt_const r (Icc (0 : ℝ) 1) (1 : (S j).Op)).congr (fun r hr ↦ hVV r hr)
            (hVV r hr)
        exact (uniqueDiffOn_Icc (zero_lt_one' ℝ) r hr).eq_deriv _ h1 h2
      have h1 := dressed_projection_equation (ε := ε j) (hVV r hr) hV'
        (h.isSpectralPatch j r hr).commute ((hst.commute j r hr).smul_left (ε j : ℂ))
        (hst.relation j r hr)
      rw [h.chainSum_flowChain G' j hr] at h1
      have h2 : (V j r * ((ε j : ℂ) ^ (N + 1) • chainSum t j r) * (V j r)ᴴ) =
          (ε j : ℂ) ^ (N + 1) • chainSum R j r := by
        rw [hRsum, mul_smul_comm, smul_mul_assoc]
      rw [h2] at h1
      have h3 := congrArg (((ε j : ℂ)⁻¹ * -Complex.I) • ·) h1
      simp only [smul_smul] at h3
      rw [show (ε j : ℂ)⁻¹ * -Complex.I * ((ε j : ℂ) * Complex.I) = 1 by
        field_simp; simp, one_smul] at h3
      refine h3.trans ?_
      simp only [hF₂, mul_smul_comm, smul_mul_assoc]
      push_cast
      module
    have h1 := norm_sub_le_integral_of_hasDerivWithinAt_Icc (φ := fun _ ↦ 0) (f' := fun _ ↦ 0)
      (f := fun r ↦ (Y r)ᴴ * (V j r * P j r * (V j r)ᴴ) * Y r) (fun r hr ↦
        (MatrixEvolution.hasDerivWithinAt_conjTranspose_mul_mul (hF₂h r hr) (hY r hr) (hVP r hr)
          (hY r hr)).congr_deriv (by rw [add_neg_cancel, mul_zero, zero_mul]))
      continuous_const (fun _ _ ↦ by simp) hs
    rw [intervalIntegral.integral_zero, norm_le_zero_iff, sub_eq_zero] at h1
    rw [h1, hY0, hst.eq_one j 0 h0]
    simp
  refine ⟨fun s ↦ (V j s)ᴴ * Y s, fun s hs ↦ ⟨mul_mem (Unitary.star_mem (hst.unitary j s hs))
    (hYu s hs), ?_, fun X O hO ↦ ?_⟩⟩
  · have hYY : Y s * (Y s)ᴴ = 1 := mem_unitaryGroup_iff.mp (hYu s hs)
    calc (V j s)ᴴ * Y s * P j 0
        = (V j s)ᴴ * (Y s * (Y s)ᴴ) * V j s * P j s * (V j s)ᴴ * Y s := by
          rw [← hcarry s hs]; simp only [mul_assoc]
      _ = _ := by rw [hYY, mul_one, hVV s hs, one_mul, mul_assoc]
  · have hXc : (X.card : ℝ) ≤ (X.card : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_self_pow two_ne_zero _
    obtain ⟨L, hL, hLN⟩ := hKε (ε j) (hε j)
    have hUreg {r} (hr : r ∈ Icc (0 : ℝ) 1) : U j r ∈ (S j).region Finset.univ :=
      MatrixEvolution.mem_of_hasDerivWithinAt_Icc ((S j).region Finset.univ).toSubalgebra hF₁c
        (fun r hr ↦ ((S j).region Finset.univ).smul_mem (h.isLocalChain.chainSum_mem j hr) _)
        (hU0 j) hUj hr
    -- the two evolutions of the observable
    have h1 : ‖(U j s)ᴴ * O * U j s - (Y s)ᴴ * O * Y s‖ ≤
        C₂ * (X.card : ℝ) ^ 2 * ‖O‖ * ε j ^ m := by
      refine norm_conj_sub_conj_le_of_commutator hF₁h hF₂h (hU0 j) hY0 hUj hY hs O (by positivity)
        fun r hr ↦ ?_
      set B := (U j s * (U j r)ᴴ)ᴴ * O * (U j s * (U j r)ᴴ) with hB
      have hWr : U j s * (U j r)ᴴ ∈ (S j).region Finset.univ :=
        mul_mem (hUreg hs) (star_mem (hUreg hr))
      have hBm : B ∈ (S j).region Finset.univ :=
        mul_mem (mul_mem (star_mem hWr) (region_mono (Finset.subset_univ X) hO)) hWr
      have hUu {r} (hr : r ∈ Icc (0 : ℝ) 1) :=
        MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc hF₁h (hU0 j) hUj hr
      have hBn : ‖B‖ = ‖O‖ := by
        have hu : U j s * (U j r)ᴴ ∈ unitaryGroup (S j).n ℂ :=
          mul_mem (hUu hs) (Unitary.star_mem (hUu hr))
        exact MatrixEvolution.norm_conjTranspose_mul_mul_eq hu hu O
      have h2 := norm_commutator_sum_le_of_spread (h.growth j) (hRb j () r hr) (X := X) hBm hBn.le
        (b := ‖O‖ * X.card * K) (by positivity) L fun l hl ↦
          (hsp j r hr s hs X O hO l).trans (by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left (hL l hl) (by positivity))
      have hdiff : F₂ r - F₁ r = (-(ε j : ℂ) ^ N) • chainSum R j r := by
        simp only [hF₁, hF₂]
        rw [← smul_sub, add_sub_cancel_left, smul_smul]
        congr 1
        push_cast
        field_simp
        ring
      rw [hdiff, mul_smul_comm, smul_mul_assoc, ← smul_sub, norm_smul, norm_neg, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hεj.le]
      have h3 := hLN N m hN
      have h4 : ε j ^ N ≤ ε j ^ m := by
        refine pow_le_pow_of_le_one hεj.le (hε j).2 ?_
        have h5 : (0 : ℝ) ≤ α * (N - m) := (Nat.cast_nonneg D).trans hN
        have h6 := nonneg_of_mul_nonneg_right h5 hα
        exact_mod_cast sub_nonneg.mp h6
      rw [abs_of_nonneg hCR] at h2
      calc _ ≤ ε j ^ N * (CR * X.card * (2 * |κ| * (2 * (L : ℝ) + 2) ^ D * ‖O‖ +
            4 * |κ| * 3 ^ (D + 2) * (‖O‖ + ‖O‖ * X.card * K))) := by
            exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = CR * ‖O‖ * (X.card * (2 * |κ| * (ε j ^ N * (2 * (L : ℝ) + 2) ^ D)) +
            4 * |κ| * 3 ^ (D + 2) * (X.card + (X.card : ℝ) ^ 2 * K) * ε j ^ N) := by ring
        _ ≤ CR * ‖O‖ * ((X.card : ℝ) ^ 2 * (2 * |κ| * (K * ε j ^ m)) +
            4 * |κ| * 3 ^ (D + 2) * ((X.card : ℝ) ^ 2 + (X.card : ℝ) ^ 2 * K) * ε j ^ m) := by
            gcongr
        _ = _ := by rw [hC₂]; ring
    have h2 : ‖(Y s)ᴴ * O * Y s - ((V j s)ᴴ * Y s)ᴴ * O * ((V j s)ᴴ * Y s)‖ =
        ‖V j s * O - O * V j s‖ := by
      have h3 : (Y s)ᴴ * O * Y s - ((V j s)ᴴ * Y s)ᴴ * O * ((V j s)ᴴ * Y s) =
          (Y s)ᴴ * ((O * V j s - V j s * O) * (V j s)ᴴ) * Y s := by
        rw [sub_mul, mul_assoc O, hVV' s hs]
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_sub, sub_mul, mul_assoc,
          mul_one]
      rw [h3, MatrixEvolution.norm_conjTranspose_mul_mul_eq (hYu s hs) (hYu s hs),
        ← star_eq_conjTranspose (V j s),
        CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (hst.unitary j s hs)), norm_sub_rev]
    have h3 := norm_sub_le_norm_sub_add_norm_sub ((U j s)ᴴ * O * U j s) ((Y s)ᴴ * O * Y s)
      (((V j s)ᴴ * Y s)ᴴ * O * ((V j s)ᴴ * Y s))
    rw [h2] at h3
    constructor
    · have h4 := hclose j s hs X O hO
      have h5 : ε j ^ m ≤ ε j := pow_le_of_le_one hεj.le (hε j).2 (by lia)
      calc _ ≤ C₂ * (X.card : ℝ) ^ 2 * ‖O‖ * ε j ^ m + C₁ * X.card * ‖O‖ * ε j :=
            h3.trans (add_le_add h1 h4)
        _ ≤ C₂ * (X.card : ℝ) ^ 2 * ‖O‖ * ε j + C₁ * (X.card : ℝ) ^ 2 * ‖O‖ * ε j := by gcongr
        _ = _ := by ring
    · intro hsZ
      rw [hst.eq_one j s hsZ, one_mul, mul_one, sub_self, norm_zero, add_zero,
        ← hst.eq_one j s hsZ] at h3
      refine h3.trans (h1.trans ?_)
      gcongr
      exact le_add_of_nonneg_right hC₁

end AdiabaticPath

section Interaction

variable {J : Type uJ} {S : J → LatticeSystem.{uV, un}} {κ : ℝ} {D : ℕ} {ι : J → Type uk}
  [∀ j, Fintype (ι j)] {T : (j : J) → ι j → Finset (S j).V}
  {Φ : (j : J) → ℝ → LocalInteraction (S j).region (T j)} {β : (j : J) → ι j → ℝ}
  {c α b δ : ℝ} {Z : Set ℝ} {N m : ℕ} {P : (j : J) → ℝ → (S j).Op}

/-- **A smooth path of gapped interactions is a path of chains.** -/
theorem adiabaticPath_siteChain (hS : ∀ j, (S j).HasBallGrowth κ D)
    (hT : ∀ j k, (T j k).Nonempty) (hc : 0 < c) (hα : 0 < α) (hα1 : α ≤ 1) (hb : 0 ≤ b) (hδ : 0 < δ)
    (hherm : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ j s).term k).IsHermitian)
    (hcd : ∀ j k, ContDiffOn ℝ (N + 1 : ℕ) (fun s ↦ (Φ j s).term k) (Icc 0 1))
    (hβ : ∀ i ≤ N + 1, ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ k,
      ‖iteratedDerivWithin i (fun s ↦ (Φ j s).term k) (Icc 0 1) s‖ ≤ β j k)
    (hdec : ∀ j, HasDecayBound (S j).graph (T j) (β j) (stretchedDecayFunction c α (D + 2)) b)
    (hZ : ∀ i, 1 ≤ i → i ≤ N + 1 → ∀ j, ∀ s ∈ Z, ∀ k,
      iteratedDerivWithin i (fun s ↦ (Φ j s).term k) (Icc 0 1) s = 0)
    (hP : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, IsSpectralPatch (Φ j s).hamiltonian (P j s) δ)
    (hPc : ∀ j, ContinuousOn (P j) (Icc 0 1)) :
    AdiabaticPath S κ D δ Z N (siteChain T fun j s k ↦ (Φ j s).term k)
      (siteChain T fun j s k ↦ iteratedDerivWithin 1 (fun s ↦ (Φ j s).term k) (Icc 0 1) s) P := by
  have hβ0 (j) (s) (hs : s ∈ Icc (0 : ℝ) 1) (k) : ‖(Φ j s).term k‖ ≤ β j k := by
    simpa using hβ 0 (Nat.zero_le _) j s hs k
  have hsum (j s) : chainSum (siteChain T fun j s k ↦ (Φ j s).term k) j s = (Φ j s).hamiltonian :=
    chainSum_siteChain hT _ j s
  exact
    { growth := hS
      gap_pos := hδ
      isLocalChain := isLocalChain_siteChain hS hc hα hα1 hb (fun j s _ k ↦ (Φ j s).mem k)
        (fun j k ↦ (hcd j k).continuousOn) hβ0 hdec
      isHermitianChain := isHermitianChain_siteChain hherm
      spread := by
        have h := hasPolynomialSpread_of_hasDecayBound hS Φ hc hα hα1 hb hherm fun j s hs x y ↦
          (Finset.sum_le_sum fun k _ ↦ hβ0 j s hs k).trans (hdec j x y)
        rwa [show chainSum (siteChain T fun j s k ↦ (Φ j s).term k) =
          fun j s ↦ (Φ j s).hamiltonian from funext fun j ↦ funext (hsum j)]
      hasDerivWithinAt := fun j p x s hs ↦ by
        refine HasDerivWithinAt.fun_sum fun k _ ↦ HasDerivWithinAt.fun_const_smul _ ?_
        simp only [iteratedDerivWithin_one]
        exact ((hcd j k).differentiableOn (by simp) s hs).hasDerivWithinAt
      isSmoothChain_deriv := isSmoothChain_siteChain hS hc hα hα1 hb
        (fun j s _ k ↦ (Φ j s).mem k) hcd hβ hdec N 1 (by lia) fun i h1 h2 ↦ hZ i h1 (by lia)
      isSpectralPatch := fun j s hs ↦ by rw [hsum]; exact hP j s hs
      continuousOn := hPc }

/-- **The adiabatic theorem for local observables.** A family of lattice systems of dimension `D`
is given, each with a path `Φ(s)`, `s ∈ [0, 1]`, of interactions that is `N + 1` times continuously
differentiable, where `D ≤ α (N - m)` and `m ≥ 1`. The terms and their derivatives have a common
decay bound with the function `e^{-c d^α} (d + 1)^{-(D + 2)}`. The Hamiltonians have a continuous
spectral patch `P(s)` at distance at least `δ` from the rest of the spectrum, and the derivatives of
`Φ` of the orders `1, …, N + 1` vanish at the times in `Z ∋ 0`.

Let `i ε U' = H U` with `U(0) = 1`. There are unitaries `W(s)` with `W(s) P(0) = P(s) W(s)` such
that `‖U(s)* O U(s) - W(s)* O W(s)‖ ≤ C |X|² ‖O‖ ε` for the observables `O` of a region `X`, and
`≤ C |X|² ‖O‖ ε^m` for `s ∈ Z`. The constant does not depend on the system or on `ε`.

Bachmann, De Roeck and Fraas, arXiv:1705.02838, Theorem `thm:mainVector`, where `α = 1`, so that
`N = D + m`.

**Local fix (one more derivative):** the source assumes `D + m` derivatives, but the remainder in
its Lemma `ConstructPhi` contains the derivative of the last coefficient, which uses the derivative
of order `D + m + 1` of the interaction. See
`docs/paper-gaps/bdf17_local_adiabatic_derivative_count.tex`. -/
theorem exists_adiabatic_intertwining (hS : ∀ j, (S j).HasBallGrowth κ D)
    (hT : ∀ j k, (T j k).Nonempty) (hc : 0 < c) (hα : 0 < α) (hα1 : α ≤ 1) (hb : 0 ≤ b) (hδ : 0 < δ)
    (hm : 1 ≤ m) (hN : (D : ℝ) ≤ α * (N - m))
    (hherm : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ j s).term k).IsHermitian)
    (hcd : ∀ j k, ContDiffOn ℝ (N + 1 : ℕ) (fun s ↦ (Φ j s).term k) (Icc 0 1))
    (hβ : ∀ i ≤ N + 1, ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ k,
      ‖iteratedDerivWithin i (fun s ↦ (Φ j s).term k) (Icc 0 1) s‖ ≤ β j k)
    (hdec : ∀ j, HasDecayBound (S j).graph (T j) (β j) (stretchedDecayFunction c α (D + 2)) b)
    (h0 : (0 : ℝ) ∈ Z) (hZ : ∀ i, 1 ≤ i → i ≤ N + 1 → ∀ j, ∀ s ∈ Z, ∀ k,
      iteratedDerivWithin i (fun s ↦ (Φ j s).term k) (Icc 0 1) s = 0)
    (hP : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, IsSpectralPatch (Φ j s).hamiltonian (P j s) δ)
    (hPc : ∀ j, ContinuousOn (P j) (Icc 0 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ U : ℝ → (S j).Op, U 0 = 1 →
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt U
        ((-Complex.I / ε) • ((Φ j s).hamiltonian * U s)) (Icc 0 1) s) →
      ∃ W : ℝ → (S j).Op, ∀ s ∈ Icc (0 : ℝ) 1, W s ∈ unitaryGroup (S j).n ℂ ∧
        W s * P j 0 = P j s * W s ∧ ∀ X : Finset (S j).V, ∀ O ∈ (S j).region X,
          ‖(U s)ᴴ * O * U s - (W s)ᴴ * O * W s‖ ≤ C * (X.card : ℝ) ^ 2 * ‖O‖ * ε ∧
          (s ∈ Z → ‖(U s)ᴴ * O * U s - (W s)ᴴ * O * W s‖ ≤
            C * (X.card : ℝ) ^ 2 * ‖O‖ * ε ^ m) := by
  -- the index of the family contains `ε` and the evolution
  let J' := Σ j : J, {r : ℝ × (ℝ → (S j).Op) // r.1 ∈ Ioc (0 : ℝ) 1 ∧ r.2 0 = 1 ∧
    ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt r.2
      ((-Complex.I / r.1) • ((Φ j s).hamiltonian * r.2 s)) (Icc 0 1) s}
  let S' : J' → LatticeSystem.{uV, un} := fun q ↦ S q.1
  let T' : (q : J') → ι q.1 → Finset (S' q).V := fun q ↦ T q.1
  have hβ0 (j) (s) (hs : s ∈ Icc (0 : ℝ) 1) (k) : ‖(Φ j s).term k‖ ≤ β j k := by
    simpa using hβ 0 (Nat.zero_le _) j s hs k
  have hcont (j k) : ContinuousOn (fun s ↦ (Φ j s).term k) (Icc 0 1) := (hcd j k).continuousOn
  let e : J' → ℝ := fun q ↦ q.2.val.1
  let V : (q : J') → ℝ → (S' q).Op := fun q ↦ q.2.val.2
  have he (q : J') : e q ∈ Ioc (0 : ℝ) 1 := q.2.property.1
  have hV0 (q : J') : V q 0 = 1 := q.2.property.2.1
  have hV (q : J') : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (V q)
      ((-Complex.I / e q) • ((Φ q.1 s).hamiltonian * V q s)) (Icc 0 1) s := q.2.property.2.2
  have hsum (q : J') (s) : chainSum (siteChain T' fun q s k ↦ (Φ q.1 s).term k) q s =
      (Φ q.1 s).hamiltonian :=
    chainSum_siteChain (T := T') (fun q k ↦ hT q.1 k) _ q s
  have hpath := adiabaticPath_siteChain (S := S') (T := T') (Φ := fun q ↦ Φ q.1)
    (β := fun q ↦ β q.1) (P := fun q ↦ P q.1) (fun q ↦ hS q.1) (fun q ↦ hT q.1) hc hα hα1 hb hδ
    (fun q ↦ hherm q.1) (fun q ↦ hcd q.1) (fun i hi q ↦ hβ i hi q.1) (fun q ↦ hdec q.1)
    (fun i h1 h2 q ↦ hZ i h1 h2 q.1) (fun q ↦ hP q.1) fun q ↦ hPc q.1
  obtain ⟨C₀, hC₀, hsp⟩ := exists_norm_propagator_between_sub_le.{uV, un, uk} κ D
  have hgen (q : J') (s : ℝ) : Complex.I • ((((-(e q)⁻¹ : ℝ) : ℂ) •
      (Φ q.1 s).hamiltonian) * V q s) =
        (-Complex.I / e q) • ((Φ q.1 s).hamiltonian * V q s) := by
    rw [smul_mul_assoc, smul_smul]
    congr 1
    push_cast
    ring
  have hspread (q : J') : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ X : Finset (S' q).V,
      ∀ A ∈ (S' q).region X, ∀ l : ℕ, ‖(V q s * (V q r)ᴴ)ᴴ * A * (V q s * (V q r)ᴴ) -
        (S' q).expect (graphNeighborhood (S' q).graph X l)
          ((V q s * (V q r)ᴴ)ᴴ * A * (V q s * (V q r)ᴴ))‖ ≤
            ‖A‖ * X.card * (C₀ * Real.exp (C₀ * b / e q - c * (l : ℝ) ^ α)) := by
    intro r hr s hs X A hA l
    have hε := he q
    have hε0 := hε.1
    rw [mul_div_assoc]
    refine hsp hc hα hα1 (hS q.1) (fun t ↦
      { term := fun k ↦ ((-(e q)⁻¹ : ℝ) : ℂ) • (Φ q.1 t).term k
        mem := fun k ↦ ((S q.1).region (T q.1 k)).smul_mem ((Φ q.1 t).mem k) _ })
      (fun k ↦ (e q)⁻¹ * β q.1 k) (by positivity)
      (fun t ht k ↦ (hherm q.1 t ht k).smul (Complex.conj_ofReal _))
      (fun k ↦ (hcont q.1 k).fun_const_smul ((-(e q)⁻¹ : ℝ) : ℂ)) (fun t ht k ↦ ?_)
      (fun x y ↦ ?_) (hV0 q) (fun t ht ↦ ?_) r hr s hs X A hA l
    · rw [norm_smul, Complex.norm_real, norm_neg, norm_inv, Real.norm_of_nonneg hε0.le]
      exact mul_le_mul_of_nonneg_left (hβ0 q.1 t ht k) (by positivity)
    · rw [← Finset.mul_sum, div_eq_inv_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hdec q.1 x y) (by positivity)
    · rw [LocalInteraction.hamiltonian, ← Finset.smul_sum]
      exact (hV q t ht).congr_deriv (hgen q t).symm
  obtain ⟨C, hC, h⟩ := hpath.exists_intertwining h0 (ε := e) he
    (U := V) hV0
    (fun q s hs ↦ by rw [hsum, hgen]; exact hV q s hs) hC₀.le (by positivity) hc hα hα1 hspread
    hm hN
  exact ⟨C, hC, fun j ε hε U hU0 hU ↦ h ⟨j, (ε, U), hε, hU0, hU⟩⟩

/-- **The adiabatic theorem for the expectation values of local observables.** Under the hypotheses
of `exists_adiabatic_intertwining`, let `i ε ψ' = H ψ` with a unit vector `ψ(0)` in the spectral
patch. There are unit vectors `φ(s)` in the patch `P(s)` such that
`|⟨ψ(s), O ψ(s)⟩ - ⟨φ(s), O φ(s)⟩| ≤ C |X|² ‖O‖ ε` for the observables `O` of a region `X`, and
`≤ C |X|² ‖O‖ ε^m` for `s ∈ Z`. Bachmann, De Roeck and Fraas, arXiv:1705.02838, Theorem
`thm:mainVector`; the sets `Z = {0}` and `Z = {0, 1}` are its parts (i) and (ii). -/
theorem exists_adiabatic_expectation (hS : ∀ j, (S j).HasBallGrowth κ D)
    (hT : ∀ j k, (T j k).Nonempty) (hc : 0 < c) (hα : 0 < α) (hα1 : α ≤ 1) (hb : 0 ≤ b) (hδ : 0 < δ)
    (hm : 1 ≤ m) (hN : (D : ℝ) ≤ α * (N - m))
    (hherm : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ j s).term k).IsHermitian)
    (hcd : ∀ j k, ContDiffOn ℝ (N + 1 : ℕ) (fun s ↦ (Φ j s).term k) (Icc 0 1))
    (hβ : ∀ i ≤ N + 1, ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ k,
      ‖iteratedDerivWithin i (fun s ↦ (Φ j s).term k) (Icc 0 1) s‖ ≤ β j k)
    (hdec : ∀ j, HasDecayBound (S j).graph (T j) (β j) (stretchedDecayFunction c α (D + 2)) b)
    (h0 : (0 : ℝ) ∈ Z) (hZ : ∀ i, 1 ≤ i → i ≤ N + 1 → ∀ j, ∀ s ∈ Z, ∀ k,
      iteratedDerivWithin i (fun s ↦ (Φ j s).term k) (Icc 0 1) s = 0)
    (hP : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, IsSpectralPatch (Φ j s).hamiltonian (P j s) δ)
    (hPc : ∀ j, ContinuousOn (P j) (Icc 0 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ ψ : ℝ → (S j).n → ℂ, star (ψ 0) ⬝ᵥ ψ 0 = 1 →
      P j 0 *ᵥ ψ 0 = ψ 0 →
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ
        ((-Complex.I / ε) • ((Φ j s).hamiltonian *ᵥ ψ s)) (Icc 0 1) s) →
      ∃ φ : ℝ → (S j).n → ℂ, ∀ s ∈ Icc (0 : ℝ) 1, star (φ s) ⬝ᵥ φ s = 1 ∧
        P j s *ᵥ φ s = φ s ∧ ∀ X : Finset (S j).V, ∀ O ∈ (S j).region X,
          ‖star (ψ s) ⬝ᵥ (O *ᵥ ψ s) - star (φ s) ⬝ᵥ (O *ᵥ φ s)‖ ≤
            C * (X.card : ℝ) ^ 2 * ‖O‖ * ε ∧
          (s ∈ Z → ‖star (ψ s) ⬝ᵥ (O *ᵥ ψ s) - star (φ s) ⬝ᵥ (O *ᵥ φ s)‖ ≤
            C * (X.card : ℝ) ^ 2 * ‖O‖ * ε ^ m) := by
  obtain ⟨C, hC, h⟩ := exists_adiabatic_intertwining hS hT hc hα hα1 hb hδ hm hN hherm hcd hβ hdec
    h0 hZ hP hPc
  refine ⟨C, hC, fun j ε hε ψ hψ1 hψP hψ ↦ ?_⟩
  have hHh (s) (hs : s ∈ Icc (0 : ℝ) 1) : (Φ j s).hamiltonian.IsHermitian := by
    rw [LocalInteraction.hamiltonian, Matrix.IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (hherm j s hs k).eq
  have hHc : ContinuousOn (fun s ↦ (Φ j s).hamiltonian) (Icc 0 1) :=
    continuousOn_finsetSum _ fun k _ ↦ (hcd j k).continuousOn
  have hgen (s : ℝ) (Y : (S j).Op) : Complex.I • ((((-ε⁻¹ : ℝ) : ℂ) • (Φ j s).hamiltonian) * Y) =
      (-Complex.I / ε) • ((Φ j s).hamiltonian * Y) := by
    rw [smul_mul_assoc, smul_smul]
    congr 1
    push_cast
    ring
  obtain ⟨U, hU0, hU, hUu⟩ := MatrixEvolution.exists_unitary_solution_Icc zero_le_one
    (G := fun s ↦ ((-ε⁻¹ : ℝ) : ℂ) • (Φ j s).hamiltonian) (hHc.fun_const_smul ((-ε⁻¹ : ℝ) : ℂ))
    fun s hs ↦ (hHh s hs).smul (Complex.conj_ofReal _)
  simp only [hgen] at hU
  have hψU (s) (hs : s ∈ Icc (0 : ℝ) 1) : ψ s = U s *ᵥ ψ 0 := by
    let L : ((S j).n → ℂ) →ₗ[ℝ] (S j).Op :=
      { toFun := fun v ↦ vecMulVec v (star (ψ 0))
        map_add' := fun v w ↦ add_vecMulVec v w _
        map_smul' := fun r v ↦ smul_vecMulVec r v _ }
    have h1 := MatrixEvolution.eq_of_hasDerivWithinAt_smul_Icc (U := fun s ↦ L (ψ s))
      (V := fun s ↦ U s * L (ψ 0)) (hHc.fun_const_smul ((-ε⁻¹ : ℝ) : ℂ)) (by simp [hU0])
      (fun s hs ↦ (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s
        (hψ s hs)).congr_deriv ?_)
      (fun s hs ↦ ((hU s hs).mul_const (L (ψ 0))).congr_deriv ?_) hs
    · have h2 := congrArg (· *ᵥ ψ 0) h1
      simpa [L, ← mulVec_mulVec, vecMulVec_mulVec, hψ1] using h2
    · refine Eq.trans ?_ (hgen s (vecMulVec (ψ s) (star (ψ 0)))).symm
      change vecMulVec ((-Complex.I / ε) • ((Φ j s).hamiltonian *ᵥ ψ s)) (star (ψ 0)) = _
      rw [smul_vecMulVec, mul_vecMulVec]
    · rw [hgen, smul_mul_assoc, Matrix.mul_assoc]
  obtain ⟨W, hW⟩ := h j ε hε U hU0 hU
  have hE {V : (S j).Op} (O : (S j).Op) : star (V *ᵥ ψ 0) ⬝ᵥ (O *ᵥ (V *ᵥ ψ 0)) =
      star (ψ 0) ⬝ᵥ ((Vᴴ * O * V) *ᵥ ψ 0) := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mul_assoc]
  have hsum : ∑ i, ‖ψ 0 i‖ ^ 2 = 1 := by
    have h1 : ((∑ i, ‖ψ 0 i‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← hψ1, dotProduct]
      push_cast
      exact Finset.sum_congr rfl fun i _ ↦ (Complex.conj_mul' (ψ 0 i)).symm
    exact_mod_cast h1
  refine ⟨fun s ↦ W s *ᵥ ψ 0, fun s hs ↦ ?_⟩
  obtain ⟨hWu, hWP, hWO⟩ := hW s hs
  refine ⟨?_, ?_, fun X O hO ↦ ?_⟩
  · rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
      show (W s)ᴴ * W s = 1 from mem_unitaryGroup_iff'.mp hWu, one_mulVec, hψ1]
  · rw [mulVec_mulVec, ← hWP, ← mulVec_mulVec, hψP]
  · have h1 : ‖star (ψ s) ⬝ᵥ (O *ᵥ ψ s) - star (W s *ᵥ ψ 0) ⬝ᵥ (O *ᵥ (W s *ᵥ ψ 0))‖ ≤
        ‖(U s)ᴴ * O * U s - (W s)ᴴ * O * W s‖ := by
      rw [hψU s hs, hE, hE, ← dotProduct_sub, ← sub_mulVec]
      exact (norm_star_dotProduct_mulVec_le _ _).trans_eq (by rw [hsum, mul_one])
    exact ⟨h1.trans (hWO X O hO).1, fun hsZ ↦ h1.trans ((hWO X O hO).2 hsZ)⟩

end Interaction

end LatticeSystem

end ManyBody
