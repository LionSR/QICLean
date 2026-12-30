/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.DimerModes
public import QICLean.ManyBody.Sites.Lattice.BoxCrossing
public import QICLean.ManyBody.Dynamics.LocalInteractionOperations
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Sharp range and wave-number dependence

Across one edge, `r` dimers of length `r` contribute variance `r`. The same
chain has static structure factor `2 sin²(k r / 2)` at every wave number.
Rescaling the Hamiltonian by `r⁻ᵛ` fixes the interaction moment of order
`ν` while giving gap exactly `r⁻ᵛ` and first harmonic structure factor two.
-/

@[expose] public section

open Matrix Equiv Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace ManyBody.Dimer

variable {V : Type*} [Fintype V] [DecidableEq V]
local notation "Spins" => fun _ : V ↦ Bool
local notation "Op" => Matrix (Config Spins) (Config Spins) ℂ

open Real Filter SimpleGraph
open scoped Topology

variable {ι : Type*} [Fintype ι] {p q : ι → V}

namespace IsCover

variable (h : IsCover p q)

include h

theorem scaled_ground {c : ℝ} (hc : 0 < c) :
    IsGapped (c • interaction p q).hamiltonian 0 c ∧
      groundSpace (c • interaction p q).hamiltonian 0 =
        groundSpace (interaction p q).hamiltonian 0 := by
  rw [LocalInteraction.hamiltonian_smul, ← Complex.coe_smul]
  constructor
  · simpa using h.ground.1.smul hc
  simpa using groundSpace_smul hc.ne' (interaction p q).hamiltonian 0

/-- No larger gap is possible once there is a bond. -/
theorem gap [Nonempty ι] {δ : ℝ} :
    IsGapped (interaction p q).hamiltonian 0 δ ↔ δ ≤ 1 := by
  refine ⟨fun hg ↦ ?_, h.ground.1.mono⟩
  by_cases hδ : 0 ≤ δ
  swap
  · exact (le_of_not_ge hδ).trans zero_le_one
  obtain ⟨Ω, hΩ, hline⟩ := h.ground.2
  obtain ⟨i⟩ := ‹Nonempty ι›
  let D := ({p i} : Finset V)
  have hpos : 0 < vectorVariance Ω (regionCharge spin D) := by
    rw [← chargeMode_cutMode, h.variance hΩ hline]
    exact sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, mem_univ _, by
      simp [cutMode, D, (h.ne i).symm]⟩
  have he := charge.observable.variance_regionCharge_le (conserves p q) (c := fun _ ↦ 0)
    (m := 1) (fun x ↦ by simp [norm_spin]) (hermitian p q) hg hδ hΩ hline D (fun _ ↦ 2⁻¹)
  rw [one_pow, mul_one, ← h.variance_cut hΩ hline] at he
  exact le_of_mul_le_mul_right (he.trans_eq (one_mul _).symm) hpos

/-- The local moment budget after rescaling is independent of range. -/
theorem scaled_strength {r : ℝ} (hr : 0 < r) (ν : ℝ) (x : V) :
    let Φ := (r ^ ν)⁻¹ • interaction p q
    ∑ i ∈ univ.filter (fun i ↦ x ∈ ({p i, q i} : Finset V)),
      (({p i, q i} : Finset V).card : ℝ) *
        (r ^ ν * ‖Φ.term i - ((r ^ ν)⁻¹ : ℝ) • ((2 : ℂ)⁻¹ • 1)‖) = 1 := by
  intro Φ
  refine Eq.trans ?_ (h.strength x)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show Φ.term i = (r ^ ν)⁻¹ • (interaction p q).term i from rfl, ← smul_sub,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_inv_cancel_left₀
      (by positivity : r ^ ν ≠ 0)]

theorem scaled_gap [Nonempty ι] {δ c : ℝ} (hc : 0 < c) :
    IsGapped (c • interaction p q).hamiltonian 0 δ ↔ δ ≤ c := by
  refine ⟨fun hg ↦ ?_, (h.scaled_ground hc).1.mono⟩
  have hg' := hg.smul (inv_pos.mpr hc)
  rw [LocalInteraction.hamiltonian_smul, ← Complex.coe_smul, Complex.ofReal_inv,
    inv_smul_smul₀ (by exact_mod_cast hc.ne' : (c : ℂ) ≠ 0), mul_zero, inv_mul_eq_div] at hg'
  exact (div_le_one hc).mp (h.gap.mp hg')

end IsCover

/-- Second-order coefficient at the origin for a chain of bond length `r`. -/
theorem tendsto_sine_ratio {r : ℝ} (hr : 0 < r) :
    Tendsto (fun k : ℝ ↦ 2 * sin (k * r / 2) ^ 2 / k ^ 2) (𝓝[≠] 0) (𝓝 (r ^ 2 / 2)) := by
  have ht : Continuous (fun k : ℝ ↦ r ^ 2 / 2 * sinc (k * r / 2) ^ 2) := by
    fun_prop
  have hl := (ht.continuousWithinAt (x := 0) (s := ({0} : Set ℝ)ᶜ)).tendsto
  simp only [zero_mul, zero_div, sinc_zero, one_pow, mul_one] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  change k ≠ 0 at hk
  rw [sinc_of_ne_zero (by positivity)]
  field_simp

/-- **Sharpness on a single family of open qubit chains.** The cut,
the whole wave profile and the long-wavelength coefficient are exact.
Every bond has length `r`. The matching supplies unit site strength,
global charge conservation and an exact unit gap. -/
theorem exists_chain (r : ℕ) (hr : 0 < r) :
    ∃ (l u : Fin 1 → ℤ) (D : Finset (integerBox l u)) (p q : Fin r → integerBox l u)
      (Ω : EuclideanSpace ℂ (Config fun _ : integerBox l u ↦ Bool)),
      IsCover p q ∧ (edgeBoundary (integerBoxGraph l u) D).card = 1 ∧
      (∀ i, l1Dist (p i).val (q i).val = r) ∧
      ‖Ω‖ = 1 ∧ groundSpace (interaction p q).hamiltonian 0 = Submodule.span ℂ {Ω} ∧
      vectorVariance Ω (regionCharge spin D) = r ∧
      (∀ k : ℝ, staticStructureFactor Ω spin (fun x ↦ k * x.val 0) =
        2 * sin (k * r / 2) ^ 2) ∧
      Tendsto (fun k : ℝ ↦ staticStructureFactor Ω spin (fun x ↦ k * x.val 0) / k ^ 2)
        (𝓝[≠] 0) (𝓝 ((r : ℝ) ^ 2 / 2)) := by
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨l, u, D, p, q, he, hp, hq, hd, ht, hu, hs⟩ :=
    integerBoxGraph.exists_perfect_cut_matching r hr
  have h : IsCover p q :=
    ⟨fun i he ↦ hq i (he ▸ hp i), hs, hu⟩
  obtain ⟨Ω, hΩ, hline⟩ := h.ground.2
  have hw (k : ℝ) : staticStructureFactor Ω spin (fun x ↦ k * x.val 0) =
      2 * sin (k * r / 2) ^ 2 :=
    h.wave_uniform hΩ hline _ fun i ↦ by rw [ht i, Int.cast_add, Int.cast_natCast]; ring
  refine ⟨l, u, D, p, q, Ω, h, he, hd, hΩ, hline, ?_, hw, ?_⟩
  · rw [← chargeMode_cutMode, h.variance hΩ hline]
    simp [cutMode, hp, hq]
  simpa only [hw] using tendsto_sine_ratio (Nat.cast_pos.mpr hr)

/-- **The power of the length is optimal at every moment order.**
With one unit of the order-`ν` site budget and a fixed first-harmonic
peak, the gap is exactly `(L/2)⁻ᵛ` for `L = 2 r`. -/
theorem exists_first_harmonic_peak (r : ℕ) (hr : 0 < r) (ν : ℝ) :
    ∃ (l u : Fin 1 → ℤ) (p q : Fin r → integerBox l u)
      (Ω : EuclideanSpace ℂ (Config fun _ : integerBox l u ↦ Bool)),
      let Φ := ((r : ℝ) ^ ν)⁻¹ • interaction p q
      IsCover p q ∧ (∀ i, l1Dist (p i).val (q i).val = r) ∧ ‖Ω‖ = 1 ∧
      groundSpace Φ.hamiltonian 0 = Submodule.span ℂ {Ω} ∧
      (∀ δ, IsGapped Φ.hamiltonian 0 δ ↔ δ ≤ ((r : ℝ) ^ ν)⁻¹) ∧
      staticStructureFactor Ω spin (fun x ↦ (2 * π / (2 * r)) * x.val 0) = 2 := by
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨l, u, -, p, q, Ω, h, -, hd, hΩ, hline, -, hw, -⟩ := exists_chain r hr
  have hc : 0 < ((r : ℝ) ^ ν)⁻¹ := by positivity
  refine ⟨l, u, p, q, Ω, h, hd, hΩ, (h.scaled_ground hc).2.trans hline,
    fun _ ↦ h.scaled_gap hc, ?_⟩
  rw [hw, show 2 * π / (2 * r) * r / 2 = π / 2 by field_simp, sin_pi_div_two]
  norm_num

end ManyBody.Dimer
