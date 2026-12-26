/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.LiebSchultzMattis
import QICLean.Analysis.Exponential.AlmostInvariantProjection
import QICLean.ManyBody.ChargeTransport.Fluctuations
import QICLean.ManyBody.Hamiltonian.GroundPatch
import QICLean.ManyBody.Hamiltonian.SpectralFlow.Projection

/-!
# The Lieb–Schultz–Mattis theorem for unique ground states and for spins

Consequences of the fractional Lieb–Schultz–Mattis theorem on a graph with a translation along a
circle, such as the torus `ℤ_L^d` or the product of a circle with a graph. For a unique ground state
with a gap the filling per slice is an integer. A half-odd-integer spin at each of an odd number of
sites per slice forces the number of low-energy states to be even.

## Main results

* `ManyBody.exists_forall_even_of_halfOddInteger`,
  `ManyBody.exists_forall_not_isGapped_of_halfOddInteger` — half-odd-integer spins.
* `ManyBody.exists_hasRapidDecay_sliceCharge`, `ManyBody.exists_forall_charge_eq_mul`,
  `ManyBody.exists_forall_not_isGapped_of_not_dvd` — the case of a unique ground state.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section `sec: example two`.
* Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Section `sec: flsm`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace ManyBody

/-- **Half-odd-integer spins need an even number of low-energy states.** Let `S_v` be a component of
the spin at the site `v`: a Hermitian operator on the site whose eigenvalues are half-odd integers,
of norm at most `m`, covariant under the translation. Let the terms of a
uniformly local interaction commute with the total spin component `∑_v S_v`, let the Hamiltonian be
invariant under the translation and commute with an invertible operator `W` that reverses
`∑_v S_v`, such as the rotation of all spins by `π` about a perpendicular axis. Let `P` be a
low-energy patch of rank `p` and width `w` below the gap `γ > 2 w`. If the number of sites in
a slice is odd and `L` is large, then `p` is even: the density of the integer charge
`S_v + 1 / 2` is `1 / 2`. -/
theorem exists_forall_even_of_halfOddInteger {w γ : ℝ} (hγ0 : 0 < γ) (hγ : 2 * w < γ)
    {p : ℕ} (hp1 : 1 ≤ p) (R vR : ℕ) (b₀ Kg m : ℝ)
    (kg : ℕ) (C : ℝ) (D : ℕ) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ {V : Type*} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} {π : V → ZMod L} {s : Equiv.Perm V}
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset V} {Φ : Interaction (fun _ : V ↦ α) T}
      {S : V → Matrix (Config fun _ : V ↦ α)
        (Config fun _ : V ↦ α) ℂ}
      {W P : Matrix (Config fun _ : V ↦ α) (Config fun _ : V ↦ α) ℂ},
      IsCircleTranslation G π s → Odd (circleSlice π 0).card →
      (Fintype.card V : ℝ) ≤ C * (1 + L) ^ D →
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      (∀ v, S v ∈ supportedOperators _ {v}) → (∀ v, (S v).IsHermitian) →
      (∀ v, spectrum ℂ (S v) ⊆ Set.range fun n : ℤ ↦ (n : ℂ) + 1 / 2) → (∀ v, ‖S v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (∑ v, S v)) →
      Commute (sitePermOp s) Φ.hamiltonian →
      (∀ v, sitePermOp s * S v * (sitePermOp s)ᴴ =
        S (s v)) →
      IsUnit W → Commute W Φ.hamiltonian → W * ∑ v, S v = -((∑ v, S v) * W) →
      IsLowEnergyPatch Φ.hamiltonian P w γ → P.trace = p → Even p := by
  obtain ⟨L₀, h⟩ := exists_forall_den_dvd_of_density hγ0 hγ hp1 R vR b₀ Kg (m + 1 / 2) kg C D
  refine ⟨L₀, ?_⟩
  rintro L _ hL V _ _ G π s α _ _ ι _ T Φ S W P hs hodd hV hΦ hHerm hS hSH hspec hm hcons hinv hcov
    hW hWH hWs hP hp
  -- the charge `S_v + 1 / 2`
  set q := fun v ↦ S v + algebraMap ℂ _ (1 / 2) with hq
  have hhalf : (algebraMap ℂ (Matrix (Config fun _ : V ↦ α)
      (Config fun _ : V ↦ α) ℂ) (1 / 2)).IsHermitian := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact isHermitian_one.smul (by simp [IsSelfAdjoint])
  have hsum : regionCharge q Finset.univ = ∑ v, S v +
      (Fintype.card V : ℂ) • algebraMap ℂ _ (1 / 2) := by
    rw [regionCharge, hq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Nat.cast_smul_eq_nsmul]
  have hqs : IsOnSiteCharge q := by
    refine ⟨fun v ↦ add_mem (hS v) (algebraMap_mem _ _), fun v ↦ (hSH v).add hhalf, fun v ↦ ?_⟩
    intro z hz
    rw [hq, ← spectrum.add_singleton_eq] at hz
    obtain ⟨y, hy, w, hw, rfl⟩ := Set.mem_add.mp hz
    obtain ⟨n, rfl⟩ := hspec v hy
    rw [Set.mem_singleton_iff.mp hw]
    exact ⟨n + 1, by push_cast; ring⟩
  have hqm (v) : ‖q v‖ ≤ m + 1 / 2 := by
    refine (norm_add_le _ _).trans (add_le_add (hm v) ?_)
    rw [Algebra.algebraMap_eq_smul_one, norm_smul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (by norm_num)
    exact (IsStarProjection.one _).norm_le
  -- the spin component vanishes in the patch
  have hWP : Commute W P := commute_of_isSpectralPatch hγ0 (Φ.isHermitian_hamiltonian hHerm)
    hP.isSpectralPatch hWH.symm
  have hzero : (P * ∑ v, S v).trace = 0 := by
    obtain ⟨W', hW'⟩ := hW.exists_left_inv
    have h1 : (P * ∑ v, S v).trace = -(P * ∑ v, S v).trace := by
      calc (P * ∑ v, S v).trace = (W' * (W * (P * ∑ v, S v))).trace := by
            rw [← mul_assoc, hW', one_mul]
        _ = -(W' * (P * (∑ v, S v) * W)).trace := by
            rw [← mul_assoc W, hWP.eq, mul_assoc P, hWs, mul_neg, mul_neg, trace_neg, mul_assoc P]
        _ = -(P * ∑ v, S v).trace := by
            rw [trace_mul_comm, mul_assoc, mul_eq_one_comm.mp hW', mul_one]
    linear_combination h1 / 2
  have h2 : ((1 / 2 : ℚ)).den = 2 := by norm_num
  have h1 := h L hL hs hV (ρ := 1 / 2) hΦ hHerm hqs hqm
    (fun i ↦ by
      rw [hsum]
      exact (hcons i).add_right (Commute.smul_right (Algebra.commutes _ _).symm _)) hinv
    (fun v ↦ by
      rw [hq, mul_add, add_mul, hcov, ← Algebra.commutes, mul_assoc,
        ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp (sitePermOp_mem_unitary _), mul_one]) hP hp
    (by
      rw [hsum, mul_add, trace_add, hzero, zero_add, Algebra.algebraMap_eq_smul_one, smul_smul,
        mul_smul_comm, mul_one, trace_smul, hp, smul_eq_mul]
      push_cast
      ring)
    (by rw [h2]; exact Nat.coprime_two_left.mpr hodd)
  rw [h2] at h1
  exact even_iff_two_dvd.mpr h1

/-! ### Unique ground states -/

/-- **The Lieb–Schultz–Mattis theorem in every dimension**, for a unique ground state. Fix a gap
`δ`, the constants of a uniformly local interaction, a bound `m` on the on-site charges, a constant
`C` and an exponent `D`. There is a function `g` of rapid decay such that the following holds for
every length `L`, every graph with a translation along the circle `ℤ_L` and at most `C (1 + L)^D`
sites, and every system of identical spins on this graph. Let the Hamiltonian of such an interaction
with Hermitian terms, each conserving the total charge, and the on-site charges be invariant under
the translation, and let the Hamiltonian have a unique ground state `Ω` with a gap at least `δ`.
Then the expected charge `⟨Ω, Q_{[0]} Ω⟩` of the slice `{π x = 0}` is within `g(L)` of an integer.
Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section `sec: example two`, where the graph is
the torus `ℤ_L^d`, the case of `isCircleTranslation_torusShift`. -/
theorem exists_hasRapidDecay_sliceCharge {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ) (b₀ Kg m : ℝ)
    (kg : ℕ) (C : ℝ) (D : ℕ) :
    ∃ g : ℕ → ℝ, HasRapidDecay g ∧ ∀ (L : ℕ) [NeZero L] {V : Type*} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} {π : V → ZMod L} {s : Equiv.Perm V}
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset V} {Φ : Interaction (fun _ : V ↦ α) T}
      {q : V → Matrix (Config fun _ : V ↦ α)
        (Config fun _ : V ↦ α) ℂ}
      {E : ℝ} {Ω : EuclideanSpace ℂ (Config fun _ : V ↦ α)},
      IsCircleTranslation G π s → (Fintype.card V : ℝ) ≤ C * (1 + L) ^ D →
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      Commute (sitePermOp s) Φ.hamiltonian →
      (∀ v, sitePermOp s * q v * (sitePermOp s)ᴴ =
        q (s v)) →
      ‖Ω‖ = 1 → IsGapped Φ.hamiltonian E δ →
      groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω} →
      ∃ k : ℤ, ‖⟪Ω, toEuclideanCLM (𝕜 := ℂ) (regionCharge q (circleSlice π 0)) Ω⟫_ℂ - k‖ ≤ g L := by
  obtain ⟨g, hg, h⟩ := exists_hasRapidDecay_trace_sliceCharge hδ (w := 0) (by rwa [mul_zero])
    le_rfl R vR b₀ Kg m kg C D
  refine ⟨g, hg, ?_⟩
  intro L _ V _ _ G π s α _ _ ι _ T Φ q E Ω hs hV hΦ hHerm hq hm hcons hinv hcov hΩ hgap hline
  obtain ⟨k, hk⟩ := h L hs hV hΦ hHerm hq hm hcons hinv hcov
    (hgap.isLowEnergyPatch_vecMulVec (Φ.isHermitian_hamiltonian hHerm) hΩ hline)
    ((trace_vecMulVec_star_self hΩ).trans Nat.cast_one.symm)
  exact ⟨k, by rwa [trace_vecMulVec_star_mul] at hk⟩

/-- **Integer filling.** In the situation of `exists_hasRapidDecay_sliceCharge` there is a side
length `L₀`, depending on the constants only, such that for `L ≥ L₀` the total charge of the ground
state is an integer multiple `L k` of the number of slices, and the expected charge of the slice
`{π x = 0}` is exactly `k`. Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section `sec:
example two`. -/
theorem exists_forall_charge_eq_mul {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ) (b₀ Kg m : ℝ)
    (kg : ℕ) (C : ℝ) (D : ℕ) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ {V : Type*} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} {π : V → ZMod L} {s : Equiv.Perm V}
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset V} {Φ : Interaction (fun _ : V ↦ α) T}
      {q : V → Matrix (Config fun _ : V ↦ α)
        (Config fun _ : V ↦ α) ℂ}
      {E : ℝ} {Ω : EuclideanSpace ℂ (Config fun _ : V ↦ α)},
      IsCircleTranslation G π s → (Fintype.card V : ℝ) ≤ C * (1 + L) ^ D →
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      Commute (sitePermOp s) Φ.hamiltonian →
      (∀ v, sitePermOp s * q v * (sitePermOp s)ᴴ =
        q (s v)) →
      ‖Ω‖ = 1 → IsGapped Φ.hamiltonian E δ →
      groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω} →
      ∃ k : ℤ, toEuclideanCLM (𝕜 := ℂ) (regionCharge q Finset.univ) Ω = ((L * k : ℤ) : ℂ) • Ω ∧
        ⟪Ω, toEuclideanCLM (𝕜 := ℂ) (regionCharge q (circleSlice π 0)) Ω⟫_ℂ = k := by
  obtain ⟨L₀, h⟩ := exists_forall_trace_charge_eq_mul hδ (w := 0) (by rwa [mul_zero]) le_rfl
    R vR b₀ Kg m kg C D
  refine ⟨L₀, ?_⟩
  intro L _ hL V _ _ G π s α _ _ ι _ T Φ q E Ω hs hV hΦ hHerm hq hm hcons hinv hcov hΩ hgap hline
  obtain ⟨k, hk, hs⟩ := h L hL hs hV hΦ hHerm hq hm hcons hinv hcov
    (hgap.isLowEnergyPatch_vecMulVec (Φ.isHermitian_hamiltonian hHerm) hΩ hline)
    ((trace_vecMulVec_star_self hΩ).trans Nat.cast_one.symm)
  simp only [trace_vecMulVec_star_mul] at hk hs
  obtain ⟨b, hb⟩ := exists_apply_eq_smul_of_commute
    (Commute.sum_right _ _ _ fun i _ ↦ (hcons i).symm) hline
  refine ⟨k, ?_, hs 0⟩
  rw [hb, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ] at hk
  rw [hb]
  congr 1
  push_cast
  simpa using hk

/-- **No uniform gap at noninteger filling.** In the situation of
`exists_hasRapidDecay_sliceCharge` there is a length `L₀`, depending on the gap `δ` and the
other constants only, such that for `L ≥ L₀` the following holds. If a ground state of the
translation-invariant charge-conserving Hamiltonian has total charge `N`, and the filling `N / L`
per slice is not an integer, then the Hamiltonian does not have a unique ground state with a gap
`δ`. Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section `sec: example two`. -/
theorem exists_forall_not_isGapped_of_not_dvd {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ)
    (b₀ Kg m : ℝ) (kg : ℕ) (C : ℝ) (D : ℕ) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ {V : Type*} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} {π : V → ZMod L} {s : Equiv.Perm V}
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset V} {Φ : Interaction (fun _ : V ↦ α) T}
      {q : V → Matrix (Config fun _ : V ↦ α)
        (Config fun _ : V ↦ α) ℂ}
      {E : ℝ} {Ω : EuclideanSpace ℂ (Config fun _ : V ↦ α)} {N : ℤ},
      IsCircleTranslation G π s → (Fintype.card V : ℝ) ≤ C * (1 + L) ^ D →
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      Commute (sitePermOp s) Φ.hamiltonian →
      (∀ v, sitePermOp s * q v * (sitePermOp s)ᴴ =
        q (s v)) →
      ‖Ω‖ = 1 → Ω ∈ groundSpace Φ.hamiltonian E →
      toEuclideanCLM (𝕜 := ℂ) (regionCharge q Finset.univ) Ω = (N : ℂ) • Ω → ¬ (L : ℤ) ∣ N →
      ¬ (IsGapped Φ.hamiltonian E δ ∧ Module.finrank ℂ (groundSpace Φ.hamiltonian E) = 1) := by
  obtain ⟨L₀, h⟩ := exists_forall_charge_eq_mul hδ R vR b₀ Kg m kg C D
  refine ⟨L₀, ?_⟩
  rintro L _ hL V _ _ G π s α _ _ ι _ T Φ q E Ω N hs hV hΦ hHerm hq hm hcons hinv hcov hΩ hmem hN
    hdvd
    ⟨hgap, hone⟩
  have hΩ0 : Ω ≠ 0 := fun h0 ↦ by simp [h0] at hΩ
  have hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω} := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rwa [Submodule.span_singleton_le_iff_mem]
    · rw [finrank_span_singleton hΩ0, hone]
  obtain ⟨k, hk, -⟩ := h L hL hs hV hΦ hHerm hq hm hcons hinv hcov hΩ hgap hline
  rw [hN] at hk
  refine hdvd ⟨k, ?_⟩
  exact_mod_cast smul_left_injective ℂ hΩ0 hk

/-- **No uniform gap for half-odd-integer spins.** Let `S_v` be a component of the spin at the site
`v`: a Hermitian operator on the site whose eigenvalues are half-odd integers, of norm at most `m`,
covariant under the translation. Let the terms of a uniformly local interaction
commute with the total spin component `∑_v S_v`, let the Hamiltonian be invariant under the
translation and commute with an invertible operator `W` that reverses `∑_v S_v`, such as the
rotation of all spins by `π` about a perpendicular axis. If the number of sites in a slice is
odd, then for large `L` the Hamiltonian does not have a unique ground state with a gap `δ`, for
any fixed `δ > 0`. Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section
`sec: example two`, last paragraph. -/
theorem exists_forall_not_isGapped_of_halfOddInteger {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ)
    (b₀ Kg m : ℝ) (kg : ℕ) (C : ℝ) (D : ℕ) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ {V : Type*} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} {π : V → ZMod L} {s : Equiv.Perm V}
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset V} {Φ : Interaction (fun _ : V ↦ α) T}
      {S : V → Matrix (Config fun _ : V ↦ α)
        (Config fun _ : V ↦ α) ℂ}
      {W : Matrix (Config fun _ : V ↦ α) (Config fun _ : V ↦ α) ℂ}
      {E : ℝ},
      IsCircleTranslation G π s → Odd (circleSlice π 0).card →
      (Fintype.card V : ℝ) ≤ C * (1 + L) ^ D →
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      (∀ v, S v ∈ supportedOperators _ {v}) → (∀ v, (S v).IsHermitian) →
      (∀ v, spectrum ℂ (S v) ⊆ Set.range fun n : ℤ ↦ (n : ℂ) + 1 / 2) → (∀ v, ‖S v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (∑ v, S v)) →
      Commute (sitePermOp s) Φ.hamiltonian →
      (∀ v, sitePermOp s * S v * (sitePermOp s)ᴴ =
        S (s v)) →
      IsUnit W → Commute W Φ.hamiltonian → W * ∑ v, S v = -((∑ v, S v) * W) →
      ¬ (IsGapped Φ.hamiltonian E δ ∧ Module.finrank ℂ (groundSpace Φ.hamiltonian E) = 1) := by
  obtain ⟨L₀, h⟩ := exists_forall_even_of_halfOddInteger hδ (w := 0) (by rwa [mul_zero]) le_rfl
    R vR b₀ Kg m kg C D
  refine ⟨L₀, ?_⟩
  rintro L _ hL V _ _ G π s α _ _ ι _ T Φ S W E hs hodd hV hΦ hHerm hS hSH hspec hm hcons hinv hcov
    hW hWH hWs
    ⟨hgap, hone⟩
  have hH := Φ.isHermitian_hamiltonian hHerm
  exact Nat.not_even_one (h L hL hs hodd hV hΦ hHerm hS hSH hspec hm hcons hinv hcov
    hW hWH hWs
    (hgap.isLowEnergyPatch hH) (by rw [trace_groundProjection hH, hone]))

end ManyBody
