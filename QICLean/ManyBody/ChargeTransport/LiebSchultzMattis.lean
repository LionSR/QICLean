/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.TorusLayer
public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.ManyBody.Hamiltonian.PatchClustering
public import QICLean.ManyBody.Sites.Relabel
import QICLean.Analysis.Exponential.AlmostInvariantProjection
import QICLean.Analysis.Exponential.ProjectionCompression
import QICLean.Analysis.Norm.ContractionChain
import QICLean.ManyBody.ChargeTransport.Fluctuations
import QICLean.ManyBody.ChargeTransport.TorusGapped
import QICLean.ManyBody.Dynamics.RapidDecay
import QICLean.ManyBody.Hamiltonian.GroundPatch
import QICLean.ManyBody.Hamiltonian.SpectralFlow.Projection

/-!
# The Lieb–Schultz–Mattis theorem in every dimension

A translation on the torus moves through one boundary of the half torus the charge of one layer:
for on-site charges the charge of a hyperplane slice, for charges of range `R_q` the sum of the
terms of the half torus that meet the slice. Let `P` be the projection onto the `p` lowest
energies, below a gap, of a translation-invariant charge-conserving Hamiltonian. The rational index
theorem makes `p` times the average charge of a layer close to an integer. The trace of the total
charge in the patch is an integer that is shared equally by the layers, so that `p` times the
charge of a layer is exactly an integer when the torus is large. The denominator of the filling
per layer therefore divides `p`. For a unique ground state, `p = 1`, the filling is an integer. A
half-odd-integer spin at each of an odd number of sites per slice forces `p` to be even. The
theorems are proved for charges of finite range; the on-site statements are their case `R_q = 0`.

## Main results

* `ManyBody.exists_hasRapidDecay_trace_layerCharge`,
  `ManyBody.exists_forall_trace_layerCharge_eq_mul`,
  `ManyBody.exists_forall_den_dvd_of_filling_of_hasChargeRange`,
  `ManyBody.exists_forall_den_dvd_of_density_of_hasChargeRange`,
  `ManyBody.exists_int_mul_density_eq_of_hasChargeRange` — the theorems below for charges of finite
  range.
* `ManyBody.exists_hasRapidDecay_trace_sliceCharge` — the fractional Lieb–Schultz–Mattis theorem of
  Bachmann, Bols, De Roeck and Fraas.
* `ManyBody.exists_forall_trace_charge_eq_mul` — for large tori the trace of the charge of a slice
  is exactly an integer.
* `ManyBody.exists_forall_den_dvd_of_filling`, `ManyBody.exists_forall_den_dvd_of_density` — the
  denominator of the filling divides the number of low-energy states.
* `ManyBody.exists_int_mul_density_eq` — the density of a sequence of two-dimensional systems.
* `ManyBody.exists_hasRapidDecay_sliceCharge`, `ManyBody.exists_forall_charge_eq_mul`,
  `ManyBody.exists_forall_not_isGapped_of_not_dvd` — the case of a unique ground state.
* `ManyBody.exists_forall_even_of_halfOddInteger`,
  `ManyBody.exists_forall_not_isGapped_of_halfOddInteger` — half-odd-integer spins.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section `sec: example two`.
* Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Section `sec: flsm`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace ManyBody

variable {d L : ℕ}

/-! ### The theorem -/

/-- The trace of a Hermitian matrix against a projection is real, hence within `1` of an integer. -/
private theorem exists_int_norm_trace_mul_sub_le_one {n : Type*} [Fintype n]
    {P A : Matrix n n ℂ} (hP : IsStarProjection P) (hA : A.IsHermitian) :
    ∃ k : ℤ, ‖(P * A).trace - k‖ ≤ 1 := by
  have h : star (P * A).trace = (P * A).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hA.eq, show Pᴴ = P from hP.isSelfAdjoint,
      trace_mul_comm]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, (P * A).trace = x := ⟨_, (Complex.conj_eq_iff_re.mp h).symm⟩
  refine ⟨round x, ?_⟩
  rw [hx, show (x : ℂ) - ((round x : ℤ) : ℂ) = ((x - round x : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs]
  linarith [abs_sub_round x]

section Covariance

variable [NeZero L] {α : Type*} [Fintype α] [DecidableEq α] {j : Fin d}

/-- The terms of on-site charges covariant under the translation are covariant. -/
private theorem conj_onSiteCharge {q : (Fin d → ZMod L) → Matrix (Config fun _ : Fin d → ZMod L ↦ α)
    (Config fun _ : Fin d → ZMod L ↦ α) ℂ}
    (hcov : ∀ v, sitePermOp (torusShift L j) * q v * (sitePermOp (torusShift L j))ᴴ =
      q (torusShift L j v)) (Z : Finset (Fin d → ZMod L)) :
    sitePermOp (torusShift L j) * onSiteCharge q Z * (sitePermOp (torusShift L j))ᴴ =
      onSiteCharge q (Z.image (torusShift L j)) := by
  by_cases hZ : ∃ u, Z = {u}
  · obtain ⟨u, rfl⟩ := hZ
    rw [Finset.image_singleton, onSiteCharge_singleton, onSiteCharge_singleton, hcov]
  · rw [onSiteCharge_eq_zero q fun u hu ↦ hZ ⟨u, hu⟩, Matrix.mul_zero, Matrix.zero_mul,
      onSiteCharge_eq_zero q fun v hv ↦ hZ ?_]
    have h1 := congrArg Finset.card hv
    rw [Finset.card_image_of_injective _ (torusShift L j).injective, Finset.card_singleton] at h1
    exact Finset.card_eq_one.mp h1

end Covariance

section OnSite

variable [NeZero L] {n : Type*}

private theorem layerCharge_onSiteCharge_eq (hL : 2 ≤ L) (q : (Fin d → ZMod L) → Matrix n n ℂ)
    (j : Fin d) (a : ZMod L) :
    layerCharge (onSiteCharge q) j a = regionCharge q (torusSlice j a) := by
  rw [layerCharge_onSiteCharge, Finset.inter_eq_right.mpr (torusSlice_subset_halfTorusFrom hL j a)]

omit [NeZero L] in
private theorem onSiteCharge_empty (q : (Fin d → ZMod L) → Matrix n n ℂ) : onSiteCharge q ∅ = 0 :=
  onSiteCharge_eq_zero q fun v h ↦ Finset.not_nonempty_empty (h ▸ Finset.singleton_nonempty v)

end OnSite

/-- **The fractional Lieb–Schultz–Mattis theorem for charges of finite range.** Fix the dimension of
the torus, a gap `γ`, a width `w` with `γ > 2 w`, a rank `p ≥ 1`, the constants of a uniformly local
interaction, a range `R_q` and a bound `m` on the norms of the charges `q_Z`. There is a function
`g` of rapid decay such that the following holds for every side length `L`, every direction `j` and
every system of identical spins on the torus `ℤ_L^d`. Let the charges have range `R_q`, let the
Hamiltonian of such an interaction with Hermitian terms, each conserving the total charge, be
invariant under the translation by one site in the direction `j`, and let the translation map each
`q_Z` to `q_{Z + e_j}`. Let `P` be the projection onto its `p` lowest energies, which lie in an
interval of length `w` and are separated from the others by at least `γ`. Then `tr(P Q_{[0]})` is
within `g(L)` of an integer, where `Q_{[0]}` is the layer of the charge at the slice `{x_j = 0}`:
the translation moves the charge of the half torus by `-Q_{[0]}` and a sum of terms near the slice
`L / 2`. Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Corollary `cor:LSM`, with eq.
`translation` for charges of finite range.

**Scope restriction (square tori):** the source allows the product of a circle of length `L₁` with
any graph of dimension `d - 1`, provided that `L₁` is at least proportional to the diameter. This is
the statement for `ℤ_L^d`. See `docs/paper-gaps/bbdf_charge_transport_spin_systems.tex`. -/
theorem exists_hasRapidDecay_trace_layerCharge (d : ℕ) {w γ : ℝ} (hγ0 : 0 < γ) (hγ : 2 * w < γ)
    {p : ℕ} (hp1 : 1 ≤ p) (R vR : ℕ) (b₀ m : ℝ) (Rq : ℕ) :
    ∃ g : ℕ → ℝ, HasRapidDecay g ∧ ∀ (L : ℕ) [NeZero L] (j : Fin d)
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset (Fin d → ZMod L)} {Φ : Interaction (fun _ : Fin d → ZMod L ↦ α) T}
      {q : Finset (Fin d → ZMod L) → Matrix (Config fun _ : Fin d → ZMod L ↦ α)
        (Config fun _ : Fin d → ZMod L ↦ α) ℂ}
      {P : Matrix (Config fun _ : Fin d → ZMod L ↦ α) (Config fun _ : Fin d → ZMod L ↦ α) ℂ},
      IsUniformlyLocal (torusGraph d L) Φ R vR b₀ (2 ^ d) d → (∀ i, (Φ.term i).IsHermitian) →
      IsLocalCharge (supportedOperators fun _ : Fin d → ZMod L ↦ α) q →
      HasChargeRange (torusGraph d L) q Rq → (∀ Z, ‖q Z‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (totalCharge q Finset.univ)) →
      Commute (sitePermOp (torusShift L j)) Φ.hamiltonian →
      (∀ Z, sitePermOp (torusShift L j) * q Z * (sitePermOp (torusShift L j))ᴴ =
        q (Z.image (torusShift L j))) →
      IsLowEnergyPatch Φ.hamiltonian P w γ → P.trace = p →
      ∃ k : ℤ, ‖(P * layerCharge q j 0).trace - k‖ ≤ g L := by
  set K := (2 * Rq + 1) ^ d with hK
  obtain ⟨g, hg, h⟩ := exists_hasRapidDecay_trace_transportedCharge_torus_of_hasChargeRange d hγ0
    hγ hp1 R vR b₀ m Rq (hasRapidDecay_ite 1) (|m| * (1 + 2 ^ K))
  refine ⟨fun L ↦ (if L < 8 * (Rq + 1) then 1 else 0) + |g L|, (hasRapidDecay_ite _).add hg.abs, ?_⟩
  intro L _ j α _ _ ι _ T Φ q P hΦ hHerm hq hqR hm hcons hinv hcov hP hp
  have hlayer : (layerCharge q j 0).IsHermitian := hq.isHermitian_sum _
  rcases Nat.lt_or_ge L (8 * (Rq + 1)) with hL | hL
  · obtain ⟨k, hk⟩ := exists_int_norm_trace_mul_sub_le_one hP.isStarProjection hlayer
    refine ⟨k, hk.trans ?_⟩
    beta_reduce
    rw [ite_eq_left hL]
    linarith [abs_nonneg (g L)]
  beta_reduce
  rw [ite_eq_right (by omega), zero_add]
  have hf : (if L < 1 then (1 : ℝ) else 0) = 0 := ite_eq_right (by have := NeZero.pos L; omega)
  set W := sitePermOp (α := α) (torusShift L j) with hW
  have hWu : W ∈ unitaryGroup _ ℂ := sitePermOp_mem_unitary _
  have hWU : Wᴴ ∈ unitaryGroup _ ℂ := Unitary.star_mem hWu
  have hcomm : Commute Wᴴ Φ.hamiltonian := by
    have h1 := hinv.star_star
    rwa [star_eq_conjTranspose, star_eq_conjTranspose,
      (Φ.isHermitian_hamiltonian hHerm).eq] at h1
  have hWP := commute_of_isSpectralPatch hγ0 (Φ.isHermitian_hamiltonian hHerm) hP.isSpectralPatch
    hcomm.symm
  -- a term meeting a slice lies in the strip about it
  have hstrip (a : ZMod L) (Z : Finset (Fin d → ZMod L)) (hZ : ¬Disjoint Z (torusSlice j a)) :
      q Z ∈ supportedOperators _ (torusStrip j a (L / 8)) := by
    by_cases h0 : q Z = 0
    · rw [h0]
      exact zero_mem _
    refine supportedOperators_mono (((hqR.subset_graphNeighborhood h0 hZ).trans
      (graphNeighborhood_mono_left (torusSlice_subset_torusStrip j a 0))).trans
      ((graphNeighborhood_torusStrip_subset j a 0 Rq).trans (torusStrip_subset ?_))) (hq.mem Z)
    simp only [sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero, add_zero]
    omega
  obtain ⟨k, hk⟩ := h L j (U := Wᴴ) (Tm := -layerCharge q j 0)
    (Tp := ∑ Z with Z ⊆ halfTorusFrom j 1 ∧ ¬Z ⊆ halfTorus j, q Z) hΦ hHerm hq hqR hm hcons hP hp
    { mem_unitaryGroup := hWU
      exists_norm_conj_sub_le := fun S A hA n ↦ by
        rw [conjTranspose_conjTranspose]
        have h1 := sitePermOp_mul_mul_conjTranspose_mem_supportedOperators (torusShift L j) hA
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rcases S.eq_empty_or_nonempty with rfl | hS
          · exact ⟨_, by simpa using h1, by simp [hW]⟩
          · refine ⟨0, zero_mem _, ?_⟩
            rw [sub_zero, hW, norm_sitePermOp_mul_mul_conjTranspose, ite_eq_left one_pos, one_mul]
            exact le_mul_of_one_le_right (norm_nonneg _) (by exact_mod_cast hS.card_pos)
        · refine ⟨_, supportedOperators_mono ((image_torusShift_subset j S).trans
            (graphNeighborhood_mono _ _ hn)) h1, ?_⟩
          rw [hW, sub_self, norm_zero, ite_eq_right (by omega)]
          simp
      isHermitian_minus := hlayer.neg
      isHermitian_plus := hq.isHermitian_sum _
      minus_mem := neg_mem (sum_mem fun Z hZ ↦ hstrip 0 Z (Finset.mem_filter.mp hZ).2.2)
      plus_mem := sum_mem fun Z hZ ↦ by
        obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hZ
        obtain ⟨x, hxZ, hx⟩ := Finset.not_subset.mp h2
        refine hstrip ((L / 2 : ℕ) : ZMod L) Z
          (Finset.not_disjoint_iff.mpr ⟨x, hxZ, mem_torusSlice.mpr ?_⟩)
        exact (eq_of_mem_halfTorusFrom_add_one (a := 0) (by rw [zero_add]; exact h1 hxZ)
          (by rwa [halfTorusFrom_zero])).trans (zero_add _)
      norm_conj_sub_le := by
        rw [conjTranspose_conjTranspose, conj_totalCharge_halfTorus_sub hcov, hf]
        refine le_of_eq (norm_eq_zero.mpr ?_)
        abel
      norm_exp_sub_one_le := by
        rw [← sub_eq_add_neg, totalCharge_halfTorus_sub_layerCharge,
          hq.hermitianUnitaryPath_sum_two_pi, sub_self, norm_zero, hf]
      norm_minus_le := by
        have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm ∅)
        have hV : (1 : ℝ) ≤ Fintype.card (Fin d → ZMod L) := by exact_mod_cast Fintype.card_pos
        rw [norm_neg, layerCharge]
        refine (hqR.norm_sum_le (fun x ↦ card_graphBall_torusGraph_le x Rq) hm _).trans ?_
        rw [abs_of_nonneg hm0]
        calc m * (1 + Fintype.card (Fin d → ZMod L) * 2 ^ K)
            ≤ m * (Fintype.card (Fin d → ZMod L) + Fintype.card (Fin d → ZMod L) * 2 ^ K) := by
              gcongr
          _ = m * (1 + 2 ^ K) * Fintype.card (Fin d → ZMod L) := by ring
      norm_commutator_le := by
        rw [hf]
        exact (norm_eq_zero.mpr (sub_eq_zero.mpr hWP.eq)).le }
  refine ⟨-k, ?_⟩
  rw [mul_neg, trace_neg] at hk
  rw [← norm_neg]
  convert hk.trans (le_abs_self _) using 2
  push_cast
  ring

/-- **The fractional Lieb–Schultz–Mattis theorem.** Fix the dimension of the torus, a gap `γ`, a
width `w` with `γ > 2 w`, a rank `p ≥ 1`, the constants of a uniformly local interaction and a bound
`m` on the on-site charges. There is a function `g` of rapid decay such that the following holds for
every side length `L`, every direction `j` and every system of identical spins on the torus `ℤ_L^d`.
Let the Hamiltonian of such an interaction with Hermitian terms, each conserving the total charge,
and the on-site charges be invariant under the translation by one site in the direction `j`. Let `P`
be the projection onto its `p` lowest energies, which lie in an interval of length `w` and are
separated from the others by at least `γ`. Then `p ⟨Q_{[0]}⟩_P = tr(P Q_{[0]})` is within `g(L)` of
an integer, where `Q_{[0]}` is the charge of the slice `{x_j = 0}`. Bachmann, Bols, De Roeck and
Fraas, arXiv:2001.06458, Corollary `cor:LSM`.

**Scope restriction (square tori):** the source allows the product of a circle of length `L₁` with
any graph of dimension `d - 1`, provided that `L₁` is at least proportional to the diameter. This is
the statement for `ℤ_L^d`. See `docs/paper-gaps/bbdf_charge_transport_spin_systems.tex`. -/
theorem exists_hasRapidDecay_trace_sliceCharge (d : ℕ) {w γ : ℝ} (hγ0 : 0 < γ) (hγ : 2 * w < γ)
    {p : ℕ} (hp1 : 1 ≤ p) (R vR : ℕ) (b₀ m : ℝ) :
    ∃ g : ℕ → ℝ, HasRapidDecay g ∧ ∀ (L : ℕ) [NeZero L] (j : Fin d)
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset (Fin d → ZMod L)} {Φ : Interaction (fun _ : Fin d → ZMod L ↦ α) T}
      {q : (Fin d → ZMod L) → Matrix (Config fun _ : Fin d → ZMod L ↦ α)
        (Config fun _ : Fin d → ZMod L ↦ α) ℂ}
      {P : Matrix (Config fun _ : Fin d → ZMod L ↦ α) (Config fun _ : Fin d → ZMod L ↦ α) ℂ},
      IsUniformlyLocal (torusGraph d L) Φ R vR b₀ (2 ^ d) d → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      Commute (sitePermOp (torusShift L j)) Φ.hamiltonian →
      (∀ v, sitePermOp (torusShift L j) * q v * (sitePermOp (torusShift L j))ᴴ =
        q (torusShift L j v)) →
      IsLowEnergyPatch Φ.hamiltonian P w γ → P.trace = p →
      ∃ k : ℤ, ‖(P * regionCharge q (torusSlice j 0)).trace - k‖ ≤ g L := by
  obtain ⟨g, hg, h⟩ := exists_hasRapidDecay_trace_layerCharge d hγ0 hγ hp1 R vR b₀ |m| 0
  refine ⟨fun L ↦ (if L < 2 then 1 else 0) + |g L|, (hasRapidDecay_ite 2).add hg.abs, ?_⟩
  intro L _ j α _ _ ι _ T Φ q P hΦ hHerm hq hm hcons hinv hcov hP hp
  rcases Nat.lt_or_ge L 2 with hL | hL
  · obtain ⟨k, hk⟩ := exists_int_norm_trace_mul_sub_le_one hP.isStarProjection
      (hq.isHermitian_regionCharge (torusSlice j 0))
    refine ⟨k, hk.trans ?_⟩
    beta_reduce
    rw [ite_eq_left hL]
    linarith [abs_nonneg (g L)]
  have hQ := totalCharge_onSiteCharge q Finset.univ
  obtain ⟨k, hk⟩ := h L j hΦ hHerm hq.isLocalCharge (hasChargeRange_onSiteCharge _ q)
    (norm_onSiteCharge_le hm) (by rwa [hQ]) hinv (conj_onSiteCharge hcov) hP hp
  rw [layerCharge_onSiteCharge_eq hL] at hk
  exact ⟨k, hk.trans (by beta_reduce; rw [ite_eq_right (by omega), zero_add]; exact le_abs_self _)⟩

/-! ### Exact filling -/

/-- **The exact filling of a low-energy patch, for charges of finite range.** In the situation of
`exists_hasRapidDecay_trace_layerCharge` there is a side length `L₀`, depending on the constants
only, such that for `L ≥ L₀` there is an integer `k` with `tr(P (Q - q_∅)) = L k` for the total
charge `Q` without its term for the empty region, and `tr(P Q_{[a]}) = k` for the layer at every
slice. The trace of `Q - q_∅` in the patch is an integer that is shared equally by the `L` layers,
so that `tr(P Q_{[0]})` is a multiple of `1 / L`, while the error in the theorem decays faster than
`1 / L`. Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Section `sec: flsm`: the identity
`⟨Q_{[0]}⟩_P = ⟨Q_Λ⟩_P / L₁`. -/
theorem exists_forall_trace_layerCharge_eq_mul (d : ℕ) {w γ : ℝ} (hγ0 : 0 < γ) (hγ : 2 * w < γ)
    {p : ℕ} (hp1 : 1 ≤ p) (R vR : ℕ) (b₀ m : ℝ) (Rq : ℕ) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ (j : Fin d)
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset (Fin d → ZMod L)} {Φ : Interaction (fun _ : Fin d → ZMod L ↦ α) T}
      {q : Finset (Fin d → ZMod L) → Matrix (Config fun _ : Fin d → ZMod L ↦ α)
        (Config fun _ : Fin d → ZMod L ↦ α) ℂ}
      {P : Matrix (Config fun _ : Fin d → ZMod L ↦ α) (Config fun _ : Fin d → ZMod L ↦ α) ℂ},
      IsUniformlyLocal (torusGraph d L) Φ R vR b₀ (2 ^ d) d → (∀ i, (Φ.term i).IsHermitian) →
      IsLocalCharge (supportedOperators fun _ : Fin d → ZMod L ↦ α) q →
      HasChargeRange (torusGraph d L) q Rq → (∀ Z, ‖q Z‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (totalCharge q Finset.univ)) →
      Commute (sitePermOp (torusShift L j)) Φ.hamiltonian →
      (∀ Z, sitePermOp (torusShift L j) * q Z * (sitePermOp (torusShift L j))ᴴ =
        q (Z.image (torusShift L j))) →
      IsLowEnergyPatch Φ.hamiltonian P w γ → P.trace = p →
      ∃ k : ℤ, (P * (totalCharge q Finset.univ - q ∅)).trace = L * k ∧
        ∀ a, (P * layerCharge q j a).trace = k := by
  obtain ⟨g, hg, h⟩ := exists_hasRapidDecay_trace_layerCharge d hγ0 hγ hp1 R vR b₀ m Rq
  obtain ⟨C, hC⟩ := hg 2
  refine ⟨max ⌈C⌉₊ (4 * Rq + 2), ?_⟩
  intro L _ hL j α _ _ ι _ T Φ q P hΦ hHerm hq hqR hm hcons hinv hcov hP hp
  obtain ⟨k, hk⟩ := h L j hΦ hHerm hq hqR hm hcons hinv hcov hP hp
  have hH := Φ.isHermitian_hamiltonian hHerm
  set W := sitePermOp (α := α) (torusShift L j) with hW
  have hWP : Commute W P := commute_of_isSpectralPatch hγ0 hH hP.isSpectralPatch hinv.symm
  have hWW : Wᴴ * W = 1 := mem_unitaryGroup_iff'.mp (sitePermOp_mem_unitary _)
  -- every layer has the same charge
  set e : ZMod L → ℂ := fun a ↦ (P * layerCharge q j a).trace with he
  have hstep (a : ZMod L) : e (a + 1) = e a := by
    rw [he]
    beta_reduce
    rw [← conj_layerCharge hcov a, ← mul_assoc, ← mul_assoc, ← hWP.eq, trace_mul_comm, ← mul_assoc,
      ← mul_assoc, hWW, one_mul]
  have hall (a : ZMod L) : e a = e 0 := by
    rw [← ZMod.natCast_zmod_val a]
    induction a.val with
    | zero => rw [Nat.cast_zero]
    | succ n ih => rw [Nat.cast_succ, hstep, ih]
  have hS := totalCharge_univ_sub q
  have htotal : (P * (totalCharge q Finset.univ - q ∅)).trace = L * e 0 := by
    rw [hS, ← sum_layerCharge hqR (le_of_max_le_right hL) j, Finset.mul_sum, trace_sum]
    change ∑ a, e a = _
    simp [hall]
  -- the trace of the total charge is an integer
  have hcommQ : Commute Φ.hamiltonian (totalCharge q Finset.univ - q ∅) :=
    (Commute.sum_left _ _ _ fun i _ ↦ hcons i).sub_right (Commute.sum_left _ _ _ fun i _ ↦
      commute_of_mem_supportedOperators_of_disjoint (Φ.mem i) (hq.mem ∅)
        (Finset.disjoint_empty_right _))
  obtain ⟨N, hN⟩ := exists_int_trace_mul_eq hP.isStarProjection
    (by rw [hS]; exact hq.isHermitian_sum _)
    (by rw [hS]; exact hq.hermitianUnitaryPath_sum_two_pi _)
    (commute_of_isSpectralPatch hγ0 hH hP.isSpectralPatch hcommQ)
  -- the error is smaller than the spacing `1 / L` of the possible values
  have hNL : (N : ℂ) = L * e 0 := by rw [← hN, htotal]
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hgL : L * g L < 1 := by
    have h1 : g L ≤ C / ((L : ℝ) + 1) ^ 2 := (le_abs_self _).trans (hC L)
    have h2 : C ≤ L := (Nat.le_ceil C).trans (by exact_mod_cast le_of_max_le_left hL)
    calc L * g L ≤ L * (C / ((L : ℝ) + 1) ^ 2) := by gcongr
      _ ≤ L * (L / ((L : ℝ) + 1) ^ 2) := by gcongr
      _ < 1 := by
        rw [← mul_div_assoc, div_lt_one (by positivity)]
        nlinarith
  have hNk : N = L * k := by
    have h1 : ‖((N - L * k : ℤ) : ℂ)‖ < 1 := by
      have h2 : ((N - L * k : ℤ) : ℂ) = L * (e 0 - k) := by
        push_cast
        rw [hNL]
        ring
      rw [h2, norm_mul, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left hk hL0.le).trans_lt hgL
    rw [Complex.norm_intCast] at h1
    have h3 : |N - L * k| < 1 := by exact_mod_cast h1
    linarith [Int.abs_lt_one_iff.mp h3]
  have h1 : (L : ℂ) * e 0 = L * k := by
    rw [← hNL, hNk]
    push_cast
    ring
  exact ⟨k, by rw [htotal, h1],
    fun a ↦ (hall a).trans (mul_left_cancel₀ (by exact_mod_cast hL0.ne') h1)⟩

/-- **The exact filling of a low-energy patch.** In the situation of
`exists_hasRapidDecay_trace_sliceCharge` there is a side length `L₀`, depending on the constants
only, such that for `L ≥ L₀` there is an integer `k` with `tr(P Q) = L k` for the total charge `Q`,
and `tr(P Q_{[a]}) = k` for every slice. The trace of the total charge in the patch is an integer
that is shared equally by the `L` slices, so that `tr(P Q_{[0]})` is a multiple of `1 / L`, while
the error in the theorem decays faster than `1 / L`. -/
theorem exists_forall_trace_charge_eq_mul (d : ℕ) {w γ : ℝ} (hγ0 : 0 < γ) (hγ : 2 * w < γ)
    {p : ℕ} (hp1 : 1 ≤ p) (R vR : ℕ) (b₀ m : ℝ) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ (j : Fin d)
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset (Fin d → ZMod L)} {Φ : Interaction (fun _ : Fin d → ZMod L ↦ α) T}
      {q : (Fin d → ZMod L) → Matrix (Config fun _ : Fin d → ZMod L ↦ α)
        (Config fun _ : Fin d → ZMod L ↦ α) ℂ}
      {P : Matrix (Config fun _ : Fin d → ZMod L ↦ α) (Config fun _ : Fin d → ZMod L ↦ α) ℂ},
      IsUniformlyLocal (torusGraph d L) Φ R vR b₀ (2 ^ d) d → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      Commute (sitePermOp (torusShift L j)) Φ.hamiltonian →
      (∀ v, sitePermOp (torusShift L j) * q v * (sitePermOp (torusShift L j))ᴴ =
        q (torusShift L j v)) →
      IsLowEnergyPatch Φ.hamiltonian P w γ → P.trace = p →
      ∃ k : ℤ, (P * regionCharge q Finset.univ).trace = L * k ∧
        ∀ a, (P * regionCharge q (torusSlice j a)).trace = k := by
  obtain ⟨L₀, h⟩ := exists_forall_trace_layerCharge_eq_mul d hγ0 hγ hp1 R vR b₀ |m| 0
  refine ⟨max L₀ 2, ?_⟩
  intro L _ hL j α _ _ ι _ T Φ q P hΦ hHerm hq hm hcons hinv hcov hP hp
  have hQ := totalCharge_onSiteCharge q Finset.univ
  obtain ⟨k, hk, hs⟩ := h L (le_of_max_le_left hL) j hΦ hHerm hq.isLocalCharge
    (hasChargeRange_onSiteCharge _ q) (norm_onSiteCharge_le hm) (by rwa [hQ]) hinv
    (conj_onSiteCharge hcov) hP hp
  rw [hQ, onSiteCharge_empty, sub_zero] at hk
  exact ⟨k, hk, fun a ↦ by rw [← layerCharge_onSiteCharge_eq (le_of_max_le_right hL)]; exact hs a⟩

/-- **The denominator of the filling divides the number of low-energy states, for charges of finite
range.** In the situation of `exists_hasRapidDecay_trace_layerCharge` let `ν` be the average charge
per layer in the patch, `tr(P (Q - q_∅)) / p = L ν`. If `L ≥ L₀`, with `L₀` depending on the
constants only, then the denominator of the rational number `ν` divides `p`. Bachmann, Bols, De
Roeck and Fraas, arXiv:2001.06458, Corollary `cor:LSM`; the error of the source is removed, because
the trace of the total charge is an integer. -/
theorem exists_forall_den_dvd_of_filling_of_hasChargeRange (d : ℕ) {w γ : ℝ}
    (hγ0 : 0 < γ) (hγ : 2 * w < γ) {p : ℕ} (hp1 : 1 ≤ p) (R vR : ℕ) (b₀ m : ℝ) (Rq : ℕ) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ (j : Fin d)
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset (Fin d → ZMod L)} {Φ : Interaction (fun _ : Fin d → ZMod L ↦ α) T}
      {q : Finset (Fin d → ZMod L) → Matrix (Config fun _ : Fin d → ZMod L ↦ α)
        (Config fun _ : Fin d → ZMod L ↦ α) ℂ}
      {P : Matrix (Config fun _ : Fin d → ZMod L ↦ α) (Config fun _ : Fin d → ZMod L ↦ α) ℂ}
      {ν : ℚ},
      IsUniformlyLocal (torusGraph d L) Φ R vR b₀ (2 ^ d) d → (∀ i, (Φ.term i).IsHermitian) →
      IsLocalCharge (supportedOperators fun _ : Fin d → ZMod L ↦ α) q →
      HasChargeRange (torusGraph d L) q Rq → (∀ Z, ‖q Z‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (totalCharge q Finset.univ)) →
      Commute (sitePermOp (torusShift L j)) Φ.hamiltonian →
      (∀ Z, sitePermOp (torusShift L j) * q Z * (sitePermOp (torusShift L j))ᴴ =
        q (Z.image (torusShift L j))) →
      IsLowEnergyPatch Φ.hamiltonian P w γ → P.trace = p →
      (P * (totalCharge q Finset.univ - q ∅)).trace = p * (L * ν) → ν.den ∣ p := by
  obtain ⟨L₀, h⟩ := exists_forall_trace_layerCharge_eq_mul d hγ0 hγ hp1 R vR b₀ m Rq
  refine ⟨L₀, ?_⟩
  intro L _ hL j α _ _ ι _ T Φ q P ν hΦ hHerm hq hqR hm hcons hinv hcov hP hp hν
  obtain ⟨k, hk, -⟩ := h L hL j hΦ hHerm hq hqR hm hcons hinv hcov hP hp
  rw [hν, mul_left_comm] at hk
  have h1 : ((p : ℤ) : ℚ) * ν = k := by
    have h2 := mul_left_cancel₀ (by exact_mod_cast NeZero.ne L) hk
    exact_mod_cast h2
  have h3 : (ν.den : ℤ) ∣ p * ν.num := ⟨k, by
    have h4 := Rat.mul_den_eq_num ν
    have h5 : ((p * ν.num : ℤ) : ℚ) = ((ν.den * k : ℤ) : ℚ) := by
      push_cast at h1 ⊢
      rw [← h1, ← h4]
      ring
    exact_mod_cast h5⟩
  have h6 : IsCoprime (ν.den : ℤ) ν.num := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact ν.reduced.symm
  exact_mod_cast h6.dvd_of_dvd_mul_right h3

/-- **The denominator of the filling divides the number of low-energy states.** In the situation of
`exists_hasRapidDecay_trace_sliceCharge` let `ν` be the average charge per slice in the patch,
`tr(P Q) / p = L ν`. If `L ≥ L₀`, with `L₀` depending on the constants only, then the denominator of
the rational number `ν` divides `p`. In particular every filling `a / b` in lowest terms needs a
multiple of `b` low-energy states. Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Corollary
`cor:LSM`; the error of the source is removed, because the trace of the total charge is an
integer. -/
theorem exists_forall_den_dvd_of_filling (d : ℕ) {w γ : ℝ} (hγ0 : 0 < γ) (hγ : 2 * w < γ)
    {p : ℕ} (hp1 : 1 ≤ p) (R vR : ℕ) (b₀ m : ℝ) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ (j : Fin d)
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset (Fin d → ZMod L)} {Φ : Interaction (fun _ : Fin d → ZMod L ↦ α) T}
      {q : (Fin d → ZMod L) → Matrix (Config fun _ : Fin d → ZMod L ↦ α)
        (Config fun _ : Fin d → ZMod L ↦ α) ℂ}
      {P : Matrix (Config fun _ : Fin d → ZMod L ↦ α) (Config fun _ : Fin d → ZMod L ↦ α) ℂ}
      {ν : ℚ},
      IsUniformlyLocal (torusGraph d L) Φ R vR b₀ (2 ^ d) d → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      Commute (sitePermOp (torusShift L j)) Φ.hamiltonian →
      (∀ v, sitePermOp (torusShift L j) * q v * (sitePermOp (torusShift L j))ᴴ =
        q (torusShift L j v)) →
      IsLowEnergyPatch Φ.hamiltonian P w γ → P.trace = p →
      (P * regionCharge q Finset.univ).trace = p * (L * ν) → ν.den ∣ p := by
  obtain ⟨L₀, h⟩ := exists_forall_den_dvd_of_filling_of_hasChargeRange d hγ0 hγ hp1 R vR b₀ |m| 0
  refine ⟨L₀, ?_⟩
  intro L _ hL j α _ _ ι _ T Φ q P ν hΦ hHerm hq hm hcons hinv hcov hP hp hν
  have hQ := totalCharge_onSiteCharge q Finset.univ
  exact h L hL j hΦ hHerm hq.isLocalCharge (hasChargeRange_onSiteCharge _ q)
    (norm_onSiteCharge_le hm) (by rwa [hQ]) hinv (conj_onSiteCharge hcov) hP hp
    (by rwa [hQ, onSiteCharge_empty, sub_zero])

/-- **The Lieb–Schultz–Mattis theorem at fractional density, for charges of finite range.** In the
situation of `exists_hasRapidDecay_trace_layerCharge` let `ρ` be the average charge per site in the
patch, `tr(P (Q - q_∅)) / p = L^d ρ`. If `L ≥ L₀` and the number `L^{d-1}` of sites in a slice is
coprime to the denominator of `ρ`, then this denominator divides the number `p` of low-energy
states. Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Section `sec: flsm`. -/
theorem exists_forall_den_dvd_of_density_of_hasChargeRange (d : ℕ) {w γ : ℝ}
    (hγ0 : 0 < γ) (hγ : 2 * w < γ) {p : ℕ} (hp1 : 1 ≤ p) (R vR : ℕ) (b₀ m : ℝ) (Rq : ℕ) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ (j : Fin d)
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset (Fin d → ZMod L)} {Φ : Interaction (fun _ : Fin d → ZMod L ↦ α) T}
      {q : Finset (Fin d → ZMod L) → Matrix (Config fun _ : Fin d → ZMod L ↦ α)
        (Config fun _ : Fin d → ZMod L ↦ α) ℂ}
      {P : Matrix (Config fun _ : Fin d → ZMod L ↦ α) (Config fun _ : Fin d → ZMod L ↦ α) ℂ}
      {ρ : ℚ},
      IsUniformlyLocal (torusGraph d L) Φ R vR b₀ (2 ^ d) d → (∀ i, (Φ.term i).IsHermitian) →
      IsLocalCharge (supportedOperators fun _ : Fin d → ZMod L ↦ α) q →
      HasChargeRange (torusGraph d L) q Rq → (∀ Z, ‖q Z‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (totalCharge q Finset.univ)) →
      Commute (sitePermOp (torusShift L j)) Φ.hamiltonian →
      (∀ Z, sitePermOp (torusShift L j) * q Z * (sitePermOp (torusShift L j))ᴴ =
        q (Z.image (torusShift L j))) →
      IsLowEnergyPatch Φ.hamiltonian P w γ → P.trace = p →
      (P * (totalCharge q Finset.univ - q ∅)).trace = p * (L ^ d * ρ) →
      Nat.Coprime ρ.den (L ^ (d - 1)) → ρ.den ∣ p := by
  obtain ⟨L₀, h⟩ := exists_forall_den_dvd_of_filling_of_hasChargeRange d hγ0 hγ hp1 R vR b₀ m Rq
  refine ⟨L₀, ?_⟩
  intro L _ hL j α _ _ ι _ T Φ q P ρ hΦ hHerm hq hqR hm hcons hinv hcov hP hp hρ hco
  have hd : d - 1 + 1 = d := by have := j.pos; omega
  have h1 := h L hL j (ν := (L ^ (d - 1) : ℕ) * ρ) hΦ hHerm hq hqR hm hcons hinv hcov hP hp (by
    rw [hρ]
    nth_rewrite 1 [← hd]
    push_cast
    ring)
  refine Dvd.dvd.trans (dvd_of_eq ?_) h1
  have h2 := Rat.mul_den ((L ^ (d - 1) : ℕ) : ℚ) ρ
  rw [h2, Rat.den_natCast, one_mul, Rat.num_natCast, Int.natAbs_mul, Int.natAbs_natCast,
    Nat.Coprime.gcd_eq_one (Nat.Coprime.mul_left hco.symm ρ.reduced), Nat.div_one]

/-- **The Lieb–Schultz–Mattis theorem at fractional density.** In the situation of
`exists_hasRapidDecay_trace_sliceCharge` let `ρ` be the average charge per site in the patch,
`tr(P Q) / p = L^d ρ`. If `L ≥ L₀` and the number `L^{d-1}` of sites in a slice is coprime to the
denominator of `ρ`, then this denominator divides the number `p` of low-energy states. Bachmann,
Bols, De Roeck and Fraas, arXiv:2001.06458, Section `sec: flsm`. -/
theorem exists_forall_den_dvd_of_density (d : ℕ) {w γ : ℝ} (hγ0 : 0 < γ) (hγ : 2 * w < γ)
    {p : ℕ} (hp1 : 1 ≤ p) (R vR : ℕ) (b₀ m : ℝ) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ (j : Fin d)
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset (Fin d → ZMod L)} {Φ : Interaction (fun _ : Fin d → ZMod L ↦ α) T}
      {q : (Fin d → ZMod L) → Matrix (Config fun _ : Fin d → ZMod L ↦ α)
        (Config fun _ : Fin d → ZMod L ↦ α) ℂ}
      {P : Matrix (Config fun _ : Fin d → ZMod L ↦ α) (Config fun _ : Fin d → ZMod L ↦ α) ℂ}
      {ρ : ℚ},
      IsUniformlyLocal (torusGraph d L) Φ R vR b₀ (2 ^ d) d → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      Commute (sitePermOp (torusShift L j)) Φ.hamiltonian →
      (∀ v, sitePermOp (torusShift L j) * q v * (sitePermOp (torusShift L j))ᴴ =
        q (torusShift L j v)) →
      IsLowEnergyPatch Φ.hamiltonian P w γ → P.trace = p →
      (P * regionCharge q Finset.univ).trace = p * (L ^ d * ρ) →
      Nat.Coprime ρ.den (L ^ (d - 1)) → ρ.den ∣ p := by
  obtain ⟨L₀, h⟩ := exists_forall_den_dvd_of_density_of_hasChargeRange d hγ0 hγ hp1 R vR b₀ |m| 0
  refine ⟨L₀, ?_⟩
  intro L _ hL j α _ _ ι _ T Φ q P ρ hΦ hHerm hq hm hcons hinv hcov hP hp hρ hco
  have hQ := totalCharge_onSiteCharge q Finset.univ
  exact h L hL j hΦ hHerm hq.isLocalCharge (hasChargeRange_onSiteCharge _ q)
    (norm_onSiteCharge_le hm) (by rwa [hQ]) hinv (conj_onSiteCharge hcov) hP hp
    (by rwa [hQ, onSiteCharge_empty, sub_zero]) hco

/-- **The density of a sequence of two-dimensional systems, for charges of finite range.** For every
side length `L = n + 1` let a system on the torus `ℤ_L^2` satisfy the hypotheses of
`exists_hasRapidDecay_trace_layerCharge` with common constants, a common range `R_q` and a common
rank `p`, and let `ρ_L = tr(P (Q - q_∅)) / (p L²)` be its charge density. If `L (ρ - ρ_L)` tends to
zero, then `p ρ` is an integer. Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, eq.
`eq: lsm physical`.

**Scope restriction (square tori):** the source allows `L₁ × L₂` tori with comparable sides, along a
sequence in which `L₂` takes every positive value. See
`docs/paper-gaps/bbdf_charge_transport_spin_systems.tex`. -/
theorem exists_int_mul_density_eq_of_hasChargeRange {w γ : ℝ} (hγ0 : 0 < γ) (hγ : 2 * w < γ)
    {p : ℕ} (hp1 : 1 ≤ p)
    (R vR : ℕ) (b₀ m : ℝ) (Rq : ℕ) (j : Fin 2) {α : ℕ → Type*} [∀ n, Fintype (α n)]
    [∀ n, DecidableEq (α n)] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {T : ∀ n, ι n → Finset (Fin 2 → ZMod (n + 1))}
    {Φ : ∀ n, Interaction (fun _ : Fin 2 → ZMod (n + 1) ↦ α n) (T n)}
    {q : ∀ n, Finset (Fin 2 → ZMod (n + 1)) → Matrix (Config fun _ : Fin 2 → ZMod (n + 1) ↦ α n)
      (Config fun _ : Fin 2 → ZMod (n + 1) ↦ α n) ℂ}
    {P : ∀ n, Matrix (Config fun _ : Fin 2 → ZMod (n + 1) ↦ α n)
      (Config fun _ : Fin 2 → ZMod (n + 1) ↦ α n) ℂ} {ρ : ℝ}
    (hΦ : ∀ n, IsUniformlyLocal (torusGraph 2 (n + 1)) (Φ n) R vR b₀ (2 ^ 2) 2)
    (hHerm : ∀ n i, ((Φ n).term i).IsHermitian)
    (hq : ∀ n, IsLocalCharge (supportedOperators fun _ : Fin 2 → ZMod (n + 1) ↦ α n) (q n))
    (hqR : ∀ n, HasChargeRange (torusGraph 2 (n + 1)) (q n) Rq) (hm : ∀ n Z, ‖q n Z‖ ≤ m)
    (hcons : ∀ n i, Commute ((Φ n).term i) (totalCharge (q n) Finset.univ))
    (hinv : ∀ n, Commute (sitePermOp (torusShift (n + 1) j)) (Φ n).hamiltonian)
    (hcov : ∀ n Z, sitePermOp (torusShift (n + 1) j) * q n Z *
      (sitePermOp (torusShift (n + 1) j))ᴴ = q n (Z.image (torusShift (n + 1) j)))
    (hP : ∀ n, IsLowEnergyPatch (Φ n).hamiltonian (P n) w γ) (hp : ∀ n, (P n).trace = p)
    (hρ : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) *
      (ρ - (P n * (totalCharge (q n) Finset.univ - q n ∅)).trace.re / (p * ((n : ℝ) + 1) ^ 2)))
      Filter.atTop (nhds 0)) :
    ∃ k : ℤ, p * ρ = k := by
  obtain ⟨L₀, h⟩ := exists_forall_trace_layerCharge_eq_mul 2 hγ0 hγ hp1 R vR b₀ m Rq
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
  refine ⟨round (p * ρ), sub_eq_zero.mp (abs_nonpos_iff.mp
    (le_of_forall_pos_le_add fun ε hε ↦ ?_))⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hρ (ε / (2 * p)) (by positivity)
  -- the filling of a slice is close to an integer
  have hclose (n : ℕ) (hn : N + L₀ ≤ n) : ∃ k : ℤ, |((n : ℝ) + 1) * (p * ρ) - k| < ε / 2 := by
    obtain ⟨k, hk, -⟩ := h (n + 1) (by omega) j (hΦ n) (hHerm n) (hq n) (hqR n) (hm n) (hcons n)
      (hinv n)
      (hcov n) (hP n) (hp n)
    refine ⟨k, ?_⟩
    have h1 := hN n (by omega)
    have h2 : (P n * (totalCharge (q n) Finset.univ - q n ∅)).trace.re = ((n : ℝ) + 1) * k := by
      rw [hk, show (((n + 1 : ℕ) : ℂ) * (k : ℂ)) = ((((n : ℝ) + 1) * k : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re]
    have h3 : ((n : ℝ) + 1) * (p * ρ) - k = p * (((n : ℝ) + 1) *
        (ρ - ((n : ℝ) + 1) * k / (p * ((n : ℝ) + 1) ^ 2))) := by
      have : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    rw [Real.dist_eq, sub_zero, h2, lt_div_iff₀ (by positivity)] at h1
    rw [h3, abs_mul, abs_of_pos hp0]
    linarith
  obtain ⟨k₁, hk₁⟩ := hclose (N + L₀) le_rfl
  obtain ⟨k₂, hk₂⟩ := hclose (N + L₀ + 1) (by omega)
  have h4 := round_le (p * ρ) (k₂ - k₁)
  rw [zero_add]
  refine h4.trans ?_
  rw [abs_lt] at hk₁ hk₂
  rw [abs_le]
  push_cast at hk₁ hk₂ ⊢
  constructor <;> linarith

/-- **The density of a sequence of two-dimensional systems.** For every side length `L = n + 1` let
a system on the torus `ℤ_L^2` satisfy the hypotheses of `exists_hasRapidDecay_trace_sliceCharge`
with common constants and a common rank `p`, and let `ρ_L = tr(P Q) / (p L²)` be its charge density.
If `L (ρ - ρ_L)` tends to zero, then `p ρ` is an integer. Bachmann, Bols, De Roeck and Fraas,
arXiv:2001.06458, eq. `eq: lsm physical`.

**Scope restriction (square tori):** the source allows `L₁ × L₂` tori with comparable sides, along a
sequence in which `L₂` takes every positive value. See
`docs/paper-gaps/bbdf_charge_transport_spin_systems.tex`. -/
theorem exists_int_mul_density_eq {w γ : ℝ} (hγ0 : 0 < γ) (hγ : 2 * w < γ) {p : ℕ} (hp1 : 1 ≤ p)
    (R vR : ℕ) (b₀ m : ℝ) (j : Fin 2) {α : ℕ → Type*} [∀ n, Fintype (α n)]
    [∀ n, DecidableEq (α n)] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {T : ∀ n, ι n → Finset (Fin 2 → ZMod (n + 1))}
    {Φ : ∀ n, Interaction (fun _ : Fin 2 → ZMod (n + 1) ↦ α n) (T n)}
    {q : ∀ n, (Fin 2 → ZMod (n + 1)) → Matrix (Config fun _ : Fin 2 → ZMod (n + 1) ↦ α n)
      (Config fun _ : Fin 2 → ZMod (n + 1) ↦ α n) ℂ}
    {P : ∀ n, Matrix (Config fun _ : Fin 2 → ZMod (n + 1) ↦ α n)
      (Config fun _ : Fin 2 → ZMod (n + 1) ↦ α n) ℂ} {ρ : ℝ}
    (hΦ : ∀ n, IsUniformlyLocal (torusGraph 2 (n + 1)) (Φ n) R vR b₀ (2 ^ 2) 2)
    (hHerm : ∀ n i, ((Φ n).term i).IsHermitian) (hq : ∀ n, IsOnSiteCharge (q n))
    (hm : ∀ n v, ‖q n v‖ ≤ m)
    (hcons : ∀ n i, Commute ((Φ n).term i) (regionCharge (q n) Finset.univ))
    (hinv : ∀ n, Commute (sitePermOp (torusShift (n + 1) j)) (Φ n).hamiltonian)
    (hcov : ∀ n v, sitePermOp (torusShift (n + 1) j) * q n v *
      (sitePermOp (torusShift (n + 1) j))ᴴ = q n (torusShift (n + 1) j v))
    (hP : ∀ n, IsLowEnergyPatch (Φ n).hamiltonian (P n) w γ) (hp : ∀ n, (P n).trace = p)
    (hρ : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) *
      (ρ - (P n * regionCharge (q n) Finset.univ).trace.re / (p * ((n : ℝ) + 1) ^ 2)))
      Filter.atTop (nhds 0)) :
    ∃ k : ℤ, p * ρ = k := by
  have hQ (n : ℕ) := totalCharge_onSiteCharge (q n) Finset.univ
  exact exists_int_mul_density_eq_of_hasChargeRange hγ0 hγ hp1 R vR b₀ |m| 0 j
    (fun n ↦ (hΦ n)) hHerm (fun n ↦ (hq n).isLocalCharge)
    (fun n ↦ hasChargeRange_onSiteCharge _ (q n)) (fun n ↦ norm_onSiteCharge_le (hm n))
    (fun n ↦ by rw [hQ n]; exact hcons n) hinv (fun n ↦ conj_onSiteCharge (hcov n)) hP hp
    (by simpa only [hQ, onSiteCharge_empty, sub_zero] using hρ)

/-- **Half-odd-integer spins need an even number of low-energy states.** Let `S_v` be a component of
the spin at the site `v`: a Hermitian operator on the site whose eigenvalues are half-odd integers,
of norm at most `m`, covariant under the translation in the direction `j`. Let the terms of a
uniformly local interaction commute with the total spin component `∑_v S_v`, let the Hamiltonian be
invariant under the translation and commute with an invertible operator `W` that reverses
`∑_v S_v`, such as the rotation of all spins by `π` about a perpendicular axis. Let `P` be a
low-energy patch of rank `p` and width `w` below the gap `γ > 2 w`. If the number `L^{d-1}` of sites
in a slice is odd and `L` is large, then `p` is even: the density of the integer charge
`S_v + 1 / 2` is `1 / 2`. -/
theorem exists_forall_even_of_halfOddInteger (d : ℕ) {w γ : ℝ} (hγ0 : 0 < γ) (hγ : 2 * w < γ)
    {p : ℕ} (hp1 : 1 ≤ p) (R vR : ℕ) (b₀ m : ℝ) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → Odd (L ^ (d - 1)) → ∀ (j : Fin d)
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset (Fin d → ZMod L)} {Φ : Interaction (fun _ : Fin d → ZMod L ↦ α) T}
      {s : (Fin d → ZMod L) → Matrix (Config fun _ : Fin d → ZMod L ↦ α)
        (Config fun _ : Fin d → ZMod L ↦ α) ℂ}
      {W P : Matrix (Config fun _ : Fin d → ZMod L ↦ α) (Config fun _ : Fin d → ZMod L ↦ α) ℂ},
      IsUniformlyLocal (torusGraph d L) Φ R vR b₀ (2 ^ d) d → (∀ i, (Φ.term i).IsHermitian) →
      (∀ v, s v ∈ supportedOperators _ {v}) → (∀ v, (s v).IsHermitian) →
      (∀ v, spectrum ℂ (s v) ⊆ Set.range fun n : ℤ ↦ (n : ℂ) + 1 / 2) → (∀ v, ‖s v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (∑ v, s v)) →
      Commute (sitePermOp (torusShift L j)) Φ.hamiltonian →
      (∀ v, sitePermOp (torusShift L j) * s v * (sitePermOp (torusShift L j))ᴴ =
        s (torusShift L j v)) →
      IsUnit W → Commute W Φ.hamiltonian → W * ∑ v, s v = -((∑ v, s v) * W) →
      IsLowEnergyPatch Φ.hamiltonian P w γ → P.trace = p → Even p := by
  obtain ⟨L₀, h⟩ := exists_forall_den_dvd_of_density d hγ0 hγ hp1 R vR b₀ (m + 1 / 2)
  refine ⟨L₀, ?_⟩
  rintro L _ hL hodd j α _ _ ι _ T Φ s W P hΦ hHerm hs hsH hspec hm hcons hinv hcov hW hWH hWs hP hp
  -- the charge `S_v + 1 / 2`
  set q := fun v ↦ s v + algebraMap ℂ _ (1 / 2) with hq
  have hhalf : (algebraMap ℂ (Matrix (Config fun _ : Fin d → ZMod L ↦ α)
      (Config fun _ : Fin d → ZMod L ↦ α) ℂ) (1 / 2)).IsHermitian := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact isHermitian_one.smul (by simp [IsSelfAdjoint])
  have hsum : regionCharge q Finset.univ = ∑ v, s v +
      ((L ^ d : ℕ) : ℂ) • algebraMap ℂ _ (1 / 2) := by
    rw [regionCharge, hq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  have hqs : IsOnSiteCharge q := by
    refine ⟨fun v ↦ add_mem (hs v) (algebraMap_mem _ _), fun v ↦ (hsH v).add hhalf, fun v ↦ ?_⟩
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
  have hzero : (P * ∑ v, s v).trace = 0 := by
    obtain ⟨W', hW'⟩ := hW.exists_left_inv
    have h1 : (P * ∑ v, s v).trace = -(P * ∑ v, s v).trace := by
      calc (P * ∑ v, s v).trace = (W' * (W * (P * ∑ v, s v))).trace := by
            rw [← mul_assoc, hW', one_mul]
        _ = -(W' * (P * (∑ v, s v) * W)).trace := by
            rw [← mul_assoc W, hWP.eq, mul_assoc P, hWs, mul_neg, mul_neg, trace_neg, mul_assoc P]
        _ = -(P * ∑ v, s v).trace := by
            rw [trace_mul_comm, mul_assoc, mul_eq_one_comm.mp hW', mul_one]
    linear_combination h1 / 2
  have h2 : ((1 / 2 : ℚ)).den = 2 := by norm_num
  have h1 := h L hL j (ρ := 1 / 2) hΦ hHerm hqs hqm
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

/-- **The Lieb–Schultz–Mattis theorem in every dimension**, for a unique ground state. Fix the
dimension of the torus, a gap `δ`, the constants of a uniformly local interaction and a bound `m` on
the on-site charges. There is a function `g` of rapid decay such that the following holds for every
side length `L`, every direction `j` and every system of identical spins on the torus `ℤ_L^d`. Let
the Hamiltonian of such an interaction with Hermitian terms, each conserving the total charge, and
the on-site charges be invariant under the translation by one site in the direction `j`, and let the
Hamiltonian have a unique ground state `Ω` with a gap at least `δ`. Then the expected charge `⟨Ω,
Q_{[0]} Ω⟩` of the slice `{x_j = 0}` is within `g(L)` of an integer. Bachmann, Bols, De Roeck and
Fraas, arXiv:1810.07351, Section `sec: example two`. -/
theorem exists_hasRapidDecay_sliceCharge (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ) (b₀ m : ℝ) :
    ∃ g : ℕ → ℝ, HasRapidDecay g ∧ ∀ (L : ℕ) [NeZero L] (j : Fin d)
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset (Fin d → ZMod L)} {Φ : Interaction (fun _ : Fin d → ZMod L ↦ α) T}
      {q : (Fin d → ZMod L) → Matrix (Config fun _ : Fin d → ZMod L ↦ α)
        (Config fun _ : Fin d → ZMod L ↦ α) ℂ}
      {E : ℝ} {Ω : EuclideanSpace ℂ (Config fun _ : Fin d → ZMod L ↦ α)},
      IsUniformlyLocal (torusGraph d L) Φ R vR b₀ (2 ^ d) d → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      Commute (sitePermOp (torusShift L j)) Φ.hamiltonian →
      (∀ v, sitePermOp (torusShift L j) * q v * (sitePermOp (torusShift L j))ᴴ =
        q (torusShift L j v)) →
      ‖Ω‖ = 1 → IsGapped Φ.hamiltonian E δ →
      groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω} →
      ∃ k : ℤ, ‖⟪Ω, toEuclideanCLM (𝕜 := ℂ) (regionCharge q (torusSlice j 0)) Ω⟫_ℂ - k‖ ≤ g L := by
  obtain ⟨g, hg, h⟩ := exists_hasRapidDecay_trace_sliceCharge d hδ (w := 0) (by rwa [mul_zero])
    le_rfl R vR b₀ m
  refine ⟨g, hg, ?_⟩
  intro L _ j α _ _ ι _ T Φ q E Ω hΦ hHerm hq hm hcons hinv hcov hΩ hgap hline
  obtain ⟨k, hk⟩ := h L j hΦ hHerm hq hm hcons hinv hcov
    (hgap.isLowEnergyPatch_vecMulVec (Φ.isHermitian_hamiltonian hHerm) hΩ hline)
    ((trace_vecMulVec_star_self hΩ).trans Nat.cast_one.symm)
  exact ⟨k, by rwa [trace_vecMulVec_star_mul] at hk⟩

/-- **Integer filling.** In the situation of `exists_hasRapidDecay_sliceCharge` there is a side
length `L₀`, depending on the constants only, such that for `L ≥ L₀` the total charge of the ground
state is an integer multiple `L k` of the number of slices, and the expected charge of every slice
`{x_j = 0}` is exactly `k`. Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section `sec:
example two`. -/
theorem exists_forall_charge_eq_mul (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ) (b₀ m : ℝ) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ (j : Fin d)
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset (Fin d → ZMod L)} {Φ : Interaction (fun _ : Fin d → ZMod L ↦ α) T}
      {q : (Fin d → ZMod L) → Matrix (Config fun _ : Fin d → ZMod L ↦ α)
        (Config fun _ : Fin d → ZMod L ↦ α) ℂ}
      {E : ℝ} {Ω : EuclideanSpace ℂ (Config fun _ : Fin d → ZMod L ↦ α)},
      IsUniformlyLocal (torusGraph d L) Φ R vR b₀ (2 ^ d) d → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      Commute (sitePermOp (torusShift L j)) Φ.hamiltonian →
      (∀ v, sitePermOp (torusShift L j) * q v * (sitePermOp (torusShift L j))ᴴ =
        q (torusShift L j v)) →
      ‖Ω‖ = 1 → IsGapped Φ.hamiltonian E δ →
      groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω} →
      ∃ k : ℤ, toEuclideanCLM (𝕜 := ℂ) (regionCharge q Finset.univ) Ω = ((L * k : ℤ) : ℂ) • Ω ∧
        ⟪Ω, toEuclideanCLM (𝕜 := ℂ) (regionCharge q (torusSlice j 0)) Ω⟫_ℂ = k := by
  obtain ⟨L₀, h⟩ := exists_forall_trace_charge_eq_mul d hδ (w := 0) (by rwa [mul_zero]) le_rfl
    R vR b₀ m
  refine ⟨L₀, ?_⟩
  intro L _ hL j α _ _ ι _ T Φ q E Ω hΦ hHerm hq hm hcons hinv hcov hΩ hgap hline
  obtain ⟨k, hk, hs⟩ := h L hL j hΦ hHerm hq hm hcons hinv hcov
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
`exists_hasRapidDecay_sliceCharge` there is a side length `L₀`, depending on the gap `δ` and the
other constants only, such that for `L ≥ L₀` the following holds. If a ground state of the
translation-invariant charge-conserving Hamiltonian has total charge `N`, and the filling `N / L`
per slice is not an integer, then the Hamiltonian does not have a unique ground state with a gap
`δ`. Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section `sec: example two`. -/
theorem exists_forall_not_isGapped_of_not_dvd (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ)
    (b₀ m : ℝ) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ (j : Fin d)
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset (Fin d → ZMod L)} {Φ : Interaction (fun _ : Fin d → ZMod L ↦ α) T}
      {q : (Fin d → ZMod L) → Matrix (Config fun _ : Fin d → ZMod L ↦ α)
        (Config fun _ : Fin d → ZMod L ↦ α) ℂ}
      {E : ℝ} {Ω : EuclideanSpace ℂ (Config fun _ : Fin d → ZMod L ↦ α)} {N : ℤ},
      IsUniformlyLocal (torusGraph d L) Φ R vR b₀ (2 ^ d) d → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      Commute (sitePermOp (torusShift L j)) Φ.hamiltonian →
      (∀ v, sitePermOp (torusShift L j) * q v * (sitePermOp (torusShift L j))ᴴ =
        q (torusShift L j v)) →
      ‖Ω‖ = 1 → Ω ∈ groundSpace Φ.hamiltonian E →
      toEuclideanCLM (𝕜 := ℂ) (regionCharge q Finset.univ) Ω = (N : ℂ) • Ω → ¬ (L : ℤ) ∣ N →
      ¬ (IsGapped Φ.hamiltonian E δ ∧ Module.finrank ℂ (groundSpace Φ.hamiltonian E) = 1) := by
  obtain ⟨L₀, h⟩ := exists_forall_charge_eq_mul d hδ R vR b₀ m
  refine ⟨L₀, ?_⟩
  rintro L _ hL j α _ _ ι _ T Φ q E Ω N hΦ hHerm hq hm hcons hinv hcov hΩ hmem hN hdvd
    ⟨hgap, hone⟩
  have hΩ0 : Ω ≠ 0 := fun h0 ↦ by simp [h0] at hΩ
  have hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω} := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rwa [Submodule.span_singleton_le_iff_mem]
    · rw [finrank_span_singleton hΩ0, hone]
  obtain ⟨k, hk, -⟩ := h L hL j hΦ hHerm hq hm hcons hinv hcov hΩ hgap hline
  rw [hN] at hk
  refine hdvd ⟨k, ?_⟩
  exact_mod_cast smul_left_injective ℂ hΩ0 hk

/-- **No uniform gap for half-odd-integer spins.** Let `S_v` be a component of the spin at the site
`v`: a Hermitian operator on the site whose eigenvalues are half-odd integers, of norm at most `m`,
covariant under the translation in the direction `j`. Let the terms of a uniformly local interaction
commute with the total spin component `∑_v S_v`, let the Hamiltonian be invariant under the
translation and commute with an invertible operator `W` that reverses `∑_v S_v`, such as the
rotation of all spins by `π` about a perpendicular axis. If the number `L^{d-1}` of sites in a slice
is odd, then for large `L` the Hamiltonian does not have a unique ground state with a gap `δ`, for
any fixed `δ > 0`. Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section
`sec: example two`, last paragraph. -/
theorem exists_forall_not_isGapped_of_halfOddInteger (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ)
    (b₀ m : ℝ) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → Odd (L ^ (d - 1)) → ∀ (j : Fin d)
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset (Fin d → ZMod L)} {Φ : Interaction (fun _ : Fin d → ZMod L ↦ α) T}
      {s : (Fin d → ZMod L) → Matrix (Config fun _ : Fin d → ZMod L ↦ α)
        (Config fun _ : Fin d → ZMod L ↦ α) ℂ}
      {W : Matrix (Config fun _ : Fin d → ZMod L ↦ α) (Config fun _ : Fin d → ZMod L ↦ α) ℂ}
      {E : ℝ},
      IsUniformlyLocal (torusGraph d L) Φ R vR b₀ (2 ^ d) d → (∀ i, (Φ.term i).IsHermitian) →
      (∀ v, s v ∈ supportedOperators _ {v}) → (∀ v, (s v).IsHermitian) →
      (∀ v, spectrum ℂ (s v) ⊆ Set.range fun n : ℤ ↦ (n : ℂ) + 1 / 2) → (∀ v, ‖s v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (∑ v, s v)) →
      Commute (sitePermOp (torusShift L j)) Φ.hamiltonian →
      (∀ v, sitePermOp (torusShift L j) * s v * (sitePermOp (torusShift L j))ᴴ =
        s (torusShift L j v)) →
      IsUnit W → Commute W Φ.hamiltonian → W * ∑ v, s v = -((∑ v, s v) * W) →
      ¬ (IsGapped Φ.hamiltonian E δ ∧ Module.finrank ℂ (groundSpace Φ.hamiltonian E) = 1) := by
  obtain ⟨L₀, h⟩ := exists_forall_even_of_halfOddInteger d hδ (w := 0) (by rwa [mul_zero]) le_rfl
    R vR b₀ m
  refine ⟨L₀, ?_⟩
  rintro L _ hL hodd j α _ _ ι _ T Φ s W E hΦ hHerm hs hsH hspec hm hcons hinv hcov hW hWH hWs
    ⟨hgap, hone⟩
  have hH := Φ.isHermitian_hamiltonian hHerm
  exact Nat.not_even_one (h L hL hodd j hΦ hHerm hs hsH hspec hm hcons hinv hcov hW hWH hWs
    (hgap.isLowEnergyPatch hH) (by rw [trace_groundProjection hH, hone]))

end ManyBody
