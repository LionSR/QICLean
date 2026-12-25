/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.CircleLayer
public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.ManyBody.Hamiltonian.PatchClustering
public import QICLean.ManyBody.Sites.Relabel
import QICLean.Analysis.Exponential.AlmostInvariantProjection
import QICLean.Analysis.Exponential.ProjectionCompression
import QICLean.Analysis.Norm.ContractionChain
import QICLean.ManyBody.ChargeTransport.Fluctuations
import QICLean.ManyBody.ChargeTransport.PatchIndex
import QICLean.ManyBody.Dynamics.DecayFunction.Neighborhoods
import QICLean.ManyBody.Dynamics.RapidDecay
import QICLean.ManyBody.Hamiltonian.GroundPatch
import QICLean.ManyBody.Hamiltonian.SpectralFlow.Projection

/-!
# The fractional Lieb–Schultz–Mattis theorem

Let a graph have a translation along a circle, see `ManyBody.IsCircleTranslation`; the examples are
the product of a circle with any graph and the torus `ℤ_L^d`. The translation moves through one
boundary of a half circle the charge of one layer: for on-site charges the charge of a slice, for
charges of range `R_q` the sum of the terms of the half circle that meet the slice. Let `P` be the
projection onto the `p` lowest energies, below a gap, of a translation-invariant charge-conserving
Hamiltonian. The rational index theorem makes `p` times the average charge of a layer close to an
integer. The trace of the total charge in the patch is an integer that is shared equally by the
layers, so that `p` times the charge of a layer is exactly an integer when the circle is long. The
denominator of the filling per layer therefore divides `p`. The theorems are proved for charges of
finite range; the on-site statements are their case `R_q = 0`. All conditions on the size of the
system concern the length of the circle; the number of sites has to be at most polynomial in it.

## Main results

* `ManyBody.exists_hasRapidDecay_trace_layerCharge`,
  `ManyBody.exists_forall_trace_layerCharge_eq_mul`,
  `ManyBody.exists_forall_den_dvd_of_filling_of_hasChargeRange`,
  `ManyBody.exists_forall_den_dvd_of_density_of_hasChargeRange`,
  `ManyBody.exists_int_mul_density_eq_of_hasChargeRange` — the theorems below for charges of finite
  range.
* `ManyBody.exists_hasRapidDecay_trace_sliceCharge` — the fractional Lieb–Schultz–Mattis theorem of
  Bachmann, Bols, De Roeck and Fraas.
* `ManyBody.exists_hasRapidDecay_trace_sliceCharge_boxProd` — the theorem for the product of a
  circle with a graph, as in the source.
* `ManyBody.exists_forall_trace_charge_eq_mul` — for long circles the trace of the charge of a slice
  is exactly an integer.
* `ManyBody.exists_forall_den_dvd_of_filling`, `ManyBody.exists_forall_den_dvd_of_density` — the
  denominator of the filling divides the number of low-energy states.
* `ManyBody.exists_int_mul_density_eq` — the density of a sequence of systems on `L₁ × L₂` tori.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Section `sec: flsm`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}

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

variable {α : Type*} [Fintype α] [DecidableEq α] {s : Equiv.Perm V}

/-- The terms of on-site charges covariant under the translation are covariant. -/
private theorem conj_onSiteCharge {q : V → Matrix (Config fun _ : V ↦ α)
    (Config fun _ : V ↦ α) ℂ}
    (hcov : ∀ v, sitePermOp s * q v * (sitePermOp s)ᴴ =
      q (s v)) (Z : Finset V) :
    sitePermOp s * onSiteCharge q Z * (sitePermOp s)ᴴ =
      onSiteCharge q (Z.image s) := by
  by_cases hZ : ∃ u, Z = {u}
  · obtain ⟨u, rfl⟩ := hZ
    rw [Finset.image_singleton, onSiteCharge_singleton, onSiteCharge_singleton, hcov]
  · rw [onSiteCharge_eq_zero q fun u hu ↦ hZ ⟨u, hu⟩, Matrix.mul_zero, Matrix.zero_mul,
      onSiteCharge_eq_zero q fun v hv ↦ hZ ?_]
    have h1 := congrArg Finset.card hv
    rw [Finset.card_image_of_injective _ s.injective, Finset.card_singleton] at h1
    exact Finset.card_eq_one.mp h1

end Covariance

section OnSite

variable {n : Type*}

private theorem layerCharge_onSiteCharge_eq (hL : 2 ≤ L) (q : V → Matrix n n ℂ)
    (π : V → ZMod L) (a : ZMod L) :
    layerCharge (onSiteCharge q) π a = regionCharge q (circleSlice π a) := by
  rw [layerCharge_onSiteCharge, Finset.inter_eq_right.mpr (circleSlice_subset_circleHalf hL a)]

omit [Fintype V] in
private theorem onSiteCharge_empty (q : V → Matrix n n ℂ) : onSiteCharge q ∅ = 0 :=
  onSiteCharge_eq_zero q fun v h ↦ Finset.not_nonempty_empty (h ▸ Finset.singleton_nonempty v)

end OnSite

/-- **The fractional Lieb–Schultz–Mattis theorem for charges of finite range.** Fix a gap `γ`, a
width `w` with `γ > 2 w`, a rank `p ≥ 1`, the constants of a uniformly local interaction, a range
`R_q`, a bound `m` on the norms of the charges `q_Z`, a constant `C` and an exponent `D`. There is a
function `g` of rapid decay such that the following holds for every length `L`, every graph with a
translation along the circle `ℤ_L` and at most `C (1 + L)^D` sites, and every system of identical
spins on this graph. Let the charges have range `R_q`, let the Hamiltonian of such an interaction
with Hermitian terms, each conserving the total charge, be invariant under the translation `s`, and
let the translation map each `q_Z` to `q_{s(Z)}`. Let `P` be the projection onto its `p` lowest
energies, which lie in an interval of length `w` and are separated from the others by at least `γ`.
Then `tr(P Q_{[0]})` is within `g(L)` of an integer, where `Q_{[0]}` is the layer of the charge at
the slice `{π x = 0}`: the translation moves the charge of the half circle by `-Q_{[0]}` and a sum
of terms near the slice `L / 2`. Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Corollary
`cor:LSM`, with eq. `translation` for charges of finite range. The product of a circle with a graph
is `exists_hasRapidDecay_trace_sliceCharge_boxProd`; the torus `ℤ_L^d` with a translation in one of
its directions is the case of `isCircleTranslation_torusShift`, with `C = 1` and `D = d`. -/
theorem exists_hasRapidDecay_trace_layerCharge {w γ : ℝ} (hγ0 : 0 < γ) (hγ : 2 * w < γ)
    {p : ℕ} (hp1 : 1 ≤ p) (R vR : ℕ) (b₀ Kg m : ℝ) (kg Rq : ℕ) (C : ℝ) (D : ℕ) :
    ∃ g : ℕ → ℝ, HasRapidDecay g ∧ ∀ (L : ℕ) [NeZero L] {V : Type*} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} {π : V → ZMod L} {s : Equiv.Perm V}
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset V} {Φ : Interaction (fun _ : V ↦ α) T}
      {q : Finset V → Matrix (Config fun _ : V ↦ α)
        (Config fun _ : V ↦ α) ℂ}
      {P : Matrix (Config fun _ : V ↦ α) (Config fun _ : V ↦ α) ℂ},
      IsCircleTranslation G π s → (Fintype.card V : ℝ) ≤ C * (1 + L) ^ D →
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      IsLocalCharge (supportedOperators fun _ : V ↦ α) q →
      HasChargeRange (G) q Rq → (∀ Z, ‖q Z‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (totalCharge q Finset.univ)) →
      Commute (sitePermOp s) Φ.hamiltonian →
      (∀ Z, sitePermOp s * q Z * (sitePermOp s)ᴴ =
        q (Z.image s)) →
      IsLowEnergyPatch Φ.hamiltonian P w γ → P.trace = p →
      ∃ k : ℤ, ‖(P * layerCharge q π 0).trace - k‖ ≤ g L := by
  obtain ⟨K, hK⟩ := exists_nat_ge (|Kg| * ((Rq : ℝ) + 1) ^ (kg + 1))
  set C' : ℝ := |C| * 4 ^ D + |m| * (1 + 2 ^ K) with hC'
  obtain ⟨g, hg, h⟩ := exists_hasRapidDecay_trace_transportedCharge_of_hasChargeRange hγ0
    hγ hp1 R vR b₀ Kg m kg Rq (hasRapidDecay_ite 1) C' D
  set R' := R + 2 * Rq with hR'
  refine ⟨fun L ↦ (if L < 32 * (R' + 1) then 1 else 0) + |g (L / 4)|,
    (hasRapidDecay_ite _).add (hg.div_two_pow 2).abs, ?_⟩
  intro L _ V _ _ G π s α _ _ ι _ T Φ q P hs hV hΦ hHerm hq hqR hm hcons hinv hcov hP hp
  have hlayer : (layerCharge q π 0).IsHermitian := hq.isHermitian_sum _
  beta_reduce
  rcases Nat.lt_or_ge L (32 * (R' + 1)) with hL | hL
  · obtain ⟨k, hk⟩ := exists_int_norm_trace_mul_sub_le_one hP.isStarProjection hlayer
    refine ⟨k, hk.trans ?_⟩
    rw [ite_eq_left hL]
    linarith [abs_nonneg (g (L / 4))]
  rw [ite_eq_right (by omega), zero_add]
  have hf : (if L / 4 < 1 then (1 : ℝ) else 0) = 0 := ite_eq_right (by omega)
  have hπ := hs.natAbs_valMinAbs_sub_le_edist
  set W := sitePermOp (α := α) s with hW
  have hWu : W ∈ unitaryGroup _ ℂ := sitePermOp_mem_unitary _
  have hcomm : Commute Wᴴ Φ.hamiltonian := by
    have h1 := hinv.star_star
    rwa [star_eq_conjTranspose, star_eq_conjTranspose,
      (Φ.isHermitian_hamiltonian hHerm).eq] at h1
  have hWP := commute_of_isSpectralPatch hγ0 (Φ.isHermitian_hamiltonian hHerm) hP.isSpectralPatch
    hcomm.symm
  -- a term meeting a slice lies in the strip about it
  have hstrip (a : ZMod L) (Z : Finset V) (hZ : ¬Disjoint Z (circleSlice π a)) :
      q Z ∈ supportedOperators _
        (graphNeighborhood G (circleStrip π a (2 * R')) (L / 4 / 4)) := by
    by_cases h0 : q Z = 0
    · rw [h0]
      exact zero_mem _
    refine supportedOperators_mono (((hqR.subset_graphNeighborhood h0 hZ).trans
      (graphNeighborhood_mono_left (circleSlice_subset_circleStrip π a 0))).trans
      (((graphNeighborhood_circleStrip_subset hπ a 0 Rq).trans (circleStrip_subset ?_)).trans
        subset_graphNeighborhood)) (hq.mem Z)
    simp only [sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero, add_zero]
    omega
  have hgeo (i : ι) : graphNeighborhood G (T i) Rq ⊆ circleHalf π 0 ∨
      Disjoint (T i) (circleHalf π 0) ∨ T i ⊆ circleStrip π 0 (2 * R') ∨
      T i ⊆ circleStrip π ((L / 2 : ℕ) : ZMod L) (2 * R') := by
    rcases subset_circleHalf_or_subset_circleStrip hπ
      (edist_le_of_mem_graphNeighborhood (r := Rq) (hΦ.edist_le i)) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (h.mono_left subset_graphNeighborhood))
    · exact Or.inr (Or.inr (Or.inl (subset_graphNeighborhood.trans h)))
    · exact Or.inr (Or.inr (Or.inr (subset_graphNeighborhood.trans h)))
  have hcard : (Fintype.card V : ℝ) ≤ C' * (1 + (L / 4 : ℕ)) ^ D := by
    have h1 : 1 + (L : ℝ) ≤ 4 * (1 + (L / 4 : ℕ)) := by
      exact_mod_cast (show 1 + L ≤ 4 * (1 + L / 4) by omega)
    calc (Fintype.card V : ℝ) ≤ |C| * (4 * (1 + (L / 4 : ℕ))) ^ D :=
          hV.trans (by gcongr; exact le_abs_self C)
      _ = |C| * 4 ^ D * (1 + (L / 4 : ℕ)) ^ D := by rw [mul_pow, mul_assoc]
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
  obtain ⟨k, hk⟩ := h (U := Wᴴ) (Tm := -layerCharge q π 0)
    (Tp := ∑ Z with Z ⊆ circleHalf π 1 ∧ ¬Z ⊆ circleHalf π 0, q Z) (Γ := circleHalf π 0)
    (ℓ := L / 4) hΦ hHerm hq hqR hm hcons hP hp hcard hgeo
    (fun x hx y hy ↦ le_trans (by
      have := le_natAbs_valMinAbs_sub_of_mem_circleStrip hx hy
      exact_mod_cast (show L / 4 ≤ _ by omega)) (hπ x y))
    (Unitary.star_mem hWu)
    (fun S A hA n ↦ by
      rw [conjTranspose_conjTranspose]
      have h1 := sitePermOp_mul_mul_conjTranspose_mem_supportedOperators s hA
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rcases S.eq_empty_or_nonempty with rfl | hS
        · exact ⟨_, by simpa using h1, by simp [hW]⟩
        · refine ⟨0, zero_mem _, ?_⟩
          rw [sub_zero, hW, norm_sitePermOp_mul_mul_conjTranspose, ite_eq_left one_pos, one_mul]
          exact le_mul_of_one_le_right (norm_nonneg _) (by exact_mod_cast hS.card_pos)
      · refine ⟨_, supportedOperators_mono ((hs.image_subset S).trans
          (graphNeighborhood_mono _ _ hn)) h1, ?_⟩
        rw [hW, sub_self, norm_zero, ite_eq_right (by omega)]
        simp)
    (by
      rw [hf]
      exact (norm_eq_zero.mpr (sub_eq_zero.mpr hWP.eq)).le)
    hlayer.neg (hq.isHermitian_sum _)
    (neg_mem (sum_mem fun Z hZ ↦ hstrip 0 Z (Finset.mem_filter.mp hZ).2.2))
    (sum_mem fun Z hZ ↦ by
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hZ
      obtain ⟨x, hxZ, hx⟩ := Finset.not_subset.mp h2
      refine hstrip ((L / 2 : ℕ) : ZMod L) Z
        (Finset.not_disjoint_iff.mpr ⟨x, hxZ, mem_circleSlice.mpr ?_⟩)
      exact (eq_of_mem_circleHalf_add_one (a := 0) (by rw [zero_add]; exact h1 hxZ) hx).trans
        (zero_add _))
    (by
      rw [conjTranspose_conjTranspose, hs.conj_totalCharge_circleHalf_sub hcov, hf]
      refine le_of_eq (norm_eq_zero.mpr ?_)
      abel)
    (by
      rw [← sub_eq_add_neg, totalCharge_circleHalf_sub_layerCharge,
        hq.hermitianUnitaryPath_sum_two_pi, sub_self, norm_zero, hf])
    (by
      rcases isEmpty_or_nonempty V with hV0 | hV0
      · simp [layerCharge]
      have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm ∅)
      have hV1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
      rw [norm_neg, layerCharge]
      refine (hqR.norm_sum_le (fun x ↦ by
        exact_mod_cast (card_graphBall_le_of_card_sphere_le hΦ.card_sphere_le x Rq).trans hK)
        hm _).trans ?_
      calc m * (1 + Fintype.card V * 2 ^ K)
          ≤ |m| * (Fintype.card V + Fintype.card V * 2 ^ K) := by
            gcongr
            exact le_abs_self m
        _ = |m| * (1 + 2 ^ K) * Fintype.card V := by ring
        _ ≤ C' * Fintype.card V := by
            gcongr
            exact le_add_of_nonneg_left (by positivity))
  refine ⟨-k, ?_⟩
  rw [mul_neg, trace_neg] at hk
  rw [← norm_neg]
  convert hk.trans (le_abs_self _) using 2
  push_cast
  ring

/-- **The fractional Lieb–Schultz–Mattis theorem.** Fix a gap `γ`, a width `w` with `γ > 2 w`, a
rank `p ≥ 1`, the constants of a uniformly local interaction, a bound `m` on the on-site charges, a
constant `C` and an exponent `D`. There is a function `g` of rapid decay such that the following
holds for every length `L`, every graph with a translation along the circle `ℤ_L` and at most
`C (1 + L)^D` sites, and every system of identical spins on this graph. Let the Hamiltonian of such
an interaction with Hermitian terms, each conserving the total charge, and the on-site charges be
invariant under the translation. Let `P` be the projection onto its `p` lowest energies, which lie
in an interval of length `w` and are separated from the others by at least `γ`. Then
`p ⟨Q_{[0]}⟩_P = tr(P Q_{[0]})` is within `g(L)` of an integer, where `Q_{[0]}` is the charge of the
slice `{π x = 0}`. Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Corollary `cor:LSM`. -/
theorem exists_hasRapidDecay_trace_sliceCharge {w γ : ℝ} (hγ0 : 0 < γ) (hγ : 2 * w < γ)
    {p : ℕ} (hp1 : 1 ≤ p) (R vR : ℕ) (b₀ Kg m : ℝ)
    (kg : ℕ) (C : ℝ) (D : ℕ) :
    ∃ g : ℕ → ℝ, HasRapidDecay g ∧ ∀ (L : ℕ) [NeZero L] {V : Type*} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} {π : V → ZMod L} {s : Equiv.Perm V}
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset V} {Φ : Interaction (fun _ : V ↦ α) T}
      {q : V → Matrix (Config fun _ : V ↦ α)
        (Config fun _ : V ↦ α) ℂ}
      {P : Matrix (Config fun _ : V ↦ α) (Config fun _ : V ↦ α) ℂ},
      IsCircleTranslation G π s → (Fintype.card V : ℝ) ≤ C * (1 + L) ^ D →
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      Commute (sitePermOp s) Φ.hamiltonian →
      (∀ v, sitePermOp s * q v * (sitePermOp s)ᴴ =
        q (s v)) →
      IsLowEnergyPatch Φ.hamiltonian P w γ → P.trace = p →
      ∃ k : ℤ, ‖(P * regionCharge q (circleSlice π 0)).trace - k‖ ≤ g L := by
  obtain ⟨g, hg, h⟩ := exists_hasRapidDecay_trace_layerCharge hγ0 hγ hp1 R vR b₀ Kg |m| kg 0 C D
  refine ⟨fun L ↦ (if L < 2 then 1 else 0) + |g L|, (hasRapidDecay_ite 2).add hg.abs, ?_⟩
  intro L _ V _ _ G π s α _ _ ι _ T Φ q P hs hV hΦ hHerm hq hm hcons hinv hcov hP hp
  rcases Nat.lt_or_ge L 2 with hL | hL
  · obtain ⟨k, hk⟩ := exists_int_norm_trace_mul_sub_le_one hP.isStarProjection
      (hq.isHermitian_regionCharge (circleSlice π 0))
    refine ⟨k, hk.trans ?_⟩
    beta_reduce
    rw [ite_eq_left hL]
    linarith [abs_nonneg (g L)]
  have hQ := totalCharge_onSiteCharge q Finset.univ
  obtain ⟨k, hk⟩ := h L hs hV hΦ hHerm hq.isLocalCharge (hasChargeRange_onSiteCharge _ q)
    (norm_onSiteCharge_le hm) (by rwa [hQ]) hinv (conj_onSiteCharge hcov) hP hp
  rw [layerCharge_onSiteCharge_eq hL] at hk
  exact ⟨k, hk.trans (by beta_reduce; rw [ite_eq_right (by omega), zero_add]; exact le_abs_self _)⟩

/-- **The size of a product of a circle with a graph.** Let the spheres of radius `r` in the
product `ℤ_{L₁} □ Λ'` have at most `K_g (r + 1)^{k_g}` sites, and let `Λ'` have diameter at most
`C L₁`. Then the number of sites is at most a constant times `(1 + L₁)^{k_g + 2}`, since a slice is
contained in a ball of radius `C L₁`. -/
theorem card_boxProd_le {L₁ : ℕ} [NeZero L₁] {Λ' : Type*} [Fintype Λ'] {G' : SimpleGraph Λ'}
    {Kg : ℝ} {kg C : ℕ}
    (hsphere : ∀ x (r : ℕ), ((Finset.univ.filter fun y ↦ (SimpleGraph.circulantGraph
      {(1 : ZMod L₁)} □ G').edist x y = r).card : ℝ) ≤ Kg * ((r : ℝ) + 1) ^ kg)
    (hdiam : ∀ x y, G'.edist x y ≤ ((C * L₁ : ℕ) : ℕ∞)) :
    (Fintype.card (ZMod L₁ × Λ') : ℝ) ≤
      |Kg| * ((C : ℝ) + 1) ^ (kg + 1) * (1 + L₁) ^ (kg + 2) := by
  have hslice : ((circleSlice (Prod.fst : ZMod L₁ × Λ' → ZMod L₁) 0).card : ℝ) ≤
      |Kg| * (((C * L₁ : ℕ) : ℝ) + 1) ^ (kg + 1) := by
    rcases (circleSlice (Prod.fst : ZMod L₁ × Λ' → ZMod L₁) 0).eq_empty_or_nonempty
      with h0 | ⟨x, hx⟩
    · rw [h0, Finset.card_empty, Nat.cast_zero]
      positivity
    refine le_trans ?_ (card_graphBall_le_of_card_sphere_le hsphere x (C * L₁))
    refine Nat.cast_le.mpr (Finset.card_le_card fun y hy ↦ mem_graphBall.mpr ?_)
    rw [SimpleGraph.edist_boxProd, mem_circleSlice.mp hx, mem_circleSlice.mp hy,
      SimpleGraph.edist_self, zero_add]
    exact hdiam _ _
  have hL0 : (0 : ℝ) ≤ L₁ := Nat.cast_nonneg _
  rw [(isCircleTranslation_boxProd (L := L₁) G').card_eq_mul, Nat.cast_mul]
  calc _ ≤ (1 + (L₁ : ℝ)) * (|Kg| * (((C : ℝ) + 1) * (1 + L₁)) ^ (kg + 1)) := by
        refine mul_le_mul (by linarith) (hslice.trans ?_) (by positivity) (by positivity)
        gcongr
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) C]
    _ = _ := by rw [mul_pow]; ring

/-- **The fractional Lieb–Schultz–Mattis theorem on the product of a circle with a graph.** Fix a
gap `γ`, a width `w` with `γ > 2 w`, a rank `p ≥ 1`, the constants of a uniformly local
interaction, a bound `m` on the on-site charges and a constant `C`. There is a function `g` of
rapid decay such that the following holds for every length `L₁`, every graph `Λ'` of diameter at
most `C L₁` and every system of identical spins on the product `ℤ_{L₁} □ Λ'`. Let the Hamiltonian
of such an interaction with Hermitian terms, each conserving the total charge, and the on-site
charges be invariant under the translation along the circle. Let `P` be the projection onto its `p`
lowest energies, which lie in an interval of length `w` and are separated from the others by at
least `γ`.
Then `p ⟨Q_{[0]}⟩_P = tr(P Q_{[0]})` is within `g(L₁)` of an integer, where `Q_{[0]}` is the charge
of the slice `{0} × Λ'`. Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Corollary `cor:LSM`.
The growth of the spheres of the product, a part of the uniform locality, is the finite spatial
dimension of the source, and the bound on the diameter is its assumption that `L₁` is at least
proportional to the diameter of the product. For charges of finite range combine
`exists_hasRapidDecay_trace_layerCharge` with `card_boxProd_le`. -/
theorem exists_hasRapidDecay_trace_sliceCharge_boxProd {w γ : ℝ} (hγ0 : 0 < γ) (hγ : 2 * w < γ)
    {p : ℕ} (hp1 : 1 ≤ p) (R vR : ℕ) (b₀ Kg m : ℝ) (kg C : ℕ) :
    ∃ g : ℕ → ℝ, HasRapidDecay g ∧ ∀ (L₁ : ℕ) [NeZero L₁] {Λ' : Type*} [Fintype Λ']
      [DecidableEq Λ'] {G' : SimpleGraph Λ'} {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*}
      [Fintype ι] {T : ι → Finset (ZMod L₁ × Λ')} {Φ : Interaction (fun _ : ZMod L₁ × Λ' ↦ α) T}
      {q : ZMod L₁ × Λ' → Matrix (Config fun _ : ZMod L₁ × Λ' ↦ α)
        (Config fun _ : ZMod L₁ × Λ' ↦ α) ℂ}
      {P : Matrix (Config fun _ : ZMod L₁ × Λ' ↦ α) (Config fun _ : ZMod L₁ × Λ' ↦ α) ℂ},
      (∀ x y, G'.edist x y ≤ ((C * L₁ : ℕ) : ℕ∞)) →
      IsUniformlyLocal (SimpleGraph.circulantGraph {(1 : ZMod L₁)} □ G') Φ R vR b₀ Kg kg →
      (∀ i, (Φ.term i).IsHermitian) → IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      Commute (sitePermOp (circleShift L₁ Λ')) Φ.hamiltonian →
      (∀ v, sitePermOp (circleShift L₁ Λ') * q v * (sitePermOp (circleShift L₁ Λ'))ᴴ =
        q (circleShift L₁ Λ' v)) →
      IsLowEnergyPatch Φ.hamiltonian P w γ → P.trace = p →
      ∃ k : ℤ, ‖(P * regionCharge q (circleSlice Prod.fst 0)).trace - k‖ ≤ g L₁ := by
  obtain ⟨g, hg, h⟩ := exists_hasRapidDecay_trace_sliceCharge hγ0 hγ hp1 R vR b₀ Kg m kg
    (|Kg| * ((C : ℝ) + 1) ^ (kg + 1)) (kg + 2)
  refine ⟨g, hg, ?_⟩
  intro L₁ _ Λ' _ _ G' α _ _ ι _ T Φ q P hdiam hΦ
  exact h L₁ (isCircleTranslation_boxProd G') (card_boxProd_le hΦ.card_sphere_le hdiam) hΦ

/-! ### Exact filling -/

/-- **The exact filling of a low-energy patch, for charges of finite range.** In the situation of
`exists_hasRapidDecay_trace_layerCharge` there is a length `L₀`, depending on the constants
only, such that for `L ≥ L₀` there is an integer `k` with `tr(P (Q - q_∅)) = L k` for the total
charge `Q` without its term for the empty region, and `tr(P Q_{[a]}) = k` for the layer at every
slice. The trace of `Q - q_∅` in the patch is an integer that is shared equally by the `L` layers,
so that `tr(P Q_{[0]})` is a multiple of `1 / L`, while the error in the theorem decays faster than
`1 / L`. Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Section `sec: flsm`: the identity
`⟨Q_{[0]}⟩_P = ⟨Q_Λ⟩_P / L₁`. -/
theorem exists_forall_trace_layerCharge_eq_mul {w γ : ℝ} (hγ0 : 0 < γ) (hγ : 2 * w < γ)
    {p : ℕ} (hp1 : 1 ≤ p) (R vR : ℕ) (b₀ Kg m : ℝ)
    (kg Rq : ℕ) (C : ℝ) (D : ℕ) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ {V : Type*} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} {π : V → ZMod L} {s : Equiv.Perm V}
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset V} {Φ : Interaction (fun _ : V ↦ α) T}
      {q : Finset V → Matrix (Config fun _ : V ↦ α)
        (Config fun _ : V ↦ α) ℂ}
      {P : Matrix (Config fun _ : V ↦ α) (Config fun _ : V ↦ α) ℂ},
      IsCircleTranslation G π s → (Fintype.card V : ℝ) ≤ C * (1 + L) ^ D →
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      IsLocalCharge (supportedOperators fun _ : V ↦ α) q →
      HasChargeRange (G) q Rq → (∀ Z, ‖q Z‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (totalCharge q Finset.univ)) →
      Commute (sitePermOp s) Φ.hamiltonian →
      (∀ Z, sitePermOp s * q Z * (sitePermOp s)ᴴ =
        q (Z.image s)) →
      IsLowEnergyPatch Φ.hamiltonian P w γ → P.trace = p →
      ∃ k : ℤ, (P * (totalCharge q Finset.univ - q ∅)).trace = L * k ∧
        ∀ a, (P * layerCharge q π a).trace = k := by
  obtain ⟨g, hg, h⟩ := exists_hasRapidDecay_trace_layerCharge hγ0 hγ hp1 R vR b₀ Kg m kg Rq C D
  obtain ⟨C, hC⟩ := hg 2
  refine ⟨max ⌈C⌉₊ (4 * Rq + 2), ?_⟩
  intro L _ hL V _ _ G π s α _ _ ι _ T Φ q P hs hV hΦ hHerm hq hqR hm hcons hinv hcov hP hp
  obtain ⟨k, hk⟩ := h L hs hV hΦ hHerm hq hqR hm hcons hinv hcov hP hp
  have hH := Φ.isHermitian_hamiltonian hHerm
  set W := sitePermOp (α := α) s with hW
  have hWP : Commute W P := commute_of_isSpectralPatch hγ0 hH hP.isSpectralPatch hinv.symm
  have hWW : Wᴴ * W = 1 := mem_unitaryGroup_iff'.mp (sitePermOp_mem_unitary _)
  -- every layer has the same charge
  set e : ZMod L → ℂ := fun a ↦ (P * layerCharge q π a).trace with he
  have hstep (a : ZMod L) : e (a + 1) = e a := by
    rw [he]
    beta_reduce
    rw [← hs.conj_layerCharge hcov a, ← mul_assoc, ← mul_assoc, ← hWP.eq, trace_mul_comm,
      ← mul_assoc, ← mul_assoc, hWW, one_mul]
  have hall (a : ZMod L) : e a = e 0 := by
    rw [← ZMod.natCast_zmod_val a]
    induction a.val with
    | zero => rw [Nat.cast_zero]
    | succ n ih => rw [Nat.cast_succ, hstep, ih]
  have hS := totalCharge_univ_sub q
  have htotal : (P * (totalCharge q Finset.univ - q ∅)).trace = L * e 0 := by
    rw [hS, ← sum_layerCharge hs.natAbs_valMinAbs_sub_le_edist hqR (le_of_max_le_right hL),
      Finset.mul_sum, trace_sum]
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
`exists_hasRapidDecay_trace_sliceCharge` there is a length `L₀`, depending on the constants
only, such that for `L ≥ L₀` there is an integer `k` with `tr(P Q) = L k` for the total charge `Q`,
and `tr(P Q_{[a]}) = k` for every slice. The trace of the total charge in the patch is an integer
that is shared equally by the `L` slices, so that `tr(P Q_{[0]})` is a multiple of `1 / L`, while
the error in the theorem decays faster than `1 / L`. -/
theorem exists_forall_trace_charge_eq_mul {w γ : ℝ} (hγ0 : 0 < γ) (hγ : 2 * w < γ)
    {p : ℕ} (hp1 : 1 ≤ p) (R vR : ℕ) (b₀ Kg m : ℝ)
    (kg : ℕ) (C : ℝ) (D : ℕ) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ {V : Type*} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} {π : V → ZMod L} {s : Equiv.Perm V}
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset V} {Φ : Interaction (fun _ : V ↦ α) T}
      {q : V → Matrix (Config fun _ : V ↦ α)
        (Config fun _ : V ↦ α) ℂ}
      {P : Matrix (Config fun _ : V ↦ α) (Config fun _ : V ↦ α) ℂ},
      IsCircleTranslation G π s → (Fintype.card V : ℝ) ≤ C * (1 + L) ^ D →
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      Commute (sitePermOp s) Φ.hamiltonian →
      (∀ v, sitePermOp s * q v * (sitePermOp s)ᴴ =
        q (s v)) →
      IsLowEnergyPatch Φ.hamiltonian P w γ → P.trace = p →
      ∃ k : ℤ, (P * regionCharge q Finset.univ).trace = L * k ∧
        ∀ a, (P * regionCharge q (circleSlice π a)).trace = k := by
  obtain ⟨L₀, h⟩ := exists_forall_trace_layerCharge_eq_mul hγ0 hγ hp1 R vR b₀ Kg |m| kg 0 C D
  refine ⟨max L₀ 2, ?_⟩
  intro L _ hL V _ _ G π s α _ _ ι _ T Φ q P hs hV hΦ hHerm hq hm hcons hinv hcov hP hp
  have hQ := totalCharge_onSiteCharge q Finset.univ
  obtain ⟨k, hk, hs⟩ := h L (le_of_max_le_left hL) hs hV hΦ hHerm hq.isLocalCharge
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
theorem exists_forall_den_dvd_of_filling_of_hasChargeRange {w γ : ℝ}
    (hγ0 : 0 < γ) (hγ : 2 * w < γ) {p : ℕ} (hp1 : 1 ≤ p) (R vR : ℕ) (b₀ Kg m : ℝ)
    (kg Rq : ℕ) (C : ℝ) (D : ℕ) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ {V : Type*} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} {π : V → ZMod L} {s : Equiv.Perm V}
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset V} {Φ : Interaction (fun _ : V ↦ α) T}
      {q : Finset V → Matrix (Config fun _ : V ↦ α)
        (Config fun _ : V ↦ α) ℂ}
      {P : Matrix (Config fun _ : V ↦ α) (Config fun _ : V ↦ α) ℂ}
      {ν : ℚ},
      IsCircleTranslation G π s → (Fintype.card V : ℝ) ≤ C * (1 + L) ^ D →
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      IsLocalCharge (supportedOperators fun _ : V ↦ α) q →
      HasChargeRange (G) q Rq → (∀ Z, ‖q Z‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (totalCharge q Finset.univ)) →
      Commute (sitePermOp s) Φ.hamiltonian →
      (∀ Z, sitePermOp s * q Z * (sitePermOp s)ᴴ =
        q (Z.image s)) →
      IsLowEnergyPatch Φ.hamiltonian P w γ → P.trace = p →
      (P * (totalCharge q Finset.univ - q ∅)).trace = p * (L * ν) → ν.den ∣ p := by
  obtain ⟨L₀, h⟩ := exists_forall_trace_layerCharge_eq_mul hγ0 hγ hp1 R vR b₀ Kg m kg Rq C D
  refine ⟨L₀, ?_⟩
  intro L _ hL V _ _ G π s α _ _ ι _ T Φ q P ν hs hV hΦ hHerm hq hqR hm hcons hinv hcov hP hp hν
  obtain ⟨k, hk, -⟩ := h L hL hs hV hΦ hHerm hq hqR hm hcons hinv hcov hP hp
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
theorem exists_forall_den_dvd_of_filling {w γ : ℝ} (hγ0 : 0 < γ) (hγ : 2 * w < γ)
    {p : ℕ} (hp1 : 1 ≤ p) (R vR : ℕ) (b₀ Kg m : ℝ)
    (kg : ℕ) (C : ℝ) (D : ℕ) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ {V : Type*} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} {π : V → ZMod L} {s : Equiv.Perm V}
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset V} {Φ : Interaction (fun _ : V ↦ α) T}
      {q : V → Matrix (Config fun _ : V ↦ α)
        (Config fun _ : V ↦ α) ℂ}
      {P : Matrix (Config fun _ : V ↦ α) (Config fun _ : V ↦ α) ℂ}
      {ν : ℚ},
      IsCircleTranslation G π s → (Fintype.card V : ℝ) ≤ C * (1 + L) ^ D →
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      Commute (sitePermOp s) Φ.hamiltonian →
      (∀ v, sitePermOp s * q v * (sitePermOp s)ᴴ =
        q (s v)) →
      IsLowEnergyPatch Φ.hamiltonian P w γ → P.trace = p →
      (P * regionCharge q Finset.univ).trace = p * (L * ν) → ν.den ∣ p := by
  obtain ⟨L₀, h⟩ := exists_forall_den_dvd_of_filling_of_hasChargeRange hγ0 hγ hp1 R vR b₀
    Kg |m| kg 0 C D
  refine ⟨L₀, ?_⟩
  intro L _ hL V _ _ G π s α _ _ ι _ T Φ q P ν hs hV hΦ hHerm hq hm hcons hinv hcov hP hp hν
  have hQ := totalCharge_onSiteCharge q Finset.univ
  exact h L hL hs hV hΦ hHerm hq.isLocalCharge (hasChargeRange_onSiteCharge _ q)
    (norm_onSiteCharge_le hm) (by rwa [hQ]) hinv (conj_onSiteCharge hcov) hP hp
    (by rwa [hQ, onSiteCharge_empty, sub_zero])

/-- **The Lieb–Schultz–Mattis theorem at fractional density, for charges of finite range.** In the
situation of `exists_hasRapidDecay_trace_layerCharge` let `ρ` be the average charge per site in the
patch, `tr(P (Q - q_∅)) / p = |V| ρ`. If `L ≥ L₀` and the number of sites in a slice is coprime to
the denominator of `ρ`, then this denominator divides the number `p` of low-energy states. Bachmann,
Bols, De Roeck and Fraas, arXiv:2001.06458, Section `sec: flsm`. -/
theorem exists_forall_den_dvd_of_density_of_hasChargeRange {w γ : ℝ}
    (hγ0 : 0 < γ) (hγ : 2 * w < γ) {p : ℕ} (hp1 : 1 ≤ p) (R vR : ℕ) (b₀ Kg m : ℝ)
    (kg Rq : ℕ) (C : ℝ) (D : ℕ) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ {V : Type*} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} {π : V → ZMod L} {s : Equiv.Perm V}
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset V} {Φ : Interaction (fun _ : V ↦ α) T}
      {q : Finset V → Matrix (Config fun _ : V ↦ α)
        (Config fun _ : V ↦ α) ℂ}
      {P : Matrix (Config fun _ : V ↦ α) (Config fun _ : V ↦ α) ℂ}
      {ρ : ℚ},
      IsCircleTranslation G π s → (Fintype.card V : ℝ) ≤ C * (1 + L) ^ D →
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      IsLocalCharge (supportedOperators fun _ : V ↦ α) q →
      HasChargeRange (G) q Rq → (∀ Z, ‖q Z‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (totalCharge q Finset.univ)) →
      Commute (sitePermOp s) Φ.hamiltonian →
      (∀ Z, sitePermOp s * q Z * (sitePermOp s)ᴴ =
        q (Z.image s)) →
      IsLowEnergyPatch Φ.hamiltonian P w γ → P.trace = p →
      (P * (totalCharge q Finset.univ - q ∅)).trace = p * (Fintype.card V * ρ) →
      Nat.Coprime ρ.den (circleSlice π 0).card → ρ.den ∣ p := by
  obtain ⟨L₀, h⟩ := exists_forall_den_dvd_of_filling_of_hasChargeRange hγ0 hγ hp1 R vR b₀
    Kg m kg Rq C D
  refine ⟨L₀, ?_⟩
  intro L _ hL V _ _ G π s α _ _ ι _ T Φ q P ρ hs hV hΦ hHerm hq hqR hm hcons hinv hcov hP hp hρ hco
  have h1 := h L hL hs hV (ν := (circleSlice π 0).card * ρ) hΦ hHerm hq hqR hm hcons hinv hcov hP
    hp (by
      rw [hρ, hs.card_eq_mul]
      push_cast
      ring)
  refine Dvd.dvd.trans (dvd_of_eq ?_) h1
  have h2 := Rat.mul_den ((circleSlice π 0).card : ℚ) ρ
  rw [h2, Rat.den_natCast, one_mul, Rat.num_natCast, Int.natAbs_mul, Int.natAbs_natCast,
    Nat.Coprime.gcd_eq_one (Nat.Coprime.mul_left hco.symm ρ.reduced), Nat.div_one]

/-- **The Lieb–Schultz–Mattis theorem at fractional density.** In the situation of
`exists_hasRapidDecay_trace_sliceCharge` let `ρ` be the average charge per site in the patch,
`tr(P Q) / p = |V| ρ`. If `L ≥ L₀` and the number of sites in a slice is coprime to the
denominator of `ρ`, then this denominator divides the number `p` of low-energy states. Bachmann,
Bols, De Roeck and Fraas, arXiv:2001.06458, Section `sec: flsm`. -/
theorem exists_forall_den_dvd_of_density {w γ : ℝ} (hγ0 : 0 < γ) (hγ : 2 * w < γ)
    {p : ℕ} (hp1 : 1 ≤ p) (R vR : ℕ) (b₀ Kg m : ℝ)
    (kg : ℕ) (C : ℝ) (D : ℕ) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ {V : Type*} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} {π : V → ZMod L} {s : Equiv.Perm V}
      {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
      {T : ι → Finset V} {Φ : Interaction (fun _ : V ↦ α) T}
      {q : V → Matrix (Config fun _ : V ↦ α)
        (Config fun _ : V ↦ α) ℂ}
      {P : Matrix (Config fun _ : V ↦ α) (Config fun _ : V ↦ α) ℂ}
      {ρ : ℚ},
      IsCircleTranslation G π s → (Fintype.card V : ℝ) ≤ C * (1 + L) ^ D →
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      Commute (sitePermOp s) Φ.hamiltonian →
      (∀ v, sitePermOp s * q v * (sitePermOp s)ᴴ =
        q (s v)) →
      IsLowEnergyPatch Φ.hamiltonian P w γ → P.trace = p →
      (P * regionCharge q Finset.univ).trace = p * (Fintype.card V * ρ) →
      Nat.Coprime ρ.den (circleSlice π 0).card → ρ.den ∣ p := by
  obtain ⟨L₀, h⟩ := exists_forall_den_dvd_of_density_of_hasChargeRange hγ0 hγ hp1 R vR b₀
    Kg |m| kg 0 C D
  refine ⟨L₀, ?_⟩
  intro L _ hL V _ _ G π s α _ _ ι _ T Φ q P ρ hs hV hΦ hHerm hq hm hcons hinv hcov hP hp hρ hco
  have hQ := totalCharge_onSiteCharge q Finset.univ
  exact h L hL hs hV hΦ hHerm hq.isLocalCharge (hasChargeRange_onSiteCharge _ q)
    (norm_onSiteCharge_le hm) (by rwa [hQ]) hinv (conj_onSiteCharge hcov) hP hp
    (by rwa [hQ, onSiteCharge_empty, sub_zero]) hco

/-- **The density of a sequence of systems, for charges of finite range.** For every `n` let a
system on a graph `G_n` with a translation along a circle satisfy the hypotheses of
`exists_hasRapidDecay_trace_layerCharge` with common constants, a common range `R_q` and a common
rank `p`. Let `N_n` be the number of sites in a slice and `ρ_n = tr(P (Q - q_∅)) / (p |V_n|)` the
charge density. If every positive integer is one of the numbers `N_n`, and `N_n (ρ - ρ_n)` tends to
zero, then `p ρ` is an integer: `p N_n ρ_n` is an integer when the circle is long, and the numbers
`p N ρ` for two consecutive `N` differ by `p ρ`. Bachmann, Bols, De Roeck and Fraas,
arXiv:2001.06458, eq. `eq: lsm physical`. -/
theorem exists_int_mul_density_eq_of_hasChargeRange {w γ : ℝ} (hγ0 : 0 < γ) (hγ : 2 * w < γ)
    {p : ℕ} (hp1 : 1 ≤ p)
    (R vR : ℕ) (b₀ Kg m : ℝ) (kg Rq : ℕ) (C : ℝ) (D : ℕ) {L : ℕ → ℕ} [∀ n, NeZero (L n)]
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] {G : ∀ n, SimpleGraph (V n)}
    {π : ∀ n, V n → ZMod (L n)} {s : ∀ n, Equiv.Perm (V n)} {α : ℕ → Type*} [∀ n, Fintype (α n)]
    [∀ n, DecidableEq (α n)] {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {T : ∀ n, ι n → Finset (V n)}
    {Φ : ∀ n, Interaction (fun _ : V n ↦ α n) (T n)}
    {q : ∀ n, Finset (V n) → Matrix (Config fun _ : V n ↦ α n) (Config fun _ : V n ↦ α n) ℂ}
    {P : ∀ n, Matrix (Config fun _ : V n ↦ α n) (Config fun _ : V n ↦ α n) ℂ} {ρ : ℝ}
    (hs : ∀ n, IsCircleTranslation (G n) (π n) (s n))
    (hV : ∀ n, (Fintype.card (V n) : ℝ) ≤ C * (1 + L n) ^ D)
    (hslice : ∀ N : ℕ, 0 < N → ∃ n, (circleSlice (π n) 0).card = N)
    (hΦ : ∀ n, IsUniformlyLocal (G n) (Φ n) R vR b₀ Kg kg)
    (hHerm : ∀ n i, ((Φ n).term i).IsHermitian)
    (hq : ∀ n, IsLocalCharge (supportedOperators fun _ : V n ↦ α n) (q n))
    (hqR : ∀ n, HasChargeRange (G n) (q n) Rq) (hm : ∀ n Z, ‖q n Z‖ ≤ m)
    (hcons : ∀ n i, Commute ((Φ n).term i) (totalCharge (q n) Finset.univ))
    (hinv : ∀ n, Commute (sitePermOp (s n)) (Φ n).hamiltonian)
    (hcov : ∀ n Z, sitePermOp (s n) * q n Z * (sitePermOp (s n))ᴴ = q n (Z.image (s n)))
    (hP : ∀ n, IsLowEnergyPatch (Φ n).hamiltonian (P n) w γ) (hp : ∀ n, (P n).trace = p)
    (hρ : Filter.Tendsto (fun n : ℕ ↦ ((circleSlice (π n) 0).card : ℝ) *
      (ρ - (P n * (totalCharge (q n) Finset.univ - q n ∅)).trace.re /
        (p * Fintype.card (V n)))) Filter.atTop (nhds 0)) :
    ∃ k : ℤ, p * ρ = k := by
  obtain ⟨L₀, h⟩ := exists_forall_trace_layerCharge_eq_mul hγ0 hγ hp1 R vR b₀ Kg m kg Rq C D
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
  refine ⟨round (p * ρ), sub_eq_zero.mp (abs_nonpos_iff.mp
    (le_of_forall_pos_le_add fun ε hε ↦ ?_))⟩
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hρ (ε / (2 * p)) (by positivity)
  -- a system with a large slice has a large index and a long circle
  obtain ⟨M, hM⟩ := exists_nat_ge (|C| * (1 + (L₀ : ℝ)) ^ D)
  obtain ⟨M', hM'⟩ :=
    ((Finset.range N₀).image fun n ↦ (circleSlice (π n) 0).card).exists_nat_subset_range
  -- the filling of a slice is close to an integer
  have hclose (N : ℕ) (hN : M + M' + 1 ≤ N) : ∃ k : ℤ, |(N : ℝ) * (p * ρ) - k| < ε / 2 := by
    obtain ⟨n, hn⟩ := hslice N (by omega)
    have hn0 : N₀ ≤ n := by
      by_contra hlt
      have := Finset.mem_range.mp (hM' (Finset.mem_image_of_mem _
        (Finset.mem_range.mpr (not_le.mp hlt))))
      omega
    have hcard : (Fintype.card (V n) : ℝ) = L n * N := by
      rw [(hs n).card_eq_mul, hn]
      push_cast
      rfl
    have hL1 : (0 : ℝ) < L n := by exact_mod_cast NeZero.pos (L n)
    have hN1 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hL : L₀ ≤ L n := by
      by_contra hlt
      have h1 : (N : ℝ) ≤ M := by
        calc (N : ℝ) ≤ L n * N :=
              le_mul_of_one_le_left hN1.le (by exact_mod_cast NeZero.pos (L n))
          _ ≤ |C| * (1 + (L n : ℝ)) ^ D := by
              rw [← hcard]
              exact (hV n).trans (by gcongr; exact le_abs_self C)
          _ ≤ |C| * (1 + (L₀ : ℝ)) ^ D := by
              gcongr
              exact (not_le.mp hlt).le
          _ ≤ M := hM
      have : N ≤ M := by exact_mod_cast h1
      omega
    obtain ⟨k, hk, -⟩ := h (L n) hL (hs n) (hV n) (hΦ n) (hHerm n) (hq n) (hqR n) (hm n) (hcons n)
      (hinv n) (hcov n) (hP n) (hp n)
    refine ⟨k, ?_⟩
    have h1 := hN₀ n hn0
    have h2 : (P n * (totalCharge (q n) Finset.univ - q n ∅)).trace.re = L n * k := by
      rw [hk, show ((L n : ℂ) * (k : ℂ)) = ((L n * k : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re]
    have h3 : (N : ℝ) * (p * ρ) - k = p * (N * (ρ - L n * k / (p * (L n * N)))) := by
      field_simp
    rw [Real.dist_eq, sub_zero, h2, hn, hcard, lt_div_iff₀ (by positivity)] at h1
    rw [h3, abs_mul, abs_of_pos hp0]
    linarith
  obtain ⟨k₁, hk₁⟩ := hclose (M + M' + 1) le_rfl
  obtain ⟨k₂, hk₂⟩ := hclose (M + M' + 1 + 1) (by omega)
  have h4 := round_le (p * ρ) (k₂ - k₁)
  rw [zero_add]
  refine h4.trans ?_
  rw [abs_lt] at hk₁ hk₂
  rw [abs_le]
  push_cast at hk₁ hk₂ ⊢
  constructor <;> linarith

/-- **The density of a sequence of two-dimensional tori.** For every `n` let a system on the torus
`ℤ_{L₁(n)} × ℤ_{L₂(n)}` satisfy the hypotheses of `exists_hasRapidDecay_trace_sliceCharge` for the
translation of the first coordinate, with common constants and a common rank `p`, and let
`ρ_n = tr(P Q) / (p L₁(n) L₂(n))` be its charge density. Let `L₂(n) ≤ C L₁(n)`, let `L₂` take every
positive value, and let `L₂(n) (ρ - ρ_n)` tend to zero. Then `p ρ` is an integer. Bachmann, Bols, De
Roeck and Fraas, arXiv:2001.06458, eq. `eq: lsm physical`. The source indexes the sequence by the
diameter `L = ⌊(L₁ + L₂) / 2⌋`, assumes in addition that `L₁` is at most proportional to `L₂`, and
asks that `L (ρ - ρ_L)` tends to zero, which is stronger because `L₂ ≤ 2 L + 1`. -/
theorem exists_int_mul_density_eq {w γ : ℝ} (hγ0 : 0 < γ) (hγ : 2 * w < γ) {p : ℕ} (hp1 : 1 ≤ p)
    (R vR : ℕ) (b₀ Kg m : ℝ) (kg : ℕ) (C : ℝ) {L₁ L₂ : ℕ → ℕ} [∀ n, NeZero (L₁ n)]
    [∀ n, NeZero (L₂ n)] {α : ℕ → Type*} [∀ n, Fintype (α n)] [∀ n, DecidableEq (α n)]
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {T : ∀ n, ι n → Finset (ZMod (L₁ n) × ZMod (L₂ n))}
    {Φ : ∀ n, Interaction (fun _ : ZMod (L₁ n) × ZMod (L₂ n) ↦ α n) (T n)}
    {q : ∀ n, ZMod (L₁ n) × ZMod (L₂ n) →
      Matrix (Config fun _ : ZMod (L₁ n) × ZMod (L₂ n) ↦ α n)
        (Config fun _ : ZMod (L₁ n) × ZMod (L₂ n) ↦ α n) ℂ}
    {P : ∀ n, Matrix (Config fun _ : ZMod (L₁ n) × ZMod (L₂ n) ↦ α n)
      (Config fun _ : ZMod (L₁ n) × ZMod (L₂ n) ↦ α n) ℂ} {ρ : ℝ}
    (hL : ∀ n, (L₂ n : ℝ) ≤ C * L₁ n) (hL₂ : ∀ N : ℕ, 0 < N → ∃ n, L₂ n = N)
    (hΦ : ∀ n, IsUniformlyLocal (SimpleGraph.circulantGraph {(1 : ZMod (L₁ n))} □
      SimpleGraph.circulantGraph {(1 : ZMod (L₂ n))}) (Φ n) R vR b₀ Kg kg)
    (hHerm : ∀ n i, ((Φ n).term i).IsHermitian) (hq : ∀ n, IsOnSiteCharge (q n))
    (hm : ∀ n v, ‖q n v‖ ≤ m)
    (hcons : ∀ n i, Commute ((Φ n).term i) (regionCharge (q n) Finset.univ))
    (hinv : ∀ n, Commute (sitePermOp (circleShift (L₁ n) (ZMod (L₂ n)))) (Φ n).hamiltonian)
    (hcov : ∀ n v, sitePermOp (circleShift (L₁ n) (ZMod (L₂ n))) * q n v *
      (sitePermOp (circleShift (L₁ n) (ZMod (L₂ n))))ᴴ = q n (circleShift (L₁ n) (ZMod (L₂ n)) v))
    (hP : ∀ n, IsLowEnergyPatch (Φ n).hamiltonian (P n) w γ) (hp : ∀ n, (P n).trace = p)
    (hρ : Filter.Tendsto (fun n : ℕ ↦ (L₂ n : ℝ) *
      (ρ - (P n * regionCharge (q n) Finset.univ).trace.re / (p * (L₁ n * L₂ n))))
      Filter.atTop (nhds 0)) :
    ∃ k : ℤ, p * ρ = k := by
  have hQ (n : ℕ) := totalCharge_onSiteCharge (q n) Finset.univ
  have hN (n : ℕ) : (circleSlice (Prod.fst : ZMod (L₁ n) × ZMod (L₂ n) → ZMod (L₁ n)) 0).card =
      L₂ n := by rw [card_circleSlice_fst, ZMod.card]
  have hcard (n : ℕ) : (Fintype.card (ZMod (L₁ n) × ZMod (L₂ n)) : ℝ) = L₁ n * L₂ n := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul]
  refine exists_int_mul_density_eq_of_hasChargeRange hγ0 hγ hp1 R vR b₀ Kg |m| kg 0 |C| 2
    (fun n ↦ isCircleTranslation_boxProd _) (fun n ↦ ?_) (by simpa only [hN] using hL₂)
    hΦ hHerm (fun n ↦ (hq n).isLocalCharge)
    (fun n ↦ hasChargeRange_onSiteCharge _ (q n)) (fun n ↦ norm_onSiteCharge_le (hm n))
    (fun n ↦ by rw [hQ n]; exact hcons n) hinv (fun n ↦ conj_onSiteCharge (hcov n)) hP hp
    (by simpa only [hQ, onSiteCharge_empty, sub_zero, hN, hcard] using hρ)
  have h1 : (0 : ℝ) ≤ L₁ n := Nat.cast_nonneg _
  rw [hcard]
  calc (L₁ n : ℝ) * L₂ n ≤ L₁ n * (|C| * L₁ n) := by
        gcongr
        exact (hL n).trans (by gcongr; exact le_abs_self C)
    _ = |C| * (L₁ n : ℝ) ^ 2 := by ring
    _ ≤ |C| * (1 + L₁ n) ^ 2 := by
        gcongr
        linarith

end ManyBody
