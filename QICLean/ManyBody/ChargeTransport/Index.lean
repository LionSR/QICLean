/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.VectorVariance
public import QICLean.ManyBody.ChargeTransport.Charge
public import QICLean.ManyBody.Sites.RegionExpectation
import QICLean.Analysis.Exponential.CommutingTransport
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.Analysis.Exponential.UnitaryEvolution

/-!
# The index of charge transport

A unitary operator `U` which transports charge only near two disjoint regions `S₁` and `S₂` of a
spin system, `Uᴴ Q U - Q ≈ T₁ + T₂` for the charge `Q` of a region `Γ`, transports in an
approximately invariant state `Ω` an integer amount of charge near each of them. The state is
assumed to have local fluctuations of the charge and small correlations between the two regions.
The bounds hold for one finite system, with explicit errors, and the regions are arbitrary.

## Main results

* `ManyBody.exists_int_norm_transportedCharge_sub_le` — the index theorem for one system.
* `ManyBody.exists_real_norm_hermitianUnitaryPath_sub_one_le` — the constant in the choice of the
  transported charge of one side.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Theorem `thm:main` and Section `sub:nu`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {q : V → Matrix (Config X) (Config X) ℂ} {Γ S₁ S₂ : Finset V}

local notation "T" => toEuclideanCLM (n := Config X) (𝕜 := ℂ)
local notation "Tn" => toEuclideanCLM (𝕜 := ℂ)

/-- The Hermitian part of an approximation of a Hermitian matrix is as good. -/
theorem norm_sub_half_add_conjTranspose_le {n : Type*} [Fintype n] [DecidableEq n]
    {A R : Matrix n n ℂ} (hA : A.IsHermitian) {ε : ℝ} (h : ‖A - R‖ ≤ ε) :
    ‖A - (2⁻¹ : ℂ) • (R + Rᴴ)‖ ≤ ε := by
  have h1 : ‖A - Rᴴ‖ ≤ ε := by
    rw [← l2_opNorm_conjTranspose, conjTranspose_sub, conjTranspose_conjTranspose, hA.eq]
    exact h
  have h2 : A - (2⁻¹ : ℂ) • (R + Rᴴ) = (2⁻¹ : ℂ) • ((A - R) + (A - Rᴴ)) := by module
  rw [h2, norm_smul, norm_inv, Complex.norm_ofNat]
  linarith [norm_add_le (A - R) (A - Rᴴ)]

omit [Fintype V] [DecidableEq V] in
/-- **The index theorem for one finite system**, in any net of local algebras `𝓡`. Let `q` be
local charges with integer eigenvalues, `Q` the charge of a region `Γ`, `S₁` and `S₂` disjoint
regions, `U` a unitary operator and `Ω` a unit vector. Assume

* (i) `Uᴴ K₁ U` and `Uᴴ K₂ U` are within `ε_U` of operators supported on `S₁` and on `S₂`, for the
  operators `K₁` and `K₂` of (iv);
* (ii) `‖Uᴴ Q U - Q - T₁ - T₂‖ ≤ ε_T` with `T₁` and `T₂` Hermitian and supported on `S₁` and `S₂`,
  chosen so that `‖e^{2πi (Q + T₁)} - 1‖ ≤ ε_c`;
* (iii) the variance of `U` in `Ω` is at most `ν²`;
* (iv) the variance of `Q - K₁ - K₂` in `Ω` is at most `κ²`, with `K₁` and `K₂` Hermitian and
  supported on `S₁` and `S₂`;
* (v) the correlations in `Ω` between operators on `S₁` and on `S₂` are at most `ζ`.

Then `⟨Ω, T₁ Ω⟩` is within `125 (1 + M) (ε_T + ε_c + ε_U + ν + κ + √ζ)` of an integer, for any bound
`M` on the norms of `T₁` and `K₁`. Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Theorem
`thm:main`, for one system and with an explicit error; there `S₁`, `S₂` are the strips `S₋`,
`S₊` of a torus. The source treats spin systems and lattice fermions on the same footing
(Section `sec:setup`, subsection Locality): the proof uses the algebras of the regions only through
the two properties of a net of local algebras. -/
theorem exists_int_norm_transportedCharge_sub_le_of_isLocalNet
    {n : Type*} [Fintype n] [DecidableEq n] {𝓡 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)}
    (hR : IsLocalNet 𝓡) {q : V → Matrix n n ℂ} (hq : IsLocalCharge 𝓡 q) (hS : Disjoint S₁ S₂)
    {Ω : EuclideanSpace ℂ (n)} (hΩ : ‖Ω‖ = 1) {U : Matrix (n) (n) ℂ}
    (hU : U ∈ unitaryGroup (n) ℂ) {T₁ T₂ K₁ K₂ R₁ R₂ : Matrix (n) (n) ℂ}
    (hT₁ : T₁.IsHermitian) (hT₂ : T₂.IsHermitian) (hK₁ : K₁.IsHermitian) (hK₂ : K₂.IsHermitian)
    (hT₁S : T₁ ∈ 𝓡 S₁) (hT₂S : T₂ ∈ 𝓡 S₂)
    (hK₁S : K₁ ∈ 𝓡 S₁) (hK₂S : K₂ ∈ 𝓡 S₂)
    (hR₁S : R₁ ∈ 𝓡 S₁) (hR₂S : R₂ ∈ 𝓡 S₂)
    {M εT εc εU ν κ ζ : ℝ} (hMT : ‖T₁‖ ≤ M) (hMK : ‖K₁‖ ≤ M)
    (hU₁ : ‖Uᴴ * K₁ * U - R₁‖ ≤ εU) (hU₂ : ‖Uᴴ * K₂ * U - R₂‖ ≤ εU)
    (hT : ‖Uᴴ * regionCharge q Γ * U - regionCharge q Γ - T₁ - T₂‖ ≤ εT)
    (hc : ‖hermitianUnitaryPath (regionCharge q Γ + T₁) (2 * Real.pi) - 1‖ ≤ εc)
    (hν : 0 ≤ ν) (hinv : vectorVariance Ω U ≤ ν ^ 2)
    (hκ : 0 ≤ κ) (hK : vectorVariance Ω (regionCharge q Γ - K₁ - K₂) ≤ κ ^ 2)
    (hclus : ∀ A ∈ 𝓡 S₁, ∀ B ∈ 𝓡 S₂,
      ‖⟪Ω, Tn (A * B) Ω⟫_ℂ - ⟪Ω, Tn A Ω⟫_ℂ * ⟪Ω, Tn B Ω⟫_ℂ‖ ≤ ζ * (‖A‖ * ‖B‖)) :
    ∃ m : ℤ, ‖⟪Ω, Tn T₁ Ω⟫_ℂ - m‖ ≤ 125 * (1 + M) * (εT + εc + εU + ν + κ + √ζ) := by
  classical
  have hQ := regionCharge_eq_add q Γ hS
  have hm := hq.regionCharge_mem hR (Γ \ (S₁ ∪ S₂))
  have hd₁ : Disjoint S₁ (Γ \ (S₁ ∪ S₂)) := Finset.disjoint_left.mpr fun v hv hv' ↦
    (Finset.mem_sdiff.mp hv').2 (Finset.mem_union_left _ hv)
  have hd₂ : Disjoint (Γ \ (S₁ ∪ S₂)) S₂ := Finset.disjoint_left.mpr fun v hv' hv ↦
    (Finset.mem_sdiff.mp hv').2 (Finset.mem_union_right _ hv)
  have hherm (R : Matrix (n) (n) ℂ) : ((2⁻¹ : ℂ) • (R + Rᴴ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
    simp
  have hmem {S : Finset V} {R : Matrix (n) (n) ℂ}
      (hR : R ∈ 𝓡 S) : (2⁻¹ : ℂ) • (R + Rᴴ) ∈ 𝓡 S :=
    SMulMemClass.smul_mem _ (add_mem hR (star_mem hR))
  rw [hQ] at hT hc hK
  exact exists_int_norm_inner_transport_sub_le (𝓐 := 𝓡 S₁)
    (𝓑 := 𝓡 S₂)
    (fun A hA B hB ↦ hR.commute_of_disjoint hS hA hB)
    (hR.mono Finset.inter_subset_right (hq.regionCharge_mem hR _))
    (hR.mono Finset.inter_subset_right (hq.regionCharge_mem hR _))
    (fun A hA ↦ hR.commute_of_disjoint hd₁ hA hm)
    (fun B hB ↦ hR.commute_of_disjoint hd₂ hm hB)
    (hq.isHermitian_regionCharge _) (hq.isHermitian_regionCharge _) (hq.isHermitian_regionCharge _)
    (hq.hermitianUnitaryPath_two_pi hR _) (hq.hermitianUnitaryPath_two_pi hR _)
    (hq.hermitianUnitaryPath_two_pi hR _) hU hT₁S hT₂S hK₁S hK₂S (hmem hR₁S) (hmem hR₂S) hT₁ hT₂ hK₁
    hK₂ (hherm R₁) (hherm R₂) hΩ hMT hMK hT hc
    (norm_sub_half_add_conjTranspose_le (isHermitian_conjTranspose_mul_mul U hK₁) hU₁)
    (norm_sub_half_add_conjTranspose_le (isHermitian_conjTranspose_mul_mul U hK₂) hU₂)
    hν hinv hκ hK hclus

/-- **The index theorem for one finite system.** Let `q` be on-site charges with integer
eigenvalues, `Q` the charge of a region `Γ`, `S₁` and `S₂` disjoint regions, `U` a unitary operator
and `Ω` a unit vector. Assume

* (i) `Uᴴ K₁ U` and `Uᴴ K₂ U` are within `ε_U` of operators supported on `S₁` and on `S₂`, for the
  operators `K₁` and `K₂` of (iv);
* (ii) `‖Uᴴ Q U - Q - T₁ - T₂‖ ≤ ε_T` with `T₁` and `T₂` Hermitian and supported on `S₁` and `S₂`,
  chosen so that `‖e^{2πi (Q + T₁)} - 1‖ ≤ ε_c`;
* (iii) the variance of `U` in `Ω` is at most `ν²`;
* (iv) the variance of `Q - K₁ - K₂` in `Ω` is at most `κ²`, with `K₁` and `K₂` Hermitian and
  supported on `S₁` and `S₂`;
* (v) the correlations in `Ω` between operators on `S₁` and on `S₂` are at most `ζ`.

Then `⟨Ω, T₁ Ω⟩` is within `125 (1 + M) (ε_T + ε_c + ε_U + ν + κ + √ζ)` of an integer, for any bound
`M` on the norms of `T₁` and `K₁`. Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Theorem
`thm:main`, for one spin system and with an explicit error; there `S₁`, `S₂` are the strips `S₋`,
`S₊` of a torus. -/
theorem exists_int_norm_transportedCharge_sub_le (hq : IsOnSiteCharge q) (hS : Disjoint S₁ S₂)
    {Ω : EuclideanSpace ℂ (Config X)} (hΩ : ‖Ω‖ = 1) {U : Matrix (Config X) (Config X) ℂ}
    (hU : U ∈ unitaryGroup (Config X) ℂ) {T₁ T₂ K₁ K₂ R₁ R₂ : Matrix (Config X) (Config X) ℂ}
    (hT₁ : T₁.IsHermitian) (hT₂ : T₂.IsHermitian) (hK₁ : K₁.IsHermitian) (hK₂ : K₂.IsHermitian)
    (hT₁S : T₁ ∈ supportedOperators X S₁) (hT₂S : T₂ ∈ supportedOperators X S₂)
    (hK₁S : K₁ ∈ supportedOperators X S₁) (hK₂S : K₂ ∈ supportedOperators X S₂)
    (hR₁S : R₁ ∈ supportedOperators X S₁) (hR₂S : R₂ ∈ supportedOperators X S₂)
    {M εT εc εU ν κ ζ : ℝ} (hMT : ‖T₁‖ ≤ M) (hMK : ‖K₁‖ ≤ M)
    (hU₁ : ‖Uᴴ * K₁ * U - R₁‖ ≤ εU) (hU₂ : ‖Uᴴ * K₂ * U - R₂‖ ≤ εU)
    (hT : ‖Uᴴ * regionCharge q Γ * U - regionCharge q Γ - T₁ - T₂‖ ≤ εT)
    (hc : ‖hermitianUnitaryPath (regionCharge q Γ + T₁) (2 * Real.pi) - 1‖ ≤ εc)
    (hν : 0 ≤ ν) (hinv : vectorVariance Ω U ≤ ν ^ 2)
    (hκ : 0 ≤ κ) (hK : vectorVariance Ω (regionCharge q Γ - K₁ - K₂) ≤ κ ^ 2)
    (hclus : ∀ A ∈ supportedOperators X S₁, ∀ B ∈ supportedOperators X S₂,
      ‖⟪Ω, T (A * B) Ω⟫_ℂ - ⟪Ω, T A Ω⟫_ℂ * ⟪Ω, T B Ω⟫_ℂ‖ ≤ ζ * (‖A‖ * ‖B‖)) :
    ∃ m : ℤ, ‖⟪Ω, T T₁ Ω⟫_ℂ - m‖ ≤ 125 * (1 + M) * (εT + εc + εU + ν + κ + √ζ) :=
  exists_int_norm_transportedCharge_sub_le_of_isLocalNet (isLocalNet_supportedOperators X)
    hq.isLocalCharge hS hΩ hU hT₁ hT₂ hK₁ hK₂ hT₁S hT₂S hK₁S hK₂S hR₁S hR₂S hMT hMK hU₁ hU₂ hT hc hν
    hinv hκ hK hclus

/-! ### The choice of the transported charge -/

/-- The region expectation of an operator supported on a disjoint region is a multiple of the
identity. -/
theorem exists_regionExpectation_eq_smul_one [Nonempty (Config X)]
    {A : Matrix (Config X) (Config X) ℂ} (hA : A ∈ supportedOperators X S₁)
    (hS : Disjoint S₁ S₂) : ∃ c : ℂ, regionExpectation S₂ A = c • 1 := by
  have hX (v : V) : Nonempty (X v) := ⟨Classical.arbitrary (Config X) v⟩
  obtain ⟨K, hK⟩ := exists_eq_place_of_mem_supportedOperators
    (regionExpectation_mem_supportedOperators S₂ A)
  have hcomm (C : Matrix (RegionConfig X S₂) (RegionConfig X S₂) ℂ) : Commute K C := by
    have hC := place_mem_supportedOperators (X := X) C
    have h1 := regionExpectation_mul_mul (A := A) hC (one_mem _)
    have h2 := regionExpectation_mul_mul (A := A) (one_mem _) hC
    rw [mul_one, mul_one] at h1
    rw [one_mul, one_mul,
      (commute_of_mem_supportedOperators_of_disjoint hA hC hS).eq] at h2
    refine place_injective S₂ ?_
    rw [place_mul, place_mul, ← hK, ← h2, h1]
  obtain ⟨c, hc⟩ := mem_range_scalar_iff_commute_single'.mpr fun i j ↦ (hcomm (single i j 1)).symm
  exact ⟨c, by rw [hK, ← hc, scalar_apply, ← smul_one_eq_diagonal, place_smul, place_one]⟩

/-- An operator supported on `S₁` which is close to an operator supported on a disjoint region is
close to a multiple of the identity. -/
private theorem exists_norm_sub_smul_one_le [Nonempty (Config X)]
    {A B : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X S₁) (hB : B ∈ supportedOperators X S₂) (hS : Disjoint S₁ S₂) :
    ∃ c : ℂ, ‖A - c • 1‖ ≤ 2 * ‖A - B‖ := by
  obtain ⟨c, h3⟩ := exists_regionExpectation_eq_smul_one hA hS
  refine ⟨c, ?_⟩
  rw [← h3]
  exact norm_sub_regionExpectation_le_two_mul_norm_sub S₂ A B hB

/-- **The choice of the transported charge.** If `Uᴴ Q U - Q` is within `ε` of `T₁ + T₂`, with `T₁`
and `T₂` Hermitian and supported on disjoint regions, then a real multiple of the identity can be
moved from `T₂` to `T₁` after which `e^{2πi (Q + T₁)}` is within `8 π ε` of the identity. Bachmann,
Bols, De Roeck and Fraas, arXiv:1810.07351, eq. `eq: choice t` and Section `sub:nu`. -/
theorem exists_real_norm_hermitianUnitaryPath_sub_one_le (hq : IsOnSiteCharge q)
    (hS : Disjoint S₁ S₂) {U T₁ T₂ : Matrix (Config X) (Config X) ℂ}
    (hU : U ∈ unitaryGroup (Config X) ℂ) (hT₁ : T₁.IsHermitian) (hT₂ : T₂.IsHermitian)
    (hT₁S : T₁ ∈ supportedOperators X S₁) (hT₂S : T₂ ∈ supportedOperators X S₂) {ε : ℝ}
    (hT : ‖Uᴴ * regionCharge q Γ * U - regionCharge q Γ - T₁ - T₂‖ ≤ ε) :
    ∃ ν ∈ Set.Icc (0 : ℝ) 1,
      ‖hermitianUnitaryPath (regionCharge q Γ + (T₁ - (ν : ℂ) • 1)) (2 * Real.pi) - 1‖ ≤
        8 * Real.pi * ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hT
  rcases isEmpty_or_nonempty (Config X) with hX | hX
  · refine ⟨0, by simp, ?_⟩
    rw [Subsingleton.elim (hermitianUnitaryPath _ _ - 1) 0, norm_zero]
    positivity
  set s : ℝ := 2 * Real.pi with hs
  have hs0 : 0 ≤ s := by positivity
  have hQ := regionCharge_eq_add q Γ hS
  set Q₁ := regionCharge q (Γ ∩ S₁)
  set Qm := regionCharge q (Γ \ (S₁ ∪ S₂))
  set Q₂ := regionCharge q (Γ ∩ S₂)
  have hm : Qm ∈ supportedOperators X (Γ \ (S₁ ∪ S₂)) := hq.regionCharge_mem _
  have hX₁ : Q₁ + T₁ ∈ supportedOperators X S₁ := add_mem
    (supportedOperators_mono Finset.inter_subset_right (hq.regionCharge_mem _)) hT₁S
  have hQ₂S : Q₂ ∈ supportedOperators X S₂ :=
    supportedOperators_mono Finset.inter_subset_right (hq.regionCharge_mem _)
  have hX₂ : Q₂ + T₂ ∈ supportedOperators X S₂ := add_mem hQ₂S hT₂S
  have hQ₂i : hermitianUnitaryPath Q₂ s = 1 := hq.hermitianUnitaryPath_two_pi _
  have hsum {Y : Matrix (Config X) (Config X) ℂ} (hY : Y ∈ supportedOperators X S₂) :
      hermitianUnitaryPath (Q₁ + T₁ + Qm + Y) s =
        hermitianUnitaryPath (Q₁ + T₁) s * hermitianUnitaryPath Y s := by
    have h1 : Commute (Q₁ + T₁) Qm := commute_of_mem_supportedOperators_of_disjoint hX₁ hm
      (Finset.disjoint_left.mpr fun v hv hv' ↦
        (Finset.mem_sdiff.mp hv').2 (Finset.mem_union_left _ hv))
    have h2 : Commute Qm Y := commute_of_mem_supportedOperators_of_disjoint hm hY
      (Finset.disjoint_left.mpr fun v hv' hv ↦
        (Finset.mem_sdiff.mp hv').2 (Finset.mem_union_right _ hv))
    rw [hermitianUnitaryPath_add_of_commute _ _
      ((commute_of_mem_supportedOperators_of_disjoint hX₁ hY hS).add_left h2),
      hermitianUnitaryPath_add_of_commute _ _ h1, hq.hermitianUnitaryPath_two_pi _, mul_one]
  set E := hermitianUnitaryPath (Q₁ + T₁) s
  set F := hermitianUnitaryPath (Q₂ + T₂) s
  have hE : hermitianUnitaryPath (regionCharge q Γ + T₁) s = E := by
    rw [hQ, show Q₁ + Qm + Q₂ + T₁ = Q₁ + T₁ + Qm + Q₂ by abel, hsum hQ₂S, hQ₂i, mul_one]
  have hEu : E ∈ unitaryGroup (Config X) ℂ := SpectralFilter.hermitianUnitaryPath_mem_unitary
    ((hq.isHermitian_regionCharge _).add hT₁) s
  have hFu : F ∈ unitaryGroup (Config X) ℂ := SpectralFilter.hermitianUnitaryPath_mem_unitary
    ((hq.isHermitian_regionCharge _).add hT₂) s
  -- the two exponentials are inverse to each other up to `2 π ε`
  have hEF : ‖E * F - 1‖ ≤ s * ε := by
    have h1 : hermitianUnitaryPath (Uᴴ * regionCharge q Γ * U) s = 1 := by
      rw [hermitianUnitaryPath_conjTranspose_mul_mul hU, hq.hermitianUnitaryPath_two_pi, mul_one]
      exact mem_unitaryGroup_iff'.mp hU
    have h2 : Q₁ + T₁ + Qm + (Q₂ + T₂) = regionCharge q Γ + T₁ + T₂ := by rw [hQ]; abel
    rw [← hsum hX₂, ← h1, h2]
    refine (norm_hermitianUnitaryPath_sub_le (((hq.isHermitian_regionCharge _).add hT₁).add hT₂)
      (isHermitian_conjTranspose_mul_mul U (hq.isHermitian_regionCharge _)) s).trans ?_
    rw [abs_of_nonneg hs0, norm_sub_rev, mul_comm]
    refine mul_le_mul_of_nonneg_left (le_of_eq_of_le (congrArg norm ?_) hT) hs0
    abel
  have hEF' : ‖E - Fᴴ‖ ≤ s * ε := by
    have h1 : E - Fᴴ = (E * F - 1) * Fᴴ := by
      rw [sub_mul, mul_assoc, show F * Fᴴ = 1 from mem_unitaryGroup_iff.mp hFu, mul_one, one_mul]
    rw [h1]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (CStarRing.norm_le_one_of_mem_unitary (Unitary.star_mem hFu))).trans hEF)
  obtain ⟨c, hc⟩ := exists_norm_sub_smul_one_le (hermitianUnitaryPath_mem_supportedOperators hX₁ s)
    (star_mem (hermitianUnitaryPath_mem_supportedOperators hX₂ s)) hS
  replace hc : ‖E - c • 1‖ ≤ 2 * (s * ε) := hc.trans (by gcongr; exact hEF')
  -- the phase of the multiple of the identity
  have hc1 : |1 - ‖c‖| ≤ 2 * (s * ε) := by
    have h1 := abs_norm_sub_norm_le E (c • 1)
    rw [CStarRing.norm_of_mem_unitary hEu, norm_smul, norm_one, mul_one] at h1
    exact h1.trans hc
  refine ⟨Int.fract (c.arg / s), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  set ν := Int.fract (c.arg / s) with hν
  set w := Complex.exp (Complex.I * (s * ν : ℝ)) with hw
  have hw1 : ‖w‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hcw : c = ‖c‖ * w := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I c]
    congr 1
    rw [hw, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨⌊c.arg / s⌋, ?_⟩
    have h1 : s * ν = c.arg - s * ⌊c.arg / s⌋ := by
      have hs' : s ≠ 0 := by positivity
      rw [hν, Int.fract, mul_sub, mul_div_cancel₀ _ hs']
    rw [h1, hs]
    push_cast
    ring
  have hEw : ‖E - w • 1‖ ≤ 8 * Real.pi * ε := by
    have h1 : ‖c • (1 : Matrix (Config X) (Config X) ℂ) - w • 1‖ = |1 - ‖c‖| := by
      have h2 : c - w = ((‖c‖ - 1 : ℝ) : ℂ) * w := by
        conv_lhs => rw [hcw]
        push_cast
        ring
      rw [← sub_smul, norm_smul, norm_one, mul_one, h2, norm_mul, hw1, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_comm]
    have h2 := norm_sub_le_norm_sub_add_norm_sub E (c • 1) (w • 1)
    rw [h1] at h2
    rw [hs] at hc hc1
    linarith
  have hfin : hermitianUnitaryPath (regionCharge q Γ + (T₁ - (ν : ℂ) • 1)) s - 1 =
      star w • (E - w • 1) := by
    have h1 : hermitianUnitaryPath (-((ν : ℂ) • 1) : Matrix (Config X) (Config X) ℂ) s =
        star w • 1 := by
      have h2 : s • Complex.I • (-((ν : ℂ) • 1) : Matrix (Config X) (Config X) ℂ) =
          algebraMap ℂ _ (star (Complex.I * (s * ν : ℝ))) := by
        rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, ← neg_smul, smul_smul, smul_smul]
        congr 1
        simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
        push_cast
        ring
      rw [hermitianUnitaryPath, h2, ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ,
        Algebra.algebraMap_eq_smul_one, hw, Complex.star_def, ← Complex.exp_conj]
    have h3 : star w * w = 1 := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hw1]
      simp
    rw [← add_sub_assoc, sub_eq_add_neg (regionCharge q Γ + T₁),
      hermitianUnitaryPath_add_of_commute _ _ ((Commute.one_right _).smul_right _).neg_right, h1,
      hE, mul_smul_comm, mul_one, smul_sub, smul_smul, h3, one_smul]
  rw [hfin, norm_smul, norm_star, hw1, one_mul]
  exact hEw

end ManyBody
