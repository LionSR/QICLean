/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import QICLean.Analysis.OperatorMean.FiniteTree
public import QICLean.ManyBody.Replica.LowDefect.RegionalLowDefectMass
public import QICLean.ManyBody.Replica.Metric.Metric
import QICLean.ManyBody.Replica.LowDefect.RegionalLowDefectProductMass
import QICLean.ManyBody.Replica.LowDefect.RegionalLowDefectLowerPin
import QICLean.Analysis.OperatorMean.MeanTreeProjectionSectors
import QICLean.ManyBody.Replica.Metric.SymmetricMetricFloor
import QICLean.ManyBody.Replica.Configuration.RegionalReplicaMetricRegions
import QICLean.Analysis.Parameter.RoughLowerCoefficient
import QICLean.Analysis.Isometry.FramePerturbation
import QICLean.ManyBody.Replica.Metric.SymmetricBandCommute

/-!
# An explicit rough lower norm bound in the original physical coordinates

The original regional lower bound, the uniform symmetric floor and the
original physical gap give a lower norm estimate for the same normalized
inverse-power vector. Its remainder is independent of terminal weights
and excess energy. Neither a final mass estimate nor a final lower bound
is a premise.

Source: *A two-dimensional area law from a global spectral gap*, September 24,
2026, `07-comparators.tex`, lines 97--169 and 585--651,
`comparator:rough-lower`, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

It also contains the following results.

* `Matrix.exists_replicaMetric_symProj_bandProduct_lower_norm`: the lower norm estimate from given
  lower bounds for the band factors, which the rough and the sharp comparison share.
* `Matrix.exists_replicaMetric_symProj_bandProduct_rough_lower_norm_three`: the rough lower
  comparison at fixed total band weight.
-/

@[expose] public section

section RegionalRoughLowerNorm

universe u v

noncomputable section
open TensorPower PermutationRepresentation
open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (β : V → Type u) (C R : Type u)
variable [∀ x, Fintype (β x)] [∀ x, DecidableEq (β x)]
variable [Fintype C] [DecidableEq C] [Fintype R] [DecidableEq R]

local notation "ι₀" => addedSiteSpace (addedSiteSpace β C) R

variable [∀ x, Nonempty (β x)] [Nonempty C] [Nonempty R]

/-- A lower norm estimate for the actual common-tree band product from lower bounds for each
compressed band factor by the common low-defect projection. If the factor of leaf `j` in band `g` is
at least `(coeff j g)⁻¹` times the projection, where
`log (coeff j g) = r - 2 * t * k * leafRate j g` and `leafRate j g ≤ top`, then the norm decays at
the weighted mean of the leaf rates. The original unit state and gap give the mass of the same
normalized vector used by the logarithmic comparison.
Source: `07-comparators.tex`, lines 585--651. -/
theorem exists_replicaMetric_symProj_bandProduct_lower_norm
    {t : ℝ} (ht : 0 < t) :
    ∃ Cf : ℝ, 0 ≤ Cf ∧
      ∀ (k n : ℕ), 0 < k →
      ∀ (H : Matrix ((x : V) → β x) ((x : V) → β x) ℂ)
        (Ω : ((x : V) → β x) → ℂ) (E₀ gap : ℝ),
      (H - (E₀ : ℂ) • 1 -
        (gap : ℂ) • (1 - vecMulVec Ω (star Ω))).PosSemidef →
      ‖WithLp.toLp 2 Ω‖ = 1 → 0 < gap →
      ∀ (Z : Matrix (Config k ι₀) (Fin n) ℂ),
      Zᴴ * Z = 1 →
      Z * Zᴴ = symProj (copyPerm ((x : Option (Option V)) → ι₀ x) k) →
      ∀ (J : Type v) [Fintype J] [DecidableEq J] (G : ℕ)
        (Q Y : J → Fin G → Finset V),
      (∀ j g, Disjoint (Q j g) (Y j g)) →
      (∀ j j' g h, g < h → Q j g ∪ Y j g ⊆ Q j' h) →
      ∀ (T : MeanTree J) (ellC ellR : IrrepLabel (Equiv.Perm (Fin k)))
        (s : ℝ), 0 ≤ s →
      ∀ ξ : EuclideanSpace ℂ (Config k ι₀), ξ ≠ 0 → ‖ξ‖ ≤ 1 →
      symProj (copyPerm ((x : Option (Option V)) → ι₀ x) k) *ᵥ ξ = ξ →
      labelProj (subsystemPerm k ι₀ {some none}) ellC *ᵥ ξ = ξ →
      labelProj (subsystemPerm k ι₀ {none}) ellR *ᵥ ξ = ξ →
      let W := replicaMetric ι₀ t k
      let L := fun j g => insert (some none) ((Q j g).image fun x => some (some x))
      let F := fun j g => insert none
        (((Q j g ∪ Y j g)ᶜ).image fun x => some (some x))
      let E := fun j g => (Y j g).image fun x => some (some x)
      let A := fun j g => ((W (L j g))⁻¹ * (W (F j g))⁻¹ * W (E j g)) ^ 2
      let B := fun j g => Zᴴ * A j g * Z
      let M := (List.ofFn fun g => T.eval (B · g)).prod
      let w := toEuclideanLin (M ^ (-s)) (toEuclideanLin Zᴴ ξ)
      let φ := (‖w‖⁻¹ : ℂ) • w
      let v := toEuclideanLin Z φ
      let δ := ((star v ⬝ᵥ (globalReplicaMeanHamiltonian β C R H k *ᵥ v)).re - E₀) / gap
      let b := ((k : ℝ) + 2) ^ (-Cf) / 2
      w ≠ 0 ∧ ‖v‖ = 1 ∧ 0 ≤ δ ∧
        ∀ (τ : ℝ), 0 < τ → ∀ (r top : ℝ) (leafRate coeff : J → Fin G → ℝ),
          (∀ j g, leafRate j g ≤ top) → (∀ j g, 0 < coeff j g) →
          (∀ j g, Real.log (coeff j g) = r - 2 * t * (k : ℝ) * leafRate j g) →
          (∀ j g, (coeff j g)⁻¹ •
            (Zᴴ * globalReplicaLowDefectProjection β C R Ω k ellC ellR τ * Z) ≤ B j g) →
          2 * s * (∑ g,
            (2 * t * (k : ℝ) * ((∑ j, T.weight j * leafRate j g) - δ / τ * max 0 top) -
              (2 * |r| + |Real.log b| + Real.log 2 + Real.log (3 / 2)))) ≤
            -Real.log (‖w‖ ^ 2) := by
  let : ∀ x, Nonempty (ι₀ x) := fun
    | none => ‹Nonempty R›
    | some none => ‹Nonempty C›
    | some (some x) => ‹∀ x, Nonempty (β x)› x
  obtain ⟨Cf, hCf, hfloor⟩ := exists_replicaMetric_symProj_isometric_floor ι₀ ht
  refine ⟨Cf, hCf, ?_⟩
  intro k n hk H Ω E₀ gap hgap hΩ hgap_pos Z hZ hZZ J _ _ G Q Y hdisj hnest
    T ellC ellR s hs ξ hξ hξnorm hsym hC hR W L F E A B M w φ v δ b
  obtain ⟨hM, hw, hφ, hv, hδ, hmass⟩ :
      M.PosDef ∧ w ≠ 0 ∧ ‖φ‖ = 1 ∧ ‖v‖ = 1 ∧ 0 ≤ δ ∧
        ∀ τ : ℝ, 0 < τ →
          let P := Zᴴ * globalReplicaLowDefectProjection β C R Ω k ellC ellR τ * Z
          IsStarProjection P ∧ 1 - δ / τ ≤ (star φ ⬝ᵥ (P *ᵥ φ)).re :=
    replicaMetric_normalized_symProj_bandProduct_lowDefect_mass_ge
      β C R hgap hΩ hgap_pos k n hk Z hZ hZZ ht.le
      G Q Y hdisj hnest T ellC ellR s ξ hξ hsym hC hR
  refine ⟨hw, hv, hδ, fun τ hτ r top leafRate coeff htop hcoeff hlog hpin ↦ ?_⟩
  obtain ⟨hLE, hfar, hnestL⟩ :
      (∀ j g, Disjoint (L j g) (E j g)) ∧
        (∀ j g, F j g = (L j g ∪ E j g)ᶜ) ∧
          ∀ j j' g h, g < h → L j g ∪ E j g ⊆ L j' h :=
    replicaMetric_lifted_region_geometry G Q Y hdisj hnest
  have hB (j : J) (g : Fin G) : (B j g).PosDef := by
    simpa only [B, A, W, hfar] using
      ((replicaMetric_symProj_compressions_posDef_commute
        ι₀ k n Z hZ hZZ ht.le G L E hLE hnestL).1 j g).1
  have hcomm (g h : Fin G) (hgh : g ≠ h) :
      Commute (T.eval (B · g)) (T.eval (B · h)) := by
    simpa only [B, A, W, hfar] using
      (replicaMetric_symProj_meanTree_roots_commute
        ι₀ k n Z hZ hZZ ht.le G L E hLE hnestL).2 g h hgh T T
  have hfloorB (j : J) (g : Fin G) :
      (2 * b) • (1 : Matrix (Fin n) (Fin n) ℂ) ≤ B j g := by
    simpa only [b, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), B, A, W,
      (regionalOriginalRegion_metric_regions (Q j g) (Y j g) (hdisj j g)).1,
      (regionalOriginalRegion_metric_regions (Q j g) (Y j g) (hdisj j g)).2.1,
      (regionalOriginalRegion_metric_regions (Q j g) (Y j g) (hdisj j g)).2.2] using
      (hfloor k _ _ _
        (regionalOriginalRegion_metric_partition (Q j g) (Y j g)).1
        (regionalOriginalRegion_metric_partition (Q j g) (Y j g)).2.1
        (regionalOriginalRegion_metric_partition (Q j g) (Y j g)).2.2.1
        (by
          rw [Finset.union_assoc, Finset.union_left_comm]
          exact (regionalOriginalRegion_metric_partition (Q j g) (Y j g)).2.2.2)
        n Z hZ hZZ).2
  have hcoefficient (j : J) (g : Fin G) :
      (coeff j g)⁻¹ = Real.exp (2 * t * (k : ℝ) * leafRate j g - r) := by
    rw [← Real.exp_log (hcoeff j g), ← Real.exp_neg, hlog, neg_sub]
  have hpNorm : ‖toEuclideanLin Zᴴ ξ‖ ≤ 1 :=
    (l2_opNorm_mulVec Zᴴ ξ).trans
      ((mul_le_mul
        ((l2_opNorm_conjTranspose Z).le.trans
          (l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hZ))
        hξnorm (norm_nonneg ξ) zero_le_one).trans (one_mul (1 : ℝ)).le)
  have hp : toEuclideanLin Zᴴ ξ ≠ 0 :=
    fun h ↦ hw ((congrArg (toEuclideanLin (M ^ (-s))) h).trans (map_zero _))
  exact MeanTree.explicit_lower_norm_of_exponential_projection_lower_bound
    (fun _ : Fin G ↦ T) hB hcomm
    (fun _ ↦ (hmass τ hτ).1) (fun _ ↦ show 0 < b by positivity)
    (fun _ ↦ show 0 ≤ 2 * t * (k : ℝ) by positivity)
    leafRate (fun _ ↦ top) (fun _ ↦ r) htop
    hfloorB (fun j g ↦ hcoefficient j g ▸ hpin j g)
    hs (toEuclideanLin Zᴴ ξ) hp hpNorm
    (fun _ ↦ div_nonneg hδ hτ.le) (fun _ ↦ (hmass τ hτ).2)

/-- An explicit rough lower norm estimate for the actual common-tree
band product. The constants precede all state, copy, label, tree and
coordinate data. The original unit state and gap give the mass of the
same normalized vector used by the logarithmic comparison.
Source: `07-comparators.tex`, `comparator:rough-lower`, lines 153--169
and 585--651. -/
theorem exists_replicaMetric_symProj_bandProduct_rough_lower_norm
    {t : ℝ} (ht : 0 < t) (htsmall : 4 * t ≤ 1) :
    ∃ c Cf : ℝ, 0 ≤ c ∧ 0 ≤ Cf ∧
      ∀ (k n : ℕ), 0 < k →
      ∀ (H : Matrix ((x : V) → β x) ((x : V) → β x) ℂ)
        (Ω : ((x : V) → β x) → ℂ) (E₀ gap : ℝ),
      (H - (E₀ : ℂ) • 1 -
        (gap : ℂ) • (1 - vecMulVec Ω (star Ω))).PosSemidef →
      ‖WithLp.toLp 2 Ω‖ = 1 → 0 < gap →
      ∀ (Z : Matrix (Config k ι₀) (Fin n) ℂ),
      Zᴴ * Z = 1 →
      Z * Zᴴ = symProj (copyPerm ((x : Option (Option V)) → ι₀ x) k) →
      ∀ (J : Type v) [Fintype J] [DecidableEq J] (G : ℕ)
        (Q Y : J → Fin G → Finset V),
      (∀ j g, Disjoint (Q j g) (Y j g)) →
      (∀ j j' g h, g < h → Q j g ∪ Y j g ⊆ Q j' h) →
      ∀ (T : MeanTree J) (ellC ellR : IrrepLabel (Equiv.Perm (Fin k)))
        (S ε s : ℝ),
      2 * (k : ℝ) * S - ε ≤ Real.log ellC.dim + Real.log ellR.dim →
      0 ≤ s →
      ∀ ξ : EuclideanSpace ℂ (Config k ι₀), ξ ≠ 0 → ‖ξ‖ ≤ 1 →
      symProj (copyPerm ((x : Option (Option V)) → ι₀ x) k) *ᵥ ξ = ξ →
      labelProj (subsystemPerm k ι₀ {some none}) ellC *ᵥ ξ = ξ →
      labelProj (subsystemPerm k ι₀ {none}) ellR *ᵥ ξ = ξ →
      let W := replicaMetric ι₀ t k
      let L := fun j g => insert (some none) ((Q j g).image fun x => some (some x))
      let F := fun j g => insert none
        (((Q j g ∪ Y j g)ᶜ).image fun x => some (some x))
      let E := fun j g => (Y j g).image fun x => some (some x)
      let A := fun j g => ((W (L j g))⁻¹ * (W (F j g))⁻¹ * W (E j g)) ^ 2
      let B := fun j g => Zᴴ * A j g * Z
      let M := (List.ofFn fun g => T.eval (B · g)).prod
      let w := toEuclideanLin (M ^ (-s)) (toEuclideanLin Zᴴ ξ)
      let φ := (‖w‖⁻¹ : ℂ) • w
      let v := toEuclideanLin Z φ
      let δ := ((star v ⬝ᵥ (globalReplicaMeanHamiltonian β C R H k *ᵥ v)).re - E₀) / gap
      let d := Real.log (Fintype.card C) + Real.log (Fintype.card R)
      let r := Real.log ((k : ℝ) + 1) + c * Real.log ((k : ℝ) + 2) + 2 * t * ε
      let b := ((k : ℝ) + 2) ^ (-Cf) / 2
      w ≠ 0 ∧ ‖v‖ = 1 ∧ 0 ≤ δ ∧
        ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
          let rate := 2 * S - τ * d - (3 + 1 / (2 * t)) * Real.binEntropy τ
          2 * s * (G : ℝ) *
            (2 * t * (k : ℝ) * (rate - δ / τ * max 0 (2 * S)) -
              (2 * |r| + |Real.log b| + Real.log 2 + Real.log (3 / 2))) ≤
            -Real.log (‖w‖ ^ 2) := by
  obtain ⟨c, hc, hlower⟩ :=
    exists_globalReplicaLowDefectProjection_rough_lower_pin β C R ht htsmall
  obtain ⟨Cf, hCf, hnorm⟩ := exists_replicaMetric_symProj_bandProduct_lower_norm β C R ht
  refine ⟨c, Cf, hc, hCf, ?_⟩
  intro k n hk H Ω E₀ gap hgap hΩ hgap_pos Z hZ hZZ J _ _ G Q Y hdisj hnest
    T ellC ellR S ε s hlabel hs ξ hξ hξnorm hsym hC hR W L F E A B M w φ v δ d r b
  obtain ⟨hw, hv, hδ, hrates⟩ := hnorm k n hk H Ω E₀ gap hgap hΩ hgap_pos Z hZ hZZ J G Q Y
    hdisj hnest T ellC ellR s hs ξ hξ hξnorm hsym hC hR
  refine ⟨hw, hv, hδ, fun τ hτ hτhalf ↦ ?_⟩
  intro rate
  have hpin_original :=
    (hlower k Ω hΩ ellC ellR τ S ε hτ.le hτhalf hlabel n Z hZZ).2
  let pinCoeff := ((k : ℝ) + 1) * Real.exp (k * Real.binEntropy τ) *
    (((k : ℝ) + 2) ^ c * Real.exp
      (-(k : ℝ) * (2 * t) * (2 * S - τ * d - 3 * Real.binEntropy τ) + (2 * t) * ε))
  have hpinB (j : J) (g : Fin G) :
      pinCoeff⁻¹ • (Zᴴ * globalReplicaLowDefectProjection β C R Ω k ellC ellR τ * Z) ≤
        B j g := by
    simpa only [pinCoeff, d, B, A, W,
      (regionalOriginalRegion_metric_regions (Q j g) (Y j g) (hdisj j g)).1,
      (regionalOriginalRegion_metric_regions (Q j g) (Y j g) (hdisj j g)).2.1,
      (regionalOriginalRegion_metric_regions (Q j g) (Y j g) (hdisj j g)).2.2] using
      hpin_original (Q j g) (Y j g) (hdisj j g)
  have hpinCoeff : 0 < pinCoeff := by positivity
  have hlog : Real.log pinCoeff = r - 2 * t * (k : ℝ) * rate := by
    simp (disch := positivity) only
      [pinCoeff, Real.log_mul, Real.log_exp, Real.log_rpow, r, rate]
    field_simp [ht.ne']
    ring
  have hrate : rate ≤ 2 * S :=
    (sub_le_self (2 * S - τ * d)
      (mul_nonneg (show 0 ≤ 3 + 1 / (2 * t) by positivity)
        (Real.binEntropy_nonneg hτ.le (hτhalf.trans (by norm_num))))).trans
      (sub_le_self (2 * S) (mul_nonneg hτ.le
        (add_nonneg (Real.log_natCast_nonneg (Fintype.card C))
          (Real.log_natCast_nonneg (Fintype.card R)))))
  have h := hrates τ hτ r (2 * S) (fun _ _ ↦ rate) (fun _ _ ↦ pinCoeff) (fun _ _ ↦ hrate)
    (fun _ _ ↦ hpinCoeff) (fun _ _ ↦ hlog) hpinB
  simp only [← Finset.sum_mul, T.sum_weight, one_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [← mul_assoc] at h
  exact h

end Matrix

end

end RegionalRoughLowerNorm

section RegionalRoughLowerThree

/-!
## The rough lower comparison at fixed total band weight

With K bands, choose the metric parameter 2/K and the inverse-power
exponent 1/4. The resulting total weight gives a rough lower comparison
with numerical coefficient three. The physical Hamiltonian, reference
state, initial vector, band product and normalized filtered vector are
retained from the explicit lower estimate.

The entropy parameter and the label error may have either sign. The defect
is proved nonnegative using the original global gap; it is not required to
be bounded by the auxiliary fraction. Both logarithms of two in the
remainder are retained.

This is the fixed-weight consequence of the supplied-vector lower estimate.
Selection of the common auxiliary label and identification with a scanner's
actual root and filtered vector are separate applications.

Source: OpenAI, A two-dimensional area law from a global spectral gap,
07-comparators.tex, lines 153–169 and 585–651, and 08-scanner.tex,
lines 755–769, revision adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open TensorPower PermutationRepresentation
open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-- Numerical normalization of the same explicit lower expression.
Source:07-comparators.tex153–169,585–651;08-scanner.tex755–769,adc7f124. -/
private theorem rough_lower_three_of_explicit
    (K k : ℕ) (hK : 8 ≤ K) (hk : 0 < k)
    (Cf S D h delta tau r A : ℝ)
    (hCf : 0 ≤ Cf) (hD : 0 ≤ D) (hh : 0 ≤ h)
    (hdelta : 0 ≤ delta) (htau : 0 < tau)
    (hraw : 2 * (1 / 4 : ℝ) * (K : ℝ) *
      (2 * (2 / (K : ℝ)) * (k : ℝ) *
        (2 * S - tau * (D + D) - (3 + 1 / (2 * (2 / (K : ℝ)))) * h -
          (delta / tau) * max 0 (2 * S)) -
        (2 * |r| + |Real.log (((k : ℝ) + 2) ^ (-Cf) / 2)| +
          Real.log 2 + Real.log (3 / 2))) ≤ A) :
    4 * S - 6 * (tau * D + h / (4 / (K : ℝ))) -
      3 * (delta / tau) * max 0 (2 * S) -
      ((K : ℝ) / 2 * (2 * |r| + Cf * Real.log ((k : ℝ) + 2) +
        2 * Real.log 2 + Real.log (3 / 2))) / (k : ℝ) ≤ A / (k : ℝ) := by
  have hKreal : (8 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith only [hKreal]
  have ha : 0 < 4 / (K : ℝ) := div_pos (by norm_num) hKpos
  have haHalf : 4 / (K : ℝ) ≤ 1 / 2 := (div_le_iff₀ hKpos).2 (by linarith only [hKreal])
  have hcoefficient := Real.rough_lower_coefficient_three S D h delta tau (4 / (K : ℝ))
    hD hh hdelta htau ha haHalf
  rw [Real.abs_log_rpow_neg_div_two k hCf] at hraw
  have htwot : 2 * (2 / (K : ℝ)) = 4 / (K : ℝ) := by ring
  rw [htwot] at hraw
  have hnormalization (u R : ℝ) :
      (2 * (1 / 4 : ℝ) * (K : ℝ) * (4 / (K : ℝ) * (k : ℝ) * u - R)) / (k : ℝ) =
        2 * u - (K : ℝ) / 2 * R / (k : ℝ) := by
    field_simp [hKpos.ne', show (k : ℝ) ≠ 0 by exact_mod_cast (Nat.ne_of_gt hk)]
    ring
  have hdiv := div_le_div_of_nonneg_right hraw (Nat.cast_nonneg (α := ℝ) k)
  rw [hnormalization] at hdiv
  convert (sub_le_sub_right hcoefficient
    ((K : ℝ) / 2 * (2 * |r| + (Cf * Real.log ((k : ℝ) + 2) + Real.log 2) +
      Real.log 2 + Real.log (3 / 2)) / (k : ℝ))).trans hdiv using 1
  ring

variable {V : Type} [Fintype V] [DecidableEq V]
variable (β : V → Type) [∀ x, Fintype (β x)] [∀ x, DecidableEq (β x)]
variable [∀ x, Nonempty (β x)] (d : ℕ) [NeZero d]

local notation "ι₀" => addedSiteSpace (addedSiteSpace β (Fin d)) (Fin d)

/-- The rough lower estimate with coefficient three and total band weight
four, on the same normalized inverse-power vector as the explicit estimate.
The constants are chosen before the state, label, mean tree and copy number.
Source: 07-comparators.tex, comparator:rough-lower, lines 153–169 and
585–651; 08-scanner.tex, scanner:bootstrap-comparison, lines 755–769,
revision adc7f1241b42e322a6451854ab7e4b4c146bf78a. -/
theorem exists_replicaMetric_symProj_bandProduct_rough_lower_norm_three
    (K : ℕ) (hK : 8 ≤ K) :
    ∃ c Cf : ℝ, 0 ≤ c ∧ 0 ≤ Cf ∧
      ∀ (k n : ℕ), 0 < k →
      ∀ (H : Matrix ((x : V) → β x) ((x : V) → β x) ℂ)
        (Ω : ((x : V) → β x) → ℂ) (E₀ gap : ℝ),
      (H - (E₀ : ℂ) • 1 -
        (gap : ℂ) • (1 - vecMulVec Ω (star Ω))).PosSemidef →
      ‖WithLp.toLp 2 Ω‖ = 1 → 0 < gap →
      ∀ (Z : Matrix (Config k ι₀) (Fin n) ℂ),
      Zᴴ * Z = 1 →
      Z * Zᴴ = symProj (copyPerm ((x : Option (Option V)) → ι₀ x) k) →
      ∀ (J : Type) [Fintype J] [DecidableEq J]
        (Q Y : J → Fin K → Finset V),
      (∀ j g, Disjoint (Q j g) (Y j g)) →
      (∀ j j' g h, g < h → Q j g ∪ Y j g ⊆ Q j' h) →
      ∀ (T : MeanTree J) (ell : IrrepLabel (Equiv.Perm (Fin k))) (S ε : ℝ),
      2 * (k : ℝ) * S - ε ≤ Real.log ell.dim + Real.log ell.dim →
      ∀ ξ : EuclideanSpace ℂ (Config k ι₀), ξ ≠ 0 → ‖ξ‖ ≤ 1 →
      symProj (copyPerm ((x : Option (Option V)) → ι₀ x) k) *ᵥ ξ = ξ →
      labelProj (subsystemPerm k ι₀ {some none}) ell *ᵥ ξ = ξ →
      labelProj (subsystemPerm k ι₀ {none}) ell *ᵥ ξ = ξ →
      let a := 4 / (K : ℝ)
      let t := 2 / (K : ℝ)
      let W := replicaMetric ι₀ t k
      let L := fun j g => insert (some none) ((Q j g).image fun x => some (some x))
      let F := fun j g => insert none
        (((Q j g ∪ Y j g)ᶜ).image fun x => some (some x))
      let E := fun j g => (Y j g).image fun x => some (some x)
      let A := fun j g => ((W (L j g))⁻¹ * (W (F j g))⁻¹ * W (E j g)) ^ 2
      let B := fun j g => Zᴴ * A j g * Z
      let M := (List.ofFn fun g => T.eval (B · g)).prod
      let w := toEuclideanLin (M ^ (-(1 / 4 : ℝ))) (toEuclideanLin Zᴴ ξ)
      let φ := (‖w‖⁻¹ : ℂ) • w
      let v := toEuclideanLin Z φ
      let δ := ((star v ⬝ᵥ (globalReplicaMeanHamiltonian β (Fin d) (Fin d) H k *ᵥ v)).re -
        E₀) / gap
      let r := Real.log ((k : ℝ) + 1) + c * Real.log ((k : ℝ) + 2) + a * ε
      let remainder := ((K : ℝ) / 2 * (2 * |r| + Cf * Real.log ((k : ℝ) + 2) +
        2 * Real.log 2 + Real.log (3 / 2))) / (k : ℝ)
      w ≠ 0 ∧ ‖v‖ = 1 ∧ 0 ≤ δ ∧
        ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
          4 * S - 6 * (τ * Real.log (d : ℝ) + Real.binEntropy τ / a) -
              3 * (δ / τ) * max 0 (2 * S) - remainder ≤
            -Real.log (‖w‖ ^ 2) / (k : ℝ) := by
  have hKreal : (8 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith only [hKreal]
  have ht : 0 < 2 / (K : ℝ) := div_pos zero_lt_two hKpos
  have htSmall : 4 * (2 / (K : ℝ)) ≤ 1 := by
    simpa only [← mul_div_assoc, show (4 : ℝ) * 2 = 8 by norm_num] using
      (div_le_one hKpos).2 hKreal
  obtain ⟨c, Cf, hc, hCf, hbound⟩ :=
    exists_replicaMetric_symProj_bandProduct_rough_lower_norm β (Fin d) (Fin d) ht htSmall
  refine ⟨c, Cf, hc, hCf, ?_⟩
  intro k n hk H Ω E₀ gap hgap hΩ hgap_pos Z hZ hZZ J _ _ Q Y hdisj hnest
    T ell S ε hlabel ξ hξ hξnorm hsym hC hR a t W L F E A B M w φ v δ r remainder
  obtain ⟨hw, hv, hδ, hlower⟩ :=
    hbound k n hk H Ω E₀ gap hgap hΩ hgap_pos Z hZ hZZ J K Q Y hdisj hnest
      T ell ell S ε (1 / 4 : ℝ) hlabel (by norm_num) ξ hξ hξnorm hsym hC hR
  refine ⟨hw, hv, hδ, fun τ hτ hτhalf ↦ ?_⟩
  exact rough_lower_three_of_explicit K k hK hk Cf S (Real.log (d : ℝ))
    (Real.binEntropy τ) δ τ r (-Real.log (‖w‖ ^ 2)) hCf
    (Real.log_natCast_nonneg d)
    (Real.binEntropy_nonneg hτ.le (hτhalf.trans (by norm_num))) hδ hτ
    (by
      simpa only [Fintype.card_fin, r, a,
        show 2 * (2 / (K : ℝ)) * ε = (4 / (K : ℝ)) * ε by ring] using
        hlower τ hτ hτhalf)

end Matrix

end

end RegionalRoughLowerThree
