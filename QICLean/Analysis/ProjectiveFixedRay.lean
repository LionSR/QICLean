/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Analysis.FixedPoint.CompactConvexFixedPoint
import QICLean.Analysis.Order.ConePairInterpolation
import QICLean.Analysis.Real.BirkhoffBoundaryDiameter
import QICLean.Analysis.Real.ProjectiveDiameterConventions

/-!
# Positive eigenrays at finite interior projective diameter

Birkhoff's contraction gives uniqueness of a positive eigenray even when the ray
lies on the boundary. Existence for the interior-pair diameter additionally
requires that the square of the map is nonzero.
-/

open Set
open scoped ENNReal

namespace ProperCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C : ProperCone ℝ E}

/-- A strictly positive continuous functional cuts out a compact base of a
finite-dimensional closed cone. -/
theorem isCompact_functional_one_slice [FiniteDimensional ℝ E] {e : StrongDual ℝ E}
    (he : ∀ x ∈ C, x ≠ 0 → 0 < e x) :
    IsCompact ((C : Set E) ∩ e ⁻¹' ({1} : Set ℝ)) := by
  let U := Metric.sphere (0 : E) 1 ∩ (C : Set E)
  let f (x : E) := (e x)⁻¹ • x
  have hU : IsCompact U := (isCompact_sphere _ _).inter_right C.isClosed
  have hpos (x : E) (hx : x ∈ U) : 0 < e x := by
    refine he x hx.2 ?_
    intro h
    simpa [h] using hx.1
  have hf : ContinuousOn f U :=
    (e.continuous.continuousOn.inv₀ fun x hx ↦ (hpos x hx).ne').smul
      continuous_id.continuousOn
  have hbase : f '' U = (C : Set E) ∩ e ⁻¹' ({1} : Set ℝ) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h := hpos y hy
      exact ⟨C.smul_mem hy.2 (inv_nonneg.mpr h.le), by
        change e ((e y)⁻¹ • y) = 1
        simp [h.ne']⟩
    · rintro ⟨hx, hmass⟩
      change e x = 1 at hmass
      have hx₀ : x ≠ 0 := by
        intro h
        simp [h] at hmass
      have hn := norm_pos_iff.mpr hx₀
      refine ⟨‖x‖⁻¹ • x, ⟨?_, C.smul_mem hx (inv_nonneg.mpr hn.le)⟩, ?_⟩
      · simp [norm_smul, hn.ne']
      · change (e (‖x‖⁻¹ • x))⁻¹ • (‖x‖⁻¹ • x) = x
        rw [map_smul, smul_eq_mul, hmass, mul_one, inv_inv, smul_smul,
          mul_inv_cancel₀ hn.ne', one_smul]
  rw [← hbase]
  exact hU.image_of_continuousOn hf

private theorem fixedPoint_on_compact_convex [FiniteDimensional ℝ E]
    {S : Set E} (hne : S.Nonempty) (hcomp : IsCompact S) (hconv : Convex ℝ S)
    {f : E → E} (hcont : ContinuousOn f S) (hmaps : MapsTo f S S) :
    ∃ x ∈ S, f x = x := by
  by_cases hd : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, Subsingleton.elim _ _⟩
  let : NeZero (Module.finrank ℝ E) := ⟨hd⟩
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have he : MapsTo e.symm (e '' S) S := by
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  have hcont' : ContinuousOn (fun y ↦ e (f (e.symm y))) (e '' S) :=
    e.continuous.comp_continuousOn (hcont.comp e.symm.continuous.continuousOn he)
  have hmaps' : MapsTo (fun y ↦ e (f (e.symm y))) (e '' S) (e '' S) :=
    fun _ hy ↦ mem_image_of_mem _ (hmaps (he hy))
  obtain ⟨y, hy, hfixed⟩ := brouwer_fixedPoint_compactConvex
    (hne.image e) (hcomp.image e.continuous) (hconv.linear_image e.toLinearMap) hcont' hmaps'
  exact ⟨e.symm y, he hy, e.injective (hfixed.trans (e.apply_symm_apply y).symm)⟩

/-- A nonzero positive subeigenvector with positive lower bound gives a
positive eigenvector. The invariant compact set retains the same lower
bound, so normalization does not encounter a zero image. -/
theorem exists_pos_eigenvector_of_subinvariant [FiniteDimensional ℝ E]
    (hs : (C : ConvexCone ℝ E).Salient) {T : E →L[ℝ] E} (hT : ∀ x ∈ C, T x ∈ C)
    {y : E} (hy : y ∈ C) (hy₀ : y ≠ 0) {a : ℝ} (ha : 0 < a) (hle : T y - a • y ∈ C) :
    ∃ x ∈ C, x ≠ 0 ∧ ∃ q : ℝ, 0 < q ∧ T x = q • x := by
  obtain ⟨e, he⟩ := exists_strictlyPositive_functional hs
  let A := T - a • ContinuousLinearMap.id ℝ E
  let B := (C : Set E) ∩ e ⁻¹' ({1} : Set ℝ)
  let S := B ∩ A ⁻¹' (C : Set E)
  have hcomp : IsCompact S :=
    (isCompact_functional_one_slice he).inter_right (C.isClosed.preimage A.continuous)
  have hconv : Convex ℝ S := (C.convex.inter ((convex_singleton 1).linear_preimage
    e.toLinearMap)).inter (C.convex.linear_preimage A.toLinearMap)
  have hn (z : E) (hz : z ∈ C) (hAz : A z ∈ C) (hp : 0 < e z) : (e z)⁻¹ • z ∈ S :=
    ⟨⟨C.smul_mem hz (inv_nonneg.mpr hp.le), by
      change e ((e z)⁻¹ • z) = 1
      simp [hp.ne']⟩, by
      change A ((e z)⁻¹ • z) ∈ C
      rw [map_smul]
      exact C.smul_mem hAz (inv_nonneg.mpr hp.le)⟩
  have hne : S.Nonempty := ⟨_, hn y hy hle (he y hy hy₀)⟩
  have hmass {x : E} (hx : x ∈ S) : e x = 1 := hx.1.2
  have hx₀ {x : E} (hx : x ∈ S) : x ≠ 0 := by
    intro h
    simpa [h] using hmass hx
  have hTx₀ (x : E) (hx : x ∈ S) : T x ≠ 0 := by
    intro h
    have hr : T x - a • x ∈ C := hx.2
    rw [h, zero_sub] at hr
    exact hs _ (C.smul_mem hx.1.1 ha.le) (smul_ne_zero ha.ne' (hx₀ hx)) hr
  have hp (x : E) (hx : x ∈ S) : 0 < e (T x) := he _ (hT x hx.1.1) (hTx₀ x hx)
  let f (x : E) := (e (T x))⁻¹ • T x
  have hcont : ContinuousOn f S :=
    ((e.continuous.comp T.continuous).continuousOn.inv₀ fun x hx ↦ (hp x hx).ne').smul
      T.continuous.continuousOn
  have hmaps : MapsTo f S S := by
    intro x hx
    apply hn _ (hT x hx.1.1) _ (hp x hx)
    have h := hT _ hx.2
    change T (T x - a • x) ∈ C at h
    rw [map_sub, map_smul] at h
    exact h
  obtain ⟨x, hx, hfixed⟩ := fixedPoint_on_compact_convex hne hcomp hconv hcont hmaps
  refine ⟨x, hx.1.1, hx₀ hx, e (T x), hp x hx, ?_⟩
  calc
    T x = e (T x) • f x := by simp [f, smul_smul, (hp x hx).ne']
    _ = e (T x) • x := by rw [hfixed]

/-- At finite interior projective diameter, a positive nonzero cone
eigenvector exists exactly when the square of the map is nonzero. -/
theorem exists_pos_eigenvector_iff_comp_ne_zero [FiniteDimensional ℝ E]
    (hs : (C : ConvexCone ℝ E).Salient) {T : E →L[ℝ] E} (hT : ∀ x ∈ C, T x ∈ C)
    (hu : (interior (C : Set E)).Nonempty)
    (hd : C.projectiveDiameter C T.toLinearMap ≠ ⊤) :
    (∃ x ∈ C, x ≠ 0 ∧ ∃ q : ℝ, 0 < q ∧ T x = q • x) ↔ T.comp T ≠ 0 := by
  constructor
  · rintro ⟨x, _, hx₀, q, hq, heq⟩ hzero
    have h := DFunLike.congr_fun hzero x
    change T (T x) = 0 at h
    rw [heq, map_smul, heq, smul_smul] at h
    exact smul_ne_zero (mul_ne_zero hq.ne' hq.ne') hx₀ h
  · intro hn
    obtain ⟨u, hu⟩ := hu
    have hT₂ : (T.comp T).toLinearMap ≠ 0 := by
      intro h
      apply hn
      ext z
      exact DFunLike.congr_fun h z
    have hT₂C : ∀ z ∈ C, (T.comp T).toLinearMap z ∈ C :=
      fun z hz ↦ hT _ (hT z hz)
    have hn₂ : T (T u) ≠ 0 := map_ne_zero_of_mem_interior hs hT₂ hT₂C hu
    have hn₁ : T u ≠ 0 := fun h ↦ hn₂ (by simp [h])
    have huC : u ∈ C := interior_subset hu
    have hy := hT _ huC
    have hTy := hT _ hy
    have hle := projectiveEDist_map_le_diameter_of_cone hs hT hu hy huC hn₂ hn₁
    have hfin : C.projectiveEDist (T (T u)) (T u) ≠ ⊤ := ne_top_of_le_ne_top hd hle
    have hlo := ((projectiveEDist_ne_top_iff hn₂ hn₁).1 hfin).1
    exact exists_pos_eigenvector_of_subinvariant hs hT hy hn₁ hlo
      (lowerRatio_mem_of_salient hs hTy hy hn₁).2

/-- The nonzero-input diameter excludes a vanished nonzero cone point,
so finiteness for a nonzero positive map already implies a positive eigenray. -/
theorem exists_pos_eigenvector_of_nonzeroInputs_diameter [FiniteDimensional ℝ E]
    (hs : (C : ConvexCone ℝ E).Salient) {T : E →L[ℝ] E} (hT₀ : T.toLinearMap ≠ 0)
    (hT : ∀ x ∈ C, T x ∈ C) {u : E} (hu : u ∈ interior (C : Set E))
    (hd : C.projectiveDiameterNonzeroInputs C T.toLinearMap ≠ ⊤) :
    ∃ x ∈ C, x ≠ 0 ∧ ∃ q : ℝ, 0 < q ∧ T x = q • x := by
  obtain ⟨hfin, hk⟩ := (projectiveDiameterNonzeroInputs_ne_top_iff hs hT₀ hT hu).1 hd
  have hn : T u ≠ 0 := map_ne_zero_of_mem_interior hs hT₀ hT hu
  have hn₂ : T (T u) ≠ 0 := hk _ (hT _ (interior_subset hu)) hn
  apply (exists_pos_eigenvector_iff_comp_ne_zero hs hT ⟨u, hu⟩ hfin).2
  exact fun h ↦ hn₂ (DFunLike.congr_fun h u)

/-- At finite interior projective diameter, two positive cone eigenvectors
have the same ray, including when both lie on a proper face. -/
theorem exists_pos_smul_of_pos_eigenvectors
    (hs : (C : ConvexCone ℝ E).Salient) {T : E →L[ℝ] E} (hT : ∀ x ∈ C, T x ∈ C)
    {u : E} (hu : u ∈ interior (C : Set E))
    (hd : C.projectiveDiameter C T.toLinearMap ≠ ⊤)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) (hx₀ : x ≠ 0) (hy₀ : y ≠ 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hTx : T x = a • x) (hTy : T y = b • y) :
    ∃ t : ℝ, 0 < t ∧ x = t • y := by
  have hx' : T x ≠ 0 := hTx ▸ smul_ne_zero ha.ne' hx₀
  have hy' : T y ≠ 0 := hTy ▸ smul_ne_zero hb.ne' hy₀
  have heq : C.projectiveEDist (T x) (T y) = C.projectiveEDist x y := by
    rw [hTx, hTy]
    exact projectiveEDist_pos_smul_pos_smul hs hx hy hx₀ hy₀ ha hb
  have hle := projectiveEDist_map_le_diameter_of_cone hs hT hu hx hy hx' hy'
  rw [heq] at hle
  have hfin := ne_top_of_le_ne_top hd hle
  have hc := projectiveEDist_map_le_diameter_factor_of_cone_finite
    hs hs hT hu hx hx₀ hy hy₀ hfin
  rw [heq] at hc
  have hk : projectiveContractionFactor (C.projectiveDiameter C T.toLinearMap) < 1 := by
    rw [projectiveContractionFactor, ite_eq_right hd, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (Real.tanh_lt_one _)
  apply (projectiveEDist_eq_zero_iff_exists_pos_smul hs hx hy hx₀ hy₀).1
  by_contra hn
  have hl := ENNReal.mul_lt_mul_right hn hfin hk
  rw [mul_one, mul_comm] at hl
  exact (not_lt_of_ge hc) hl

private theorem cone_preserved_by_pow {T : E →L[ℝ] E} (hT : ∀ x ∈ C, T x ∈ C)
    (n : ℕ) {x : E} (hx : x ∈ C) : (T ^ n) x ∈ C := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact hT _ ih

/-- A finite-diameter positive power gives a unique positive eigenray
for the original map when the square of that power is nonzero. -/
theorem exists_pos_eigenvector_of_pow_diameter [FiniteDimensional ℝ E]
    (hs : (C : ConvexCone ℝ E).Salient) {T : E →L[ℝ] E} (hT : ∀ x ∈ C, T x ∈ C)
    {u : E} (hu : u ∈ interior (C : Set E)) {n : ℕ} (hn : 0 < n)
    (hd : C.projectiveDiameter C (T ^ n).toLinearMap ≠ ⊤)
    (h₂ : T ^ (2 * n) ≠ 0) :
    ∃ x ∈ C, x ≠ 0 ∧ ∃ q : ℝ, 0 < q ∧ T x = q • x := by
  have hpow : ∀ z ∈ C, (T ^ n) z ∈ C := fun _ hz ↦ cone_preserved_by_pow hT n hz
  have hm : (T ^ n).comp (T ^ n) ≠ 0 := by
    rw [← ContinuousLinearMap.mul_def, ← pow_add]
    simpa only [two_mul] using h₂
  obtain ⟨x, hx, hx₀, a, ha, heq⟩ :=
    (exists_pos_eigenvector_iff_comp_ne_zero hs hpow ⟨u, hu⟩ hd).2 hm
  have hTx₀ : T x ≠ 0 := by
    intro hz
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ, mul_apply_eq_comp, hz, map_zero] at heq
    exact smul_ne_zero ha.ne' hx₀ heq.symm
  have hcomm : (T ^ n) (T x) = T ((T ^ n) x) :=
    DFunLike.congr_fun (Commute.pow_left (Commute.refl T) n).eq x
  have hTx : (T ^ n) (T x) = a • T x := by
    rw [hcomm, heq, map_smul]
  obtain ⟨q, hq, hqeq⟩ := exists_pos_smul_of_pos_eigenvectors hs hpow hu hd
    (hT x hx) hx hTx₀ hx₀ ha ha hTx heq
  exact ⟨x, hx, hx₀, q, hq, hqeq⟩

/-- Finite interior diameter of a positive power still forces uniqueness
of the positive eigenray of the original map, if one exists. -/
theorem exists_pos_smul_of_pos_eigenvectors_of_pow_diameter
    (hs : (C : ConvexCone ℝ E).Salient) {T : E →L[ℝ] E} (hT : ∀ x ∈ C, T x ∈ C)
    {u : E} (hu : u ∈ interior (C : Set E)) {n : ℕ}
    (hd : C.projectiveDiameter C (T ^ n).toLinearMap ≠ ⊤)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) (hx₀ : x ≠ 0) (hy₀ : y ≠ 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hTx : T x = a • x) (hTy : T y = b • y) :
    ∃ t : ℝ, 0 < t ∧ x = t • y := by
  have hpow : ∀ z ∈ C, (T ^ n) z ∈ C := fun _ hz ↦ cone_preserved_by_pow hT n hz
  have heig (m : ℕ) (z : E) (q : ℝ) (hz : T z = q • z) :
      (T ^ m) z = q ^ m • z := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, mul_apply_eq_comp, hz, map_smul, ih, smul_smul, pow_succ']
  exact exists_pos_smul_of_pos_eigenvectors hs hpow hu hd hx hy hx₀ hy₀
    (pow_pos ha n) (pow_pos hb n) (heig n x a hTx) (heig n y b hTy)

end ProperCone
