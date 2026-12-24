/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.SpinCover.Basic
public import QICLean.Analysis.Real.EulerAngles
public import QICLean.Algebra.Cohomology.ProjectiveRepresentation
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linter.HaveILetI
public import QICLean.Algebra.Cohomology.CocycleCohomology
public import QICLean.Representation.ZMod2Representation
public import Mathlib.Algebra.Order.Star.Real
import QICLean.Probability.Haar.UnitaryHaar
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Star.Unitary
import QICLean.Analysis.Order.ComplexPhasePositivity

/-!
# Covering spaces and continuous projective representations of `SO(3)`

This module develops the covering-space theory of the spin double cover `SU(2) → SO(3)` and the
projective unitary quotient `SU(D) → PU(D)` (`D ≥ 1`), and constructs the `ℤ₂`-valued lifting
obstruction classifying continuous projective unitary representations of `SO(3)` (arXiv:2011.12127,
Section III.A, line 1159):

* `SU(2) ≃ₜ S³` is locally path-connected and simply connected.
* `SU(D) → PU(D)` (`D ≥ 1`) and `SU(2) → SO(3)` are quotient covering maps, giving
  `π₁(SO(3), 1) ≃* ℤ₂`.
* Every continuous `ρ : SO(3) →* PU(D)` lifts uniquely to a continuous homomorphism
  `F : SU(2) →* SU(D)` with `F(-I) = ε(ρ) • I` for a unique sign `ε(ρ) ∈ ℤˣ`.
* The sign `ε(ρ)` is multiplicative under Kronecker tensor products, equals `1` if and only if
  `ρ` lifts continuously to a linear unitary representation `SO(3) →* U(D)`, and agrees with the
  generator commutator phase and `H²(V₄, ℂˣ)` obstruction upon restriction to the Klein
  four-subgroup `V₄ = ℤ₂ × ℤ₂ ⊂ SO(3)`.

Moved from TNLean, `TNLean/MPS/Examples/AKLT/AKLTRotationCohomology.lean` at commit `6382a6843a`
(Apache-2.0). Changes: extracted the generic `SU(2)`/`SO(3)`/`PU(D)` covering-space and continuous
projective lifting-obstruction development into `namespace SpinCover`, omitting the AKLT-specific
section and making the quotient-descent, unitary-inclusion, and lift-uniqueness lemmas public.
-/

@[expose] public section

open scoped Matrix BigOperators RealInnerProductSpace Kronecker ScalarCohomology
open Matrix Finset Metric Topology

noncomputable section

namespace SpinCover

local notation "Euc4" => EuclideanSpace ℝ (Fin 4)
local notation "Sphere3" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
local notation "SU(" D ")" => Matrix.specialUnitaryGroup (Fin D) ℂ
local notation "UGroup(" D ")" => Matrix.unitaryGroup (Fin D) ℂ
local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "V4" => Multiplicative (ZMod 2 × ZMod 2)

private local instance instIsTopologicalGroupSU (D : ℕ) : IsTopologicalGroup (SU(D)) where
  continuous_mul := continuous_induced_rng.mpr ((continuous_subtypeVal.comp continuous_fst)
    |>.matrix_mul (continuous_subtypeVal.comp continuous_snd))
  continuous_inv := continuous_induced_rng.mpr continuous_subtypeVal.star

private local instance instCompactSpaceSU (D : ℕ) : CompactSpace (SU(D)) :=
  isCompact_iff_compactSpace.mp <| (Matrix.isCompact_unitaryGroup (Fin D)).of_isClosed_subset
    ((isClosed_unitary (R := Matrix (Fin D) (Fin D) ℂ)).inter
      (isClosed_singleton.preimage continuous_id.matrix_det))
    Matrix.specialUnitaryGroup_le_unitaryGroup

/-- The canonical inclusion homomorphism `SU(D) →* U(D)`. -/
def suToU (D : ℕ) : SU(D) →* UGroup(D) := ⟨⟨fun U => ⟨U.val, U.property.1⟩, rfl⟩, fun _ _ => rfl⟩

private lemma continuous_suToU (D : ℕ) : Continuous (suToU D) :=
  Continuous.subtype_mk continuous_subtypeVal _

/-- For `U ∈ SU(2)`, the inverse of its general-linear lift coerces to the conjugate transpose. -/
lemma su2ToGL_inv_eq_star (U : SU(2)) :
    (((su2ToGL U.val U.property)⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = star U.val := by
  rw [Matrix.GeneralLinearGroup.coe_inv, su2ToGL_coe]
  exact Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.mp U.property.1)

/-! ### Homeomorphism `SU(2) ≃ₜ S³` and simple connectedness -/

private lemma su2_entry_relations (U : SU(2)) :
    U.val 1 1 = starRingEnd ℂ (U.val 0 0) ∧ U.val 0 1 = -starRingEnd ℂ (U.val 1 0) ∧
      (U.val 0 0).re ^ 2 + (U.val 0 0).im ^ 2 + (U.val 1 0).re ^ 2 + (U.val 1 0).im ^ 2 = 1 := by
  obtain ⟨hu, hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.mp U.property
  have hkey : U.val.adjugate = star U.val := by
    rw [← Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.mp hu), Matrix.inv_def, hdet]; simp
  rw [Matrix.adjugate_fin_two] at hkey
  have e11 := congrFun (congrFun hkey 0) 0; have e01 := congrFun (congrFun hkey 0) 1
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.star_apply, Complex.star_def] at e11 e01
  have h01 : U.val 0 1 = -starRingEnd ℂ (U.val 1 0) := by linear_combination -e01
  rw [Matrix.det_fin_two, e11, h01] at hdet
  have hre := congrArg Complex.re hdet
  simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.conj_re, Complex.conj_im,
    Complex.one_re, Complex.neg_im] at hre
  exact ⟨e11, h01, by linarith⟩

/-- The homeomorphism `SU(2) ≃ₜ S³` sending `!![a+bi, -c+di; c+di, a-bi]` to `(a,b,c,d)`. -/
def su2HomeomorphSphere3 : SU(2) ≃ₜ Sphere3 where
  toFun U :=
    let x : Euc4 := WithLp.toLp 2 ![(U.val 0 0).re, (U.val 0 0).im, (U.val 1 0).re, (U.val 1 0).im]
    ⟨x, mem_sphere_zero_iff_norm.mpr <| by
      have hsq : ‖x‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
        simpa [x] using (su2_entry_relations U).2.2
      nlinarith only [hsq, norm_nonneg x]⟩
  invFun v :=
    ⟨!![(v.val 0 : ℂ) + (v.val 1 : ℂ) * Complex.I, -(v.val 2 : ℂ) + (v.val 3 : ℂ) * Complex.I;
        (v.val 2 : ℂ) + (v.val 3 : ℂ) * Complex.I, (v.val 0 : ℂ) - (v.val 1 : ℂ) * Complex.I], by
      have hsq : (v.val 0) ^ 2 + (v.val 1) ^ 2 + (v.val 2) ^ 2 + (v.val 3) ^ 2 = 1 := by
        simpa [mem_sphere_zero_iff_norm.mp v.property, Fin.sum_univ_four] using
          (EuclideanSpace.real_norm_sq_eq v.val).symm
      rw [Matrix.mem_specialUnitaryGroup_iff]
      refine ⟨(Matrix.mem_unitaryGroup_iff').mpr ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> refine Complex.ext ?_ ?_ <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;> linarith [hsq]
      · rw [Matrix.det_fin_two_of]; refine Complex.ext ?_ ?_ <;> simp <;> linarith [hsq]⟩
  left_inv U := by
    obtain ⟨h11, h01, _⟩ := su2_entry_relations U; apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> refine Complex.ext ?_ ?_ <;> simp [h01, h11]
  right_inv v := Subtype.ext <| by ext i; fin_cases i <;> simp
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    have hc (a b : Fin 2) : Continuous (fun U : SU(2) => U.val a b) :=
      (continuous_apply b).comp ((continuous_apply a).comp continuous_subtypeVal)
    fin_cases i <;>
      first | exact Complex.continuous_re.comp (hc 0 0) | exact Complex.continuous_im.comp (hc 0 0)
            | exact Complex.continuous_re.comp (hc 1 0) | exact Complex.continuous_im.comp (hc 1 0)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one] <;>
      fun_prop

/-- The unit 3-sphere `S³` is locally path-connected, as a charted space over `ℝ³`. -/
theorem locallyPathConnectedSpace_sphere3 : LocallyPathConnectedSpace Sphere3 :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Sphere3

/-- `SU(2)` is locally path-connected via `SU(2) ≃ₜ S³`. -/
theorem locallyPathConnectedSpace_su2 : LocallyPathConnectedSpace (SU(2)) :=
  have := locallyPathConnectedSpace_sphere3; su2HomeomorphSphere3.symm.locallyPathConnectedSpace

private def normSphere3 (x : Euc4) (hx : 0 < ‖x‖) : Sphere3 := ⟨‖x‖⁻¹ • x, by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx.ne']⟩

private lemma continuous_normSphere3 {α : Type*} [TopologicalSpace α] {f : α → Euc4}
    (hf : Continuous f) (hpos : ∀ x, 0 < ‖f x‖) : Continuous fun x => normSphere3 (f x) (hpos x) :=
  continuous_induced_rng.mpr ((hf.norm.inv₀ fun x => (hpos x).ne').smul hf)

private lemma path_homotopic_refl_of_misses_point {x₀ : Sphere3} (γ : Path x₀ x₀) (p : Sphere3)
    (hp : ∀ t, γ t ≠ p) : Path.Homotopic γ (Path.refl x₀) := by
  let φ := stereographic (norm_eq_of_mem_sphere p)
  have hmem : ∀ t, γ t ∈ φ.source := fun t => by simp [φ, stereographic_source, hp t]
  have hx₀ : x₀ ∈ φ.source := by simpa using hmem 0
  have hinv : Continuous φ.symm :=
    continuousOn_univ.mp (by simpa [φ, stereographic_target] using φ.continuousOn_invFun)
  have hφγ := (φ.continuousOn_toFun.comp_continuous γ.continuous hmem).comp
    (continuous_snd (X := unitInterval))
  exact ⟨{
    toFun := fun q => φ.symm ((1 - (q.1 : ℝ)) • φ (γ q.2) + (q.1 : ℝ) • φ x₀)
    continuous_toFun := hinv.comp <|
      ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul hφγ).add
        ((continuous_subtypeVal.comp continuous_fst).smul continuous_const)
    map_zero_left := fun t => by simp [φ.left_inv (hmem t)]
    map_one_left := fun t => by simp [φ.left_inv hx₀]
    prop' := fun s t ht => by rcases ht with rfl | rfl <;> simp [← add_smul, φ.left_inv hx₀] }⟩

private lemma exists_sphere3_not_mem_planes {ι : Type*} [Finite ι] (u v : ι → Euc4) :
    ∃ p : Sphere3, ∀ k : ι, (p : Euc4) ∉ Submodule.span ℝ ({u k, v k} : Set Euc4) := by
  have horth : ∀ k : ι, ∃ w : Euc4, w ≠ 0 ∧
      ∀ x ∈ Submodule.span ℝ ({u k, v k} : Set Euc4), ⟪w, x⟫ = 0 := fun k => by
    let W := Submodule.span ℝ ({u k, v k} : Set Euc4)
    have hne : W ≠ ⊤ := fun ht => by
      have h2 : Module.finrank ℝ W ≤ 2 :=
        (finrank_span_le_card _).trans (by simpa using Finset.card_le_two (a := u k) (b := v k))
      rw [ht, finrank_top, finrank_euclideanSpace_fin] at h2; omega
    obtain ⟨w, hwW, hw0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (fun hb => hne (Submodule.orthogonal_eq_bot_iff.mp hb))
    exact ⟨w, hw0, fun x hx => real_inner_comm x w ▸ (Submodule.mem_orthogonal W w).mp hwW x hx⟩
  choose w hw0 hworth using horth
  let μ (t : ℝ) : Euc4 := WithLp.toLp 2 ![1, t, t ^ 2, t ^ 3]
  let P (k : ι) : Polynomial ℝ := Polynomial.C (w k 0) + Polynomial.C (w k 1) * Polynomial.X +
    Polynomial.C (w k 2) * Polynomial.X ^ 2 + Polynomial.C (w k 3) * Polynomial.X ^ 3
  have hP_ne (k : ι) : P k ≠ 0 := fun hzero => hw0 k <| by
    ext i; have hc := congrArg (fun q : Polynomial ℝ => q.coeff i.val) hzero
    fin_cases i <;> simpa [P, Polynomial.coeff_X_pow] using hc
  obtain ⟨t₀, ht₀⟩ := (Set.finite_iUnion fun k =>
    Polynomial.finite_setOfPred_isRoot (hP_ne k)).infinite_compl.nonempty
  have hpos : 0 < ‖μ t₀‖ := norm_pos_iff.mpr fun h => by simpa [μ] using congrArg (· 0) h
  refine ⟨normSphere3 (μ t₀) hpos, fun k hmem => ht₀ (Set.mem_iUnion.mpr ⟨k, ?_⟩)⟩
  have h1 := hworth k _ hmem; dsimp [normSphere3] at h1; rw [inner_smul_right] at h1
  change (P k).eval t₀ = 0
  rw [show (P k).eval t₀ = ⟪w k, μ t₀⟫ by
    rw [PiLp.inner_apply, Fin.sum_univ_four]; simp [P, μ, RCLike.inner_apply]; ring,
    (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hpos.ne')]

private lemma exists_homotopic_in_planes :
    ∀ (m : ℕ) {x y : Sphere3} (γ : Path x y),
      (∀ a b : unitInterval, |(a : ℝ) - b| ≤ (1 / 2 : ℝ) ^ m → ‖(γ a : Euc4) - γ b‖ < 1 / 2) →
      ∃ (γ' : Path x y) (S : Finset (Euc4 × Euc4)), Path.Homotopic γ γ' ∧
        ∀ t, ∃ p ∈ S, (γ' t : Euc4) ∈ Submodule.span ℝ ({p.1, p.2} : Set Euc4)
  | 0, x, y, γ, h => by
    let v (t : unitInterval) : Euc4 := (1 - (t : ℝ)) • (x : Euc4) + (t : ℝ) • (y : Euc4)
    let W (q : unitInterval × unitInterval) : Euc4 :=
      (1 - (q.1 : ℝ)) • (γ q.2 : Euc4) + (q.1 : ℝ) • v q.2
    have hv_dist (t : unitInterval) : ‖v t - (γ t : Euc4)‖ < 1 / 2 := by
      have h0 := h 0 t (by simp [abs_of_nonneg t.property.1, t.property.2])
      have h1 := h 1 t (by simp [abs_of_nonneg (sub_nonneg.mpr t.property.2), t.property.1])
      simpa [v, Metric.mem_ball, dist_eq_norm] using convex_ball (γ t : Euc4) (1 / 2)
        (by simpa [Metric.mem_ball, dist_eq_norm] using h0)
        (by simpa [Metric.mem_ball, dist_eq_norm] using h1) (sub_nonneg.mpr t.prop.2)
        t.prop.1 (by ring)
    have hW_pos (q : unitInterval × unitInterval) : 0 < ‖W q‖ := norm_pos_iff.mpr fun h0 => by
      have hlt : ‖W q - (γ q.2 : Euc4)‖ < 1 / 2 := by
        rw [show W q - (γ q.2 : Euc4) = (q.1 : ℝ) • (v q.2 - (γ q.2 : Euc4)) by
          simp only [W, sub_smul, one_smul, smul_sub]; abel, norm_smul,
            Real.norm_of_nonneg q.1.prop.1]
        nlinarith only [hv_dist q.2, q.1.property.2, norm_nonneg (v q.2 - (γ q.2 : Euc4))]
      rw [h0, zero_sub, norm_neg, mem_sphere_zero_iff_norm.mp (γ q.2).property] at hlt; linarith
    have hv_pos (t : unitInterval) : 0 < ‖v t‖ := by simpa [W] using hW_pos (1, t)
    refine ⟨⟨⟨fun t => normSphere3 (v t) (hv_pos t), continuous_normSphere3 (by fun_prop) hv_pos⟩,
        Subtype.ext (by simp [normSphere3, v, mem_sphere_zero_iff_norm.mp x.property]),
        Subtype.ext (by simp [normSphere3, v, mem_sphere_zero_iff_norm.mp y.property])⟩,
      {((x : Euc4), (y : Euc4))}, ⟨{
        toFun := fun q => normSphere3 (W q) (hW_pos q)
        continuous_toFun := continuous_normSphere3 (by fun_prop) hW_pos
        map_zero_left := fun t => Subtype.ext (by
          simp [normSphere3, W, mem_sphere_zero_iff_norm.mp (γ t).property])
        map_one_left := fun t => Subtype.ext (by simp [normSphere3, W])
        prop' := fun s t ht => by rcases ht with rfl | rfl <;> apply Subtype.ext <;>
          simp [normSphere3, W, v, ← add_smul, mem_sphere_zero_iff_norm.mp x.property,
            mem_sphere_zero_iff_norm.mp y.property] }⟩,
      fun t => ⟨((x : Euc4), (y : Euc4)), Finset.mem_singleton_self _, Submodule.smul_mem _ _ <|
        Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩⟩
  | m + 1, x, y, γ, h => by
    let mid : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let f (c : ℝ) (hc : c = 0 ∨ c = 1) (t : unitInterval) : unitInterval :=
      ⟨((t : ℝ) + c) / 2, by rcases hc with rfl | rfl <;> linarith [t.property.1],
        by rcases hc with rfl | rfl <;> linarith [t.property.2]⟩
    let γ₁ : Path x (γ mid) := ⟨⟨γ ∘ f 0 (Or.inl rfl), by fun_prop⟩,
      by convert γ.source using 2; ext; simp [f], congrArg γ (Subtype.ext (by norm_num [f, mid]))⟩
    let γ₂ : Path (γ mid) y := ⟨⟨γ ∘ f 1 (Or.inr rfl), by fun_prop⟩,
      congrArg γ (Subtype.ext (by norm_num [f, mid])),
      by convert γ.target using 2; ext; norm_num [f]⟩
    have hsplit : γ₁.trans γ₂ = γ := Path.ext (funext fun t => by
      simp only [Path.trans_apply]
      split_ifs <;> (change γ _ = γ _; congr 1; apply Subtype.ext; dsimp [f]; ring))
    have hstep (c : ℝ) (hc : c = 0 ∨ c = 1) (a b : unitInterval)
        (hab : |(a : ℝ) - b| ≤ (1 / 2 : ℝ) ^ m) : ‖(γ (f c hc a) : Euc4) - γ (f c hc b)‖ < 1 / 2 :=
      h (f c hc a) (f c hc b) (by
        dsimp [f]; rw [show ((a : ℝ) + c) / 2 - ((b : ℝ) + c) / 2 = ((a : ℝ) - b) / 2 by ring,
          abs_div, show |(2 : ℝ)| = 2 by norm_num, pow_succ]; linarith)
    obtain ⟨γ₁', S₁, h₁, hS₁⟩ := exists_homotopic_in_planes m γ₁ (hstep 0 (Or.inl rfl))
    obtain ⟨γ₂', S₂, h₂, hS₂⟩ := exists_homotopic_in_planes m γ₂ (hstep 1 (Or.inr rfl))
    refine ⟨γ₁'.trans γ₂', S₁ ∪ S₂, by convert h₁.hcomp h₂ using 1; exact hsplit.symm, fun t => by
      rw [Path.trans_apply]; split_ifs
      · exact let ⟨p, hp, hm⟩ := hS₁ _; ⟨p, Finset.mem_union_left _ hp, hm⟩
      · exact let ⟨p, hp, hm⟩ := hS₂ _; ⟨p, Finset.mem_union_right _ hp, hm⟩⟩

/-- The unit 3-sphere `S³` is simply connected via dyadic chord approximation. -/
theorem simplyConnectedSpace_sphere3 : SimplyConnectedSpace Sphere3 := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one),
    fun x₀ γ => ?_⟩
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (continuous_subtypeVal.comp γ.continuous))
    (1 / 2) (by norm_num)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδpos (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨γ', S, hhom, hS⟩ := exists_homotopic_in_planes m γ fun a b hab => by
    simpa [dist_eq_norm] using hδ (show dist a b < δ by
      rw [Subtype.dist_eq, Real.dist_eq]; exact lt_of_le_of_lt hab hm)
  obtain ⟨p, hp⟩ := exists_sphere3_not_mem_planes (fun s : S => s.val.1) (fun s : S => s.val.2)
  exact hhom.trans (path_homotopic_refl_of_misses_point γ' p fun t heq =>
    let ⟨q, hq, hmem⟩ := hS t; hp ⟨q, hq⟩ (by rwa [← congrArg Subtype.val heq]))

/-- `SU(2)` is simply connected via `SU(2) ≃ₜ S³`. -/
theorem simplyConnectedSpace_su2 : SimplyConnectedSpace (SU(2)) :=
  have := simplyConnectedSpace_sphere3; su2HomeomorphSphere3.toHomotopyEquiv.simplyConnectedSpace

/-! ### Projective unitary group `PU(D)` and covering maps -/

/-- The projective unitary group `PU(D) = U(D) / Z(U(D))` with the quotient topology. -/
abbrev ProjectiveUnitaryGroup (D : ℕ) :=
  Matrix.unitaryGroup (Fin D) ℂ ⧸ Subgroup.center (Matrix.unitaryGroup (Fin D) ℂ)

local notation "PU(" D ")" => ProjectiveUnitaryGroup D

private local instance instT2SpacePU (D : ℕ) : T2Space (PU(D)) :=
  have : IsClosed (Subgroup.center (UGroup(D)) : Set (UGroup(D))) := by
    convert isClosed_iInter fun g : UGroup(D) =>
      isClosed_eq (f := (g * ·)) (g := (· * g)) (by fun_prop) (by fun_prop)
    ext x; simp [Subgroup.mem_center_iff]
  inferInstance

/-- A scalar multiple of the identity in `U(D)` (`D ≥ 1`) has unit modulus. -/
lemma unitary_smul_one_norm {D : ℕ} [NeZero D] {U : UGroup(D)} {c : ℂ}
    (h : U.val = c • 1) : ‖c‖ = 1 :=
  CStarRing.norm_of_mem_unitary <| Unitary.mem_iff.mpr
    ⟨by simpa [h, Matrix.star_eq_conjTranspose, mul_comm] using congrFun (congrFun U.prop.1 0) 0,
     by simpa [h, Matrix.star_eq_conjTranspose, mul_comm] using congrFun (congrFun U.prop.2 0) 0⟩

/-- The center of `U(D)` (`D ≥ 1`) consists precisely of scalar multiples `c • I` (`c ∈ U(1)`). -/
theorem mem_center_unitaryGroup_iff {D : ℕ} [NeZero D] (U : UGroup(D)) :
    U ∈ Subgroup.center (UGroup(D)) ↔
      ∃ c : Circle, (U : Matrix (Fin D) (Fin D) ℂ) = (c : ℂ) • 1 := by
  refine ⟨fun hU => ?_, fun ⟨c, hc⟩ =>
    Subgroup.mem_center_iff.mpr fun V => Subtype.ext (by simp [hc])⟩
  rw [Subgroup.mem_center_iff] at hU
  have hdiag (i j : Fin D) (hij : i ≠ j) : U.val i j = 0 := by
    let d : Fin D → ℂ := fun k => if k = i then -1 else 1
    have hd : Matrix.diagonal d ∈ UGroup(D) :=
      Matrix.diagonal_mem_unitary.mpr <| Unitary.mem_iff.mpr
      ⟨by ext k; dsimp [d]; split_ifs <;> simp, by ext k; dsimp [d]; split_ifs <;> simp⟩
    have hc := congrFun (congrFun (congrArg Subtype.val (hU ⟨Matrix.diagonal d, hd⟩)) i) j
    simp only [Matrix.UnitaryGroup.mul_val, Matrix.diagonal_mul, Matrix.mul_diagonal, d,
      ite_true, hij.symm, ite_false, neg_one_mul, mul_one] at hc
    exact (mul_eq_zero.mp (show (2 : ℂ) * U.val i j = 0 by linear_combination -hc)).resolve_left
      two_ne_zero
  have heq_diag (i j : Fin D) : U.val i i = U.val j j := by
    let P : Matrix (Fin D) (Fin D) ℂ := (1 : Matrix (Fin D) (Fin D) ℂ).submatrix id (Equiv.swap i j)
    have hP : P ∈ UGroup(D) := (Matrix.mem_unitaryGroup_iff').mpr <| by
      ext a b; simp [P, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, eq_comm]
    have hc := congrFun (congrFun (congrArg Subtype.val (hU ⟨P, hP⟩)) j) i
    have hsw : ∀ k : Fin D, j = Equiv.swap i j k ↔ k = i := fun k => by
      rw [eq_comm, ← Equiv.eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_right]
    simpa [P, Matrix.mul_apply, Matrix.one_apply, hsw, Equiv.swap_apply_left] using hc
  have hsc : U.val = U.val 0 0 • (1 : Matrix (Fin D) (Fin D) ℂ) := Matrix.ext fun i j =>
    (eq_or_ne i j).elim (fun h => by simp [h, heq_diag j 0]) (fun h => by simp [h, hdiag i j h])
  exact ⟨⟨U.val 0 0, mem_sphere_zero_iff_norm.mpr (unitary_smul_one_norm hsc)⟩, hsc⟩

/-- Two unitary matrices with the same class in `PU(D)` (`D ≥ 1`) differ by a unit-modulus scalar
phase `c ∈ U(1)`. -/
lemma exists_circle_smul_of_quotient_eq {D : ℕ} [NeZero D] {U V : UGroup(D)}
    (h : (QuotientGroup.mk U : PU(D)) = QuotientGroup.mk V) :
    ∃ c : Circle, V.val = (c : ℂ) • U.val := by
  obtain ⟨c, hc⟩ := (mem_center_unitaryGroup_iff _).mp (QuotientGroup.eq.mp h)
  exact ⟨c, by
    rw [show V.val = U.val * (U⁻¹ * V).val by simp [← Matrix.mul_assoc, U.prop.2], hc]; simp⟩

/-- The canonical projection `SU(D) →* PU(D)`. -/
def suToPU (D : ℕ) : SU(D) →* PU(D) :=
  (QuotientGroup.mk' (Subgroup.center (UGroup(D)))).comp (suToU D)

/-- The canonical projection `SU(D) →* PU(D)` is continuous. -/
lemma continuous_suToPU (D : ℕ) : Continuous (suToPU D) :=
  QuotientGroup.continuous_mk.comp (continuous_suToU D)

private lemma suToPU_surjective (D : ℕ) [NeZero D] : Function.Surjective (suToPU D) := by
  intro q; obtain ⟨U, rfl⟩ := QuotientGroup.mk_surjective q
  have hdet : ‖U.val.det‖ = 1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary U.prop)
  let ζ : Circle := Circle.exp (-Complex.arg U.val.det / (D : ℝ))
  have hζ_pow : (ζ : ℂ) ^ D = (U.val.det)⁻¹ := by
    rw [Circle.coe_exp, ← Complex.exp_natCast_mul,
      show (D : ℂ) * ((-Complex.arg U.val.det / (D : ℝ) : ℝ) * Complex.I) =
        -(Complex.arg U.val.det * Complex.I) by
        push_cast; field_simp [Nat.cast_ne_zero.mpr (NeZero.ne D)], Complex.exp_neg]
    congr 1; simpa [hdet] using Complex.norm_mul_exp_arg_mul_I U.val.det
  refine ⟨⟨(ζ : ℂ) • U.val, Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨by simpa using (UGroup(D)).mul_mem ((Matrix.mem_unitaryGroup_iff' (A := (ζ : ℂ) • 1)).mpr
        (by simp [← Circle.coe_inv_eq_conj])) U.property, by
      rw [Matrix.det_smul, Fintype.card_fin, hζ_pow,
        inv_mul_cancel₀ (Complex.ne_zero_of_norm_eq_one hdet)]⟩⟩, ?_⟩
  change (QuotientGroup.mk (⟨(ζ : ℂ) • U.val, _⟩ : UGroup(D)) : PU(D)) = _
  rw [QuotientGroup.eq, mem_center_unitaryGroup_iff]; refine ⟨ζ⁻¹, ?_⟩
  change star ((ζ : ℂ) • U.val) * U.val = (ζ⁻¹ : ℂ) • 1
  rw [star_smul, Matrix.smul_mul, U.prop.1, Complex.star_def,
    ← Circle.coe_inv_eq_conj, Circle.coe_inv]

/-- The kernel of `SU(D) →* PU(D)` (`D ≥ 1`) consists of `D`-th roots of unity times `I`. -/
lemma mem_ker_suToPU_iff {D : ℕ} [NeZero D] (U : SU(D)) :
    U ∈ (suToPU D).ker ↔ ∃ c : ℂ, U.val = c • 1 ∧ c ^ D = 1 := by
  rw [MonoidHom.mem_ker]; change (QuotientGroup.mk (suToU D U) : PU(D)) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff, mem_center_unitaryGroup_iff]
  refine ⟨fun ⟨c, hc⟩ => ?_, fun ⟨c, hc, hpow⟩ => ?_⟩
  · have hc' : U.val = (c : ℂ) • 1 := hc; have hdet : U.val.det = 1 := U.property.2
    rw [hc', Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet
    exact ⟨c, hc', hdet⟩
  · have h1 : ‖c‖ ^ D = 1 := by rw [← norm_pow, hpow, norm_one]
    exact ⟨⟨c, mem_sphere_zero_iff_norm.mpr <| by_contra fun hne => (lt_or_gt_of_ne hne).elim
      (fun h => ne_of_lt (pow_lt_one₀ (norm_nonneg c) h (NeZero.ne D)) h1)
      (fun h => ne_of_gt (one_lt_pow₀ h (NeZero.ne D)) h1)⟩, hc⟩

/-- `SU(D) → PU(D)` (`D ≥ 1`) is a quotient covering map with finite central kernel `μ_D · I`. -/
theorem isQuotientCoveringMap_suToPU (D : ℕ) [NeZero D] :
    IsQuotientCoveringMap (suToPU D) (suToPU D).ker :=
  ((continuous_suToPU D).isClosedMap.isQuotientMap (continuous_suToPU D)
    (suToPU_surjective D)).isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
    (Set.Finite.isDiscrete <| by
      have hroots : {c : ℂ | c ^ D = 1}.Finite := by
        simpa [Polynomial.IsRoot, sub_eq_zero] using Polynomial.finite_setOfPred_isRoot
          (show (Polynomial.X ^ D - 1 : Polynomial ℂ) ≠ 0 from fun h => by
            have := congrArg (fun p : Polynomial ℂ => p.coeff D) h
            simp [Polynomial.coeff_one, NeZero.ne D] at this)
      refine Set.Finite.of_finite_image (f := fun U : SU(D) => U.val 0 0)
        (hroots.subset fun _ ⟨U, hU, h0⟩ => by
          obtain ⟨c, hc, hp⟩ := (mem_ker_suToPU_iff U).mp hU; simpa [← h0, hc] using hp)
        fun U hU V hV h00 => by
          obtain ⟨c₁, hc₁, _⟩ := (mem_ker_suToPU_iff U).mp hU
          obtain ⟨c₂, hc₂, _⟩ := (mem_ker_suToPU_iff V).mp hV
          exact Subtype.ext (by rw [hc₁, hc₂, show c₁ = c₂ by simpa [hc₁, hc₂] using h00]))

/-! ### The double cover `SU(2) → SO(3)` and `π₁(SO(3), 1) ≃* ℤ₂` -/

/-- The central element `-I ∈ SU(2)`. -/
def negOneSU2 : SU(2) :=
  ⟨-1, (Matrix.mem_unitaryGroup_iff').mpr (by simp), by simp [Matrix.det_neg]⟩

private lemma negOneSU2_sq : negOneSU2 ^ 2 = 1 := Subtype.ext (by simp [negOneSU2, sq])
private lemma negOneSU2_ne_one : negOneSU2 ≠ 1 := fun h => by
  have := congrFun (congrFun (congrArg Subtype.val h) 0) 0; norm_num [negOneSU2] at this

/-- Any `2 × 2` complex matrix commuting with all three Pauli matrices is a scalar multiple of the
identity. -/
lemma commutes_pauli_imp_scalar {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ j : Fin 3, M * pauli j = pauli j * M) : M = M 0 0 • 1 := by
  have h (k : Fin 3) (a b : Fin 2) := congrFun (congrFun (hM k) a) b
  have h01 : -M 0 1 = M 0 1 := by
    simpa [pauli_two, Matrix.mul_apply, Fin.sum_univ_two] using h 2 0 1
  have h10 : M 1 0 = -M 1 0 := by
    simpa [pauli_two, Matrix.mul_apply, Fin.sum_univ_two] using h 2 1 0
  have h11 : M 0 0 = M 1 1 := by
    simpa [pauli_zero, Matrix.mul_apply, Fin.sum_univ_two] using h 0 0 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [h11,
    show M 0 1 = 0 by linear_combination -h01 / 2, show M 1 0 = 0 by linear_combination h10 / 2]

/-- The spin-`½` cover `spinHalfCoverSO3 : SU(2) →* SO(3)` is continuous. -/
theorem continuous_spinHalfCoverSO3 : Continuous spinHalfCoverSO3 := by
  refine continuous_induced_rng.mpr (continuous_pi fun i => continuous_pi fun j => ?_)
  let M (A : SU(2)) := pauli i * A.val * pauli j * star A.val
  have hM : Continuous M := ((continuous_const.matrix_mul continuous_subtypeVal).matrix_mul
    continuous_const).matrix_mul continuous_subtypeVal.star
  change Continuous fun A : SU(2) => (spinHalfCoverSO3 A).val i j
  rw [show (fun A : SU(2) => (spinHalfCoverSO3 A).val i j) =
      fun A => ((M A 0 0 + M A 1 1) / 2).re from funext fun A => by
    change (pauliConjAd (su2ToGL A.val A.property) i j).re = _
    simp only [pauliConjAd, su2ToGL_coe, su2ToGL_inv_eq_star, Matrix.trace_fin_two, M]]
  fun_prop

private lemma spinHalfCoverSO3_negOneSU2 : spinHalfCoverSO3 negOneSU2 = 1 := by
  apply Subtype.ext; apply Matrix.map_injective Complex.ofReal_injective
  change (spinHalfCoverSO3 negOneSU2).val.map Complex.ofReal =
    (1 : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal
  rw [spinHalfCoverSO3_coe_map, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]
  have hinv : (-1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = -1 := Matrix.inv_eq_left_inv (by simp)
  ext i j; simp only [pauliConjAd, su2ToGL_coe, Matrix.GeneralLinearGroup.coe_inv, negOneSU2, hinv,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, neg_neg, pauli_mul_pauli_trace,
    Matrix.one_apply]; split <;> norm_num

/-- The kernel of `spinHalfCoverSO3 : SU(2) →* SO(3)` is `{1, -I}`. -/
theorem mem_ker_spinHalfCoverSO3_iff (U : SU(2)) :
    U ∈ spinHalfCoverSO3.ker ↔ U = 1 ∨ U = negOneSU2 := by
  refine ⟨fun hU => ?_, fun h =>
    h.elim (fun h1 => h1 ▸ map_one _) (fun h2 => h2 ▸ spinHalfCoverSO3_negOneSU2)⟩
  have hR : pauliConjAd (su2ToGL U.val U.property) = 1 := by
    rw [← spinHalfCoverSO3_coe_map, MonoidHom.mem_ker.mp hU]; simp
  have hsc := commutes_pauli_imp_scalar fun j : Fin 3 => by
    have hconj := pauli_conj_eq (su2ToGL U.val U.property) j
    rw [hR, su2ToGL_coe, su2ToGL_inv_eq_star, show ∑ i : Fin 3,
      (1 : Matrix (Fin 3) (Fin 3) ℂ) i j • pauli i = pauli j by
      simp [Matrix.one_apply]] at hconj
    simpa only [Matrix.mul_assoc, U.property.1.1, Matrix.mul_one] using congrArg (· * U.val) hconj
  have hdet : U.val.det = 1 := U.property.2
  rw [hsc, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet
  exact (sq_eq_one_iff.mp hdet).elim (fun hc => Or.inl (Subtype.ext (by simp [hsc, hc])))
    (fun hc => Or.inr (Subtype.ext (by simp [negOneSU2, hsc, hc])))

/-- The spin-`½` double cover `SU(2) → SO(3)` is a quotient covering map. -/
theorem isQuotientCoveringMap_spinHalfCoverSO3 :
    IsQuotientCoveringMap spinHalfCoverSO3 spinHalfCoverSO3.ker :=
  (continuous_spinHalfCoverSO3.isClosedMap.isQuotientMap continuous_spinHalfCoverSO3
    spinHalfCoverSO3_surjective).isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
    (Set.Finite.isDiscrete <| by
      rw [show (spinHalfCoverSO3.ker : Set (SU(2))) = {1, negOneSU2} from
        Set.ext mem_ker_spinHalfCoverSO3_iff]; exact Set.toFinite _)

/-- Any homomorphism `F : SU(2) →* H` sending `-I` to `1` descends along `SU(2) → SO(3)` to a
homomorphism `SO(3) →* H`. -/
def descendFromSU2 {H : Type*} [Group H] (F : SU(2) →* H) (hF : F negOneSU2 = 1) :
    SO3 →* H :=
  (QuotientGroup.lift spinHalfCoverSO3.ker F fun U hU => by
    rcases (mem_ker_spinHalfCoverSO3_iff U).mp hU with rfl | rfl <;> simp [hF]).comp
    (QuotientGroup.quotientKerEquivOfSurjective spinHalfCoverSO3
      spinHalfCoverSO3_surjective).symm.toMonoidHom

/-- Composing `descendFromSU2 F hF` with `spinHalfCoverSO3` recovers `F`. -/
lemma descendFromSU2_comp {H : Type*} [Group H] (F : SU(2) →* H) (hF : F negOneSU2 = 1)
    (U : SU(2)) : descendFromSU2 F hF (spinHalfCoverSO3 U) = F U := by
  have heq : (QuotientGroup.quotientKerEquivOfSurjective spinHalfCoverSO3
      spinHalfCoverSO3_surjective).symm (spinHalfCoverSO3 U) =
      QuotientGroup.mk U :=
    (QuotientGroup.quotientKerEquivOfSurjective _ _).injective
      (by rw [MulEquiv.apply_symm_apply]; rfl)
  simp only [descendFromSU2, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, heq]; rfl

/-- The descended homomorphism `descendFromSU2 F hF` is continuous whenever `F` is continuous. -/
lemma continuous_descendFromSU2 {H : Type*} [Group H] [TopologicalSpace H]
    (F : SU(2) →* H) (hF : F negOneSU2 = 1) (hcont : Continuous F) :
    Continuous (descendFromSU2 F hF) :=
  isQuotientCoveringMap_spinHalfCoverSO3.toIsQuotientMap.continuous_iff.mpr <| by
    rwa [show (descendFromSU2 F hF) ∘ spinHalfCoverSO3 = F from
      funext (descendFromSU2_comp F hF)]

/-- The fundamental group of `SO(3)` at the identity is isomorphic to `ℤ₂`. -/
def fundamentalGroupSO3EquivZMod2 : FundamentalGroup SO3 1 ≃* Multiplicative (ZMod 2) := by
  haveI := simplyConnectedSpace_su2
  let hneg : negOneSU2 ∈ spinHalfCoverSO3.ker :=
    (mem_ker_spinHalfCoverSO3_iff _).mpr (Or.inr rfl)
  refine (isQuotientCoveringMap_spinHalfCoverSO3.fundamentalGroupEquiv
    (x := (1 : SO3)) ⟨1, map_one _⟩).trans
    ⟨⟨fun x => if x.unop.val = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2),
      fun z => if Multiplicative.toAdd z = 0 then 1 else MulOpposite.op ⟨negOneSU2, hneg⟩,
      fun x => MulOpposite.unop_injective <| Subtype.ext <| by
        rcases (mem_ker_spinHalfCoverSO3_iff x.unop.val).mp x.unop.property with h | h <;>
          simp [h, negOneSU2_ne_one],
      fun z => by rcases Multiplicative.zmod2_cases z with rfl | rfl <;> simp [negOneSU2_ne_one]⟩,
    fun x y => by
      rcases (mem_ker_spinHalfCoverSO3_iff x.unop.val).mp x.unop.property with hx | hx <;>
        rcases (mem_ker_spinHalfCoverSO3_iff y.unop.val).mp y.unop.property with hy | hy <;>
        simp [hx, hy, negOneSU2_ne_one, show negOneSU2 * negOneSU2 = 1 by rw [← sq, negOneSU2_sq],
          ← ofAdd_add, ZMod.zmod2_one_add_one]⟩

/-! ### Unique lift and `ℤ₂` lifting obstruction of continuous `SO(3) →* PU(D)` -/

private lemma existsUnique_su2_hom_lift {E X : Type*} [Group E] [Group X]
    [TopologicalSpace E] [TopologicalSpace X] [ContinuousMul E]
    {p : E →* X} (hp : IsCoveringMap p) (f : SU(2) →* X) (hf : Continuous f) :
    ∃! F : SU(2) →* E, Continuous F ∧ ∀ U, p (F U) = f U := by
  have := simplyConnectedSpace_su2; have := locallyPathConnectedSpace_su2
  obtain ⟨F₀, ⟨hF₀1, hF₀lift⟩, hF₀uniq⟩ := hp.existsUnique_continuousMap_lifts ⟨f, hf⟩ 1 1 (by simp)
  have hpt : ∀ U : SU(2), p (F₀ U) = f U := fun U => congrFun hF₀lift U
  have hmul : ∀ g h : SU(2), F₀ (g * h) = F₀ g * F₀ h := fun g => by
    obtain ⟨_, -, hGuniq⟩ := hp.existsUnique_continuousMap_lifts
      ⟨fun h => f (g * h), by fun_prop⟩ 1 (F₀ g) (by simp [hpt])
    have h1 := hGuniq ⟨fun h => F₀ (g * h), by fun_prop⟩ ⟨by simp, funext fun h => hpt (g * h)⟩
    have h2 := hGuniq ⟨fun h => F₀ g * F₀ h, by fun_prop⟩ ⟨by simp [hF₀1], funext fun h => by
      change p (F₀ g * F₀ h) = f (g * h); rw [map_mul, hpt g, hpt h, map_mul]⟩
    exact fun h => congrArg (fun k : C(SU(2), E) => k h) (h1.trans h2.symm)
  refine ⟨⟨⟨F₀, hF₀1⟩, hmul⟩, ⟨F₀.continuous, hpt⟩, fun F' ⟨hF'c, hF'l⟩ => DFunLike.ext _ _ fun U =>
    congrArg (fun k : C(SU(2), E) => k U) (hF₀uniq ⟨F', hF'c⟩ ⟨map_one F', funext hF'l⟩)⟩

/-- Every continuous `ρ : SO(3) →* PU(D)` (`D ≥ 1`) lifts uniquely along `SU(2) → SO(3)` and
`SU(D) → PU(D)` to a continuous homomorphism `SU(2) →* SU(D)`. -/
theorem existsUnique_su2_lift {D : ℕ} [NeZero D] (ρ : SO3 →* PU(D)) (hρ : Continuous ρ) :
    ∃! F : SU(2) →* SU(D), Continuous F ∧
      ∀ U, suToPU D (F U) = ρ (spinHalfCoverSO3 U) :=
  existsUnique_su2_hom_lift (isQuotientCoveringMap_suToPU D).isCoveringMap
    (ρ.comp spinHalfCoverSO3) (hρ.comp continuous_spinHalfCoverSO3)

/-- The unique continuous homomorphism `SU(2) →* SU(D)` lifting `ρ ∘ spinHalfCoverSO3`. -/
def so3ProjectiveLift {D : ℕ} [NeZero D] (ρ : SO3 →* PU(D)) (hρ : Continuous ρ) : SU(2) →* SU(D) :=
  (existsUnique_su2_lift ρ hρ).choose

/-- The lifted homomorphism `so3ProjectiveLift ρ hρ` is continuous. -/
lemma continuous_so3ProjectiveLift {D : ℕ} [NeZero D] (ρ : SO3 →* PU(D))
    (hρ : Continuous ρ) : Continuous (so3ProjectiveLift ρ hρ) :=
  (existsUnique_su2_lift ρ hρ).choose_spec.1.1

/-- The lifted homomorphism `so3ProjectiveLift ρ hρ` projects to `ρ ∘ spinHalfCoverSO3`. -/
lemma suToPU_so3ProjectiveLift {D : ℕ} [NeZero D] (ρ : SO3 →* PU(D)) (hρ : Continuous ρ)
    (U : SU(2)) : suToPU D (so3ProjectiveLift ρ hρ U) = ρ (spinHalfCoverSO3 U) :=
  (existsUnique_su2_lift ρ hρ).choose_spec.1.2 U

/-- Uniqueness of `so3ProjectiveLift`: any continuous homomorphism `SU(2) →* SU(D)` lifting
`ρ ∘ spinHalfCoverSO3` equals `so3ProjectiveLift ρ hρ`. -/
lemma so3ProjectiveLift_unique {D : ℕ} [NeZero D] (ρ : SO3 →* PU(D)) (hρ : Continuous ρ)
    {F : SU(2) →* SU(D)} (hFc : Continuous F)
    (hFl : ∀ U, suToPU D (F U) = ρ (spinHalfCoverSO3 U)) :
    F = so3ProjectiveLift ρ hρ := (existsUnique_su2_lift ρ hρ).choose_spec.2 F ⟨hFc, hFl⟩

lemma so3ProjectiveLift_negOneSU2_exists_sign {D : ℕ} [NeZero D] (ρ : SO3 →* PU(D))
    (hρ : Continuous ρ) : ∃ ε : ℤˣ,
      (so3ProjectiveLift ρ hρ negOneSU2 : Matrix (Fin D) (Fin D) ℂ) = ((ε : ℤ) : ℂ) • 1 := by
  obtain ⟨c, hc, _⟩ := (mem_ker_suToPU_iff (D := D) (so3ProjectiveLift ρ hρ negOneSU2)).mp <| by
    rw [MonoidHom.mem_ker, suToPU_so3ProjectiveLift, spinHalfCoverSO3_negOneSU2, map_one]
  have hc2 : c ^ 2 = 1 := by
    simpa [SubmonoidClass.coe_pow, hc, smul_pow] using congrFun (congrFun (congrArg Subtype.val
      (show so3ProjectiveLift ρ hρ negOneSU2 ^ 2 = 1 by rw [← map_pow, negOneSU2_sq, map_one])) 0) 0
  exact (sq_eq_one_iff.mp hc2).elim (fun h => ⟨1, by simpa [h] using hc⟩)
    (fun h => ⟨-1, by simpa [h] using hc⟩)

/-- The `ℤ₂`-valued topological obstruction `ε(ρ) ∈ ℤˣ` defined by `lift(-I) = ε(ρ) • I`. -/
def so3ProjectiveSign {D : ℕ} [NeZero D] (ρ : SO3 →* PU(D)) (hρ : Continuous ρ) : ℤˣ :=
  (so3ProjectiveLift_negOneSU2_exists_sign ρ hρ).choose

/-- Defining identity of `so3ProjectiveSign`: `so3ProjectiveLift ρ hρ (-I) = ε(ρ) • I`. -/
theorem so3ProjectiveLift_negOneSU2 {D : ℕ} [NeZero D] (ρ : SO3 →* PU(D)) (hρ : Continuous ρ) :
    (so3ProjectiveLift ρ hρ negOneSU2 : Matrix (Fin D) (Fin D) ℂ) =
      ((so3ProjectiveSign ρ hρ : ℤ) : ℂ) • 1 :=
  (so3ProjectiveLift_negOneSU2_exists_sign ρ hρ).choose_spec

/-- Uniqueness characterization of `so3ProjectiveSign`: if `so3ProjectiveLift ρ hρ (-I) = ε • I`
with `ε ∈ ℤˣ`, then `so3ProjectiveSign ρ hρ = ε`. -/
lemma so3ProjectiveSign_eq_of_lift_negOne {D : ℕ} [NeZero D] (ρ : SO3 →* PU(D))
    (hρ : Continuous ρ) (ε : ℤˣ)
    (hε : (so3ProjectiveLift ρ hρ negOneSU2 : Matrix (Fin D) (Fin D) ℂ) = ((ε : ℤ) : ℂ) • 1) :
    so3ProjectiveSign ρ hρ = ε := Units.ext <| by
  have h0 := congrFun (congrFun ((so3ProjectiveLift_negOneSU2 ρ hρ).symm.trans hε) 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0; exact_mod_cast h0

/-- Every continuous group homomorphism `SU(2) →* U(1)` is trivial. -/
theorem su2_continuous_circle_hom_trivial (χ : SU(2) →* Circle) (hχ : Continuous χ) (U : SU(2)) :
    χ U = 1 := by
  obtain ⟨φ, ⟨hφcont, hφlift⟩, -⟩ := existsUnique_su2_hom_lift
    (p := (⟨⟨fun x => Circle.exp (Multiplicative.toAdd x), by simp⟩,
      fun _ _ => by simp [Circle.exp_add]⟩ : Multiplicative ℝ →* Circle))
    Circle.isCoveringMap_exp χ hχ
  let ψ (g : SU(2)) : ℝ := Multiplicative.toAdd (φ g)
  obtain ⟨M, hM⟩ := (isCompact_range (f := ψ) hφcont).isBounded.subset_closedBall (0 : ℝ)
  have hzero : ψ U = 0 := by
    by_contra hne; obtain ⟨n, hn⟩ := exists_nat_gt (M / |ψ U|)
    have hmem := hM ⟨U ^ n, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, show ψ (U ^ n) = (n : ℝ) * ψ U by
      simp [ψ, map_pow, nsmul_eq_mul], abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hmem
    linarith [(div_lt_iff₀ (abs_pos.mpr hne)).mp hn]
  simpa [ψ, hzero] using (hφlift U).symm

/-- A continuous `ρ : SO(3) →* PU(D)` (`D ≥ 1`) has `so3ProjectiveSign ρ hρ = 1` iff it lifts to a
continuous linear unitary representation `SO(3) →* U(D)`. -/
theorem so3ProjectiveSign_eq_one_iff_exists_continuous_unitary_lift {D : ℕ} [NeZero D]
    (ρ : SO3 →* PU(D)) (hρ : Continuous ρ) : so3ProjectiveSign ρ hρ = 1 ↔
      ∃ τ : SO3 →* UGroup(D), Continuous τ ∧ ∀ R, QuotientGroup.mk (τ R) = ρ R := by
  refine ⟨fun hsign => ?_, fun ⟨τ, hτ_cont, hτ_lift⟩ => ?_⟩
  · let F_U := (suToU D).comp (so3ProjectiveLift ρ hρ)
    have hkill : F_U negOneSU2 = 1 := Subtype.ext (by
      simpa [F_U, suToU, hsign] using so3ProjectiveLift_negOneSU2 ρ hρ)
    refine ⟨descendFromSU2 F_U hkill, continuous_descendFromSU2 F_U hkill
      ((continuous_suToU D).comp (continuous_so3ProjectiveLift ρ hρ)), fun R => ?_⟩
    obtain ⟨U, rfl⟩ := spinHalfCoverSO3_surjective R
    rw [descendFromSU2_comp]; exact suToPU_so3ProjectiveLift ρ hρ U
  · let τ' := τ.comp spinHalfCoverSO3
    have hτ'c : Continuous τ' := hτ_cont.comp continuous_spinHalfCoverSO3
    let χ : SU(2) →* Circle := ⟨⟨fun U => ⟨(τ' U).val.det, mem_sphere_zero_iff_norm.mpr <|
      CStarRing.norm_of_mem_unitary <| Matrix.det_of_mem_unitary (τ' U).prop⟩,
      Circle.ext (by simp)⟩,
      fun _ _ => Circle.ext (by simp [Matrix.det_mul]; rfl)⟩
    have hdet1 (U : SU(2)) : (τ' U).val.det = 1 := congrArg Subtype.val <|
      su2_continuous_circle_hom_trivial χ
        (Continuous.subtype_mk (continuous_subtypeVal.comp hτ'c).matrix_det _) U
    let F : SU(2) →* SU(D) := ⟨⟨fun U => ⟨(τ' U).val, (τ' U).prop, hdet1 U⟩, Subtype.ext (by simp)⟩,
      fun _ _ => Subtype.ext (by simp)⟩
    have hF_eq := so3ProjectiveLift_unique ρ hρ (F := F)
      (Continuous.subtype_mk (continuous_subtypeVal.comp hτ'c) _) (fun U => hτ_lift _)
    exact so3ProjectiveSign_eq_of_lift_negOne ρ hρ 1
      (by rw [← hF_eq]; simp [F, τ', spinHalfCoverSO3_negOneSU2])

/-! ### Tensor product of projective representations and multiplicativity -/

/-- The Kronecker product of unitary matrices as a group homomorphism. -/
def unitaryKronHom (D₁ D₂ : ℕ) : UGroup(D₁) × UGroup(D₂) →* UGroup(D₁ * D₂) :=
  ⟨⟨fun p => ⟨Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv (p.1.val ⊗ₖ p.2.val),
      Matrix.submatrix_equiv_mem_unitary.mpr (Matrix.kronecker_mem_unitary p.1.prop p.2.prop)⟩,
    Subtype.ext (by simp)⟩,
   fun p q => Subtype.ext (by
     change Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv
         ((p.1.val * q.1.val) ⊗ₖ (p.2.val * q.2.val)) = _
     rw [Matrix.mul_kronecker_mul, map_mul]; rfl)⟩

private lemma continuous_unitaryKronHom (D₁ D₂ : ℕ) : Continuous (unitaryKronHom D₁ D₂) := by
  have h₁ : Continuous fun p : UGroup(D₁) × UGroup(D₂) => p.1.val := by fun_prop
  have h₂ : Continuous fun p : UGroup(D₁) × UGroup(D₂) => p.2.val := by fun_prop
  exact Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j =>
    ((continuous_apply (finProdFinEquiv.symm j).1).comp
      ((continuous_apply (finProdFinEquiv.symm i).1).comp h₁)).mul
    ((continuous_apply (finProdFinEquiv.symm j).2).comp
      ((continuous_apply (finProdFinEquiv.symm i).2).comp h₂))) _

/-- The Kronecker product of projective unitary classes as a group homomorphism. -/
def puKronHom (D₁ D₂ : ℕ) [NeZero D₁] [NeZero D₂] : PU(D₁) × PU(D₂) →* PU(D₁ * D₂) := by
  have : NeZero (D₁ * D₂) := ⟨mul_ne_zero (NeZero.ne D₁) (NeZero.ne D₂)⟩
  refine ⟨⟨fun p => Quotient.liftOn₂' p.1 p.2
      (fun u₁ u₂ => (QuotientGroup.mk (unitaryKronHom D₁ D₂ (u₁, u₂)) : PU(D₁ * D₂)))
      fun u₁ u₂ v₁ v₂ h1 h2 => by
      obtain ⟨c₁, hc₁⟩ := exists_circle_smul_of_quotient_eq
        (QuotientGroup.eq.mpr (QuotientGroup.leftRel_apply.mp h1))
      obtain ⟨c₂, hc₂⟩ := exists_circle_smul_of_quotient_eq
        (QuotientGroup.eq.mpr (QuotientGroup.leftRel_apply.mp h2))
      rw [QuotientGroup.eq, mem_center_unitaryGroup_iff]; refine ⟨c₁ * c₂, ?_⟩
      rw [show (unitaryKronHom D₁ D₂ (u₁, u₂))⁻¹ * unitaryKronHom D₁ D₂ (v₁, v₂) =
        unitaryKronHom D₁ D₂ (u₁⁻¹ * v₁, u₂⁻¹ * v₂) by rw [← map_inv, ← map_mul]; rfl]
      change Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv ((u₁⁻¹ * v₁).val ⊗ₖ (u₂⁻¹ * v₂).val) = _
      rw [show (u₁⁻¹ * v₁).val = (c₁ : ℂ) • 1 by simp [hc₁, u₁.property.1],
        show (u₂⁻¹ * v₂).val = (c₂ : ℂ) • 1 by simp [hc₂, u₂.property.1], Matrix.smul_kronecker,
        Matrix.kronecker_smul, smul_smul, Matrix.one_kronecker_one, map_smul, map_one,
        Circle.coe_mul],
    by change (QuotientGroup.mk (unitaryKronHom D₁ D₂ (1, 1)) : PU(D₁ * D₂)) = 1
       rw [show unitaryKronHom D₁ D₂ (1, 1) = 1 from map_one _, QuotientGroup.mk_one]⟩,
    fun x y => by
      have hs := (QuotientGroup.mk_surjective (s := Subgroup.center (UGroup(D₁)))).prodMap
        (QuotientGroup.mk_surjective (s := Subgroup.center (UGroup(D₂))))
      obtain ⟨⟨u₁, u₂⟩, rfl⟩ := hs x; obtain ⟨⟨v₁, v₂⟩, rfl⟩ := hs y
      change (QuotientGroup.mk (unitaryKronHom D₁ D₂ (u₁ * v₁, u₂ * v₂)) : PU(D₁ * D₂)) =
        QuotientGroup.mk (unitaryKronHom D₁ D₂ (u₁, u₂)) *
        QuotientGroup.mk (unitaryKronHom D₁ D₂ (v₁, v₂))
      rw [← QuotientGroup.mk_mul, ← map_mul]; rfl⟩

/-- The tensor (Kronecker) product of two projective unitary representations of `SO(3)`. -/
def puTensorProduct {D₁ D₂ : ℕ} [NeZero D₁] [NeZero D₂]
    (ρ₁ : SO3 →* PU(D₁)) (ρ₂ : SO3 →* PU(D₂)) : SO3 →* PU(D₁ * D₂) :=
  (puKronHom D₁ D₂).comp (ρ₁.prod ρ₂)

/-- The tensor product of continuous projective unitary representations is continuous. -/
theorem continuous_puTensorProduct {D₁ D₂ : ℕ} [NeZero D₁] [NeZero D₂]
    {ρ₁ : SO3 →* PU(D₁)} (hρ₁ : Continuous ρ₁) {ρ₂ : SO3 →* PU(D₂)} (hρ₂ : Continuous ρ₂) :
    Continuous (puTensorProduct ρ₁ ρ₂) := by
  have hkron : Continuous (puKronHom D₁ D₂) := by
    rw [((QuotientGroup.isOpenQuotientMap_mk (N := Subgroup.center (UGroup(D₁)))).prodMap
      (QuotientGroup.isOpenQuotientMap_mk (N := Subgroup.center (UGroup(D₂))))).isQuotientMap
      |>.continuous_iff]
    exact QuotientGroup.continuous_mk.comp (continuous_unitaryKronHom D₁ D₂)
  exact hkron.comp (hρ₁.prodMk hρ₂)

/-- The `ℤ₂`-valued projective sign is multiplicative: `ε(ρ₁ ⊗ ρ₂) = ε(ρ₁) · ε(ρ₂)`. -/
theorem so3ProjectiveSign_puTensorProduct {D₁ D₂ : ℕ} [NeZero D₁] [NeZero D₂]
    (ρ₁ : SO3 →* PU(D₁)) (hρ₁ : Continuous ρ₁) (ρ₂ : SO3 →* PU(D₂)) (hρ₂ : Continuous ρ₂) :
    have : NeZero (D₁ * D₂) := ⟨mul_ne_zero (NeZero.ne D₁) (NeZero.ne D₂)⟩
    so3ProjectiveSign (puTensorProduct ρ₁ ρ₂) (continuous_puTensorProduct hρ₁ hρ₂) =
      so3ProjectiveSign ρ₁ hρ₁ * so3ProjectiveSign ρ₂ hρ₂ := by
  let F₁ := so3ProjectiveLift ρ₁ hρ₁; let F₂ := so3ProjectiveLift ρ₂ hρ₂
  let K := (unitaryKronHom D₁ D₂).comp (((suToU D₁).comp F₁).prod ((suToU D₂).comp F₂))
  let F₁₂ : SU(2) →* SU(D₁ * D₂) := ⟨⟨fun U => ⟨(K U).val, (K U).property, by
      have h1 : (F₁ U).val.det = 1 := (F₁ U).prop.2; have h2 : (F₂ U).val.det = 1 := (F₂ U).prop.2
      change (Matrix.reindex finProdFinEquiv finProdFinEquiv ((F₁ U).val ⊗ₖ (F₂ U).val)).det = 1
      rw [Matrix.det_reindex_self, Matrix.det_kronecker, h1, h2, one_pow, one_pow, mul_one]⟩,
    Subtype.ext (by change (K 1).val = 1; rw [map_one]; rfl)⟩,
    fun U V => Subtype.ext (by change (K (U * V)).val = (K U).val * (K V).val; rw [map_mul]; rfl)⟩
  have hF₁₂_eq := so3ProjectiveLift_unique (puTensorProduct ρ₁ ρ₂)
    (continuous_puTensorProduct hρ₁ hρ₂) (F := F₁₂)
    (Continuous.subtype_mk (continuous_subtypeVal.comp <| (continuous_unitaryKronHom D₁ D₂).comp <|
      ((continuous_suToU D₁).comp (continuous_so3ProjectiveLift ρ₁ hρ₁)).prodMk
        ((continuous_suToU D₂).comp (continuous_so3ProjectiveLift ρ₂ hρ₂))) _) fun U => by
      change (QuotientGroup.mk (K U) : PU(D₁ * D₂)) =
        puKronHom D₁ D₂ (ρ₁ (spinHalfCoverSO3 U), ρ₂ (spinHalfCoverSO3 U))
      rw [← suToPU_so3ProjectiveLift ρ₁ hρ₁ U, ← suToPU_so3ProjectiveLift ρ₂ hρ₂ U]; rfl
  refine so3ProjectiveSign_eq_of_lift_negOne _ _ _ ?_
  rw [← hF₁₂_eq]; change Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv
    ((F₁ negOneSU2).val ⊗ₖ (F₂ negOneSU2).val) = _
  rw [so3ProjectiveLift_negOneSU2 ρ₁ hρ₁, so3ProjectiveLift_negOneSU2 ρ₂ hρ₂, Matrix.smul_kronecker,
    Matrix.kronecker_smul, smul_smul, Matrix.one_kronecker_one, map_smul, map_one]; simp

/-! ### Restriction to the Klein four-subgroup `V₄ = ℤ₂ × ℤ₂ ⊂ SO(3)` -/

/-- The element of `SU(2)` above the rotation by `π` about the first axis. -/
def su2RotXPi : SU(2) := ⟨!![(0 : ℂ), -Complex.I; -Complex.I, 0],
  (Matrix.mem_unitaryGroup_iff').mpr (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]), by simp [Matrix.det_fin_two]⟩

/-- The element of `SU(2)` above the rotation by `π` about the third axis. -/
def su2RotZPi : SU(2) := ⟨!![-Complex.I, (0 : ℂ); 0, Complex.I],
  (Matrix.mem_unitaryGroup_iff').mpr (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]), by simp [Matrix.det_fin_two]⟩

private lemma su2RotXPi_mul_su2RotZPi_anticomm :
    su2RotXPi * su2RotZPi = negOneSU2 * (su2RotZPi * su2RotXPi) := Subtype.ext <| by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [su2RotXPi, su2RotZPi, negOneSU2, Matrix.mul_apply, Fin.sum_univ_two]

/-- The homomorphism from the Klein four-group given by two commuting elements whose squares are
`1`. -/
def homOfCommutingInvolutions {G : Type*} [Group G] (x y : G)
    (hx : x * x = 1) (hy : y * y = 1) (hxy : x * y = y * x) : V4 →* G :=
  ⟨⟨fun g => (if (Multiplicative.toAdd g).1 = 0 then 1 else x) *
      (if (Multiplicative.toAdd g).2 = 0 then 1 else y), by simp⟩, fun g h => by
    rcases Multiplicative.zmod2sq_cases g with rfl | rfl | rfl | rfl <;>
      rcases Multiplicative.zmod2sq_cases h with rfl | rfl | rfl | rfl <;>
      simp only [one_mul, mul_one, toAdd_one, toAdd_ofAdd, toAdd_mul, Prod.fst_zero, Prod.snd_zero,
        Prod.mk_add_mk, add_zero, zero_add, ZMod.zmod2_one_add_one, one_ne_zero, ↓reduceIte,
        hx, hy] <;>
      first | exact hxy | rw [← mul_assoc, hx, one_mul] | rw [hxy, ← mul_assoc, hy, one_mul]
            | rw [hxy, mul_assoc, hx, mul_one] | rw [mul_assoc, hy, mul_one]
            | rw [mul_assoc, ← mul_assoc y, ← hxy, mul_assoc, hy, mul_one, hx]⟩

/-- The Klein four-subgroup `V₄ = ℤ₂ × ℤ₂ ⊂ SO(3)` generated by `R_x(π)` and `R_z(π)`. -/
def v4SubgroupSO3 : V4 →* SO3 :=
  homOfCommutingInvolutions
    (spinHalfCoverSO3 su2RotXPi) (spinHalfCoverSO3 su2RotZPi)
    (by rw [← map_mul, show su2RotXPi * su2RotXPi = negOneSU2 from Subtype.ext <| Matrix.ext
      fun i j => by fin_cases i <;> fin_cases j <;> simp [su2RotXPi, negOneSU2],
      spinHalfCoverSO3_negOneSU2])
    (by rw [← map_mul, show su2RotZPi * su2RotZPi = negOneSU2 from Subtype.ext <| Matrix.ext
      fun i j => by fin_cases i <;> fin_cases j <;> simp [su2RotZPi, negOneSU2],
      spinHalfCoverSO3_negOneSU2])
    (by rw [← map_mul, su2RotXPi_mul_su2RotZPi_anticomm, map_mul, spinHalfCoverSO3_negOneSU2,
      one_mul, map_mul])

/-- `v4SubgroupSO3` is injective, embedding `V₄ = ℤ₂ × ℤ₂` as a subgroup of `SO(3)`. -/
theorem v4SubgroupSO3_injective : Function.Injective v4SubgroupSO3 := by
  rw [injective_iff_map_eq_one]
  intro g hg
  rcases Multiplicative.zmod2sq_cases g with rfl | rfl | rfl | rfl
  · rfl
  · exfalso
    have hk : su2RotXPi ∈ spinHalfCoverSO3.ker := by
      simpa [v4SubgroupSO3, homOfCommutingInvolutions] using hg
    rcases (mem_ker_spinHalfCoverSO3_iff _).mp hk with h | h <;>
      have := congrFun (congrFun (congrArg Subtype.val h) 0) 0 <;>
      simp [su2RotXPi, negOneSU2] at this
  · exfalso
    have hk : su2RotZPi ∈ spinHalfCoverSO3.ker := by
      simpa [v4SubgroupSO3, homOfCommutingInvolutions] using hg
    rcases (mem_ker_spinHalfCoverSO3_iff _).mp hk with h | h <;>
      have := congrFun (congrFun (congrArg Subtype.val h) 0) 0 <;>
      simp [su2RotZPi, negOneSU2, Complex.ext_iff] at this
  · exfalso
    have hk : su2RotXPi * su2RotZPi ∈ spinHalfCoverSO3.ker := by
      simpa [v4SubgroupSO3, homOfCommutingInvolutions, map_mul] using hg
    rcases (mem_ker_spinHalfCoverSO3_iff _).mp hk with h | h <;>
      have := congrFun (congrFun (congrArg Subtype.val h) 0) 0 <;>
      simp [su2RotXPi, su2RotZPi, negOneSU2, Matrix.mul_apply, Fin.sum_univ_two] at this

/-- For any continuous `ρ : SO(3) →* PU(D)` and unitary projective lift `π` of `ρ ∘ v4SubgroupSO3`,
the generator commutator phase equals `so3ProjectiveSign ρ hρ`. -/
theorem commPhase_v4_eq_so3ProjectiveSign {D : ℕ} [NeZero D] (ρ : SO3 →* PU(D)) (hρ : Continuous ρ)
    {ω : ScalarCocycle V4} (π : ProjectiveRepresentation (D := D) ω) (U : V4 → UGroup(D))
    (hU_eq : ∀ g, (U g : Matrix (Fin D) (Fin D) ℂ) = π.X g)
    (hU_lift : ∀ g, QuotientGroup.mk (U g) = ρ (v4SubgroupSO3 g)) :
    (ScalarCocycle.commPhase ω (Multiplicative.ofAdd (1, 0))
        (Multiplicative.ofAdd (0, 1)) : ℂ) = ((so3ProjectiveSign ρ hρ : ℤ) : ℂ) := by
  let g₁ : V4 := Multiplicative.ofAdd (1, 0); let g₂ : V4 := Multiplicative.ofAdd (0, 1)
  let F := so3ProjectiveLift ρ hρ
  have hl (A : SU(2)) (g : V4) (hg : v4SubgroupSO3 g = spinHalfCoverSO3 A) :
      ∃ c : Circle, (U g).val = (c : ℂ) • (F A).val := exists_circle_smul_of_quotient_eq
    (U := suToU D (F A)) (V := U g) (by rw [hU_lift g, hg]; exact suToPU_so3ProjectiveLift ρ hρ A)
  obtain ⟨c₁, hU₁⟩ := hl su2RotXPi g₁ (by simp [v4SubgroupSO3, homOfCommutingInvolutions, g₁])
  obtain ⟨c₂, hU₂⟩ := hl su2RotZPi g₂ (by simp [v4SubgroupSO3, homOfCommutingInvolutions, g₂])
  have hFmul : (F su2RotXPi).val * (F su2RotZPi).val =
      ((so3ProjectiveSign ρ hρ : ℤ) : ℂ) • ((F su2RotZPi).val * (F su2RotXPi).val) := by
    have h1 := congrArg Subtype.val (congrArg F su2RotXPi_mul_su2RotZPi_anticomm)
    simp only [map_mul, Submonoid.coe_mul] at h1
    rw [show (F negOneSU2).val = _ from so3ProjectiveLift_negOneSU2 ρ hρ] at h1
    simpa [Matrix.smul_mul] using h1
  have hcomm : (ScalarCocycle.commPhase ω g₁ g₂ : ℂ) • ((U g₂).val * (U g₁).val) =
      ((so3ProjectiveSign ρ hρ : ℤ) : ℂ) • ((U g₂).val * (U g₁).val) := calc
    _ = (U g₁).val * (U g₂).val := by
        rw [hU_eq g₁, hU_eq g₂, π.map_mul g₁ g₂, π.map_mul g₂ g₁, show g₁ * g₂ = g₂ * g₁ from rfl,
          smul_smul]; congr 1; simp [ScalarCocycle.commPhase]
    _ = _ := by
        rw [hU₁, hU₂]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hFmul]
        congr 1; ring
  exact ProjectiveRepresentation.smul_eq_smul_cancel (Nat.pos_of_ne_zero (NeZero.ne D))
    (by rw [hU_eq g₂, hU_eq g₁, ← Units.val_mul]; exact (π.X g₂ * π.X g₁).isUnit) hcomm

/-- A continuous `ρ : SO(3) →* PU(D)` has `ε(ρ) = -1` iff the `H²(V₄, ℂˣ)` class of any unitary
projective lift of `ρ ∘ v4SubgroupSO3` is nonzero. -/
theorem so3ProjectiveSign_eq_neg_one_iff_v4_H2_ne_zero {D : ℕ} [NeZero D] (ρ : SO3 →* PU(D))
    (hρ : Continuous ρ) {ω : ScalarCocycle V4} (π : ProjectiveRepresentation (D := D) ω)
    (U : V4 → UGroup(D)) (hU_eq : ∀ g, (U g : Matrix (Fin D) (Fin D) ℂ) = π.X g)
    (hU_lift : ∀ g, QuotientGroup.mk (U g) = ρ (v4SubgroupSO3 g)) :
    let hω := ScalarCocycle.isMulCocycle₂_of_projRep π (Nat.pos_of_ne_zero (NeZero.ne D))
    groupCohomology.H2π (Rep.ofMulDistribMulAction V4 ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₂ hω) ≠ 0 ↔ so3ProjectiveSign ρ hρ = -1 := by
  intro hω; refine ⟨fun hne => (Int.units_eq_one_or (so3ProjectiveSign ρ hρ)).resolve_left fun h1 =>
    hne <| (ScalarCohomology.H2π_eq_zero_iff_isMulCoboundary₂ hω).mpr ?_, fun hneg =>
    ScalarCocycle.H2π_ne_zero_of_commPhase_ne_one hω
      (g := Multiplicative.ofAdd (1, 0)) (h := Multiplicative.ofAdd (0, 1)) rfl fun h1 => by
      have hv := commPhase_v4_eq_so3ProjectiveSign ρ hρ π U hU_eq hU_lift
      rw [h1, hneg] at hv; norm_num at hv⟩
  obtain ⟨τ, _, hτ_lift⟩ :=
    (so3ProjectiveSign_eq_one_iff_exists_continuous_unitary_lift ρ hρ).mp h1
  choose c hc using fun g =>
    exists_circle_smul_of_quotient_eq ((hτ_lift (v4SubgroupSO3 g)).trans (hU_lift g).symm)
  simpa using (ScalarCohomology.isMulCoboundary₂_div_iff (ω₁ := ω) (ω₂ := 1)).mpr
    ⟨fun g => Circle.toUnits (c g), fun g h => Units.ext <| by
      have hmul := π.map_mul g h
      rw [← hU_eq g, ← hU_eq h, ← hU_eq (g * h), hc g, hc h, hc (g * h), Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, map_mul, map_mul, Matrix.UnitaryGroup.mul_val,
        smul_smul] at hmul
      have hsc := ProjectiveRepresentation.smul_eq_smul_cancel (Nat.pos_of_ne_zero (NeZero.ne D))
        (Unitary.toUnits (τ (v4SubgroupSO3 g) * τ (v4SubgroupSO3 h))).isUnit hmul
      simpa using (show (ω (g, h) : ℂ) = (c g : ℂ) * (c h : ℂ) * (c (g * h) : ℂ)⁻¹ by
        rw [eq_mul_inv_iff_mul_eq₀ (Circle.coe_ne_zero _)]; linear_combination -hsc)⟩

end SpinCover

end
