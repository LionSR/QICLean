/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Convexity.OperatorConvexJensen
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import QICLean.Algebra.Matrix.InvariantBlocks
import QICLean.Channel.KrausMap.ConditionNumberInterpolation
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Analysis.FunctionalCalculus.TraceCFC

/-!
# General operator monotonicity and positive-map Jensen inequalities

This module formalizes Wolf's *Quantum Channels & Operations*, Theorem 5.13 and Corollary 5.3(1)
(Section 5.4, Equations (5.34)--(5.37)) on the true half-line domain `[0, ∞)`, together with the
anti-monotone dual and negative half-line counterpart. The one-dimensional counterexamples
refuting the printed bounded-interval and negative half-line domains live in
`QICLean.Channel.Convexity.OperatorConvexCounterexamples`.

The inequalities rest on one estimate, `Wᴴ f(D) W ≤ f((1 + t) Wᴴ D W)` for an isometry `W`,
`D ≥ 0` and every `t > 0`. The factor `1 + t` keeps the kernel of `Wᴴ D W`, so the limit `t → 0`
needs the continuity of `f` only on `(0, ∞)`.

## Main results

* `Matrix.IsOperatorMonotoneOn.isometry_jensen` and
  `Matrix.IsOperatorMonotoneOn.jensen_subunital_smul`: the estimate above, and its form for a
  positive subunital map.
* `Matrix.IsOperatorMonotoneOn.jensen_contraction_add_eps`: Wolf Equation (5.36), with the
  corrected defect factor `1 - Xᴴ * X` and no continuity assumption on `f`.
* `Matrix.IsOperatorMonotoneOn.concaveOn_Ioi` and `Matrix.IsOperatorMonotoneOn.continuousOn_Ioi`:
  every operator-monotone function on `[0, ∞)` is automatically concave and continuous on
  `(0, ∞)`.
* `Matrix.IsOperatorMonotoneOn.jensen_subunital`: Wolf Theorem 5.13 on `[0, ∞)` with `f 0 ≥ 0`
  and no extra continuity assumption.
* `Matrix.IsOperatorAntitoneOn.jensen_subunital` and
  `Matrix.IsOperatorMonotoneOn.jensen_subunital_Iic`: anti-monotone dual on `[0, ∞)` and
  symmetric negative half-line counterpart on `(-∞, 0]`.
* `Matrix.IsOperatorMonotoneOn.jensen_sum_subunital`,
  `Matrix.IsOperatorAntitoneOn.jensen_sum_subunital`,
  `Matrix.IsOperatorMonotoneOn.jensen_sum_subunital_Iic`: Wolf Corollary 5.3(1) (Equation (5.37))
  on `[0, ∞)`, its anti-monotone dual, and its negative half-line counterpart.

**Corrected (false-source, half-line domain):** Wolf Theorem 5.13 is printed for `I = [0, a]` and
Corollary 5.3(1) for an arbitrary interval `I ∋ 0`. Both fail on every bounded `[0, a]` (`a > 0`),
and Corollary 5.3(1) also fails on `(-∞, 0]`. Both are proved here on `[0, ∞)`; the corollary
on every interval unbounded above is
`Matrix.IsOperatorMonotoneOn.jensen_sum_subunital_of_isUpperSet`
in `QICLean.Channel.Convexity.OperatorMonotoneDual`. See
`docs/paper-gaps/wolf_ch5_thm513_and_perspective_domain.tex`.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
open Filter

noncomputable section

namespace Matrix

/-! ### Local order and spectral lemmas -/

private lemma spectrum_subset_Ici_zero_iff_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    spectrum ℝ A ⊆ Set.Ici (0 : ℝ) ↔ A.PosSemidef := by
  constructor
  · intro hsp
    rw [hA.posSemidef_iff_eigenvalues_nonneg]
    exact fun i ↦ hsp (hA.eigenvalues_mem_spectrum_real i)
  · intro hpsd x hx
    exact spectrum_nonneg_of_nonneg hpsd.nonneg hx

private lemma spectrum_subset_Iic_zero_iff_neg_posSemidef {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    spectrum ℝ A ⊆ Set.Iic (0 : ℝ) ↔ (-A).PosSemidef := by
  have hneg : spectrum ℝ (-A) = Neg.neg '' spectrum ℝ A := by
    ext x
    simp only [Set.mem_image, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    constructor
    · intro hx
      refine ⟨-x, ?_, neg_neg x⟩
      have hEq : (-x) • (1 : Matrix n n ℂ) - A = -(x • 1 - (-A)) := by simp [neg_smul]; abel
      rwa [hEq, IsUnit.neg_iff]
    · rintro ⟨y, hy, rfl⟩
      have hEq : (-y) • (1 : Matrix n n ℂ) - (-A) = -(y • 1 - A) := by simp [neg_smul]; abel
      rwa [hEq, IsUnit.neg_iff]
  rw [← spectrum_subset_Ici_zero_iff_posSemidef hA.neg, hneg]
  constructor
  · rintro h _ ⟨y, hy, rfl⟩
    exact neg_nonneg.mpr (show y ≤ 0 from h hy)
  · intro h y hy
    exact neg_nonneg.mp (show 0 ≤ -y from h (Set.mem_image_of_mem Neg.neg hy))

/-- If `Xᴴ * X ≤ 1` in the Loewner order, then `X * Xᴴ ≤ 1`. -/
lemma contraction_mul_conjTranspose_le_one {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (hX : Xᴴ * X ≤ 1) : X * Xᴴ ≤ 1 := by
  change X * star X ≤ 1
  have h' : star X * X ≤ 1 := by simpa [Matrix.star_eq_conjTranspose] using hX
  have h_norm_sq : ‖X‖₊ * ‖X‖₊ ≤ 1 := by
    simpa only [mul_self_le_one_iff, CStarRing.nnNorm_star_mul_self] using
      (CStarAlgebra.nnNorm_le_one_iff_of_nonneg _ (star_mul_self_nonneg X)).2 h'
  have h_norm_mul_star : ‖X * star X‖₊ ≤ 1 := by
    rw [show X * star X = star (star X) * star X from by rw [star_star],
      CStarRing.nnNorm_star_mul_self]
    simpa only [nnNorm_star, mul_self_le_one_iff] using h_norm_sq
  exact (CStarAlgebra.nnNorm_le_one_iff_of_nonneg _ (mul_star_self_nonneg X)).1 h_norm_mul_star

private lemma le_of_algebraMap_le {x y : ℝ}
    (h : algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) x ≤ algebraMap ℝ _ y) : x ≤ y := by
  have h0 := (Matrix.le_iff.mp h).diag_nonneg (i := 0)
  simpa [Matrix.algebraMap_matrix_apply] using h0

/-- Every operator-monotone function on `I` is scalar monotone on `I`. -/
theorem IsOperatorMonotoneOn.monotoneOn {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn I f) : MonotoneOn f I := by
  intro x hx y hy hxy
  have hsp {z : ℝ} (hz : z ∈ I) : spectrum ℝ (algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) z) ⊆ I := by
    rwa [spectrum.scalar_eq, Set.singleton_subset_iff]
  have hH (z : ℝ) : (algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) z).IsHermitian :=
    (IsSelfAdjoint.all z).algebraMap _
  have h := hf 1 _ _ (hH x) (hH y) (hsp hx) (hsp hy)
    (algebraMap_mono _ hxy)
  rw [cfc_algebraMap, cfc_algebraMap] at h
  exact le_of_algebraMap_le h

/-- Composition of the real continuous functional calculus with negation on a Hermitian matrix. -/
theorem cfc_comp_neg_eq {n : Type*} [Fintype n] [DecidableEq n]
    {Z : Matrix n n ℂ} (hZ : Z.IsHermitian) (f : ℝ → ℝ) :
    cfc (fun x : ℝ ↦ f (-x)) Z = cfc f (-Z) := by
  have hcomp := cfc_comp' f (fun x : ℝ ↦ -x) Z
    ((Z.finite_real_spectrum.image _).continuousOn f)
    (Z.finite_real_spectrum.continuousOn _) hZ.isSelfAdjoint
  have hneg : cfc (fun x : ℝ ↦ -x) Z = -Z := by
    rw [cfc_neg (fun x : ℝ ↦ x) Z, show (fun x : ℝ ↦ x) = id from rfl,
      cfc_id ℝ Z hZ.isSelfAdjoint]
  rw [hneg] at hcomp
  exact hcomp

/-! ### Wolf Theorem 5.13 on `[0, ∞)` -/

/-- **Compression by an isometry.** For `f` operator monotone on `[0, ∞)`, an isometry `W`,
`D ≥ 0` and `t > 0`, `Wᴴ f(D) W ≤ f((1 + t) Wᴴ D W)`. With `P = W Wᴴ` and `Q = 1 - P` one has
`D ≤ (1 + t) P D P + (1 + t⁻¹) ‖D‖ Q`, and the right side acts on the range of `W` as
`(1 + t) Wᴴ D W`. -/
theorem IsOperatorMonotoneOn.isometry_jensen {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) f)
    {k n : Type*} [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]
    {W : Matrix k n ℂ} (hW : Wᴴ * W = 1) {D : Matrix k k ℂ} (hD : D.PosSemidef)
    {t : ℝ} (ht : 0 < t) :
    Wᴴ * cfc f D * W ≤ cfc f ((1 + t) • (Wᴴ * D * W)) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix k k ℂ, Q = 1 - W * Wᴴ := ⟨_, rfl⟩
  have hQh : Qᴴ = Q := by rw [hQ]; exact isHermitian_one.sub (isHermitian_mul_conjTranspose_self W)
  have hQW : Q * W = 0 := by
    rw [hQ, Matrix.sub_mul, Matrix.mul_assoc, hW, Matrix.mul_one, Matrix.one_mul, sub_self]
  have hQQ : Q * Q = Q := by
    nth_rw 2 [hQ]
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hQW, Matrix.zero_mul, Matrix.mul_one, sub_zero]
  set s : ℝ := 1 + t⁻¹
  have hs : 0 ≤ s := by positivity
  set C : Matrix k k ℂ := (1 + t) • ((1 - Q) * D * (1 - Q)) + (s * ‖D‖) • Q
  have hCpsd : C.PosSemidef := by
    have h1 := hD.mul_mul_conjTranspose_same (1 - Q)
    have h2 := posSemidef_conjTranspose_mul_self Q
    rw [conjTranspose_sub, conjTranspose_one, hQh] at h1
    rw [hQh, hQQ] at h2
    exact (h1.smul (by positivity)).add (h2.smul (by positivity))
  have hDC : D ≤ C := by
    have h1 := (hD.mul_mul_conjTranspose_same (1 - s • Q)).smul ht.le
    have h2 := ((Matrix.le_iff.mp hD.isHermitian.le_norm_smul_one).mul_mul_conjTranspose_same
      Q).smul hs
    rw [Matrix.le_iff]
    convert h1.add h2 using 1
    simp only [C, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hQh, star_trivial,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, hQQ, s]
    match_scalars <;> field_simp <;> ring
  have hCW : C * W = W * ((1 + t) • (Wᴴ * D * W)) := by
    have h1 : (1 - Q) * W = W := by rw [Matrix.sub_mul, hQW, Matrix.one_mul, sub_zero]
    have h2 : 1 - Q = W * Wᴴ := by rw [hQ, sub_sub_cancel]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hQW, smul_zero, add_zero,
      Matrix.mul_assoc _ (1 - Q), h1, h2]
    simp only [Matrix.mul_smul, Matrix.mul_assoc]
  have hX : ((1 + t) • (Wᴴ * D * W)).IsHermitian :=
    (isHermitian_conjTranspose_mul_mul W hD.isHermitian).smul (.all _)
  rw [← conjTranspose_mul_cfc_mul_of_intertwine hW hCpsd.isHermitian hX hCW f, Matrix.le_iff,
    ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (Matrix.le_iff.mp (hf.apply hD.isHermitian hCpsd.isHermitian
    ((spectrum_subset_Ici_zero_iff_posSemidef hD.isHermitian).mpr hD)
    ((spectrum_subset_Ici_zero_iff_posSemidef hCpsd.isHermitian).mpr hCpsd)
    hDC)).conjTranspose_mul_mul_same W

/-- For `f` operator monotone on `[0, ∞)`, a positive subunital map `T`, `A ≥ 0` and `t > 0`,
`T(f(A)) + f(0) (1 - T(1)) ≤ f((1 + t) T(A))`. No continuity of `f` is assumed. -/
theorem IsOperatorMonotoneOn.jensen_subunital_smul {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) f)
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hT : IsPositiveMap T) (hSub : T 1 ≤ 1)
    {A : Matrix m m ℂ} (hA : A.PosSemidef) {t : ℝ} (ht : 0 < t) :
    T (cfc f A) + f 0 • (1 - T 1) ≤ cfc f ((1 + t) • T A) := by
  obtain ⟨W, d, hW, hd, hTA, hTcfc⟩ := exists_subunital_spectral_dilation hT hSub hA.isHermitian
  rw [← hTA, ← hTcfc f]
  exact hf.isometry_jensen hW (PosSemidef.diagonal fun k ↦ Complex.zero_le_real.mpr
    ((hd k).elim (fun h ↦ spectrum_nonneg_of_nonneg hA.nonneg h) Eq.ge)) ht

/-- **Wolf Equation (5.36):**
for any operator-monotone `f` on `[0, ∞)`, square contraction `X` (`Xᴴ * X ≤ 1`), `A ≥ 0`,
and `ε > 0`, `Xᴴ * cfc f A * X + f 0 • (1 - Xᴴ * X) ≤ cfc f (Xᴴ * A * X + ε • 1)`.
No continuity assumption on `f` is needed. -/
theorem IsOperatorMonotoneOn.jensen_contraction_add_eps {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) f)
    {n : Type*} [Fintype n] [DecidableEq n]
    {X A : Matrix n n ℂ} (hX : Xᴴ * X ≤ 1) (hA : A.PosSemidef)
    {ε : ℝ} (hε : 0 < ε) :
    Xᴴ * cfc f A * X + f 0 • (1 - Xᴴ * X) ≤ cfc f (Xᴴ * A * X + ε • 1) := by
  let T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := LinearMap.mulRight ℂ X ∘ₗ LinearMap.mulLeft ℂ Xᴴ
  set B := Xᴴ * A * X
  have hB : B.PosSemidef := hA.conjTranspose_mul_mul_same X
  have ht : 0 < ε / (‖B‖ + 1) := by positivity
  have h := hf.jensen_subunital_smul (T := T) (fun M hM ↦ hM.conjTranspose_mul_mul_same X)
    (by simpa [T] using hX) hA ht
  have hle : (1 + ε / (‖B‖ + 1)) • B ≤ B + ε • 1 := by
    rw [add_smul, one_smul]
    refine add_le_add_right ((smul_le_smul_of_nonneg_left hB.isHermitian.le_norm_smul_one
      ht.le).trans ?_) B
    rw [smul_smul]
    refine smul_le_smul_of_nonneg_right ?_ zero_le_one
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have h1 : ((1 + ε / (‖B‖ + 1)) • B).PosSemidef := hB.smul (by positivity)
  have h2 : (B + ε • 1).PosSemidef := hB.add (PosSemidef.one.smul hε.le)
  refine (by simpa [T] using h : _ ≤ cfc f ((1 + ε / (‖B‖ + 1)) • B)).trans
    (hf.apply h1.isHermitian h2.isHermitian
      ((spectrum_subset_Ici_zero_iff_posSemidef h1.isHermitian).mpr h1)
      ((spectrum_subset_Ici_zero_iff_posSemidef h2.isHermitian).mpr h2) hle)

/-- Every operator-monotone function `f` on `[0, ∞)` is automatically concave on `(0, ∞)`. -/
theorem IsOperatorMonotoneOn.concaveOn_Ioi {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) f) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) f := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_Ioi, smul_eq_mul] at hx hy ⊢
  -- the value at `(1 - s) (a x + b y) + s 0`, enlarged by the factor `(1 - s)⁻¹`
  have key (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
      (1 - s) * (a * f x + b * f y) + s * f 0 ≤ f (a * x + b * y) := by
    obtain ⟨hs0, hs1⟩ := hs
    have hs2 : 0 < 1 - s := sub_pos.mpr hs1
    let T : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 1) (Fin 1) ℂ :=
      { toFun := fun X ↦ ((1 - s) * a) • X.submatrix (fun _ ↦ 0) (fun _ ↦ 0) +
          ((1 - s) * b) • X.submatrix (fun _ ↦ 1) (fun _ ↦ 1)
        map_add' := fun X Y ↦ by simp only [submatrix_add, Pi.add_apply, smul_add]; abel
        map_smul' := fun c X ↦ by
          simp only [submatrix_smul, Pi.smul_apply, RingHom.id_apply, smul_add, smul_comm c] }
    have hT : IsPositiveMap T := fun X hX ↦
      ((hX.submatrix _).smul (by positivity)).add ((hX.submatrix _).smul (by positivity))
    have hTd (u v : ℝ) : T (diagonal fun i ↦ ((![u, v] i : ℝ) : ℂ)) =
        algebraMap ℝ _ ((1 - s) * (a * u + b * v)) := by
      ext i j
      rw [Subsingleton.elim i j]
      change ((1 - s) * a) • (diagonal fun i ↦ ((![u, v] i : ℝ) : ℂ)) 0 0 +
        ((1 - s) * b) • (diagonal fun i ↦ ((![u, v] i : ℝ) : ℂ)) 1 1 = _
      simp only [diagonal_apply_eq, Matrix.algebraMap_matrix_apply, ite_true, Complex.real_smul,
        cons_val_zero, cons_val_one, Complex.coe_algebraMap]
      push_cast
      ring
    have hT1 : T 1 = algebraMap ℝ _ (1 - s) := by
      have h := hTd 1 1
      rwa [mul_one, mul_one, hab, mul_one,
        show (diagonal fun i ↦ ((![1, 1] i : ℝ) : ℂ)) = (1 : Matrix (Fin 2) (Fin 2) ℂ) by
          ext i j; fin_cases i <;> fin_cases j <;> simp] at h
    have h := hf.jensen_subunital_smul hT (A := diagonal fun i ↦ ((![x, y] i : ℝ) : ℂ))
      (by
        rw [hT1, ← map_one (algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ))]
        exact algebraMap_mono _ (by linarith))
      (PosSemidef.diagonal fun i ↦
        Complex.zero_le_real.mpr (by fin_cases i <;> simp [hx.le, hy.le]))
      (div_pos hs0 hs2)
    rw [cfc_diagonal _ f ((Set.finite_range _).continuousOn f),
      show (fun i ↦ ((f (![x, y] i) : ℝ) : ℂ)) = fun i ↦ ((![f x, f y] i : ℝ) : ℂ) by
        ext i; fin_cases i <;> rfl,
      hTd, hTd, hT1, ← map_one (algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ)), ← map_sub,
      Algebra.smul_def, ← map_mul, ← map_add, Algebra.smul_def, ← map_mul, cfc_algebraMap] at h
    have h' := le_of_algebraMap_le h
    rwa [show (1 + s / (1 - s)) * ((1 - s) * (a * x + b * y)) = a * x + b * y by
      field_simp; ring, sub_sub_cancel, mul_comm (f 0)] at h'
  have hlim : Tendsto (fun s : ℝ ↦ (1 - s) * (a * f x + b * f y) + s * f 0) (𝓝[>] 0)
      (𝓝 (a * f x + b * f y)) := by
    have h : Continuous fun s : ℝ ↦ (1 - s) * (a * f x + b * f y) + s * f 0 := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) key)

/-- Every operator-monotone function `f` on `[0, ∞)` is automatically continuous on `(0, ∞)`. -/
theorem IsOperatorMonotoneOn.continuousOn_Ioi {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) f) :
    ContinuousOn f (Set.Ioi (0 : ℝ)) := by
  simpa only [interior_Ioi] using hf.concaveOn_Ioi.continuousOn_interior

/-- Pointwise convergence on `I` implies convergence of `cfc` on every Hermitian matrix with
spectrum in `I`. -/
theorem tendsto_cfc_of_tendsto_on {n : Type*} [Fintype n] [DecidableEq n] {α : Type*}
    {l : Filter α} {I : Set ℝ} {f : α → ℝ → ℝ} {g : ℝ → ℝ}
    (hlim : ∀ x ∈ I, Tendsto (fun a ↦ f a x) l (𝓝 (g x)))
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (hspec : spectrum ℝ A ⊆ I) :
    Tendsto (fun a ↦ cfc (f a) A) l (𝓝 (cfc g A)) := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  have hrew : ∀ φ : ℝ → ℝ, cfc φ A = U * diagonal (fun i ↦ (φ (hA.eigenvalues i) : ℂ)) * star U :=
    fun φ ↦ by rw [hA.cfc_eq, hA.cfc_form]
  simp_rw [hrew]
  let Φ : (n → ℂ) →L[ℂ] Matrix n n ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun d ↦ U * diagonal d * star U
        map_add' := fun d₁ d₂ ↦ by
          have hd : diagonal (d₁ + d₂) = diagonal d₁ + diagonal d₂ := by
            ext i j; by_cases h : i = j <;> simp [h]
          rw [hd, Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r d ↦ by simp [diagonal_smul] }
  have hvec : Tendsto (fun a ↦ fun i : n ↦ (f a (hA.eigenvalues i) : ℂ)) l
      (𝓝 (fun i : n ↦ (g (hA.eigenvalues i) : ℂ))) :=
    tendsto_pi_nhds.mpr fun i ↦
      (Complex.continuous_ofReal.tendsto _).comp
        (hlim _ (hspec (hA.eigenvalues_mem_spectrum_real i)))
  exact (Φ.continuous.tendsto _).comp hvec

/-- Continuity of `cfc h (Z + (k + 1)⁻¹ • 1) → cfc h Z` for `h` continuous on `[0, ∞)` and
positive semidefinite `Z`. -/
theorem tendsto_cfc_add_inv_nat {n : Type*} [Fintype n] [DecidableEq n]
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Ici (0 : ℝ)))
    {Z : Matrix n n ℂ} (hZ : Z.PosSemidef) :
    Tendsto (fun k : ℕ ↦ cfc h (Z + ((1 / ((k : ℝ) + 1)) • (1 : Matrix n n ℂ))))
      atTop (𝓝 (cfc h Z)) := by
  have hshift (k : ℕ) : cfc h (Z + ((1 / ((k : ℝ) + 1)) • (1 : Matrix n n ℂ))) =
      cfc (fun x ↦ h (x + 1 / ((k : ℝ) + 1))) Z := by
    have hadd : cfc (fun x : ℝ ↦ x + 1 / ((k : ℝ) + 1)) Z = Z + (1 / ((k : ℝ) + 1)) • 1 := by
      rw [← Algebra.algebraMap_eq_smul_one]
      refine (cfc_add_const _ (fun x ↦ x) Z (by fun_prop) hZ.isHermitian).trans ?_
      exact congrArg (· + _) (cfc_id' ℝ Z hZ.isHermitian)
    rw [← hadd]
    exact (cfc_comp' h _ Z ((Z.finite_real_spectrum.image _).continuousOn h) (by fun_prop)
      hZ.isHermitian).symm
  simp_rw [hshift]
  refine tendsto_cfc_of_tendsto_on (I := Set.Ici 0) (fun x hx ↦ (hh x hx).tendsto.comp ?_)
    hZ.isHermitian ((spectrum_subset_Ici_zero_iff_posSemidef hZ.isHermitian).mpr hZ)
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (.of_forall fun k ↦ add_nonneg hx (by positivity))
  simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- **Wolf Theorem 5.13 (corrected domain `[0, ∞)`, Equation (5.34)).**
For any operator-monotone function `f` on `[0, ∞)` with `f 0 ≥ 0` (without any extra continuity
assumption), any positive subunital map `T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ`, and any
positive semidefinite `A`, `T (cfc f A) ≤ cfc f (T A)`. -/
theorem IsOperatorMonotoneOn.jensen_subunital {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) f) (hf0 : 0 ≤ f 0)
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hT : IsPositiveMap T) (hSub : T 1 ≤ 1)
    {A : Matrix m m ℂ} (hA : A.PosSemidef) :
    T (cfc f A) ≤ cfc f (T A) := by
  have hTA := hT A hA
  have hle (k : ℕ) : T (cfc f A) ≤ cfc (fun x ↦ f ((1 + 1 / ((k : ℝ) + 1)) * x)) (T A) := by
    refine ((le_add_of_nonneg_right (smul_nonneg hf0 (sub_nonneg.mpr hSub))).trans
      (hf.jensen_subunital_smul hT hSub hA (t := 1 / ((k : ℝ) + 1)) (by positivity))).trans_eq ?_
    exact (cfc_comp_const_mul (1 + 1 / ((k : ℝ) + 1)) f (T A)
      ((Matrix.finite_real_spectrum.image _).continuousOn f) hTA.isHermitian).symm
  refine ge_of_tendsto (tendsto_cfc_of_tendsto_on (l := atTop) (I := Set.Ici 0) (fun x hx ↦ ?_)
    hTA.isHermitian ((spectrum_subset_Ici_zero_iff_posSemidef hTA.isHermitian).mpr hTA))
    (.of_forall hle)
  rcases (show (0 : ℝ) ≤ x from hx).eq_or_lt with rfl | hx
  · simp
  · refine (hf.continuousOn_Ioi.continuousAt (Ioi_mem_nhds hx)).tendsto.comp ?_
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1).mul_const x

/-- Dual of Wolf Theorem 5.13 for operator anti-monotone `f` on `[0, ∞)` with `f 0 ≤ 0`:
`cfc f (T A) ≤ T (cfc f A)` for every positive subunital `T` and `A ≥ 0`. -/
theorem IsOperatorAntitoneOn.jensen_subunital {f : ℝ → ℝ}
    (hf : IsOperatorAntitoneOn (Set.Ici (0 : ℝ)) f) (hf0 : f 0 ≤ 0)
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hT : IsPositiveMap T) (hSub : T 1 ≤ 1)
    {A : Matrix m m ℂ} (hA : A.PosSemidef) :
    cfc f (T A) ≤ T (cfc f A) := by
  have h := ((isOperatorAntitoneOn_iff_neg _ _).mp hf).jensen_subunital
    (neg_nonneg.mpr hf0) hT hSub hA
  rw [cfc_neg, cfc_neg, map_neg] at h
  exact le_of_neg_le_neg h

/-- Symmetric counterpart of Wolf Theorem 5.13 on the negative half-line `(-∞, 0]`:
if `f` is operator monotone on `(-∞, 0]` with `f 0 ≤ 0`, then `cfc f (T A) ≤ T (cfc f A)`
for every positive subunital `T` and negative semidefinite `A` (`(-A).PosSemidef`). -/
theorem IsOperatorMonotoneOn.jensen_subunital_Iic {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn (Set.Iic (0 : ℝ)) f) (hf0 : f 0 ≤ 0)
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hT : IsPositiveMap T) (hSub : T 1 ≤ 1)
    {A : Matrix m m ℂ} (hA : (-A).PosSemidef) :
    cfc f (T A) ≤ T (cfc f A) := by
  let g : ℝ → ℝ := fun x ↦ -f (-x)
  have hg : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) g := by
    intro d X Y hX hY hspX hspY hXY
    have hspX' : spectrum ℝ (-X) ⊆ Set.Iic 0 :=
      (spectrum_subset_Iic_zero_iff_neg_posSemidef hX.neg).mpr (by
        simpa [neg_neg] using (spectrum_subset_Ici_zero_iff_posSemidef hX).mp hspX)
    have hspY' : spectrum ℝ (-Y) ⊆ Set.Iic 0 :=
      (spectrum_subset_Iic_zero_iff_neg_posSemidef hY.neg).mpr (by
        simpa [neg_neg] using (spectrum_subset_Ici_zero_iff_posSemidef hY).mp hspY)
    have hstep := hf d (-Y) (-X) hY.neg hX.neg hspY' hspX' (neg_le_neg hXY)
    have hcfc_eq (Z : Matrix (Fin d) (Fin d) ℂ) (hZ : Z.IsHermitian) : cfc g Z = -cfc f (-Z) := by
      rw [← cfc_comp_neg_eq hZ f]
      exact cfc_neg (fun x ↦ f (-x)) Z
    rw [hcfc_eq X hX, hcfc_eq Y hY]
    exact neg_le_neg hstep
  have hg0 : 0 ≤ g 0 := by simp [g, hf0]
  have h := hg.jensen_subunital hg0 hT hSub hA
  have hcfc_A : cfc g (-A) = -cfc f A := by
    have h1 := cfc_comp_neg_eq hA.isHermitian f
    rw [neg_neg] at h1
    rw [← h1]
    exact cfc_neg (fun x ↦ f (-x)) (-A)
  have hcfc_TA : cfc g (T (-A)) = -cfc f (T A) := by
    have hTAneg : (-T A).IsHermitian := by simpa [map_neg] using (hT _ hA).isHermitian
    rw [map_neg]
    have h1 := cfc_comp_neg_eq hTAneg f
    rw [neg_neg] at h1
    rw [← h1]
    exact cfc_neg (fun x ↦ f (-x)) (-T A)
  rw [hcfc_A, hcfc_TA, map_neg] at h
  exact le_of_neg_le_neg h

/-! ### Wolf Corollary 5.3(1) (finite-family monotone Jensen) -/

/-- **Wolf Corollary 5.3(1) (corrected domain `[0, ∞)`, Equation (5.37)).**
For operator-monotone `f` on `[0, ∞)` with `f 0 ≥ 0`, positive `T_i` with `∑ i, T i 1 ≤ 1`,
and `A_i ≥ 0`, `∑ i, T i (cfc f (A i)) ≤ cfc f (∑ i, T i (A i))`. -/
theorem IsOperatorMonotoneOn.jensen_sum_subunital {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) f) (hf0 : 0 ≤ f 0)
    {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {T : ι → Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hT : ∀ i, IsPositiveMap (T i)) (hSub : ∑ i, T i 1 ≤ 1)
    {A : ι → Matrix m m ℂ} (hA : ∀ i, (A i).PosSemidef) :
    ∑ i, T i (cfc f (A i)) ≤ cfc f (∑ i, T i (A i)) := by
  classical
  have h := hf.jensen_subunital hf0 (sumBlockMap_isPositive hT)
    (by rwa [sumBlockMap_one]) ((posSemidef_blockDiagonal_iff A).mpr hA)
  rwa [cfc_blockDiagonal (fun i ↦ (hA i).isHermitian) f,
    sumBlockMap_blockDiagonal, sumBlockMap_blockDiagonal] at h

/-- Dual of Wolf Corollary 5.3(1) for operator anti-monotone `f` on `[0, ∞)` with `f 0 ≤ 0`:
`cfc f (∑ i, T i (A i)) ≤ ∑ i, T i (cfc f (A i))`. -/
theorem IsOperatorAntitoneOn.jensen_sum_subunital {f : ℝ → ℝ}
    (hf : IsOperatorAntitoneOn (Set.Ici (0 : ℝ)) f) (hf0 : f 0 ≤ 0)
    {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {T : ι → Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hT : ∀ i, IsPositiveMap (T i)) (hSub : ∑ i, T i 1 ≤ 1)
    {A : ι → Matrix m m ℂ} (hA : ∀ i, (A i).PosSemidef) :
    cfc f (∑ i, T i (A i)) ≤ ∑ i, T i (cfc f (A i)) := by
  classical
  have h := hf.jensen_subunital hf0 (sumBlockMap_isPositive hT)
    (by rwa [sumBlockMap_one]) ((posSemidef_blockDiagonal_iff A).mpr hA)
  rwa [cfc_blockDiagonal (fun i ↦ (hA i).isHermitian) f,
    sumBlockMap_blockDiagonal, sumBlockMap_blockDiagonal] at h

/-- Companion of Wolf Corollary 5.3(1) on `(-∞, 0]` for operator-monotone `f` with `f 0 ≤ 0`:
`cfc f (∑ i, T i (A i)) ≤ ∑ i, T i (cfc f (A i))` whenever `-A i ≥ 0` for all `i`. -/
theorem IsOperatorMonotoneOn.jensen_sum_subunital_Iic {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn (Set.Iic (0 : ℝ)) f) (hf0 : f 0 ≤ 0)
    {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {T : ι → Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hT : ∀ i, IsPositiveMap (T i)) (hSub : ∑ i, T i 1 ≤ 1)
    {A : ι → Matrix m m ℂ} (hA : ∀ i, (-A i).PosSemidef) :
    cfc f (∑ i, T i (A i)) ≤ ∑ i, T i (cfc f (A i)) := by
  classical
  have hneg : (-Matrix.blockDiagonal A).PosSemidef := by
    rw [← Matrix.blockDiagonal_neg]
    exact (posSemidef_blockDiagonal_iff (fun i ↦ -A i)).mpr hA
  have h := hf.jensen_subunital_Iic hf0 (sumBlockMap_isPositive hT)
    (by rwa [sumBlockMap_one]) hneg
  rwa [cfc_blockDiagonal (fun i ↦ by simpa using (hA i).isHermitian.neg) f,
    sumBlockMap_blockDiagonal, sumBlockMap_blockDiagonal] at h

end Matrix
