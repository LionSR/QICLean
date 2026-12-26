/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Convexity.DividedDifference
public import QICLean.Channel.Convexity.OperatorConvexJensen
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass
import QICLean.Analysis.Norm.MatrixL2Contraction
import QICLean.Channel.Convexity.KrausTheorem
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-!
# Loewner's matrix criterion for operator monotonicity

If `g` is `C^1` on an open convex set `I ⊆ ℝ` and every matrix `(g^{[1]}(λ i, λ j))` of divided
differences at points of `I` is positive semidefinite, then `g` is operator monotone on `I`.

## Proof

Let `A ≤ B` and `H = B - A`. For a polynomial `p`, the derivative of `t ↦ p(A + t H)` is, in an
eigenbasis of `A + t H`, the Hadamard product of `H` with the matrix of divided differences of `p`;
this follows from the product rule. Choose `p` with `p'` uniformly within `ε` of `g'` on an interval
containing the spectra. Then the divided differences of `p` and `g` differ by at most `ε`, so by the
Schur product theorem the derivative is at least `-C ε`. Hence `g(A) ≤ g(B) + C' ε`, and `ε → 0`.

## Main results

* `Matrix.isOperatorMonotoneOn_of_loewnerMatrix_posSemidef`: Loewner's matrix criterion.
* `Matrix.isOperatorMonotoneOn_div_of_isOperatorConvexOn`: Kraus's theorem for `C^5` functions, a
  case of `Matrix.IsOperatorConvexOn.isOperatorMonotoneOn_dividedDiff`.

## References

* K. Löwner, *Über monotone Matrixfunktionen*, Math. Z. 38 (1934), 177–216.
* F. Kraus, *Über konvexe Matrixfunktionen*, Math. Z. 41 (1936), 18–42.
* R. Bhatia, *Matrix Analysis*, Springer (1997), Chapter V.
-/

@[expose] public section

open Filter Polynomial Topology
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-- If `F : ℝ → M_m(ℂ)` is differentiable with positive semidefinite derivative on `[0, 1]`, and
`F 0` and `F 1` are Hermitian, then `F 0 ≤ F 1`. -/
private theorem le_of_forall_hasDerivAt_posSemidef {m : Type*} [Finite m]
    {F F' : ℝ → Matrix m m ℂ} (hF : ∀ t : ℝ, HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Set.Icc (0 : ℝ) 1, (F' t).PosSemidef)
    (h0 : (F 0).IsHermitian) (h1 : (F 1).IsHermitian) : F 0 ≤ F 1 := by
  have := Fintype.ofFinite m
  classical
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨h1.sub h0, fun v ↦ ?_⟩
  let qf : Matrix m m ℂ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ (star v ⬝ᵥ X *ᵥ v).re
        map_add' := fun X Y ↦ by simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun r X ↦ by
          simp [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul] }
  let φ : ℝ → ℝ := fun t ↦ qf (F t)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (qf (F' t)) t := fun t ↦
    qf.hasFDerivAt.comp_hasDerivAt t (hF t)
  have hφ_mono : MonotoneOn φ (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hφ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hφ_deriv t).deriv]
    exact (Complex.nonneg_iff.mp
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hF' t (interior_subset ht))).2 v)).1
  have hle : φ 0 ≤ φ 1 := hφ_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hre : (star v ⬝ᵥ (F 1 - F 0) *ᵥ v).re = φ 1 - φ 0 := map_sub qf (F 1) (F 0)
  exact Complex.nonneg_iff.mpr
    ⟨by linarith, ((h1.sub h0).im_star_dotProduct_mulVec_self v).symm⟩

/-- The product rule for divided differences: `(p x)^{[1]}(x, y) = p^{[1]}(x, y) y + p(x)`. -/
private theorem dividedDiff_eval_mul_X (p : ℝ[X]) (x y : ℝ) :
    dividedDiff (p * X).eval x y = dividedDiff p.eval x y * y + p.eval x := by
  rcases eq_or_ne x y with rfl | h
  · rw [dividedDiff_self, dividedDiff_self, Polynomial.deriv, Polynomial.deriv]
    simp
  · have := sub_ne_zero.mpr h
    rw [dividedDiff_of_ne _ h, dividedDiff_of_ne _ h]
    simp only [eval_mul, eval_X]
    field_simp
    ring

/-- For a polynomial `p`, the derivative of `t ↦ p(A + t H)` at `0`, in an eigenbasis of `A`, is the
Hadamard product of `H` with the matrix of divided differences of `p` at the eigenvalues. -/
private theorem exists_hasDerivAt_aeval_add_smul {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (H : Matrix m m ℂ) (p : ℝ[X]) :
    ∃ D : Matrix m m ℂ, HasDerivAt (fun t : ℝ ↦ aeval (A + t • H) p) D 0 ∧
      (hA.eigenvectorUnitary : Matrix m m ℂ)ᴴ * D * (hA.eigenvectorUnitary : Matrix m m ℂ) =
        Matrix.of (fun i j ↦ (dividedDiff p.eval (hA.eigenvalues i) (hA.eigenvalues j) : ℂ)) ⊙
          ((hA.eigenvectorUnitary : Matrix m m ℂ)ᴴ * H *
            (hA.eigenvectorUnitary : Matrix m m ℂ)) := by
  set U : Matrix m m ℂ := (hA.eigenvectorUnitary : Matrix m m ℂ)
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hp (q : ℝ[X]) :
      aeval A q = U * diagonal (fun i ↦ ((q.eval (hA.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
    refine (cfc_polynomial q A hA.isSelfAdjoint).symm.trans ((hA.cfc_eq _).trans ?_)
    rw [IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    rfl
  induction p using Polynomial.induction_on with
  | C a =>
    refine ⟨0, by simpa using hasDerivAt_const (0 : ℝ) (algebraMap ℝ (Matrix m m ℂ) a), ?_⟩
    ext i j
    have : dividedDiff (C a).eval (hA.eigenvalues i) (hA.eigenvalues j) = 0 := by
      rcases eq_or_ne (hA.eigenvalues i) (hA.eigenvalues j) with h | h
      · rw [h, dividedDiff_self, Polynomial.deriv]
        simp
      · simp [dividedDiff_of_ne _ h]
    simp only [hadamard_apply, Matrix.of_apply, this]
    simp
  | add p q hp hq =>
    obtain ⟨D, hD, hD'⟩ := hp
    obtain ⟨E, hE, hE'⟩ := hq
    refine ⟨D + E, (hD.add hE).congr_of_eventuallyEq (.of_eq (by ext1; simp)), ?_⟩
    rw [Matrix.mul_add, Matrix.add_mul, hD', hE', ← add_hadamard]
    congr 1
    ext i j
    have : dividedDiff (p + q).eval (hA.eigenvalues i) (hA.eigenvalues j) =
        dividedDiff p.eval (hA.eigenvalues i) (hA.eigenvalues j) +
          dividedDiff q.eval (hA.eigenvalues i) (hA.eigenvalues j) := by
      rcases eq_or_ne (hA.eigenvalues i) (hA.eigenvalues j) with h | h
      · rw [h, dividedDiff_self, dividedDiff_self, dividedDiff_self, Polynomial.deriv,
          Polynomial.deriv, Polynomial.deriv, derivative_add, eval_add]
      · simp only [dividedDiff_of_ne _ h, eval_add]
        ring
    simp only [Matrix.add_apply, Matrix.of_apply, this, Complex.ofReal_add]
  | monomial n a h =>
    obtain ⟨D, hD, hD'⟩ := h
    have hlin : HasDerivAt (fun t : ℝ ↦ A + t • H) H 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const H).const_add A
    refine ⟨D * A + aeval A (C a * X ^ n) * H, ?_, ?_⟩
    · have h := hD.mul hlin
      simp only [zero_smul, add_zero] at h
      convert h using 1
      ext1 t
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
      rfl
    · have hAU : A * U = U * diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) := by
        have h := hp X
        simp only [aeval_X, eval_X] at h
        exact (congrArg (· * U) h).trans (by
          rw [Matrix.mul_assoc, hU, Matrix.mul_one])
      have hUp : Uᴴ * aeval A (C a * X ^ n) =
          diagonal (fun i ↦ (((C a * X ^ n : ℝ[X]).eval (hA.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
        rw [hp, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
      rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUp,
        Matrix.mul_assoc _ A, hAU, ← Matrix.mul_assoc, hD', Matrix.mul_assoc (diagonal _) Uᴴ,
        Matrix.mul_assoc (diagonal _) (Uᴴ * H),
        show C a * X ^ (n + 1) = C a * X ^ n * X by rw [pow_succ, mul_assoc]]
      ext i j
      simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hadamard_apply,
        Matrix.of_apply, dividedDiff_eval_mul_X]
      push_cast
      ring

/-- Every real polynomial is a derivative. -/
private theorem exists_derivative_eq (q : ℝ[X]) : ∃ p : ℝ[X], derivative p = q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', rfl⟩ := hp
    obtain ⟨q', rfl⟩ := hq
    exact ⟨p' + q', derivative_add⟩
  | monomial n a =>
    refine ⟨monomial (n + 1) (a / (n + 1)), ?_⟩
    rw [derivative_monomial]
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    congr 1
    field_simp

/-- A `C^1` function on `[a, b]` is approximated by polynomials together with its divided
differences. -/
private theorem exists_polynomial_near_dividedDiff {I : Set ℝ} (hI : IsOpen I) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g I) {a b : ℝ} (hab : a ≤ b) (hsub : Set.Icc a b ⊆ I) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ p : ℝ[X], (∀ x ∈ Set.Icc a b, |p.eval x - g x| ≤ ε * (b - a)) ∧
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |dividedDiff p.eval x y - dividedDiff g x y| ≤ ε := by
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn a b (deriv g)
    ((hg.continuousOn_deriv_of_isOpen hI le_rfl).mono hsub) ε hε
  obtain ⟨p₀, rfl⟩ := exists_derivative_eq q
  let p : ℝ[X] := p₀ + C (g a - p₀.eval a)
  have hp : derivative p = derivative p₀ := by simp [p]
  have hd (x : ℝ) (hx : x ∈ Set.Icc a b) :
      HasDerivAt (fun x ↦ p.eval x - g x) (p₀.derivative.eval x - deriv g x) x :=
    hp ▸ (p.hasDerivAt x).sub ((hg.differentiableOn one_ne_zero).differentiableAt
      (hI.mem_nhds (hsub hx))).hasDerivAt
  have hL (x : ℝ) (hx : x ∈ Set.Icc a b) (y : ℝ) (hy : y ∈ Set.Icc a b) :
      |(p.eval x - g x) - (p.eval y - g y)| ≤ ε * |x - y| := by
    simpa only [Real.norm_eq_abs] using (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz ↦ (hd z hz).hasDerivWithinAt) (fun z hz ↦ (hq z hz).le) hy hx
  refine ⟨p, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have h := hL x hx a ⟨le_rfl, hab⟩
    rw [show p.eval a - g a = 0 by simp [p], sub_zero, abs_of_nonneg (sub_nonneg.mpr hx.1)] at h
    exact h.trans (by gcongr; exact hx.2)
  · rcases eq_or_ne x y with rfl | h
    · rw [dividedDiff_self, dividedDiff_self, Polynomial.deriv, hp]
      exact (hq x hx).le
    · rw [dividedDiff_of_ne _ h, dividedDiff_of_ne _ h, ← sub_div, abs_div,
        div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))]
      convert hL x hx y hy using 2
      ring

/-- If `g` is `C^1` on an open convex set `I ⊆ ℝ` and every finite Loewner matrix
`(dividedDiff g (lam i) (lam j))` for points in `I` is positive semidefinite, then `g` is
operator monotone on `I`. -/
theorem isOperatorMonotoneOn_of_loewnerMatrix_posSemidef {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g I)
    (hloew : ∀ (n : ℕ) (lam : Fin n → ℝ), (∀ i, lam i ∈ I) →
      (Matrix.of fun i j : Fin n ↦ (dividedDiff g (lam i) (lam j) : ℂ)).PosSemidef) :
    IsOperatorMonotoneOn I g := by
  intro m A B hA hB hspA hspB hAB
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · exact (Subsingleton.elim _ _).le
  have hfin := (Matrix.finite_real_spectrum (A := A)).union (Matrix.finite_real_spectrum (A := B))
  have hne : (spectrum ℝ A ∪ spectrum ℝ B).Nonempty :=
    ⟨_, .inl (hA.eigenvalues_mem_spectrum_real (Classical.arbitrary _))⟩
  obtain ⟨a, has, ha⟩ := Set.exists_min_image _ id hfin hne
  obtain ⟨b, hbs, hb⟩ := Set.exists_max_image _ id hfin hne
  have hab : a ≤ b := ha b hbs
  have hsub : Set.Icc a b ⊆ I :=
    hI_conv.ordConnected.out (has.elim (@hspA a) (@hspB a)) (hbs.elim (@hspA b) (@hspB b))
  have hH : 0 ≤ B - A := sub_nonneg.mpr hAB
  have hHh : (B - A).IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hH).isHermitian
  let X : ℝ → Matrix (Fin m) (Fin m) ℂ := fun t ↦ A + t • (B - A)
  have hX (t : ℝ) : (X t).IsHermitian := hA.add (hHh.smul (.all t))
  have hX1 : X 1 = B := by simp [X]
  have hmono {s t : ℝ} (hst : s ≤ t) : X s ≤ X t :=
    add_le_add_right (smul_le_smul_of_nonneg_right hst hH) A
  have hsp (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : spectrum ℝ (X t) ⊆ Set.Icc a b := by
    have h0 : A ≤ X t := by simpa [X] using hmono ht.1
    have h1 : X t ≤ B := by simpa [X] using hmono ht.2
    exact fun x hx ↦
      ⟨(algebraMap_le_iff_le_spectrum (hX t).isSelfAdjoint).mp
        (((algebraMap_le_iff_le_spectrum hA.isSelfAdjoint).mpr
          fun x hx ↦ ha x (.inl hx)).trans h0) x hx,
      (le_algebraMap_iff_spectrum_le (hX t).isSelfAdjoint).mp
        (h1.trans ((le_algebraMap_iff_spectrum_le hB.isSelfAdjoint).mpr
          fun x hx ↦ hb x (.inr hx))) x hx⟩
  let c : ℝ := m * m
  let τ : ℝ := (B - A).trace.re
  suffices h : ∀ ε : ℝ, 0 < ε →
      cfc g A ≤ cfc g B + (ε * (2 * (b - a) + c * τ)) • (1 : Matrix (Fin m) (Fin m) ℂ) by
    have hlim : Tendsto (fun ε : ℝ ↦ cfc g B +
        (ε * (2 * (b - a) + c * τ)) • (1 : Matrix (Fin m) (Fin m) ℂ)) (𝓝[>] 0) (𝓝 (cfc g B)) := by
      have : Continuous fun ε : ℝ ↦ cfc g B +
        (ε * (2 * (b - a) + c * τ)) • (1 : Matrix (Fin m) (Fin m) ℂ) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with ε hε using h ε hε)
  intro ε hε
  obtain ⟨p, hp, hpd⟩ := exists_polynomial_near_dividedDiff hI_open hg hab hsub hε
  choose D hD hDU using fun t ↦ exists_hasDerivAt_aeval_add_smul (hX t) (B - A) p
  let κ : ℝ := ε * c * τ
  let F : ℝ → Matrix (Fin m) (Fin m) ℂ := fun t ↦ aeval (X t) p + (t * κ) • 1
  have hF (t : ℝ) : HasDerivAt F (D t + κ • 1) t := by
    have h1 := (sub_self t ▸ hD t : HasDerivAt _ (D t) (t - t)).comp_sub_const t t
    have h2 := ((hasDerivAt_id t).mul_const κ).smul_const (1 : Matrix (Fin m) (Fin m) ℂ)
    rw [one_mul] at h2
    refine (h1.add h2).congr_of_eventuallyEq (.of_eq ?_)
    ext1 s
    change aeval (X s) p + _ = aeval (X t + (s - t) • (B - A)) p + _
    congr 3
    simp only [X]
    module
  have hpX (t : ℝ) : aeval (X t) p = cfc p.eval (X t) := (cfc_polynomial p (X t) (hX t)).symm
  have hFh (t : ℝ) : (F t).IsHermitian := by
    simp only [F, hpX]
    exact (cfc_predicate _ _ : IsSelfAdjoint _).add (isHermitian_one.smul (.all _))
  have key : F 0 ≤ F 1 := by
    refine le_of_forall_hasDerivAt_posSemidef hF (fun t ht ↦ ?_) (hFh 0) (hFh 1)
    set U : Matrix (Fin m) (Fin m) ℂ := ((hX t).eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)
    have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self (hX t).eigenvectorUnitary
    have hU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self (hX t).eigenvectorUnitary
    set μ := (hX t).eigenvalues
    have hμ (i : Fin m) : μ i ∈ Set.Icc a b := hsp t ht ((hX t).eigenvalues_mem_spectrum_real i)
    set K : Matrix (Fin m) (Fin m) ℂ := Uᴴ * (B - A) * U
    have hK : K.PosSemidef := (Matrix.nonneg_iff_posSemidef.mp hH).conjTranspose_mul_mul_same U
    let L : (ℝ → ℝ) → Matrix (Fin m) (Fin m) ℂ := fun f ↦
      .of fun i j ↦ (dividedDiff f (μ i) (μ j) : ℂ)
    have hLh (f : ℝ → ℝ) : (L f).IsHermitian := by
      ext i j
      simp [L, dividedDiff_comm f (μ i)]
    have hE : ‖L p.eval - L g‖ ≤ ε * c := by
      refine (l2_opNorm_le_sum_norm_entry _).trans ?_
      refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (?_ : _ ≤ ε)).trans_eq
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, c]; ring)
      simpa [L, ← Complex.ofReal_sub, Complex.norm_real] using hpd _ (hμ i) _ (hμ j)
    have hE' : (L p.eval - L g + (ε * c) • 1).PosSemidef := by
      have h := IsSelfAdjoint.neg_algebraMap_norm_le_self _
        ((hLh p.eval).sub (hLh g)).isSelfAdjoint
      have h' : algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) ‖L p.eval - L g‖ ≤ (ε * c) • 1 := by
        rw [Algebra.algebraMap_eq_smul_one]
        exact smul_le_smul_of_nonneg_right hE zero_le_one
      rw [← Matrix.nonneg_iff_posSemidef, ← sub_neg_eq_add, sub_nonneg]
      exact (neg_le_neg h').trans h
    have hdiag : (diagonal fun i ↦ (ε * c : ℂ) * (K.trace - K i i)).PosSemidef := by
      refine PosSemidef.diagonal fun i ↦ mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
      exact Finset.single_le_sum (f := fun i ↦ K i i) (fun i _ ↦ hK.diag_nonneg) (Finset.mem_univ i)
    have htr : K.trace = (τ : ℂ) := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
      exact (Complex.conj_eq_iff_re.mp
        ((Matrix.trace_conjTranspose (B - A)).symm.trans (congrArg Matrix.trace hHh.eq))).symm
    have hconj : Uᴴ * (D t + κ • 1) * U =
        L g ⊙ K + (L p.eval - L g + (ε * c) • 1) ⊙ K +
          diagonal fun i ↦ (ε * c : ℂ) * (K.trace - K i i) := by
      have : Uᴴ * (D t + κ • 1) * U = L p.eval ⊙ K + κ • 1 := by
        rw [Matrix.mul_add, Matrix.add_mul, hDU t, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hU]
      rw [this, htr]
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · simp [κ]
        ring
      · simp [hij]
        ring
    have hUu : IsUnit U := (Unitary.toUnits (hX t).eigenvectorUnitary).isUnit
    rw [← Matrix.IsUnit.posSemidef_star_left_conjugate_iff hUu, star_eq_conjTranspose, hconj]
    exact (((hloew m μ fun i ↦ hsub (hμ i)).hadamard hK).add (hE'.hadamard hK)).add hdiag
  have hclose {M : Matrix (Fin m) (Fin m) ℂ} (hM : spectrum ℝ M ⊆ Set.Icc a b)
      (hMh : IsSelfAdjoint M) :
      cfc g M ≤ cfc p.eval M + (ε * (b - a)) • 1 ∧ cfc p.eval M ≤ cfc g M + (ε * (b - a)) • 1 := by
    have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ M) := M.finite_real_spectrum.continuousOn f
    rw [← Algebra.algebraMap_eq_smul_one, ← cfc_add_const _ _ _ (hc _) hMh,
      ← cfc_add_const _ _ _ (hc _) hMh]
    exact ⟨cfc_mono (fun x hx ↦ by linarith [(abs_le.mp (hp x (hM hx))).1]) (hc _) (hc _),
      cfc_mono (fun x hx ↦ by linarith [(abs_le.mp (hp x (hM hx))).2]) (hc _) (hc _)⟩
  have hX0 : X 0 = A := by simp [X]
  have h0 := (hclose (hX0 ▸ hsp 0 ⟨le_rfl, zero_le_one⟩) hA).1
  have h1 := (hclose (hX1 ▸ hsp 1 ⟨zero_le_one, le_rfl⟩) hB).2
  simp only [F, hpX, hX0, hX1, zero_mul, zero_smul, add_zero, one_mul] at key
  calc cfc g A ≤ _ := h0
    _ ≤ (cfc p.eval B + κ • 1) + (ε * (b - a)) • 1 := add_le_add_left key _
    _ ≤ ((cfc g B + (ε * (b - a)) • 1) + κ • 1) + (ε * (b - a)) • 1 := by gcongr
    _ = _ := by simp only [κ]; module

/-- **Kraus's theorem** for a `C^5` function; see
`Matrix.IsOperatorConvexOn.isOperatorMonotoneOn_dividedDiff`, which only requires differentiability
at `0`. -/
theorem isOperatorMonotoneOn_div_of_isOperatorConvexOn {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) {f : ℝ → ℝ} (hf_smooth : ContDiffOn ℝ 5 f I)
    (hf0 : f 0 = 0) (hf_conv : IsOperatorConvexOn I f) :
    IsOperatorMonotoneOn I (fun x ↦ dividedDiff f x 0) :=
  hf_conv.isOperatorMonotoneOn_dividedDiff hI_open hI_conv h0
    ((hf_smooth.contDiffAt (hI_open.mem_nhds h0)).differentiableAt (by simp)) hf0

end Matrix
