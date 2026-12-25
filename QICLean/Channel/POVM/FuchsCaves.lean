/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.FunctionalCalculus.CfcConjugation
public import QICLean.Channel.Distance.Fidelity
public import QICLean.Channel.POVM.Helstrom
public import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp

/-!
# The fidelity as the least Bhattacharyya coefficient of a measurement

For two states `ρ, σ`, every measurement `E` gives outcome distributions `p_E, q_E`, and the
root fidelity is the least Bhattacharyya coefficient
$B(p_E,q_E)=\sum_m\sqrt{p_mq_m}$ over all measurements. The inequality
$F(\rho,\sigma)\le B(p_E,q_E)$ is monotonicity of the fidelity under the measurement channel
$X\mapsto\sum_m\operatorname{tr}(E_mX)\,|m\rangle\langle m|$; the minimum is attained by the
Fuchs–Caves measurement, the eigenbasis of
$M=\sigma^{-1/2}(\sigma^{1/2}\rho\sigma^{1/2})^{1/2}\sigma^{-1/2}$ (with the inverse taken on
the support of `σ`), refined by the support projection of `σ`.

Combined with the classical inequality $1-B(p,q)\le d_{TV}(p,q)$ and Theorem 1.13 this gives
the lower Fuchs–van de Graaf inequality $1-F(\rho,\sigma)\le d_{tr}(\rho,\sigma)$.

## Main definitions

* `bhattacharyya` — the Bhattacharyya coefficient $B(p,q)=\sum_x\sqrt{p_xq_x}$ (Eq. (1.1)).
* `POVM.measureLM` — the measurement channel of a POVM.

## Main results

* `POVM.rootFidelity_le_bhattacharyya` — $F(\rho,\sigma)\le B(p_E,q_E)$ for every POVM.
* `POVM.exists_bhattacharyya_eq_rootFidelity` — the Fuchs–Caves measurement attains it.
* `POVM.isLeast_bhattacharyya_outcomeProb` — Theorem 1.9.
* `Matrix.one_sub_rootFidelity_le_traceDistance` — the lower Fuchs–van de Graaf inequality
  (Eq. (1.3), left half).

## References

* R. Trivedi, *NAT3045: Quantum error correction and fault tolerance* (Summer 2026),
  Preliminaries: Quantum Information, Section 1.2 (Eq. (1.1), Theorem 1.9, Eq. (1.3)).
* C. A. Fuchs and C. M. Caves, *Mathematical techniques for quantum communication theory*,
  Open Sys. Inf. Dyn. 3 (1995), for the optimal measurement.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder
open Finset

noncomputable section

/-! ### The Bhattacharyya coefficient -/

section Classical

variable {α : Type*} [Fintype α]

/-- The **Bhattacharyya coefficient** $B(p,q)=\sum_x\sqrt{p_xq_x}$ of two distributions.

Source: Trivedi, NAT3045 (2026), Preliminaries, Eq. (1.1). -/
def bhattacharyya (p q : α → ℝ) : ℝ := ∑ x, Real.sqrt (p x * q x)

/-- The Bhattacharyya coefficient is nonnegative. -/
theorem bhattacharyya_nonneg (p q : α → ℝ) : 0 ≤ bhattacharyya p q :=
  sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

/-- **Classical lower Fuchs–van de Graaf inequality**: for probability distributions,
$1-B(p,q)\le d_{TV}(p,q)$, since $(\sqrt{p_x}-\sqrt{q_x})^2\le\lvert p_x-q_x\rvert$.

Source: Trivedi, NAT3045 (2026), Preliminaries, Eq. (1.1) and Definition 1.10; the classical
case of Eq. (1.3), left inequality. -/
theorem one_sub_bhattacharyya_le_totalVariationDistance {p q : α → ℝ} (hp0 : ∀ x, 0 ≤ p x)
    (hq0 : ∀ x, 0 ≤ q x) (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) :
    1 - bhattacharyya p q ≤ totalVariationDistance p q := by
  have h (x : α) : (p x + q x) / 2 - Real.sqrt (p x * q x) ≤ |p x - q x| / 2 := by
    rw [Real.sqrt_mul (hp0 x)]
    set a := Real.sqrt (p x)
    set b := Real.sqrt (q x)
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    have ha : a * a = p x := Real.mul_self_sqrt (hp0 x)
    have hb : b * b = q x := Real.mul_self_sqrt (hq0 x)
    have hab : |a - b| ≤ a + b := by
      rw [abs_le]; constructor <;> linarith
    have hsq : (a - b) * (a - b) ≤ |p x - q x| := by
      rw [← ha, ← hb, show a * a - b * b = (a - b) * (a + b) by ring, abs_mul,
        abs_of_nonneg (add_nonneg ha0 hb0), ← abs_mul_abs_self (a - b)]
      exact mul_le_mul_of_nonneg_left hab (abs_nonneg _)
    nlinarith
  calc
    1 - bhattacharyya p q = ∑ x, ((p x + q x) / 2 - Real.sqrt (p x * q x)) := by
      rw [sum_sub_distrib, ← sum_div, sum_add_distrib, hp, hq, bhattacharyya]
      ring
    _ ≤ ∑ x, |p x - q x| / 2 := sum_le_sum fun x _ ↦ h x
    _ = totalVariationDistance p q := by rw [totalVariationDistance, sum_div]

end Classical

/-! ### Fidelity of diagonal states -/

namespace Matrix

section Diagonal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The square root of a nonnegative real diagonal matrix is taken entrywise. -/
theorem sqrt_diagonal_ofReal {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    CFC.sqrt (diagonal fun i ↦ (a i : ℂ)) = diagonal fun i ↦ (Real.sqrt (a i) : ℂ) := by
  apply CFC.sqrt_unique
  · rw [diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ha i)]
  · exact (posSemidef_diagonal_iff.mpr fun i ↦ by
      exact_mod_cast Real.sqrt_nonneg (a i)).nonneg

/-- **Fidelity of commuting diagonal states**: the root fidelity of two nonnegative diagonal
matrices is the Bhattacharyya coefficient of their diagonals.

Source: Trivedi, NAT3045 (2026), Preliminaries, Remark after Theorem 1.8 (Eq. (1.1)). -/
theorem rootFidelity_diagonal_ofReal {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    rootFidelity (diagonal fun i ↦ (a i : ℂ)) (diagonal fun i ↦ (b i : ℂ)) =
      bhattacharyya a b := by
  rw [rootFidelity_eq_rectangularTraceNorm, sqrt_diagonal_ofReal ha, sqrt_diagonal_ofReal hb,
    diagonal_mul_diagonal]
  have hpsd : (diagonal fun i ↦ (Real.sqrt (a i) : ℂ) * (Real.sqrt (b i) : ℂ)).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i ↦ by
      rw [← Complex.ofReal_mul]
      exact_mod_cast mul_nonneg (Real.sqrt_nonneg (a i)) (Real.sqrt_nonneg (b i))
  rw [rectangularTraceNorm_eq_re_trace_of_posSemidef hpsd, trace_diagonal, Complex.re_sum,
    bhattacharyya]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re, Real.sqrt_mul (ha i)]

end Diagonal

end Matrix

/-! ### The measurement channel -/

namespace POVM

variable {D k : ℕ}

/-- The **measurement channel** of a POVM, $X\mapsto\sum_m\operatorname{tr}(E_mX)\,
|m\rangle\langle m|$: it records the outcome distribution on the diagonal.

Source: Trivedi, NAT3045 (2026), Preliminaries, Theorem 1.9 (the distributions $p_E,q_E$). -/
def measureLM (E : POVM D k) : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ where
  toFun X := Matrix.diagonal fun i ↦ (E.ops i * X).trace
  map_add' X Y := by
    rw [Matrix.diagonal_add]
    congr 1
    funext i
    rw [Matrix.mul_add, Matrix.trace_add]
  map_smul' c X := by
    rw [RingHom.id_apply, ← Matrix.diagonal_smul]
    congr 1
    funext i
    rw [Matrix.mul_smul, Matrix.trace_smul, Pi.smul_apply]

theorem measureLM_apply (E : POVM D k) (X : Matrix (Fin D) (Fin D) ℂ) :
    E.measureLM X = Matrix.diagonal fun i ↦ (E.ops i * X).trace := rfl

/-- The measurement channel is trace preserving. -/
theorem trace_measureLM (E : POVM D k) (X : Matrix (Fin D) (Fin D) ℂ) :
    (E.measureLM X).trace = X.trace := by
  rw [measureLM_apply, Matrix.trace_diagonal, ← Matrix.trace_sum, ← Finset.sum_mul,
    E.sum_eq_one, Matrix.one_mul]

/-- The measurement channel is completely positive, with Kraus operators
$|m\rangle\langle l|\,M_m$ for $E_m=M_m^\dagger M_m$. -/
theorem measureLM_isKrausCP (E : POVM D k) : IsKrausCP E.measureLM := by
  refine ⟨k * D, fun j ↦ Matrix.single (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
    (1 : ℂ) * E.naimarkKraus (finProdFinEquiv.symm j).1, fun X ↦ ?_⟩
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type, measureLM_apply]
  ext a b
  simp only [Matrix.sum_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one]
  have hterm (i : Fin k) (l : Fin D) :
      Matrix.single i l (1 : ℂ) * E.naimarkKraus i * X *
          ((E.naimarkKraus i)ᴴ * Matrix.single l i (1 : ℂ)) =
        Matrix.single i i ((E.naimarkKraus i * X * (E.naimarkKraus i)ᴴ) l l) := by
    have := Matrix.single_mul_mul_single i l l i (1 : ℂ)
      (E.naimarkKraus i * X * (E.naimarkKraus i)ᴴ) (1 : ℂ)
    rw [one_mul, mul_one] at this
    rw [← this]
    simp only [Matrix.mul_assoc]
  have htr (i : Fin k) : ∑ l, (E.naimarkKraus i * X * (E.naimarkKraus i)ᴴ) l l =
      (E.ops i * X).trace := by
    change (E.naimarkKraus i * X * (E.naimarkKraus i)ᴴ).trace = _
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← E.naimarkKraus_spec]
  have hrhs (i : Fin k) : ∑ l, Matrix.single i i
      ((E.naimarkKraus i * X * (E.naimarkKraus i)ᴴ) l l) a b =
        if i = a ∧ i = b then (E.ops i * X).trace else 0 := by
    rw [← htr]
    simp only [Matrix.single_apply]
    split_ifs <;> simp
  simp only [hterm, hrhs, Matrix.diagonal_apply]
  split_ifs with hab
  · subst hab
    simp
  · exact (Finset.sum_eq_zero fun i _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (h.1.symm.trans h.2) hab).symm

/-- On a positive semidefinite input the measurement channel is the diagonal matrix of the
outcome probabilities. -/
theorem measureLM_eq_diagonal_outcomeProb (E : POVM D k) {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hρ : ρ.PosSemidef) :
    E.measureLM ρ = Matrix.diagonal fun i ↦ (E.outcomeProb ρ i : ℂ) := by
  rw [measureLM_apply]
  congr 1
  funext i
  have h := Matrix.PosSemidef.trace_mul_nonneg (E.posSemidef i) hρ
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact (Complex.nonneg_iff.mp h).2.symm)

/-- **Theorem 1.9, inequality**: for every POVM, $F(\rho,\sigma)\le B(p_E,q_E)$. This is
monotonicity of the fidelity under the measurement channel.

Source: Trivedi, NAT3045 (2026), Preliminaries, Theorem 1.9. -/
theorem rootFidelity_le_bhattacharyya (E : POVM D k) {ρ σ : Matrix (Fin D) (Fin D) ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    Matrix.rootFidelity ρ σ ≤ bhattacharyya (E.outcomeProb ρ) (E.outcomeProb σ) := by
  have h := Matrix.rootFidelity_le_rootFidelity_map E.measureLM_isKrausCP E.trace_measureLM
    hρ hσ
  rwa [E.measureLM_eq_diagonal_outcomeProb hρ, E.measureLM_eq_diagonal_outcomeProb hσ,
    Matrix.rootFidelity_diagonal_ofReal (E.outcomeProb_nonneg hρ)
      (E.outcomeProb_nonneg hσ)] at h

open Matrix in
/-- **Fuchs–Caves measurement** (Theorem 1.9, attainment): for positive semidefinite `ρ, σ`
there is a rank-one projective measurement with $B(p_E,q_E)=F(\rho,\sigma)$. It is a common
eigenbasis of the support projection `P` of `σ` and of
$M=\sigma^{-1/2}(\sigma^{1/2}\rho\sigma^{1/2})^{1/2}\sigma^{-1/2}$, the inverse square root
taken on the support of `σ`. On the kernel of `σ` the outcome has $q_m=0$; on the support,
$M\sigma M=P\rho P$ gives $p_m=\mu_m^2q_m$, so $\sqrt{p_mq_m}=\mu_mq_m$ and
$\sum_m\mu_mq_m=\operatorname{tr}(M\sigma)=F(\rho,\sigma)$.

Source: Trivedi, NAT3045 (2026), Preliminaries, Theorem 1.9; the measurement is that of
Fuchs and Caves (1995). -/
theorem exists_bhattacharyya_eq_rootFidelity {ρ σ : Matrix (Fin D) (Fin D) ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    ∃ E : POVM D D, bhattacharyya (E.outcomeProb ρ) (E.outcomeProb σ) =
      Matrix.rootFidelity ρ σ := by
  classical
  -- Functional calculus of `σ`.
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ σ) :=
    σ.finite_real_spectrum.continuousOn f
  have hmul (f g : ℝ → ℝ) : cfc f σ * cfc g σ = cfc (fun x ↦ f x * g x) σ :=
    (cfc_mul f g σ (hcont f) (hcont g)).symm
  have hcongr (f g : ℝ → ℝ) (h : ∀ x, f x = g x) : cfc f σ = cfc g σ :=
    cfc_congr fun x _ ↦ h x
  have hherm (f : ℝ → ℝ) : (cfc f σ)ᴴ = cfc f σ :=
    (cfc_predicate f σ : IsSelfAdjoint (cfc f σ)).isHermitian.eq
  set s := CFC.sqrt σ with hs_def
  have hs : s = cfc Real.sqrt σ := by rw [hs_def, CFC.sqrt_eq_real_sqrt σ hσ.nonneg, cfcₙ_eq_cfc]
  set R := cfc (fun x : ℝ ↦ (Real.sqrt x)⁻¹) σ with hR_def
  set P := cfc (fun x : ℝ ↦ (Real.sqrt x)⁻¹ * Real.sqrt x) σ with hP_def
  have sH : sᴴ = s := by rw [hs]; exact hherm _
  have RH : Rᴴ = R := hherm _
  have PH : Pᴴ = P := hherm _
  have hRs : R * s = P := by rw [hs, hmul]
  have hsR : s * R = P := by rw [hs, hmul]; exact hcongr _ _ fun x ↦ mul_comm _ _
  have hsP : s * P = s := by
    rw [hs, hP_def, hmul]
    exact hcongr _ _ fun x ↦ by rcases eq_or_ne (Real.sqrt x) 0 with h | h <;> simp [h]
  have hPs : P * s = s := by
    have h := congrArg conjTranspose hsP
    rwa [conjTranspose_mul, sH, PH] at h
  have hRP : R * P = R := by
    rw [hP_def, hmul]
    exact hcongr _ _ fun x ↦ by rcases eq_or_ne (Real.sqrt x) 0 with h | h <;> simp [h]
  have hPR : P * R = R := by
    have h := congrArg conjTranspose hRP
    rwa [conjTranspose_mul, RH, PH] at h
  have hPP : P * P = P := by
    rw [hP_def, hmul]
    exact hcongr _ _ fun x ↦ by rcases eq_or_ne (Real.sqrt x) 0 with h | h <;> simp [h]
  have hσss : σ = s * s := (CFC.sqrt_mul_sqrt_self σ hσ.nonneg).symm
  have hPσ : P * σ = σ := by rw [hσss, ← Matrix.mul_assoc, hPs]
  have hσP : σ * P = σ := by rw [hσss, Matrix.mul_assoc, hsP]
  -- The matrix `X = √σ ρ √σ` and its square root `Y`.
  set X := s * ρ * s with hX_def
  have hX : X.PosSemidef := by
    have h := hρ.conjTranspose_mul_mul_same s
    rwa [sH] at h
  have hXP : X * P = X := by rw [hX_def, Matrix.mul_assoc, hsP]
  set Y := CFC.sqrt X with hY_def
  have hY : Y.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)
  have YH : Yᴴ = Y := hY.isHermitian.eq
  have hYY : Y * Y = X := CFC.sqrt_mul_sqrt_self X hX.nonneg
  have hYP : Y * P = Y := by
    have hZ : (Y * (1 - P))ᴴ * (Y * (1 - P)) = 0 := by
      rw [conjTranspose_mul, YH, conjTranspose_sub, conjTranspose_one, PH, Matrix.mul_assoc,
        ← Matrix.mul_assoc Y Y, hYY, Matrix.mul_sub X, Matrix.mul_one, hXP, sub_self,
        Matrix.mul_zero]
    have h := conjTranspose_mul_self_eq_zero.mp hZ
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h
    exact h.symm
  -- The Fuchs–Caves operator `M = R Y R`.
  set M := R * Y * R with hM_def
  have hM : M.PosSemidef := by
    have h := hY.conjTranspose_mul_mul_same R
    rwa [RH] at h
  have hPM : P * M = M := by rw [hM_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPR]
  have hMP : M * P = M := by rw [hM_def, Matrix.mul_assoc, hRP]
  have hMσM : M * σ * M = P * ρ * P := by
    calc
      M * σ * M = R * (Y * ((R * s) * (s * R)) * Y) * R := by
        rw [hM_def, hσss]; simp only [Matrix.mul_assoc]
      _ = R * X * R := by rw [hRs, hsR, ← Matrix.mul_assoc Y P P, hYP, hYP, hYY]
      _ = (R * s) * ρ * (s * R) := by rw [hX_def]; simp only [Matrix.mul_assoc]
      _ = P * ρ * P := by rw [hRs, hsR]
  have hTr : (M * σ).trace = (Matrix.rootFidelity ρ σ : ℂ) := by
    have h1 : (M * σ).trace = (Y * (R * σ * R)).trace := by
      rw [hM_def, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm R, Matrix.mul_assoc]
    have h2 : R * σ * R = P := by
      rw [hσss, ← Matrix.mul_assoc, hRs, Matrix.mul_assoc, hsR, hPP]
    rw [h1, h2, hYP, hY_def, hX_def, hs_def, trace_sqrt_eq_rootFidelity σ hρ,
      rootFidelity_comm]
  -- A common eigenbasis of `P` and `M`.
  obtain ⟨W, x, y, hW, hW', hPd, hMd⟩ := exists_unitary_diagonal_of_commute
    (show P.IsHermitian from PH) hM.isHermitian (hPM.trans hMP.symm)
  set Dx : Matrix (Fin D) (Fin D) ℂ := diagonal fun i ↦ (x i : ℂ)
  set Dy : Matrix (Fin D) (Fin D) ℂ := diagonal fun i ↦ (y i : ℂ)
  have hconj (A B : Matrix (Fin D) (Fin D) ℂ) :
      Wᴴ * (A * B) * W = (Wᴴ * A * W) * (Wᴴ * B * W) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W Wᴴ, hW', Matrix.one_mul]
  have hPW : Wᴴ * P * W = Dx := by
    rw [hPd]; simp only [Matrix.mul_assoc]; rw [hW, Matrix.mul_one, ← Matrix.mul_assoc, hW,
      Matrix.one_mul]
  have hMW : Wᴴ * M * W = Dy := by
    rw [hMd]; simp only [Matrix.mul_assoc]; rw [hW, Matrix.mul_one, ← Matrix.mul_assoc, hW,
      Matrix.one_mul]
  set ρ' := Wᴴ * ρ * W
  set σ' := Wᴴ * σ * W
  have e1 : Dy * σ' * Dy = Dx * ρ' * Dx := by
    rw [← hPW, ← hMW, ← hconj, ← hconj, ← hconj, ← hconj, hMσM]
  have e2 : Dx * Dy = Dy := by rw [← hPW, ← hMW, ← hconj, hPM]
  have e3 : Dx * Dx = Dx := by rw [← hPW, ← hconj, hPP]
  have e4 : Dx * σ' * Dx = σ' := by rw [← hPW, ← hconj, ← hconj, hPσ, hσP]
  have e5 : (Dy * σ').trace = (Matrix.rootFidelity ρ σ : ℂ) := by
    rw [← hMW, ← hconj, ← hTr, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hW',
      Matrix.mul_one]
  have hy0 (i : Fin D) : 0 ≤ y i := by
    have h := hM.conjTranspose_mul_mul_same W
    rw [hMW] at h
    exact_mod_cast posSemidef_diagonal_iff.mp h i
  -- The measurement in this basis.
  let E : POVM D D :=
    { ops := fun i ↦ W * diagonal (Pi.single i 1) * Wᴴ
      posSemidef := fun i ↦ (posSemidef_diagonal_iff.mpr fun j ↦ by
        by_cases h : j = i
        · subst h; simp
        · simp [h]).mul_mul_conjTranspose_same W
      sum_eq_one := by
        have h1 : ∑ i : Fin D, diagonal (Pi.single i (1 : ℂ)) = 1 := by
          ext a b
          by_cases hab : a = b
          · subst hab; simp [Matrix.sum_apply, Pi.single_apply]
          · simp [Matrix.sum_apply, diagonal_apply_ne _ hab, one_apply_ne hab]
        rw [← Finset.sum_mul, ← Finset.mul_sum, h1, Matrix.mul_one, hW'] }
  have hout (τ : Matrix (Fin D) (Fin D) ℂ) (i : Fin D) :
      E.outcomeProb τ i = ((Wᴴ * τ * W) i i).re := by
    change ((W * diagonal (Pi.single i 1) * Wᴴ * τ).trace).re = _
    rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    simp [trace, diagonal_mul, Pi.single_apply, Matrix.mul_assoc]
  refine ⟨E, ?_⟩
  -- Entrywise relations on the diagonal of the common eigenbasis.
  have hdiag (A : Matrix (Fin D) (Fin D) ℂ) (a b : Fin D → ℝ) (i : Fin D) :
      (diagonal (fun j ↦ (a j : ℂ)) * A * diagonal (fun j ↦ (b j : ℂ))) i i =
        (a i : ℂ) * A i i * (b i : ℂ) := by
    simp [diagonal_mul, mul_diagonal]
  have hterm (i : Fin D) :
      Real.sqrt (E.outcomeProb ρ i * E.outcomeProb σ i) = y i * E.outcomeProb σ i := by
    have hq0 : 0 ≤ E.outcomeProb σ i := E.outcomeProb_nonneg hσ i
    have h3 : (x i : ℂ) * x i = x i := by
      simpa [Dx, diagonal_mul_diagonal] using congrFun (congrFun e3 i) i
    have h3' : x i * x i = x i := by exact_mod_cast h3
    rcases (show x i = 0 ∨ x i = 1 by
      rcases mul_eq_zero.mp (show x i * (x i - 1) = 0 by linarith) with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)) with hx | hx
    · -- On the kernel of `σ` the outcome has probability zero under `σ`.
      have h4 := congrFun (congrFun e4 i) i
      rw [hdiag, hx] at h4
      have hq : E.outcomeProb σ i = 0 := by
        rw [hout]
        change (σ' i i).re = 0
        rw [← h4]; simp
      rw [hq, mul_zero, mul_zero, Real.sqrt_zero]
    · have h1 := congrFun (congrFun e1 i) i
      rw [hdiag, hdiag, hx] at h1
      have hp : E.outcomeProb ρ i = y i ^ 2 * E.outcomeProb σ i := by
        rw [hout, hout]
        change (ρ' i i).re = y i ^ 2 * (σ' i i).re
        rw [← Complex.re_ofReal_mul]
        have : (ρ' i i) = ((y i ^ 2 : ℝ) : ℂ) * σ' i i := by
          rw [Complex.ofReal_one] at h1
          push_cast
          linear_combination -h1
        rw [this]
      rw [hp, show y i ^ 2 * E.outcomeProb σ i * E.outcomeProb σ i =
          (y i * E.outcomeProb σ i) ^ 2 by ring,
        Real.sqrt_sq (mul_nonneg (hy0 i) hq0)]
  rw [bhattacharyya, Finset.sum_congr rfl fun i _ ↦ hterm i]
  have h5 := congrArg Complex.re e5
  rw [Complex.ofReal_re] at h5
  rw [← h5, trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hout]
  simp [Dy, diagonal_mul, σ']

end POVM

namespace POVM

variable {D : ℕ}

/-- **Theorem 1.9**: for positive semidefinite `ρ, σ` (in particular for two states), the root
fidelity is the least Bhattacharyya coefficient of the outcome distributions of a measurement,
over measurements with any finite number of outcomes; the Fuchs–Caves measurement attains it.

The notes write `inf`; the infimum is attained, so it is stated here as a minimum.

Source: Trivedi, NAT3045 (2026), Preliminaries, Theorem 1.9. -/
theorem isLeast_bhattacharyya_outcomeProb {ρ σ : Matrix (Fin D) (Fin D) ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    IsLeast {v | ∃ (k : ℕ) (E : POVM D k),
        v = bhattacharyya (E.outcomeProb ρ) (E.outcomeProb σ)} (Matrix.rootFidelity ρ σ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨E, hE⟩ := exists_bhattacharyya_eq_rootFidelity hρ hσ
    exact ⟨D, E, hE.symm⟩
  · rintro v ⟨k, E, rfl⟩
    exact E.rootFidelity_le_bhattacharyya hρ hσ

end POVM

/-! ### The lower Fuchs–van de Graaf inequality -/

namespace Matrix

/-- The lower Fuchs–van de Graaf inequality for `Fin`-indexed states. -/
private theorem one_sub_rootFidelity_le_traceDistance_fin {D : ℕ}
    {ρ σ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1) :
    1 - rootFidelity ρ σ ≤ traceDistance ρ σ := by
  obtain ⟨E, hE⟩ := POVM.exists_bhattacharyya_eq_rootFidelity hρ hσ
  rw [← hE, traceDistance_eq_traceNorm]
  exact (one_sub_bhattacharyya_le_totalVariationDistance (E.outcomeProb_nonneg hρ)
    (E.outcomeProb_nonneg hσ) (E.sum_outcomeProb hρ1) (E.sum_outcomeProb hσ1)).trans
    (E.totalVariationDistance_outcomeProb_le hρ.isHermitian hσ.isHermitian)

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The root fidelity is invariant under a simultaneous relabelling of the basis. -/
theorem rootFidelity_submatrix_equiv {B : Type*} [Fintype B] [DecidableEq B] (e : A ≃ B)
    {ρ σ : Matrix A A ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rootFidelity (ρ.submatrix e.symm e.symm) (σ.submatrix e.symm e.symm) =
      rootFidelity ρ σ := by
  have hsqrt {τ : Matrix A A ℂ} (hτ : τ.PosSemidef) :
      CFC.sqrt (τ.submatrix e.symm e.symm) = (CFC.sqrt τ).submatrix e.symm e.symm := by
    rw [CFC.sqrt_eq_real_sqrt _ (hτ.submatrix e.symm).nonneg, CFC.sqrt_eq_real_sqrt _ hτ.nonneg,
      cfcₙ_eq_cfc, cfcₙ_eq_cfc, cfc_submatrix_equiv hτ.isHermitian]
  rw [rootFidelity_eq_rectangularTraceNorm, rootFidelity_eq_rectangularTraceNorm, hsqrt hρ,
    hsqrt hσ, submatrix_mul_equiv, ← reindex_apply, rectangularTraceNorm_reindex]

/-- **Fuchs–van de Graaf inequality, lower half** (Eq. (1.3)): for states,
$1-F(\rho,\sigma)\le d_{tr}(\rho,\sigma)$. The Fuchs–Caves measurement turns the fidelity
into a Bhattacharyya coefficient, classically $1-B(p,q)\le d_{TV}(p,q)$, and no measurement
exceeds the trace distance (Theorem 1.13).

Source: Trivedi, NAT3045 (2026), Preliminaries, Eq. (1.3), left inequality. -/
theorem one_sub_rootFidelity_le_traceDistance {ρ σ : Matrix A A ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1) :
    1 - rootFidelity ρ σ ≤ traceDistance ρ σ := by
  set e := Fintype.equivFin A
  have htr {τ : Matrix A A ℂ} (hτ : τ.trace = 1) : (τ.submatrix e.symm e.symm).trace = 1 := by
    rw [← hτ, ← reindex_apply, trace_reindex]
  have h := one_sub_rootFidelity_le_traceDistance_fin (hρ.submatrix e.symm)
    (hσ.submatrix e.symm) (htr hρ1) (htr hσ1)
  rwa [rootFidelity_submatrix_equiv e hρ hσ,
    traceDistance_submatrix_equiv e.symm hρ.isHermitian hσ.isHermitian] at h

end Matrix
