/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Kronecker.PiKronecker
public import QICLean.Entropy.VonNeumann.Entropy
import QICLean.Entropy.Relative.EffectRelativeEntropy
import QICLean.Algebra.Kronecker.KroneckerFactorPositivity
import QICLean.Analysis.FunctionalCalculus.CfcKronecker
import QICLean.Analysis.FunctionalCalculus.TraceCFC
import QICLean.Channel.Dilation.Stinespring
import QICLean.Entropy.Relative.RelativeEntropyDataProcessing
import QICLean.Entropy.Relative.RelativeEntropyUnitaryInvariance

/-!
# CPTP data processing and tensor additivity for quantum relative entropy

This module establishes two core properties of `quantumRelativeEntropy` on the
finite support domain `ker σ ⊆ ker ρ`, without positive definiteness
assumptions:

* CPTP data processing (`Matrix.quantumRelativeEntropy_map_le_of_ker_le`): for
  any rectangular CPTP map `T` on a nonempty input space and positive
  semidefinite `ρ, σ` with `ker σ ⊆ ker ρ`,
  `quantumRelativeEntropy (T ρ) (T σ) ≤ quantumRelativeEntropy ρ σ`.
* Tensor-product and `N`-fold tensor-power additivity
  (`Matrix.quantumRelativeEntropy_kronecker_of_ker_le`,
  `Matrix.quantumRelativeEntropy_piKronecker_of_ker_le`), together with kernel
  inclusion transport (`Matrix.ker_kronecker_le`, `Matrix.ker_piKronecker_le`).

## Scope and support conventions

**Scope restriction (finite support domain):** `quantumRelativeEntropy` uses
the totalized logarithm `log 0 = 0`, which equals the Umegaki relative entropy
`S(ρ | σ)` precisely when `ker σ ⊆ ker ρ`. The relative-entropy inequalities
and identities in this module (`Matrix.quantumRelativeEntropy_map_le_of_ker_le`,
`Matrix.quantumRelativeEntropy_kronecker_of_ker_le`, and
`Matrix.quantumRelativeEntropy_piKronecker_of_ker_le`) assume `ker σ ⊆ ker ρ`
(with no invertibility assumption on `ρ` or `σ`), the exact domain where the
source quantities are finite. See
`docs/paper-gaps/wolf_ch8_petz_reverse_and_stein_domain.tex`.

## Main results

* `Matrix.quantumRelativeEntropy_map_le_of_ker_le` — CPTP data processing for
  `quantumRelativeEntropy` on `ker σ ⊆ ker ρ`.
* `Matrix.ker_kronecker_le`, `Matrix.ker_piKronecker_le` — tensor products and
  tensor powers preserve kernel inclusions of positive semidefinite matrices.
* `Matrix.quantumRelativeEntropy_kronecker_of_ker_le`,
  `Matrix.quantumRelativeEntropy_piKronecker_of_ker_le` — additivity of
  `quantumRelativeEntropy` under tensor products and `N`-fold tensor powers on
  `ker σ ⊆ ker ρ`.

## References

* M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 8, Section 8.5,
  `Notes/WolfNoteTexSource/ch08_distance_measures.tex`, lines 597–621.
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix

noncomputable section

namespace Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-! ### CPTP data processing for `quantumRelativeEntropy` -/

/-- **CPTP data processing for quantum relative entropy on `ker σ ⊆ ker ρ`.**
For a rectangular CPTP map `T : M_m(ℂ) → M_n(ℂ)` with nonempty input space and
positive semidefinite `ρ, σ` with `ker σ ⊆ ker ρ`,
`quantumRelativeEntropy (T ρ) (T σ) ≤ quantumRelativeEntropy ρ σ`. -/
theorem quantumRelativeEntropy_map_le_of_ker_le [Nonempty m]
    {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hT : IsChannel T)
    {ρ σ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hsupp : ∀ v : m → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) :
    quantumRelativeEntropy (T ρ) (T σ) ≤ quantumRelativeEntropy ρ σ := by
  obtain ⟨r, K, hK, hnorm⟩ := hT.exists_kraus_normalized
  let V := stinespringV K
  have hV : Vᴴ * V = 1 := by rw [stinespringV_conjTranspose_mul, hnorm]
  have hr : Nonempty (Fin r) := by
    by_contra h
    have : IsEmpty (Fin r) := not_nonempty_iff.mp h
    have he := congrArg (fun M : Matrix m m ℂ ↦ M (Classical.choice ‹Nonempty m›)
      (Classical.choice ‹Nonempty m›)) hV
    simp [Matrix.mul_apply] at he
  have hT_eq : ∀ X : Matrix m m ℂ, T X = partialTraceRight (V * X * Vᴴ) := fun X ↦ by
    rw [hK X]
    ext i j
    exact stinespring_schrodinger_representation K X i j
  have hsuppV :
      ∀ v : n × Fin r → ℂ, (V * σ * Vᴴ) *ᵥ v = 0 → (V * ρ * Vᴴ) *ᵥ v = 0 := by
    intro v hv
    have h1 : σ *ᵥ (Vᴴ *ᵥ v) = 0 := by
      have := congrArg (Vᴴ *ᵥ ·) hv
      simpa [mulVec_mulVec, ← Matrix.mul_assoc, hV] using this
    have h2 := hsupp _ h1
    simp [← mulVec_mulVec, h2]
  rw [hT_eq ρ, hT_eq σ]
  have hdp := quantumRelativeEntropy_partialTraceRight_le_general_support
    (hρ.mul_mul_conjTranspose_same V) (hσ.mul_mul_conjTranspose_same V) hsuppV
  rwa [quantumRelativeEntropy_conj_isometry hρ.isHermitian hσ.isHermitian V hV] at hdp

/-! ### Kernel inclusions under tensor products -/

private lemma cfc_posSemidef_of_eigenvalues {A : Matrix m m ℂ} (hA : A.IsHermitian)
    {f : ℝ → ℝ} (hf : ∀ i : m, 0 ≤ f (hA.eigenvalues i)) :
    (cfc f A).PosSemidef := by
  rw [hA.cfc_eq, hA.cfc_form f]
  have hdiag : (diagonal (fun i ↦ (f (hA.eigenvalues i) : ℂ))).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i ↦ by exact_mod_cast hf i
  simpa [star_eq_conjTranspose] using
    hdiag.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix m m ℂ)

private lemma cfc_eq_of_eigenvalues {A : Matrix m m ℂ} (hA : A.IsHermitian)
    {f g : ℝ → ℝ} (hfg : ∀ i : m, f (hA.eigenvalues i) = g (hA.eigenvalues i)) :
    cfc f A = cfc g A := by
  rw [hA.cfc_eq, hA.cfc_eq, hA.cfc_form f, hA.cfc_form g]
  congr 2
  ext i j
  simp [diagonal_apply, hfg]

omit [DecidableEq m] in
private lemma posSemidef_exists_le_smul_of_ker_le {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hsupp : ∀ v : m → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ρ ≤ c • σ := by
  classical
  let s : Finset m := Finset.univ.filter fun j ↦ 0 < hσ.isHermitian.eigenvalues j
  by_cases hs : s.Nonempty
  · let μ₀ : ℝ := s.inf' hs hσ.isHermitian.eigenvalues
    have hμ₀_pos : 0 < μ₀ := by
      obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' hs hσ.isHermitian.eigenvalues
      change 0 < s.inf' hs hσ.isHermitian.eigenvalues
      rw [hjeq]
      exact (Finset.mem_filter.mp hj).2
    let M : ℝ := ∑ i : m, hρ.isHermitian.eigenvalues i
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ hρ.eigenvalues_nonneg i
    refine ⟨M / μ₀, div_nonneg hM_nn hμ₀_pos.le, ?_⟩
    let ind : ℝ → ℝ := fun x ↦ if x = 0 then 0 else 1
    let P : Matrix m m ℂ := cfc ind σ
    have hPh : P.IsHermitian := (cfc_posSemidef_of_eigenvalues hσ.isHermitian fun j ↦ by
      simp only [ind]; split_ifs <;> norm_num).isHermitian
    have hP_le : μ₀ • P ≤ σ := by
      rw [Matrix.le_iff]
      have heq : σ - μ₀ • P = cfc (fun x : ℝ ↦ x - μ₀ • ind x) σ := by
        rw [cfc_sub (fun x : ℝ ↦ x) (fun x : ℝ ↦ μ₀ • ind x) σ
          (σ.finite_real_spectrum.continuousOn _) (σ.finite_real_spectrum.continuousOn _),
          cfc_id' ℝ σ (isSelfAdjoint_iff.mpr hσ.isHermitian),
          cfc_smul μ₀ ind σ (σ.finite_real_spectrum.continuousOn _)]
      rw [heq]
      refine cfc_posSemidef_of_eigenvalues hσ.isHermitian fun j ↦ ?_
      simp only [smul_eq_mul]
      rcases (hσ.eigenvalues_nonneg j).eq_or_lt with hj0 | hjpos
      · simp [ind, ← hj0]
      · simp only [ind, hjpos.ne', ↓reduceIte, mul_one, sub_nonneg]
        exact Finset.inf'_le hσ.isHermitian.eigenvalues
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjpos⟩)
    have hρ_le_M : ρ ≤ M • (1 : Matrix m m ℂ) := by
      rw [Matrix.le_iff]
      have heq : M • (1 : Matrix m m ℂ) - ρ = cfc (fun x : ℝ ↦ M - x) ρ := by
        rw [cfc_sub (fun _ : ℝ ↦ M) (fun x : ℝ ↦ x) ρ
          (ρ.finite_real_spectrum.continuousOn _) (ρ.finite_real_spectrum.continuousOn _),
          cfc_id' ℝ ρ (isSelfAdjoint_iff.mpr hρ.isHermitian),
          show (fun _ : ℝ ↦ M) = fun _ : ℝ ↦ M • (1 : ℝ) by ext; simp,
          cfc_smul M (fun _ : ℝ ↦ (1 : ℝ)) ρ (ρ.finite_real_spectrum.continuousOn _),
          cfc_const_one ℝ ρ]
      rw [heq]
      refine cfc_posSemidef_of_eigenvalues hρ.isHermitian fun i ↦ ?_
      have hle : hρ.isHermitian.eigenvalues i ≤ M :=
        Finset.single_le_sum (fun k _ ↦ hρ.eigenvalues_nonneg k) (Finset.mem_univ i)
      linarith
    have hρP : ρ * (1 - P) = 0 := by
      have hσQ : σ * (1 - P) = 0 := by
        have h1 : (1 : Matrix m m ℂ) - P = cfc (fun x : ℝ ↦ 1 - ind x) σ := by
          rw [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) ind σ
            (σ.finite_real_spectrum.continuousOn _) (σ.finite_real_spectrum.continuousOn _),
            cfc_const_one ℝ σ]
        rw [h1]
        conv_lhs => lhs; rw [← cfc_id' ℝ σ (isSelfAdjoint_iff.mpr hσ.isHermitian)]
        rw [← cfc_mul (fun x : ℝ ↦ x) (fun x : ℝ ↦ 1 - ind x) σ
            (σ.finite_real_spectrum.continuousOn _) (σ.finite_real_spectrum.continuousOn _),
          cfc_eq_of_eigenvalues hσ.isHermitian (g := fun _ ↦ 0) fun j ↦ by
            by_cases hj : hσ.isHermitian.eigenvalues j = 0 <;> simp [ind, hj],
          cfc_const_zero ℝ σ]
      ext i j
      have hcol : (ρ * (1 - P)) *ᵥ Pi.single j 1 = 0 := by
        rw [← mulVec_mulVec]
        apply hsupp
        rw [mulVec_mulVec, hσQ, zero_mulVec]
      have h := congrFun hcol i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h
    have hPρP : P * ρ * P = ρ := by
      have hR : ρ * P = ρ := by
        have := sub_eq_zero.mp (by simpa [Matrix.mul_sub, Matrix.mul_one] using hρP)
        exact this.symm
      have hL : P * ρ = ρ := by
        have := congrArg Matrix.conjTranspose hR
        simpa [conjTranspose_mul, hρ.isHermitian.eq, hPh.eq] using this
      rw [hL, hR]
    have hP2 : P * P = P := by
      rw [← cfc_mul ind ind σ
        (σ.finite_real_spectrum.continuousOn _) (σ.finite_real_spectrum.continuousOn _)]
      exact cfc_eq_of_eigenvalues hσ.isHermitian fun j ↦ by
        by_cases hj : hσ.isHermitian.eigenvalues j = 0 <;> simp [ind, hj]
    have hρ_le_MP : ρ ≤ M • P := by
      rw [Matrix.le_iff]
      have hdiff : M • P - ρ = P * (M • (1 : Matrix m m ℂ) - ρ) * Pᴴ := by
        rw [hPh.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hP2, hPρP]
      rw [hdiff]
      exact (Matrix.le_iff.mp hρ_le_M).mul_mul_conjTranspose_same P
    have hMP_le : M • P ≤ (M / μ₀) • σ := by
      have h1 : (M / μ₀) • (μ₀ • P) ≤ (M / μ₀) • σ := by
        rw [Matrix.le_iff, ← smul_sub]
        exact (Matrix.le_iff.mp hP_le).smul (div_nonneg hM_nn hμ₀_pos.le)
      rwa [smul_smul, div_mul_cancel₀ M hμ₀_pos.ne'] at h1
    exact hρ_le_MP.trans hMP_le
  · refine ⟨0, le_rfl, ?_⟩
    have hσ0 : σ = 0 := by
      rw [← cfc_id ℝ σ (isSelfAdjoint_iff.mpr hσ.isHermitian)]
      have hev : ∀ j, hσ.isHermitian.eigenvalues j = 0 := fun j ↦ by
        rcases (hσ.eigenvalues_nonneg j).eq_or_lt with hj0 | hjpos
        · exact hj0.symm
        · exact absurd ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjpos⟩⟩ hs
      rw [cfc_eq_of_eigenvalues hσ.isHermitian (g := fun _ ↦ 0) fun j ↦ by simp [hev j],
        cfc_const_zero ℝ σ]
    have hρ0 : ρ = 0 := by
      ext i j
      have hcol : ρ *ᵥ Pi.single j 1 = 0 := hsupp _ (by rw [hσ0, zero_mulVec])
      have h := congrFun hcol i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h
    simp [hρ0]

omit [DecidableEq m] [DecidableEq n] in
/-- Tensor products preserve kernel inclusions of positive semidefinite matrices. -/
theorem ker_kronecker_le {ρ₁ σ₁ : Matrix m m ℂ} {ρ₂ σ₂ : Matrix n n ℂ}
    (hρ₁ : ρ₁.PosSemidef) (hσ₁ : σ₁.PosSemidef)
    (hρ₂ : ρ₂.PosSemidef) (hσ₂ : σ₂.PosSemidef)
    (h₁ : ∀ v : m → ℂ, σ₁ *ᵥ v = 0 → ρ₁ *ᵥ v = 0)
    (h₂ : ∀ w : n → ℂ, σ₂ *ᵥ w = 0 → ρ₂ *ᵥ w = 0) :
    ∀ v : m × n → ℂ,
      (σ₁ ⊗ₖ σ₂) *ᵥ v = 0 → (ρ₁ ⊗ₖ ρ₂) *ᵥ v = 0 := by
  classical
  obtain ⟨c₁, hc₁, hle₁⟩ := posSemidef_exists_le_smul_of_ker_le hρ₁ hσ₁ h₁
  obtain ⟨c₂, hc₂, hle₂⟩ := posSemidef_exists_le_smul_of_ker_le hρ₂ hσ₂ h₂
  have hle : ρ₁ ⊗ₖ ρ₂ ≤ (c₁ * c₂) • (σ₁ ⊗ₖ σ₂) := by
    rw [Matrix.le_iff]
    have hdiff : (c₁ * c₂) • (σ₁ ⊗ₖ σ₂) - ρ₁ ⊗ₖ ρ₂ =
        (c₁ • σ₁ - ρ₁) ⊗ₖ (c₂ • σ₂) +
          ρ₁ ⊗ₖ (c₂ • σ₂ - ρ₂) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, kronecker_apply,
        Complex.real_smul, Complex.ofReal_mul]
      ring
    rw [hdiff]
    exact ((Matrix.le_iff.mp hle₁).kronecker (hσ₂.smul hc₂)).add
      (hρ₁.kronecker (Matrix.le_iff.mp hle₂))
  intro v hv
  have hq_nn : (0 : ℂ) ≤ star v ⬝ᵥ ((ρ₁ ⊗ₖ ρ₂) *ᵥ v) :=
    (hρ₁.kronecker hρ₂).dotProduct_mulVec_nonneg v
  have hq_le : star v ⬝ᵥ ((ρ₁ ⊗ₖ ρ₂) *ᵥ v) ≤ 0 := by
    have hnn := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg v
    have hsm : ((c₁ * c₂) • (σ₁ ⊗ₖ σ₂)) *ᵥ v = 0 := by
      have hpull :
          ((c₁ * c₂) • (σ₁ ⊗ₖ σ₂)) *ᵥ v =
            (c₁ * c₂) • ((σ₁ ⊗ₖ σ₂) *ᵥ v) := by
        ext p
        simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, Complex.real_smul,
          Finset.mul_sum, mul_assoc]
      rw [hpull, hv, smul_zero]
    rw [sub_mulVec, hsm, zero_sub, dotProduct_neg] at hnn
    exact neg_nonneg.mp hnn
  exact (hρ₁.kronecker hρ₂).dotProduct_mulVec_zero_iff.mp (le_antisymm hq_le hq_nn)

omit [DecidableEq m] in
/-- Finite tensor powers preserve kernel inclusions of positive semidefinite
matrices. -/
theorem ker_piKronecker_le {ρ σ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hsupp : ∀ v : m → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) (N : ℕ) :
    ∀ v : (Fin N → m) → ℂ,
      (piKronecker (fun _ : Fin N ↦ σ)) *ᵥ v = 0 →
      (piKronecker (fun _ : Fin N ↦ ρ)) *ᵥ v = 0 := by
  classical
  induction N with
  | zero =>
    intro v hv
    have h1 : ∀ A : Matrix m m ℂ, piKronecker (fun _ : Fin 0 ↦ A) = 1 := fun A ↦ by
      ext x y
      have hxy : x = y := Subsingleton.elim x y
      subst hxy
      simp
    rw [h1 σ] at hv
    rw [h1 ρ]
    exact hv
  | succ N ih =>
    intro v hv
    let e := Fin.consEquiv (fun _ : Fin (N + 1) ↦ m)
    have hσ_sub : (piKronecker (fun _ : Fin (N + 1) ↦ σ)).submatrix e e =
        σ ⊗ₖ piKronecker (fun _ : Fin N ↦ σ) := piKronecker_submatrix_cons _
    have hρ_sub : (piKronecker (fun _ : Fin (N + 1) ↦ ρ)).submatrix e e =
        ρ ⊗ₖ piKronecker (fun _ : Fin N ↦ ρ) := piKronecker_submatrix_cons _
    have hv' : (σ ⊗ₖ piKronecker (fun _ : Fin N ↦ σ)) *ᵥ (v ∘ e) = 0 := by
      rw [← hσ_sub]
      funext p
      have h := congrFun hv (e p)
      change ∑ q, (piKronecker (fun _ : Fin (N + 1) ↦ σ)) (e p) (e q) * v (e q) = 0
      rw [Fintype.sum_equiv e (fun q ↦ (piKronecker (fun _ : Fin (N + 1) ↦ σ)) (e p) (e q) *
        v (e q))
        (fun y ↦ (piKronecker (fun _ : Fin (N + 1) ↦ σ)) (e p) y * v y)
        (fun _ ↦ rfl)]
      exact h
    have hρv' := ker_kronecker_le hρ hσ (piKronecker_posSemidef _ fun _ ↦ hρ)
      (piKronecker_posSemidef _ fun _ ↦ hσ) hsupp ih (v ∘ e) hv'
    rw [← hρ_sub] at hρv'
    funext x
    have h := congrFun hρv' (e.symm x)
    change ∑ y, (piKronecker (fun _ : Fin (N + 1) ↦ ρ)) x y * v y = 0
    rw [← Fintype.sum_equiv e
        (fun q ↦ (piKronecker (fun _ : Fin (N + 1) ↦ ρ)) x (e q) * v (e q))
      (fun y ↦ (piKronecker (fun _ : Fin (N + 1) ↦ ρ)) x y * v y) (fun _ ↦ rfl)]
    simpa [Matrix.mulVec, dotProduct] using h

/-! ### Tensor additivity of `quantumRelativeEntropy` -/

/-- If `ker σᵢ ⊆ ker ρᵢ`, then
`tr[(ρ₁ ⊗ ρ₂) log(σ₁ ⊗ σ₂)] = tr[ρ₂] tr[ρ₁ log σ₁] + tr[ρ₁] tr[ρ₂ log σ₂]`: the support projections
in the logarithm of `σ₁ ⊗ σ₂` are absorbed by `ρ₁` and `ρ₂`. -/
private lemma re_trace_kronecker_mul_log_kronecker
    {ρ₁ σ₁ : Matrix m m ℂ} {ρ₂ σ₂ : Matrix n n ℂ}
    (hρ₁ : ρ₁.PosSemidef) (hσ₁ : σ₁.PosSemidef)
    (hρ₂ : ρ₂.PosSemidef) (hσ₂ : σ₂.PosSemidef)
    (h₁ : ∀ v : m → ℂ, σ₁ *ᵥ v = 0 → ρ₁ *ᵥ v = 0)
    (h₂ : ∀ w : n → ℂ, σ₂ *ᵥ w = 0 → ρ₂ *ᵥ w = 0) :
    ((ρ₁ ⊗ₖ ρ₂) * CFC.log (σ₁ ⊗ₖ σ₂)).trace.re =
      ρ₂.trace.re * (ρ₁ * CFC.log σ₁).trace.re +
        ρ₁.trace.re * (ρ₂ * CFC.log σ₂).trace.re := by
  have him₁ : ρ₁.trace.im = 0 := (Complex.nonneg_iff.mp hρ₁.trace_nonneg).2.symm
  have him₂ : ρ₂.trace.im = 0 := (Complex.nonneg_iff.mp hρ₂.trace_nonneg).2.symm
  rw [log_kronecker_posSemidef hσ₁ hσ₂, Matrix.mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul,
    hσ₁.isHermitian.mul_supportProj_eq_self_of_mulVec_kernel_le h₁,
    hσ₂.isHermitian.mul_supportProj_eq_self_of_mulVec_kernel_le h₂,
    trace_add, trace_kronecker, trace_kronecker, Complex.add_re, Complex.mul_re, Complex.mul_re,
    him₁, him₂]
  ring

/-- **Additivity of quantum relative entropy under tensor products on
`ker σᵢ ⊆ ker ρᵢ`.** Positive definiteness is not required. -/
theorem quantumRelativeEntropy_kronecker_of_ker_le
    {ρ₁ σ₁ : Matrix m m ℂ} {ρ₂ σ₂ : Matrix n n ℂ}
    (hρ₁ : ρ₁.PosSemidef) (hσ₁ : σ₁.PosSemidef)
    (hρ₂ : ρ₂.PosSemidef) (hσ₂ : σ₂.PosSemidef)
    (h₁ : ∀ v : m → ℂ, σ₁ *ᵥ v = 0 → ρ₁ *ᵥ v = 0)
    (h₂ : ∀ w : n → ℂ, σ₂ *ᵥ w = 0 → ρ₂ *ᵥ w = 0) :
    quantumRelativeEntropy (ρ₁ ⊗ₖ ρ₂) (σ₁ ⊗ₖ σ₂) =
      ρ₂.trace.re * quantumRelativeEntropy ρ₁ σ₁ +
        ρ₁.trace.re * quantumRelativeEntropy ρ₂ σ₂ := by
  rw [quantumRelativeEntropy_eq_trace_mul_log_sub, quantumRelativeEntropy_eq_trace_mul_log_sub,
    quantumRelativeEntropy_eq_trace_mul_log_sub,
    re_trace_kronecker_mul_log_kronecker hρ₁ hρ₁ hρ₂ hρ₂ (fun _ h ↦ h) (fun _ h ↦ h),
    re_trace_kronecker_mul_log_kronecker hρ₁ hσ₁ hρ₂ hσ₂ h₁ h₂]
  ring

/-- **Additivity of quantum relative entropy under `N`-fold tensor powers.** -/
theorem quantumRelativeEntropy_piKronecker_of_ker_le {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ : σ.PosSemidef)
    (hsupp : ∀ v : m → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) (N : ℕ) :
    quantumRelativeEntropy (piKronecker (fun _ : Fin N ↦ ρ))
      (piKronecker (fun _ : Fin N ↦ σ)) = (N : ℝ) * quantumRelativeEntropy ρ σ := by
  induction N with
  | zero =>
    have h1 : ∀ A : Matrix m m ℂ, piKronecker (fun _ : Fin 0 ↦ A) = 1 := fun A ↦ by
      ext x y
      have hxy : x = y := Subsingleton.elim x y
      subst hxy
      simp
    simp [h1]
  | succ N ih =>
    let e := Fin.consEquiv (fun _ : Fin (N + 1) ↦ m)
    have hρN := piKronecker_posSemidef (fun _ : Fin N ↦ ρ) (fun _ ↦ hρ)
    have hσN := piKronecker_posSemidef (fun _ : Fin N ↦ σ) (fun _ ↦ hσ)
    have hρS := piKronecker_posSemidef (fun _ : Fin (N + 1) ↦ ρ) (fun _ ↦ hρ)
    have hσS := piKronecker_posSemidef (fun _ : Fin (N + 1) ↦ σ) (fun _ ↦ hσ)
    have hre := quantumRelativeEntropy_submatrix_equiv hρS.isHermitian hσS.isHermitian e.symm
    simp only [Equiv.symm_symm] at hre
    rw [← hre, show (piKronecker (fun _ : Fin (N + 1) ↦ ρ)).submatrix e e =
        ρ ⊗ₖ piKronecker (fun _ : Fin N ↦ ρ) from piKronecker_submatrix_cons _,
      show (piKronecker (fun _ : Fin (N + 1) ↦ σ)).submatrix e e =
        σ ⊗ₖ piKronecker (fun _ : Fin N ↦ σ) from piKronecker_submatrix_cons _,
      quantumRelativeEntropy_kronecker_of_ker_le hρ hσ hρN hσN hsupp
      (ker_piKronecker_le hρ hσ hsupp N), ih]
    have htrN : (piKronecker (fun _ : Fin N ↦ ρ)).trace.re = 1 := by
      simp [trace_piKronecker, hρ1]
    have htr1 : ρ.trace.re = 1 := by simp [hρ1]
    rw [htrN, htr1]
    push_cast
    ring

end Matrix
