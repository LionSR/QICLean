/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.FunctionalCalculus.FiniteKroneckerPowers
public import QICLean.Channel.Dilation.EnvironmentDilation
public import QICLean.Entropy.Relative.EffectRelativeEntropy
public import QICLean.Entropy.Relative.Relations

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

private lemma log_conj_unitary_diagonal {k : Type*} [Fintype k] [DecidableEq k]
    (U : unitaryGroup k ℂ) (d : k → ℝ) :
    CFC.log ((U : Matrix k k ℂ) * diagonal (fun i ↦ (d i : ℂ)) * (U : Matrix k k ℂ)ᴴ) =
      (U : Matrix k k ℂ) * diagonal (fun i ↦ (Real.log (d i) : ℂ)) *
        (U : Matrix k k ℂ)ᴴ := by
  have hd_h : (diagonal (fun i ↦ (d i : ℂ))).IsHermitian :=
    isHermitian_diagonal_iff.mpr fun i ↦ Complex.conj_ofReal (d i)
  rw [CFC.log, ← star_eq_conjTranspose, cfc_conj_unitary hd_h Real.log U,
    star_eq_conjTranspose, cfc_diagonal d Real.log ((Set.finite_range d).continuousOn _)]

private lemma re_trace_mul_log_eq_sum_eigenvalues {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) :
    (ρ * CFC.log ρ).trace.re =
      ∑ i : m, hρ.isHermitian.eigenvalues i * Real.log (hρ.isHermitian.eigenvalues i) := by
  have h := vonNeumannEntropy_eq_neg_trace_mul_log hρ.isHermitian
  rw [vonNeumannEntropy] at h
  simp only [Real.negMulLog, Finset.sum_neg_distrib, neg_mul] at h
  linarith

private lemma re_trace_eq_sum_eigenvalues {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian) :
    ρ.trace.re = ∑ i : m, hρ.eigenvalues i := by
  have h := hρ.trace_cfc_eq_sum_re id
  rw [hρ.cfc_id, RCLike.re_eq_complex_re] at h
  exact h

private lemma sum_normSq_unitary_mul_row {k : Type*} [Fintype k] [DecidableEq k]
    (A B : unitaryGroup k ℂ) (i : k) :
    ∑ j : k, Complex.normSq (((A : Matrix k k ℂ)ᴴ * (B : Matrix k k ℂ)) i j) = 1 := by
  let M : Matrix k k ℂ := (A : Matrix k k ℂ)ᴴ * (B : Matrix k k ℂ)
  have hM : M * Mᴴ = 1 := by
    have hAr : (A : Matrix k k ℂ)ᴴ * (A : Matrix k k ℂ) = 1 := by
      simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem A.property
    have hBr : (B : Matrix k k ℂ) * (B : Matrix k k ℂ)ᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem B.property
    simp only [M, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (B : Matrix k k ℂ) (B : Matrix k k ℂ)ᴴ, hBr, Matrix.one_mul, hAr]
  have hii := congrArg (fun Z : Matrix k k ℂ ↦ (Z i i).re) hM
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
    Complex.re_sum] at hii
  rw [← hii]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change Complex.normSq (M i j) = (M i j * star (M i j)).re
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

set_option linter.longDeclaration false in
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
  let U₁ := hρ₁.isHermitian.eigenvectorUnitary
  let U₂ := hρ₂.isHermitian.eigenvectorUnitary
  let V₁ := hσ₁.isHermitian.eigenvectorUnitary
  let V₂ := hσ₂.isHermitian.eigenvectorUnitary
  let U : unitaryGroup (m × n) ℂ :=
    ⟨(U₁ : Matrix m m ℂ) ⊗ₖ (U₂ : Matrix n n ℂ),
      kronecker_mem_unitary U₁.property U₂.property⟩
  let V : unitaryGroup (m × n) ℂ :=
    ⟨(V₁ : Matrix m m ℂ) ⊗ₖ (V₂ : Matrix n n ℂ),
      kronecker_mem_unitary V₁.property V₂.property⟩
  let evρ₁ := hρ₁.isHermitian.eigenvalues
  let evρ₂ := hρ₂.isHermitian.eigenvalues
  let evσ₁ := hσ₁.isHermitian.eigenvalues
  let evσ₂ := hσ₂.isHermitian.eigenvalues
  let dρ : m × n → ℝ := fun p ↦ evρ₁ p.1 * evρ₂ p.2
  let dσ : m × n → ℝ := fun q ↦ evσ₁ q.1 * evσ₂ q.2
  have hspec_ρ : ρ₁ ⊗ₖ ρ₂ = (U : Matrix (m × n) (m × n) ℂ) *
      diagonal (fun p ↦ (dρ p : ℂ)) * (U : Matrix (m × n) (m × n) ℂ)ᴴ := by
    have h1 : ρ₁ = (U₁ : Matrix m m ℂ) * diagonal (fun i ↦ (evρ₁ i : ℂ)) *
        (U₁ : Matrix m m ℂ)ᴴ := by
      conv_lhs => rw [hρ₁.isHermitian.spectral_theorem]
      rfl
    have h2 : ρ₂ = (U₂ : Matrix n n ℂ) * diagonal (fun j ↦ (evρ₂ j : ℂ)) *
        (U₂ : Matrix n n ℂ)ᴴ := by
      conv_lhs => rw [hρ₂.isHermitian.spectral_theorem]
      rfl
    have hdρ : diagonal (fun p ↦ (dρ p : ℂ)) =
        diagonal (fun i ↦ (evρ₁ i : ℂ)) ⊗ₖ diagonal (fun j ↦ (evρ₂ j : ℂ)) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      by_cases hi : i₁ = j₁ <;> by_cases hj : i₂ = j₂ <;>
        simp [dρ, hi, hj]
    conv_lhs => rw [h1, h2]
    change _ = ((U₁ : Matrix m m ℂ) ⊗ₖ (U₂ : Matrix n n ℂ)) *
        diagonal (fun p ↦ (dρ p : ℂ)) *
      ((U₁ : Matrix m m ℂ) ⊗ₖ (U₂ : Matrix n n ℂ))ᴴ
    rw [hdρ, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
  have hspec_σ : σ₁ ⊗ₖ σ₂ = (V : Matrix (m × n) (m × n) ℂ) *
      diagonal (fun q ↦ (dσ q : ℂ)) * (V : Matrix (m × n) (m × n) ℂ)ᴴ := by
    have h1 : σ₁ = (V₁ : Matrix m m ℂ) * diagonal (fun i ↦ (evσ₁ i : ℂ)) *
        (V₁ : Matrix m m ℂ)ᴴ := by
      conv_lhs => rw [hσ₁.isHermitian.spectral_theorem]
      rfl
    have h2 : σ₂ = (V₂ : Matrix n n ℂ) * diagonal (fun j ↦ (evσ₂ j : ℂ)) *
        (V₂ : Matrix n n ℂ)ᴴ := by
      conv_lhs => rw [hσ₂.isHermitian.spectral_theorem]
      rfl
    have hdσ : diagonal (fun q ↦ (dσ q : ℂ)) =
        diagonal (fun i ↦ (evσ₁ i : ℂ)) ⊗ₖ diagonal (fun j ↦ (evσ₂ j : ℂ)) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      by_cases hi : i₁ = j₁ <;> by_cases hj : i₂ = j₂ <;>
        simp [dσ, hi, hj]
    conv_lhs => rw [h1, h2]
    change _ = ((V₁ : Matrix m m ℂ) ⊗ₖ (V₂ : Matrix n n ℂ)) *
        diagonal (fun q ↦ (dσ q : ℂ)) *
      ((V₁ : Matrix m m ℂ) ⊗ₖ (V₂ : Matrix n n ℂ))ᴴ
    rw [hdσ, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
  have hUl : (U : Matrix (m × n) (m × n) ℂ)ᴴ * (U : Matrix (m × n) (m × n) ℂ) = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem U.property
  have hterm1 : ((ρ₁ ⊗ₖ ρ₂) * CFC.log (ρ₁ ⊗ₖ ρ₂)).trace.re =
      ρ₂.trace.re * (ρ₁ * CFC.log ρ₁).trace.re +
        ρ₁.trace.re * (ρ₂ * CFC.log ρ₂).trace.re := by
    rw [hspec_ρ, log_conj_unitary_diagonal U dρ]
    have hcyc : ((U : Matrix (m × n) (m × n) ℂ) * diagonal (fun p ↦ (dρ p : ℂ)) *
        (U : Matrix (m × n) (m × n) ℂ)ᴴ * ((U : Matrix (m × n) (m × n) ℂ) *
        diagonal (fun p ↦ (Real.log (dρ p) : ℂ)) *
          (U : Matrix (m × n) (m × n) ℂ)ᴴ)).trace =
        (diagonal (fun p ↦ ((dρ p * Real.log (dρ p) : ℝ) : ℂ))).trace := by
      calc _ = ((U : Matrix (m × n) (m × n) ℂ) * (diagonal (fun p ↦ (dρ p : ℂ)) *
              ((U : Matrix (m × n) (m × n) ℂ)ᴴ * (U : Matrix (m × n) (m × n) ℂ)) *
              diagonal (fun p ↦ (Real.log (dρ p) : ℂ))) *
              (U : Matrix (m × n) (m × n) ℂ)ᴴ).trace := by
            simp only [Matrix.mul_assoc]
        _ = (diagonal (fun p ↦ (dρ p : ℂ)) *
              diagonal (fun p ↦ (Real.log (dρ p) : ℂ))).trace := by
            rw [trace_mul_cycle, hUl, Matrix.one_mul, Matrix.mul_one]
        _ = _ := by
            rw [diagonal_mul_diagonal]
            congr 1; ext p q; simp [diagonal_apply]
    rw [hcyc, trace_diagonal, Complex.re_sum, Fintype.sum_prod_type]
    have hsplit : ∀ i₁ i₂, ((dρ (i₁, i₂) * Real.log (dρ (i₁, i₂)) : ℝ) : ℂ).re =
        evρ₂ i₂ * (evρ₁ i₁ * Real.log (evρ₁ i₁)) +
          evρ₁ i₁ * (evρ₂ i₂ * Real.log (evρ₂ i₂)) := by
      intro i₁ i₂
      rw [Complex.ofReal_re]
      simp only [dρ]
      by_cases h1 : evρ₁ i₁ = 0
      · simp [h1]
      · by_cases h2 : evρ₂ i₂ = 0
        · simp [h2]
        · rw [Real.log_mul h1 h2]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [re_trace_mul_log_eq_sum_eigenvalues hρ₁, re_trace_mul_log_eq_sum_eigenvalues hρ₂,
      re_trace_eq_sum_eigenvalues hρ₁.isHermitian,
      re_trace_eq_sum_eigenvalues hρ₂.isHermitian]
    simp only [Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
  let W₁ : Matrix m m ℂ := (U₁ : Matrix m m ℂ)ᴴ * (V₁ : Matrix m m ℂ)
  let W₂ : Matrix n n ℂ := (U₂ : Matrix n n ℂ)ᴴ * (V₂ : Matrix n n ℂ)
  let W : Matrix (m × n) (m × n) ℂ :=
    (U : Matrix (m × n) (m × n) ℂ)ᴴ * (V : Matrix (m × n) (m × n) ℂ)
  have hW_eq : W = W₁ ⊗ₖ W₂ := by
    change ((U₁ : Matrix m m ℂ) ⊗ₖ (U₂ : Matrix n n ℂ))ᴴ *
        ((V₁ : Matrix m m ℂ) ⊗ₖ (V₂ : Matrix n n ℂ)) = W₁ ⊗ₖ W₂
    rw [conjTranspose_kronecker, ← mul_kronecker_mul]
  let P₁ : m → m → ℝ := fun i j ↦ Complex.normSq (W₁ i j)
  let P₂ : n → n → ℝ := fun i j ↦ Complex.normSq (W₂ i j)
  have hP₁_row : ∀ i, ∑ j : m, P₁ i j = 1 :=
    fun i ↦ sum_normSq_unitary_mul_row U₁ V₁ i
  have hP₂_row : ∀ i, ∑ j : n, P₂ i j = 1 :=
    fun i ↦ sum_normSq_unitary_mul_row U₂ V₂ i
  have hlog₁ : (ρ₁ * CFC.log σ₁).trace.re =
      ∑ i : m, ∑ j : m, evρ₁ i * Real.log (evσ₁ j) * P₁ i j := by
    have h := re_trace_cfc_mul_cfc_eq_double_sum hρ₁.isHermitian hσ₁.isHermitian id Real.log
    rwa [hρ₁.isHermitian.cfc_id, ← hσ₁.isHermitian.cfc_eq, ← CFC.log] at h
  have hlog₂ : (ρ₂ * CFC.log σ₂).trace.re =
      ∑ i : n, ∑ j : n, evρ₂ i * Real.log (evσ₂ j) * P₂ i j := by
    have h := re_trace_cfc_mul_cfc_eq_double_sum hρ₂.isHermitian hσ₂.isHermitian id Real.log
    rwa [hρ₂.isHermitian.cfc_id, ← hσ₂.isHermitian.cfc_eq, ← CFC.log] at h
  have hterm2 : ((ρ₁ ⊗ₖ ρ₂) * CFC.log (σ₁ ⊗ₖ σ₂)).trace.re =
      ρ₂.trace.re * (ρ₁ * CFC.log σ₁).trace.re +
        ρ₁.trace.re * (ρ₂ * CFC.log σ₂).trace.re := by
    rw [hspec_ρ, hspec_σ, log_conj_unitary_diagonal V dσ]
    have hcyc : ((U : Matrix (m × n) (m × n) ℂ) * diagonal (fun p ↦ (dρ p : ℂ)) *
        (U : Matrix (m × n) (m × n) ℂ)ᴴ * ((V : Matrix (m × n) (m × n) ℂ) *
        diagonal (fun q ↦ (Real.log (dσ q) : ℂ)) *
          (V : Matrix (m × n) (m × n) ℂ)ᴴ)).trace =
        (diagonal (fun p ↦ (dρ p : ℂ)) * W *
          diagonal (fun q ↦ (Real.log (dσ q) : ℂ)) * Wᴴ).trace := by
      calc _ = ((U : Matrix (m × n) (m × n) ℂ) * (diagonal (fun p ↦ (dρ p : ℂ)) *
              (U : Matrix (m × n) (m × n) ℂ)ᴴ * ((V : Matrix (m × n) (m × n) ℂ) *
              diagonal (fun q ↦ (Real.log (dσ q) : ℂ)) *
              (V : Matrix (m × n) (m × n) ℂ)ᴴ))).trace := by
            simp only [Matrix.mul_assoc]
        _ = (diagonal (fun p ↦ (dρ p : ℂ)) * (U : Matrix (m × n) (m × n) ℂ)ᴴ *
              ((V : Matrix (m × n) (m × n) ℂ) * diagonal (fun q ↦ (Real.log (dσ q) : ℂ)) *
              (V : Matrix (m × n) (m × n) ℂ)ᴴ) * (U : Matrix (m × n) (m × n) ℂ)).trace :=
            Matrix.trace_mul_comm ..
        _ = _ := by
            simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hcyc]
    have hdiag_sum : (diagonal (fun p ↦ (dρ p : ℂ)) * W *
        diagonal (fun q ↦ (Real.log (dσ q) : ℂ)) * Wᴴ).trace.re =
        ∑ p : m × n, ∑ q : m × n,
          dρ p * Real.log (dσ q) * (P₁ p.1 q.1 * P₂ p.2 q.2) := by
      simp only [Matrix.trace, Matrix.diag]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [Matrix.mul_apply, diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, conjTranspose_apply]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hreorder : ((dρ p : ℂ) * W p q * (Real.log (dσ q) : ℂ)) * star (W p q) =
          (((dρ p * Real.log (dσ q) : ℝ) : ℂ) * (W p q * star (W p q))) := by
        push_cast; ring
      rw [hreorder, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
        hW_eq, kronecker_apply, Complex.normSq_mul]
    rw [hdiag_sum]
    have hsplit : ∀ (p q : m × n),
        dρ p * Real.log (dσ q) * (P₁ p.1 q.1 * P₂ p.2 q.2) =
          (evρ₂ p.2 * P₂ p.2 q.2) * (evρ₁ p.1 * Real.log (evσ₁ q.1) * P₁ p.1 q.1) +
          (evρ₁ p.1 * P₁ p.1 q.1) * (evρ₂ p.2 * Real.log (evσ₂ q.2) * P₂ p.2 q.2) := by
      intro p q
      by_cases h10 : evρ₁ p.1 * P₁ p.1 q.1 = 0
      · have hL : dρ p * Real.log (dσ q) * (P₁ p.1 q.1 * P₂ p.2 q.2) = 0 := by
          have : dρ p * Real.log (dσ q) * (P₁ p.1 q.1 * P₂ p.2 q.2) =
              (evρ₁ p.1 * P₁ p.1 q.1) * (evρ₂ p.2 * Real.log (dσ q) * P₂ p.2 q.2) := by
            simp only [dρ]; ring
          rw [this, h10, zero_mul]
        have hR1 : evρ₁ p.1 * Real.log (evσ₁ q.1) * P₁ p.1 q.1 = 0 := by
          have : evρ₁ p.1 * Real.log (evσ₁ q.1) * P₁ p.1 q.1 =
              (evρ₁ p.1 * P₁ p.1 q.1) * Real.log (evσ₁ q.1) := by ring
          rw [this, h10, zero_mul]
        rw [hL, hR1, h10, mul_zero, zero_mul, add_zero]
      · by_cases h20 : evρ₂ p.2 * P₂ p.2 q.2 = 0
        · have hL : dρ p * Real.log (dσ q) * (P₁ p.1 q.1 * P₂ p.2 q.2) = 0 := by
            have : dρ p * Real.log (dσ q) * (P₁ p.1 q.1 * P₂ p.2 q.2) =
                (evρ₂ p.2 * P₂ p.2 q.2) * (evρ₁ p.1 * Real.log (dσ q) * P₁ p.1 q.1) := by
              simp only [dρ]; ring
            rw [this, h20, zero_mul]
          have hR2 : evρ₂ p.2 * Real.log (evσ₂ q.2) * P₂ p.2 q.2 = 0 := by
            have : evρ₂ p.2 * Real.log (evσ₂ q.2) * P₂ p.2 q.2 =
                (evρ₂ p.2 * P₂ p.2 q.2) * Real.log (evσ₂ q.2) := by ring
            rw [this, h20, zero_mul]
          rw [hL, hR2, h20, mul_zero, zero_mul, add_zero]
        · have hμ₁ : evσ₁ q.1 ≠ 0 := fun hq ↦
            h10 (eigenvalues_mul_normSq_eq_zero_of_ker_le hρ₁ hσ₁.isHermitian h₁ p.1 q.1 hq)
          have hμ₂ : evσ₂ q.2 ≠ 0 := fun hq ↦
            h20 (eigenvalues_mul_normSq_eq_zero_of_ker_le hρ₂ hσ₂.isHermitian h₂ p.2 q.2 hq)
          simp only [dρ, dσ, Real.log_mul hμ₁ hμ₂]
          ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [hlog₁, hlog₂, re_trace_eq_sum_eigenvalues hρ₁.isHermitian,
      re_trace_eq_sum_eigenvalues hρ₂.isHermitian]
    have hsumA : ∑ p : m × n, ∑ q : m × n,
        (evρ₂ p.2 * P₂ p.2 q.2) * (evρ₁ p.1 * Real.log (evσ₁ q.1) * P₁ p.1 q.1) =
        (∑ i₂ : n, evρ₂ i₂) *
          ∑ i₁ : m, ∑ j₁ : m, evρ₁ i₁ * Real.log (evσ₁ j₁) * P₁ i₁ j₁ := by
      simp only [Fintype.sum_prod_type]
      calc ∑ i₁ : m, ∑ i₂ : n, ∑ j₁ : m, ∑ j₂ : n,
              (evρ₂ i₂ * P₂ i₂ j₂) *
                (evρ₁ i₁ * Real.log (evσ₁ j₁) * P₁ i₁ j₁)
          = ∑ i₁ : m, ∑ i₂ : n, ∑ j₁ : m,
              (evρ₂ i₂ * ∑ j₂ : n, P₂ i₂ j₂) *
                (evρ₁ i₁ * Real.log (evσ₁ j₁) * P₁ i₁ j₁) := by
            refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
              Finset.sum_congr rfl fun j₁ _ ↦ ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = ∑ i₁ : m, ∑ i₂ : n, ∑ j₁ : m,
              evρ₂ i₂ * (evρ₁ i₁ * Real.log (evσ₁ j₁) * P₁ i₁ j₁) := by
            simp_rw [hP₂_row, mul_one]
        _ = _ := by
            rw [Finset.sum_comm (s := Finset.univ (α := m))]
            simp only [← Finset.mul_sum, ← Finset.sum_mul]
    have hsumB : ∑ p : m × n, ∑ q : m × n,
        (evρ₁ p.1 * P₁ p.1 q.1) * (evρ₂ p.2 * Real.log (evσ₂ q.2) * P₂ p.2 q.2) =
        (∑ i₁ : m, evρ₁ i₁) *
          ∑ i₂ : n, ∑ j₂ : n, evρ₂ i₂ * Real.log (evσ₂ j₂) * P₂ i₂ j₂ := by
      simp only [Fintype.sum_prod_type]
      calc ∑ i₁ : m, ∑ i₂ : n, ∑ j₁ : m, ∑ j₂ : n,
              (evρ₁ i₁ * P₁ i₁ j₁) *
                (evρ₂ i₂ * Real.log (evσ₂ j₂) * P₂ i₂ j₂)
          = ∑ i₁ : m, ∑ i₂ : n,
              (evρ₁ i₁ * ∑ j₁ : m, P₁ i₁ j₁) *
                ∑ j₂ : n, evρ₂ i₂ * Real.log (evσ₂ j₂) * P₂ i₂ j₂ := by
            refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            rw [← Finset.mul_sum]
        _ = ∑ i₁ : m, ∑ i₂ : n,
              evρ₁ i₁ *
                ∑ j₂ : n, evρ₂ i₂ * Real.log (evσ₂ j₂) * P₂ i₂ j₂ := by
            simp_rw [hP₁_row, mul_one]
        _ = _ := by
            simp only [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsumA, hsumB]
  rw [quantumRelativeEntropy_eq_trace_mul_log_sub, quantumRelativeEntropy_eq_trace_mul_log_sub,
    quantumRelativeEntropy_eq_trace_mul_log_sub, hterm1, hterm2]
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
