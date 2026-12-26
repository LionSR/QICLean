/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.GraphPropagation
public import QICLean.Analysis.Calculus.LinearEvolution
public import QICLean.Analysis.Exponential.MatrixFilter

/-!
# Localizing a local change of a frustration-free Hamiltonian

Let `G̃(s) = ∑ᵢ gᵢ(s)`, `s ∈ [0, 1]`, be a path of Hamiltonians of local terms that changes only
on a region `Y`, and let `φ₀` be annihilated by every term at `s = 0`. Replace `G̃` by the sum `G`
of the terms in a set `M` containing all changing terms. If the omitted terms are at graph distance
at least `n` from `Y`, then the solutions of `ψ' = -i τ G̃ ψ` and `ψ' = -i τ G ψ` starting at `φ₀`
differ by at most a multiple of `τ² e^{vτ - μn}`.

This is Theorem `thm:locality` of Ge, Molnár and Cirac, arXiv:1508.00570v2, Supplemental Material.
The proof here is shorter than the printed one. The omitted terms annihilate `φ₀`, and
`‖g ψ(s)‖`, for an omitted term `g`, is bounded by a Lieb–Robinson commutator for the constant
Hamiltonian `G(0)`; only the time-independent Lieb–Robinson bound is used, and the prefactor is
linear in the number of omitted terms instead of quadratic in the number of all terms.

## Main results

* `LinearEvolution.norm_apply_le_of_commutator` — growth of `‖g ψ‖` for an operator `g`
  annihilating the initial vector.
* `ManyBody.norm_localized_path_sub_le` — the localization theorem.
-/

@[expose] public section

open Set Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace LinearEvolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Let `ψ' = -i τ H(s) ψ` with `ψ(0)` annihilated by `K`, and let `A(t)` solve `A' = i [K, A]` with
`A(t) ψ(0) = 0`. If `‖[H(s) - K, A(t)]‖ ≤ B` for `t ∈ [0, τ]`, then `‖A(0) ψ(s)‖ ≤ τ B`. -/
theorem norm_apply_le_of_commutator {H : ℝ → E →L[ℂ] E} {K : E →L[ℂ] E} {A : ℝ → E →L[ℂ] E}
    {τ B : ℝ} (hτ : 0 ≤ τ) (hB0 : 0 ≤ B)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s : E →ₗ[ℂ] E).IsSymmetric)
    (hA : ∀ t, HasDerivAt A (Complex.I • (K * A t - A t * K)) t) {ψ : ℝ → E}
    (hψ : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt ψ (-Complex.I • (τ : ℂ) • H s (ψ s)) (Icc 0 1) s)
    (hA0 : ∀ t, A t (ψ 0) = 0)
    (hB : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 τ,
      ‖(H s - K) * A t - A t * (H s - K)‖ ≤ B) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖A 0 (ψ t)‖ ≤ τ * B * ‖ψ 0‖ := by
  have hIcc : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
  have hsymm : ∀ s ∈ Icc (0 : ℝ) 1, (((τ : ℂ) • H s : E →L[ℂ] E) : E →ₗ[ℂ] E).IsSymmetric := by
    intro s hs x y
    have h1 := hH s hs x y
    simp only [ContinuousLinearMap.coe_coe] at h1
    change inner ℂ ((τ : ℂ) • H s x) y = inner ℂ x ((τ : ℂ) • H s y)
    rw [inner_smul_left, inner_smul_right, h1, Complex.conj_ofReal]
  have hnorm : ∀ s ∈ Icc (0 : ℝ) 1, ‖ψ s‖ = ‖ψ 0‖ := fun s hs ↦
    norm_eq_of_selfAdjoint (h := fun s ↦ (τ : ℂ) • H s) hsymm hψ hs
  have hderiv : ∀ r ∈ Icc (0 : ℝ) t, HasDerivWithinAt (fun r ↦ A (τ * (t - r)) (ψ r))
      (-Complex.I • ((τ : ℂ) • H r) (A (τ * (t - r)) (ψ r)) +
        (Complex.I • (τ : ℂ) • ((H r - K) * A (τ * (t - r)) - A (τ * (t - r)) * (H r - K)) (ψ r)))
      (Icc 0 t) r := by
    intro r hr
    have h1 : HasDerivAt (fun r : ℝ ↦ τ * (t - r)) (-τ) r := by
      simpa using ((hasDerivAt_id r).const_sub t).const_mul τ
    have h2 := ((hA (τ * (t - r))).scomp r h1).hasDerivWithinAt (s := Icc 0 t)
    have h2' := (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt
      r h2
    have h3 := h2'.clm_apply ((hψ r (hIcc hr)).mono hIcc)
    refine h3.congr_deriv ?_
    change ((-τ • Complex.I • (K * A (τ * (t - r)) - A (τ * (t - r)) * K) : E →L[ℂ] E)) (ψ r) +
      A (τ * (t - r)) (-Complex.I • (τ : ℂ) • H r (ψ r)) = _
    simp only [smul_apply, sub_apply, mul_apply_eq_comp, map_smul, map_sub,
      ← Complex.coe_smul, smul_sub, smul_smul]
    push_cast
    module
  have hbd := norm_le_of_forced (b := t) (h := fun r ↦ (τ : ℂ) • H r)
    (fun r hr ↦ hsymm r (hIcc hr)) hderiv (B := τ * B * ‖ψ 0‖) (fun r hr ↦ ?_) (t := t)
    ⟨ht.1, le_rfl⟩
  · simp only [sub_self, mul_zero, sub_zero, hA0, norm_zero, zero_add] at hbd
    refine hbd.trans (mul_le_of_le_one_right (by positivity) ht.2)
  · rw [norm_smul, norm_smul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hτ, mul_assoc, ← hnorm r (hIcc hr)]
    gcongr
    exact ContinuousLinearMap.le_of_opNorm_le _ (hB r (hIcc hr) _
      ⟨mul_nonneg hτ (by linarith [hr.2]), mul_le_of_le_one_right hτ (by linarith [hr.1, ht.2])⟩) _

end LinearEvolution

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- The Heisenberg picture solves `A' = i [H, A]`. -/
theorem hasDerivAt_heisenbergEvolution {n : Type*} [Fintype n] [DecidableEq n]
    (H A : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun s ↦ heisenbergEvolution H s A)
      (Complex.I • (H * heisenbergEvolution H t A - heisenbergEvolution H t A * H)) t := by
  have hleft : HasDerivAt (Matrix.hermitianUnitaryPath H)
      ((Complex.I • H) * Matrix.hermitianUnitaryPath H t) t :=
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • H) t
  have hright : HasDerivAt (fun s : ℝ ↦ Matrix.hermitianUnitaryPath H (-s))
      (-(Matrix.hermitianUnitaryPath H (-t) * (Complex.I • H))) t := by
    simpa only [Matrix.hermitianUnitaryPath, Function.comp_def, neg_one_smul, neg_mul] using
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • H) (-t)).scomp t (hasDerivAt_neg t)
  refine ((hleft.mul_const A).mul hright).congr_deriv ?_
  simp only [heisenbergEvolution, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg,
    Matrix.mul_assoc, smul_sub]
  abel

/-- The Heisenberg picture of an operator annihilating a zero vector of `H` annihilates it. -/
theorem heisenbergEvolution_mulVec_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {H A : Matrix n n ℂ} {v : n → ℂ} (hH : H *ᵥ v = 0) (hA : A *ᵥ v = 0) (t : ℝ) :
    heisenbergEvolution H t A *ᵥ v = 0 := by
  have h1 : ∀ s, Matrix.hermitianUnitaryPath H s *ᵥ v = v := by
    intro s
    simpa using SpectralFilter.hermitianUnitaryPath_mulVec (E := 0) (by simpa using hH) s
  rw [heisenbergEvolution, ← mulVec_mulVec, ← mulVec_mulVec, h1, hA, mulVec_zero]

/-- **Locality of a local adiabatic change**, Theorem `thm:locality` of arXiv:1508.00570v2. -/
theorem norm_localized_path_sub_le {κ : Type*} [Fintype κ] [DecidableEq κ] {T : κ → Finset V}
    (G : SimpleGraph V) (Φ : ℝ → Interaction X T) (M : Finset κ) (Y : Finset V)
    (hHerm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ s).term k).IsHermitian)
    (hconst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k ∉ M, (Φ s).term k = (Φ 0).term k)
    {f : ℝ} (hY : ∀ s ∈ Icc (0 : ℝ) 1,
      (Φ s).hamiltonian - (Φ 0).hamiltonian ∈ supportedOperators X Y)
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, ‖(Φ s).hamiltonian - (Φ 0).hamiltonian‖ ≤ f)
    (R : ℕ) (hDiam : ∀ k, ∀ x ∈ T k, ∀ z ∈ T k, G.edist x z ≤ R)
    (vR : ℕ) (hCard : ∀ k, (T k).card ≤ vR) {b₀ : ℝ} (hb₀ : 0 ≤ b₀)
    (hBudget : ∀ x, ∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ T j), ‖(Φ 0).term j‖ ≤ b₀)
    (n : ℕ) (hn : ∀ k ∉ M, ∀ x ∈ T k, ∀ y ∈ Y, (n : ℕ∞) ≤ G.edist x y)
    {μ τ : ℝ} (hμ : 0 ≤ μ) (hτ : 0 ≤ τ)
    {ψ₁ ψ₂ : ℝ → EuclideanSpace ℂ (Config X)}
    (h₀ : ψ₁ 0 = ψ₂ 0) (hff : ∀ k, (Φ 0).term k *ᵥ (ψ₂ 0).ofLp = 0)
    (hψ₁ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ₁
      (-Complex.I • (τ : ℂ) • toEuclideanCLM (𝕜 := ℂ) (Φ s).hamiltonian (ψ₁ s)) (Icc 0 1) s)
    (hψ₂ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ₂
      (-Complex.I • (τ : ℂ) • toEuclideanCLM (𝕜 := ℂ) (∑ k ∈ M, (Φ s).term k) (ψ₂ s))
        (Icc 0 1) s) :
    ‖ψ₁ 1 - ψ₂ 1‖ ≤ 4 * vR * f * (∑ k ∈ Mᶜ, ‖(Φ 0).term k‖) * τ ^ 2 *
      Real.exp (4 * vR * b₀ * Real.exp (2 * μ * R) * τ - μ * n) * ‖ψ₂ 0‖ := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hf0 : 0 ≤ f := (norm_nonneg _).trans (hf 0 h01)
  -- the constant localized interaction
  let Ψ : Interaction X T :=
    { term := fun k ↦ if k ∈ M then (Φ 0).term k else 0
      mem := fun k ↦ by split_ifs; exacts [(Φ 0).mem k, zero_mem _] }
  have hΨH : Ψ.hamiltonian = ∑ k ∈ M, (Φ 0).term k := by
    simp [LocalInteraction.hamiltonian, Ψ, Finset.sum_ite_mem]
  have hsplit : ∀ s, (Φ s).hamiltonian = ∑ k ∈ M, (Φ s).term k + ∑ k ∈ Mᶜ, (Φ s).term k :=
    fun s ↦ (Finset.sum_add_sum_compl M _).symm
  have hdiff : ∀ s ∈ Icc (0 : ℝ) 1, ∑ k ∈ M, (Φ s).term k - Ψ.hamiltonian =
      (Φ s).hamiltonian - (Φ 0).hamiltonian := by
    intro s hs
    rw [hsplit s, hsplit 0, hΨH, Finset.sum_congr rfl fun k hk ↦
      hconst s hs k (Finset.mem_compl.mp hk)]
    abel
  have hsym : ∀ {A : Matrix (Config X) (Config X) ℂ}, A.IsHermitian →
      (toEuclideanCLM (𝕜 := ℂ) A : EuclideanSpace ℂ (Config X) →ₗ[ℂ] _).IsSymmetric :=
    fun hA ↦ Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hMherm : ∀ s ∈ Icc (0 : ℝ) 1, (∑ k ∈ M, (Φ s).term k).IsHermitian := fun s hs ↦
    (isSelfAdjoint_sum M fun i _ ↦ (hHerm s hs i).isSelfAdjoint).isHermitian
  have hΨ0 : Ψ.hamiltonian *ᵥ (ψ₂ 0).ofLp = 0 := by
    rw [hΨH, sum_mulVec]; exact Finset.sum_eq_zero fun k _ ↦ hff k
  set v := 4 * vR * b₀ * Real.exp (2 * μ * R) with hv
  have hv0 : 0 ≤ v := by positivity
  -- each omitted term stays small on the localized solution
  have hterm : ∀ k ∈ Mᶜ, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖toEuclideanCLM (𝕜 := ℂ) ((Φ 0).term k) (ψ₂ s)‖ ≤
        τ * (4 * vR * ‖(Φ 0).term k‖ * f * Real.exp (v * τ - μ * n)) * ‖ψ₂ 0‖ := by
    intro k hk s hs
    rw [Finset.mem_compl] at hk
    have := LinearEvolution.norm_apply_le_of_commutator
      (H := fun s ↦ toEuclideanCLM (𝕜 := ℂ) (∑ k ∈ M, (Φ s).term k))
      (K := toEuclideanCLM (𝕜 := ℂ) Ψ.hamiltonian)
      (A := fun t ↦ toEuclideanCLM (𝕜 := ℂ) (heisenbergEvolution Ψ.hamiltonian t ((Φ 0).term k)))
      (B := 4 * vR * ‖(Φ 0).term k‖ * f * Real.exp (v * τ - μ * n)) hτ (by positivity)
      (fun s hs ↦ hsym (hMherm s hs)) (fun t ↦ ?_) hψ₂ (fun t ↦ ?_) (fun s hs t ht ↦ ?_) hs
    · simpa [heisenbergEvolution_def] using this
    · have h1 := (toEuclideanCLM (𝕜 := ℂ) (n := Config X)).toAlgEquiv.toLinearEquiv
        |>.toLinearMap.restrictScalars ℝ |>.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_heisenbergEvolution Ψ.hamiltonian ((Φ 0).term k) t)
      refine h1.congr_deriv ?_
      change toEuclideanCLM (𝕜 := ℂ) _ = _
      rw [map_smul, map_sub, map_mul, map_mul]
    · have h1 := heisenbergEvolution_mulVec_eq_zero hΨ0 (hff k) t
      ext i
      exact congrFun h1 i
    · rw [← map_sub, ← map_mul, ← map_mul, ← map_sub, l2_opNorm_toEuclideanCLM, hdiff s hs,
        norm_sub_rev]
      have h1 := norm_heisenberg_commutator_le_graphDistance_finsets_numeric G Ψ
        (fun j ↦ by
          simp only [Ψ]; split_ifs; exacts [hHerm 0 h01 j, isHermitian_zero])
        R hDiam vR hCard b₀ (fun x ↦ (Finset.sum_le_sum fun j _ ↦ by
          simp only [Ψ]; split_ifs
          · exact le_rfl
          · simp).trans (hBudget x)) (T k) ((Φ 0).mem k) Y (hY s hs) μ hμ n (hn k hk) t
      refine h1.trans ?_
      rw [abs_of_nonneg hb₀, abs_of_nonneg ht.1, ← hv]
      have h2 := hCard k
      have h3 := hf s hs
      have h4 := ht.2
      gcongr
  -- compare the two solutions
  have hcmp := LinearEvolution.norm_le_of_forced (b := 1)
    (h := fun s ↦ toEuclideanCLM (𝕜 := ℂ) ((τ : ℂ) • (Φ s).hamiltonian))
    (x := fun s ↦ ψ₁ s - ψ₂ s)
    (r := fun s ↦ -Complex.I • (τ : ℂ) •
      ∑ k ∈ Mᶜ, toEuclideanCLM (𝕜 := ℂ) ((Φ 0).term k) (ψ₂ s))
    (B := τ * ∑ k ∈ Mᶜ,
      τ * (4 * vR * ‖(Φ 0).term k‖ * f * Real.exp (v * τ - μ * n)) * ‖ψ₂ 0‖)
    (fun s hs ↦ hsym ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_) (t := 1) ⟨zero_le_one, le_rfl⟩
  · rw [h₀, sub_self, norm_zero, zero_add, mul_one] at hcmp
    refine hcmp.trans (le_of_eq ?_)
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  · have := Interaction.isHermitian_hamiltonian (hHerm s hs)
    rw [IsHermitian, conjTranspose_smul, this.eq, Complex.star_def, Complex.conj_ofReal]
  · refine ((hψ₁ s hs).fun_sub (hψ₂ s hs)).congr_deriv ?_
    have h1 : (Φ s).hamiltonian = ∑ k ∈ M, (Φ s).term k + ∑ k ∈ Mᶜ, (Φ 0).term k := by
      rw [hsplit s, Finset.sum_congr rfl fun k hk ↦ hconst s hs k (Finset.mem_compl.mp hk)]
    rw [map_smul, map_sub, smul_apply, smul_apply]
    have h2 : toEuclideanCLM (𝕜 := ℂ) (Φ s).hamiltonian (ψ₂ s) =
        toEuclideanCLM (𝕜 := ℂ) (∑ k ∈ M, (Φ s).term k) (ψ₂ s) +
          ∑ k ∈ Mᶜ, toEuclideanCLM (𝕜 := ℂ) ((Φ 0).term k) (ψ₂ s) := by
      rw [h1, map_add, add_apply, map_sum (toEuclideanCLM (𝕜 := ℂ)) _ Mᶜ,
        sum_apply]
    rw [h2]
    module
  · rw [norm_smul, norm_smul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hτ]
    gcongr
    exact norm_sum_le_of_le _ fun k hk ↦ hterm k hk s hs

end ManyBody
