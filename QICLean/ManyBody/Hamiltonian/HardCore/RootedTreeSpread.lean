/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.HardCore.RootedTreeCompression
public import QICLean.Spectral.LowEnergy.Basis.TwoDimensionalSpread

/-!
# The ground-space spectral spread of the Hastings terms

The compressed matrices have zero diagonal in the vacuum/mode basis. Their
spectral spread is twice the modulus of the off-diagonal entry. The spread
is maximal at the root and lies between three and four.

Source: Section 4 of `docs/paper-gaps/hastings05_tree_basis_counterexample.tex`.
-/

@[expose] public section

open Matrix

namespace ManyBody.HardCore.RootedTree

variable {L : ℕ}

private theorem isHermitian_compressGround_localTerm (v : Site 256 L) :
    (compressGround L (localTerm v)).IsHermitian := by
  change (compressGround L (localTerm v))ᴴ = _
  simp only [compressGround, conjTranspose_mul, conjTranspose_conjTranspose,
    (localTerm_isHermitian v).eq, Matrix.mul_assoc]

private theorem depthPauli_diag (d : ℕ) (i : Fin 2) : depthPauli d i i = 0 := by
  unfold depthPauli
  split_ifs <;> fin_cases i <;> rfl

private theorem norm_depthPauli_offDiag (d : ℕ) : ‖depthPauli d 0 1‖ = 1 := by
  unfold depthPauli
  split_ifs <;> simp

private theorem diag_compressGround_localTerm (v : Site 256 L) (i : Fin 2) :
    compressGround L (localTerm v) i i = 0 := by
  rw [compressGround_localTerm]
  split_ifs <;> simp [Matrix.sub_apply, Matrix.smul_apply, depthPauli_diag]

private theorem square_zero_diagonal_hermitian {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (hd : ∀ i, A i i = 0) :
    A * A = ((‖A 0 1‖ ^ 2 : ℝ) : ℂ) • 1 := by
  have h := congrFun (congrFun hA.eq 0) 1
  change star (A 1 0) = A 0 1 at h
  have h' : A 1 0 = (starRingEnd ℂ) (A 0 1) := by
    change A 1 0 = star (A 0 1)
    rw [← h, star_star]
  have hnorm : A 0 1 * (starRingEnd ℂ) (A 0 1) = (‖A 0 1‖ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
    exact Complex.mul_conj _
  have hnorm' : (starRingEnd ℂ) (A 0 1) * A 0 1 = (‖A 0 1‖ : ℂ) ^ 2 :=
    (mul_comm _ _).trans hnorm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hd, h', hnorm, hnorm']

/-- The spread of the local term restricted to the ordered Hastings ground coordinates. -/
noncomputable def localTermSpectralSpread (v : Site 256 L) : ℝ :=
  LowEnergyBasis.twoDimensionalSpectralSpread
    (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (compressGround L (localTerm v)))
    (by
      exact (isHermitian_compressGround_localTerm v).isSelfAdjoint.map
        (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))) finrank_euclideanSpace_fin

/-- The spread is twice the modulus of the off-diagonal entry in the vacuum/mode basis. -/
theorem localTermSpectralSpread_eq (v : Site 256 L) :
    localTermSpectralSpread v = 2 * ‖compressGround L (localTerm v) 0 1‖ := by
  let A := compressGround L (localTerm v)
  refine LowEnergyBasis.twoDimensionalSpectralSpread_eq_two_mul_of_sq _ _ _ (norm_nonneg _)
    ?_ ?_
  · rw [← map_mul, square_zero_diagonal_hermitian (isHermitian_compressGround_localTerm v)
      (diag_compressGround_localTerm v), map_smul, map_one]
  · intro hn c hc
    let F := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
    have he : A = (c : ℂ) • 1 := by
      apply F.injective
      change F A = F ((c : ℂ) • 1)
      rw [map_smul, map_one]
      exact hc
    apply hn
    change ‖A 0 1‖ = 0
    rw [he]
    simp

/-- The real unit mode is nonnegative. -/
theorem hastingsMode_nonneg (v : Site 256 L) : 0 ≤ hastingsMode v := by
  unfold hastingsMode mode
  positivity

/-- The normalized root amplitude is between three quarters and one. -/
theorem hastingsMode_root_bounds (L : ℕ) :
    (3 / 4 : ℝ) ≤ hastingsMode (root : Site 256 L) ∧
      hastingsMode (root : Site 256 L) ≤ 1 := by
  have hn := hastingsMode_nonneg (root : Site 256 L)
  have hl := hastingsMode_root_sq_ge (L := L)
  have hu : hastingsMode (root : Site 256 L) ^ 2 ≤ 1 := by
    rw [← sum_hastingsMode_sq (L := L)]
    exact Finset.single_le_sum (fun u _ ↦ sq_nonneg (hastingsMode u)) (Finset.mem_univ root)
  constructor <;> nlinarith only [hn, hl, hu]

/-- A nonroot amplitude is at most one edge weight times the root value. -/
theorem hastingsMode_le_root_div_of_ne {v : Site 256 L} (hv : v ≠ root) :
    hastingsMode v ≤ (1 / 128 : ℝ) * hastingsMode (root : Site 256 L) := by
  have hd : 1 ≤ v.1.val := by
    by_contra! h
    apply hv
    rcases v with ⟨d, w⟩
    change d.val < 1 at h
    have he : d = 0 := Fin.ext (by change d.val = 0; omega)
    subst d
    exact congrArg (Sigma.mk (0 : Fin (L + 1))) (funext fun i ↦ Fin.elim0 i)
  have he : hastingsMode v =
      hastingsMode (root : Site 256 L) * (1 / 128 : ℝ) ^ v.1.val := by
    rw [hastingsMode, hastingsMode, mode_root]
    simp [mode]
  rw [he, mul_comm (1 / 128 : ℝ)]
  have hpow : (1 / 128 : ℝ) ^ v.1.val ≤ (1 / 128 : ℝ) := by
    simpa only [pow_one] using
      (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 128)
        (by norm_num : (1 / 128 : ℝ) ≤ 1) hd)
  exact mul_le_mul_of_nonneg_left hpow (hastingsMode_nonneg _)

/-- The spread at the root is four times the root amplitude. -/
theorem localTermSpectralSpread_root (hL : 0 < L) :
    localTermSpectralSpread (root : Site 256 L) = 4 * hastingsMode (root : Site 256 L) := by
  rw [localTermSpectralSpread_eq, compressGround_localTerm_root hL, Matrix.smul_apply,
    smul_eq_mul, norm_mul, norm_depthPauli_offDiag, mul_one, norm_mul, hastingsComplexMode,
    Complex.norm_real, Real.norm_of_nonneg (hastingsMode_nonneg _)]
  norm_num
  ring

/-- Every nonroot term has spread at most six times its decaying site amplitude. -/
theorem localTermSpectralSpread_le_nonroot (v : Site 256 L) (hv : v ≠ root) :
    localTermSpectralSpread v ≤ 6 * hastingsMode v := by
  rw [localTermSpectralSpread_eq]
  have hn := hastingsMode_nonneg v
  have hnorm : ‖hastingsComplexMode L v‖ = hastingsMode v := by
    rw [hastingsComplexMode, Complex.norm_real, Real.norm_of_nonneg hn]
  by_cases h : v.1.val < L
  · rw [compressGround_localTerm_internal v hv h, Matrix.smul_apply, smul_eq_mul,
      norm_mul, hnorm, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hb := norm_sub_le (depthPauli v.1.val 0 1)
      ((2 : ℂ) * depthPauli (v.1.val + 1) 0 1)
    rw [norm_depthPauli_offDiag, norm_mul, norm_depthPauli_offDiag] at hb
    norm_num at hb
    nlinarith
  · have he : v.1.val = L := by omega
    rw [compressGround_localTerm_leaf v hv he, Matrix.smul_apply, smul_eq_mul,
      norm_mul, hnorm, norm_depthPauli_offDiag, mul_one]
    linarith

/-- The largest spread is attained at the root and lies between three and four. -/
theorem localTermSpectralSpread_max (hL : 0 < L) :
    (∀ v : Site 256 L, localTermSpectralSpread v ≤ localTermSpectralSpread (root : Site 256 L)) ∧
      3 ≤ localTermSpectralSpread (root : Site 256 L) ∧
      localTermSpectralSpread (root : Site 256 L) ≤ 4 := by
  obtain ⟨hlo, hhi⟩ := hastingsMode_root_bounds L
  rw [localTermSpectralSpread_root hL]
  refine ⟨?_, by linarith, by linarith⟩
  intro v
  by_cases hv : v = root
  · subst v
    exact (localTermSpectralSpread_root hL).le
  · have h₁ := localTermSpectralSpread_le_nonroot v hv
    have h₂ := hastingsMode_le_root_div_of_ne hv
    linarith

end ManyBody.HardCore.RootedTree
