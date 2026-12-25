/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.LowEnergy.HierarchyLevels
import QICLean.Spectral.LowEnergy.RelativeLowEnergyCloseness
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Hierarchical energy bounds, closing-link windows, and fibre partitions

This module develops the energy bounds and final-state counts for Hastings' hierarchical
window construction (arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 609–756) for arbitrary
finite-dimensional complex matrices, with no lattice or chain coordinates:

* **Binary-tree sums (`Matrix.hierarchySum`)**: every vector kept by a compressed window has
  expectation of the joining operator within the window radius of the centre; summing over the
  tree yields eq. `hchy` for every final state and bounds the number of orthonormal final
  states by `2 Re Tr P₀`.
* **Closing-link window (`Matrix.norm_sub_closingLinkWindow_le`,
  `Matrix.re_inner_hierarchySum_add_le_add`, `Matrix.card_le_two_mul_re_trace_of_closingLink`)**:
  one additional window inside the final projection controls a closing operator `W`, lifting
  eq. `hchy` and the state count to `hierarchySum M h 0 + W`.
* **Operator-norm approximation (`Matrix.abs_re_inner_sub_le_norm_sub`,
  `Matrix.card_le_two_mul_re_trace_of_approximation`)**: transfers the state count from an
  approximated sum `T` to an operator `H` with `‖H - T‖ ≤ δ`.
* **Fibre partitions (`Matrix.edgePartition`)**: summing a family of operators over the fibres
  of an index map preserves the total sum, Hermiticity, centring, and scales uniform norm and
  residual bounds by the cardinality of the index type.

Moved from TNLean, `TNLean/MPS/AreaLaw/LocalSolution/{FinalStateEnergy,ClosingLink,
PhysicalEnergy,HierarchyEdgePartition}.lean` (Apache-2.0).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator ComplexOrder InnerProductSpace

namespace Matrix

/-! ## Binary-tree sums and hierarchical energy bounds -/

/-- The sum over the binary tree below block `k` of level `m`: the value at level `m + 1` is
its own term plus the sums of its two halves. -/
def hierarchySum {A : Type*} [AddCommMonoid A] (f : ℕ → ℕ → A) : ℕ → ℕ → A
  | 0, _ => 0
  | m + 1, k => f m k + hierarchySum f m (2 * k) + hierarchySum f m (2 * k + 1)

@[simp]
theorem hierarchySum_zero {A : Type*} [AddCommMonoid A] (f : ℕ → ℕ → A) (k : ℕ) :
    hierarchySum f 0 k = 0 := rfl

theorem hierarchySum_succ {A : Type*} [AddCommMonoid A] (f : ℕ → ℕ → A) (m k : ℕ) :
    hierarchySum f (m + 1) k =
      f m k + hierarchySum f m (2 * k) + hierarchySum f m (2 * k + 1) := rfl

/-- `hierarchySum` commutes with additive maps. -/
theorem map_hierarchySum {A B F : Type*} [AddCommMonoid A] [AddCommMonoid B]
    [FunLike F A B] [AddMonoidHomClass F A B] (g : F) (f : ℕ → ℕ → A) (m k : ℕ) :
    g (hierarchySum f m k) = hierarchySum (fun m k ↦ g (f m k)) m k := by
  induction m generalizing k with
  | zero => simp
  | succ m ih => simp [hierarchySum_succ, ih]

/-- The number of joining operators below a block of level `m` is `2^m - 1`. -/
theorem hierarchySum_one (m k : ℕ) : hierarchySum (fun _ _ ↦ (1 : ℕ)) m k = 2 ^ m - 1 := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    rw [hierarchySum_succ, ih, ih, pow_succ]
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega

section Hierarchy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A vector kept by a window.** Let `A` be Hermitian, `x ≥ 0`, and let `φ` be kept by the
window projection of `A` at `c` and `x`. Then `|re⟨φ, A φ⟩ - c ‖φ‖²| ≤ x ‖φ‖²`.
Hastings, arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 640–642. -/
theorem abs_re_inner_sub_le_of_windowProjection {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (c : ℝ) {x : ℝ} (hx : 0 ≤ x) {φ : EuclideanSpace ℂ ι}
    (hφ : toEuclideanLin (windowProjection A c x) φ = φ) :
    |(⟪φ, toEuclideanLin A φ⟫_ℂ).re - c * ‖φ‖ ^ 2| ≤ x * ‖φ‖ ^ 2 := by
  have hAc := hA.sub_smul_one (Complex.conj_ofReal c)
  have e : (⟪φ, toEuclideanLin A φ⟫_ℂ).re - c * ‖φ‖ ^ 2 =
      (⟪φ, toEuclideanLin ((A - (c : ℂ) • 1) * windowProjection A c x) φ⟫_ℂ).re := by
    rw [toEuclideanLin_mul_apply, hφ, map_sub, LinearMap.sub_apply, inner_sub_right,
      Complex.sub_re, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply,
      inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  rw [e]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_)
  have hn : ‖toEuclideanLin ((A - (c : ℂ) • 1) * windowProjection A c x) φ‖ ≤
      ‖(A - (c : ℂ) • 1) * windowProjection A c x‖ * ‖φ‖ :=
    (toEuclideanCLM (n := ι) (𝕜 := ℂ) ((A - (c : ℂ) • 1) * windowProjection A c x)).le_opNorm φ
  have hW : ‖(A - (c : ℂ) • 1) * windowProjection A c x‖ ≤ x :=
    norm_mul_spectralCutoff_le hAc hx
  calc ‖φ‖ * ‖toEuclideanLin ((A - (c : ℂ) • 1) * windowProjection A c x) φ‖
      ≤ ‖φ‖ * (x * ‖φ‖) := by
        gcongr
        exact hn.trans (mul_le_mul_of_nonneg_right hW (norm_nonneg _))
    _ = x * ‖φ‖ ^ 2 := by ring

/-- **A vector kept by a compressed window.** Let `Q` be an orthogonal projection, `M`
Hermitian and `x ≥ 0`. If `φ` is kept by `compressedWindowProjection Q M c x`, then `Q φ = φ`
and `|re⟨φ, M φ⟩ - c ‖φ‖²| ≤ x ‖φ‖²`. Hastings, arXiv:cond-mat/0508554v3, `proj3new.tex`,
lines 671–685. -/
theorem abs_re_inner_sub_le_of_compressedWindowProjection {Q M : Matrix ι ι ℂ}
    (hQ : IsStarProjection Q) (hM : M.IsHermitian) (c : ℝ) {x : ℝ} (hx : 0 ≤ x)
    {φ : EuclideanSpace ℂ ι}
    (hφ : toEuclideanLin (compressedWindowProjection Q M c x) φ = φ) :
    toEuclideanLin Q φ = φ ∧ |(⟪φ, toEuclideanLin M φ⟫_ℂ).re - c * ‖φ‖ ^ 2| ≤ x * ‖φ‖ ^ 2 := by
  have hQφ : toEuclideanLin Q φ = φ :=
    toEuclideanLin_eq_of_mul_eq
      (by rw [compressedWindowProjection, ← mul_assoc, hQ.isIdempotentElem.eq]) hφ
  refine ⟨hQφ, ?_⟩
  have hQM : (Q * M * Q).IsHermitian := by
    simpa only [hQ.isSelfAdjoint.isHermitian.eq] using isHermitian_mul_mul_conjTranspose Q hM
  have hW : toEuclideanLin (windowProjection (Q * M * Q) c x) φ = φ := by
    rw [← toEuclideanLin_compressedWindowProjection_of_mem hQ M c x hQφ, hφ]
  have hsym := isSymmetric_toEuclideanLin_iff.2 hQ.isSelfAdjoint.isHermitian
  have e : ⟪φ, toEuclideanLin (Q * M * Q) φ⟫_ℂ = ⟪φ, toEuclideanLin M φ⟫_ℂ := by
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hQφ, ← hsym, hQφ]
  rw [← e]
  exact abs_re_inner_sub_le_of_windowProjection hQM c hx hW

variable (P M : ℕ → ℕ → Matrix ι ι ℂ) (c : ℕ → ℕ → ℝ) (x : ℕ → ℝ)

/-- **Eq. `hchy` below one block.** Every vector `φ` kept by the projection of block `k` of
level `m` satisfies `|re⟨φ, M_T φ⟩ - c_T ‖φ‖²| ≤ x_T ‖φ‖²`.
Hastings, arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 668–720. -/
theorem abs_re_inner_hierarchySum_sub_le (hP0 : ∀ k, P 0 k = 1)
    (hstep : ∀ m k, P (m + 1) k =
      compressedWindowProjection (P m (2 * k) * P m (2 * k + 1)) (M m k) (c m k) (x m))
    (hcomm : ∀ m k, Commute (P m (2 * k)) (P m (2 * k + 1)))
    (hM : ∀ m k, (M m k).IsHermitian) (hx : ∀ m, 0 ≤ x m) :
    ∀ m k {φ : EuclideanSpace ℂ ι}, toEuclideanLin (P m k) φ = φ →
      |(⟪φ, toEuclideanLin (hierarchySum M m k) φ⟫_ℂ).re - hierarchySum c m k * ‖φ‖ ^ 2| ≤
        hierarchySum (fun m _ ↦ x m) m k * ‖φ‖ ^ 2 := by
  have hproj := isStarProjection_hierarchy P M c x hP0 hstep hcomm hM
  intro m
  induction m with
  | zero => intro k φ _; simp
  | succ m ih =>
    intro k φ hφ
    rw [hstep] at hφ
    have hQ := (hproj m (2 * k)).mul (hproj m (2 * k + 1)) (hcomm m k)
    obtain ⟨hQφ, h0⟩ :=
      abs_re_inner_sub_le_of_compressedWindowProjection hQ (hM m k) (c m k) (hx m) hφ
    have hφ1 : toEuclideanLin (P m (2 * k)) φ = φ :=
      toEuclideanLin_eq_of_mul_eq
        (by rw [← mul_assoc, (hproj m (2 * k)).isIdempotentElem.eq]) hQφ
    have hφ2 : toEuclideanLin (P m (2 * k + 1)) φ = φ :=
      toEuclideanLin_eq_of_mul_eq
        (by rw [← mul_assoc, ← (hcomm m k).eq, mul_assoc,
          (hproj m (2 * k + 1)).isIdempotentElem.eq]) hQφ
    have h1 := ih (2 * k) hφ1
    have h2 := ih (2 * k + 1) hφ2
    simp only [hierarchySum_succ, map_add, LinearMap.add_apply, inner_add_right,
      Complex.add_re]
    calc _ = |((⟪φ, toEuclideanLin (M m k) φ⟫_ℂ).re - c m k * ‖φ‖ ^ 2) +
          ((⟪φ, toEuclideanLin (hierarchySum M m (2 * k)) φ⟫_ℂ).re -
            hierarchySum c m (2 * k) * ‖φ‖ ^ 2) +
          ((⟪φ, toEuclideanLin (hierarchySum M m (2 * k + 1)) φ⟫_ℂ).re -
            hierarchySum c m (2 * k + 1) * ‖φ‖ ^ 2)| := by ring_nf
      _ ≤ _ := (abs_add_three _ _ _).trans (by linarith)

/-- **Eq. `hchy` for every final state of the open hierarchy.**
Hastings, arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 709–720. -/
theorem re_inner_hierarchySum_le_add (hP0 : ∀ k, P 0 k = 1)
    {Ψ : EuclideanSpace ℂ ι}
    (hstep : ∀ m k, P (m + 1) k = compressedWindowProjection (P m (2 * k) * P m (2 * k + 1))
      (M m k) (⟪Ψ, toEuclideanLin (M m k) Ψ⟫_ℂ).re (x m))
    (hcomm : ∀ m k, Commute (P m (2 * k)) (P m (2 * k + 1)))
    (hM : ∀ m k, (M m k).IsHermitian) (hx : ∀ m, 0 ≤ x m) (m k : ℕ)
    {φ : EuclideanSpace ℂ ι} (hφ1 : ‖φ‖ = 1) (hφ : toEuclideanLin (P m k) φ = φ) :
    (⟪φ, toEuclideanLin (hierarchySum M m k) φ⟫_ℂ).re ≤
      (⟪Ψ, toEuclideanLin (hierarchySum M m k) Ψ⟫_ℂ).re + hierarchySum (fun m _ ↦ x m) m k := by
  have h := abs_re_inner_hierarchySum_sub_le P M _ x hP0 hstep hcomm hM hx m k hφ
  have hc : hierarchySum (fun m k ↦ (⟪Ψ, toEuclideanLin (M m k) Ψ⟫_ℂ).re) m k =
      (⟪Ψ, toEuclideanLin (hierarchySum M m k) Ψ⟫_ℂ).re := by
    let g : Matrix ι ι ℂ →+ ℝ :=
      { toFun := fun A ↦ (⟪Ψ, toEuclideanLin A Ψ⟫_ℂ).re
        map_zero' := by simp
        map_add' := fun A B ↦ by simp [inner_add_right] }
    exact (map_hierarchySum g M m k).symm
  rw [hc, hφ1] at h
  simp only [one_pow, mul_one] at h
  linarith [le_abs_self ((⟪φ, toEuclideanLin (hierarchySum M m k) φ⟫_ℂ).re -
    (⟪Ψ, toEuclideanLin (hierarchySum M m k) Ψ⟫_ℂ).re)]

/-- **At most `2n` final states for the open hierarchy.**
Hastings, arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 722–730. -/
theorem card_le_two_mul_re_trace_of_hierarchy (hP0 : ∀ k, P 0 k = 1)
    {Ψ : EuclideanSpace ℂ ι}
    (hstep : ∀ m k, P (m + 1) k = compressedWindowProjection (P m (2 * k) * P m (2 * k + 1))
      (M m k) (⟪Ψ, toEuclideanLin (M m k) Ψ⟫_ℂ).re (x m))
    (hcomm : ∀ m k, Commute (P m (2 * k)) (P m (2 * k + 1)))
    (hM : ∀ m k, (M m k).IsHermitian) (hx : ∀ m, 0 ≤ x m) (h : ℕ)
    {P₀ : Matrix ι ι ℂ} (hP₀ : IsStarProjection P₀) {E₀ ΔE : ℝ} (hΔ : 0 < ΔE)
    (hgap : ∀ v : EuclideanSpace ℂ ι,
      ΔE * (‖v‖ ^ 2 - (⟪v, toEuclideanLin P₀ v⟫_ℂ).re) ≤
        (⟪v, toEuclideanLin (hierarchySum M h 0) v⟫_ℂ).re - E₀ * ‖v‖ ^ 2)
    (hE : (⟪Ψ, toEuclideanLin (hierarchySum M h 0) Ψ⟫_ℂ).re +
      hierarchySum (fun m _ ↦ x m) h 0 ≤ E₀ + ΔE / 2)
    {κ : Type*} {φ : κ → EuclideanSpace ℂ ι} (hφ : Orthonormal ℂ φ) (s : Finset κ)
    (hφP : ∀ j ∈ s, toEuclideanLin (P h 0) (φ j) = φ j) :
    (s.card : ℝ) ≤ 2 * (trace P₀).re :=
  card_le_two_mul_re_trace hP₀ hΔ hgap hφ s fun j hj ↦
    (re_inner_hierarchySum_le_add P M x hP0 hstep hcomm hM hx h 0 (hφ.1 j) (hφP j hj)).trans hE

/-! ## Closing-link window -/

/-- **The closing-link window on a reference vector.** One further window of `W` inside the
range of `P h 0` moves `ψ` by at most `Real.hierarchyDeficiency ε K x (h + 1)`.
Hastings, arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 626–628 and 668–707. -/
theorem norm_sub_closingLinkWindow_le (hP0 : ∀ k, P 0 k = 1)
    (hstep : ∀ m k, P (m + 1) k =
      compressedWindowProjection (P m (2 * k) * P m (2 * k + 1)) (M m k) (c m k) (x m))
    (hcomm : ∀ m k, Commute (P m (2 * k)) (P m (2 * k + 1)))
    (hM : ∀ m k, (M m k).IsHermitian) (hx : ∀ m, 0 < x m) {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) {ε K : ℝ}
    (hres : ∀ m k, ‖toEuclideanLin (M m k - (c m k : ℂ) • 1) ψ‖ ≤ ε)
    (hK : ∀ m k, ‖M m k - (c m k : ℂ) • 1‖ ≤ K) (h : ℕ) {W : Matrix ι ι ℂ}
    (hW : W.IsHermitian) (cW : ℝ) (hresW : ‖toEuclideanLin (W - (cW : ℂ) • 1) ψ‖ ≤ ε)
    (hKW : ‖W - (cW : ℂ) • 1‖ ≤ K) :
    IsStarProjection (compressedWindowProjection (P h 0) W cW (x h)) ∧
      ‖ψ - toEuclideanLin (compressedWindowProjection (P h 0) W cW (x h)) ψ‖ ≤
        Real.hierarchyDeficiency ε K x (h + 1) := by
  obtain ⟨hP, hD⟩ := norm_sub_hierarchy_le P M c x hP0 hstep hcomm hM hx hψ hres hK h 0
  refine ⟨isStarProjection_compressedWindowProjection hP hW cW (x h), ?_⟩
  set D := Real.hierarchyDeficiency ε K x h
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hD
  have hD' : ‖ψ - toEuclideanLin 1 ψ‖ ≤ D := by
    rwa [toEuclideanLin_one_apply, sub_self, norm_zero]
  have hb := norm_sub_compressedWindowProjection_mul_sq_le hP (IsStarProjection.one _)
    (Commute.one_right _) hW cW (hx h) hψ hresW hD hD'
  rw [mul_one] at hb
  have hε : 0 ≤ ε := (norm_nonneg _).trans hresW
  have hmono : (ε + ‖W - (cW : ℂ) • 1‖ * (2 * D)) / x h ≤ (ε + K * (2 * D)) / x h :=
    div_le_div_of_nonneg_right (by nlinarith only [hKW, hD0]) (hx h).le
  have hnn : 0 ≤ (ε + ‖W - (cW : ℂ) • 1‖ * (2 * D)) / x h :=
    div_nonneg (by positivity) (hx h).le
  rw [Real.hierarchyDeficiency_succ]
  refine Real.le_sqrt_of_sq_le (hb.trans ?_)
  have := pow_le_pow_left₀ hnn hmono 2
  linarith

/-- **Eq. `hchy` for the closed sum `hierarchySum M h 0 + W`.**
Hastings, arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 709–720. -/
theorem re_inner_hierarchySum_add_le_add (hP0 : ∀ k, P 0 k = 1)
    {Ψ : EuclideanSpace ℂ ι}
    (hstep : ∀ m k, P (m + 1) k = compressedWindowProjection (P m (2 * k) * P m (2 * k + 1))
      (M m k) (⟪Ψ, toEuclideanLin (M m k) Ψ⟫_ℂ).re (x m))
    (hcomm : ∀ m k, Commute (P m (2 * k)) (P m (2 * k + 1)))
    (hM : ∀ m k, (M m k).IsHermitian) (hx : ∀ m, 0 ≤ x m) (h : ℕ) {W : Matrix ι ι ℂ}
    (hW : W.IsHermitian) {xW : ℝ} (hxW : 0 ≤ xW) {φ : EuclideanSpace ℂ ι} (hφ1 : ‖φ‖ = 1)
    (hφ : toEuclideanLin
      (compressedWindowProjection (P h 0) W (⟪Ψ, toEuclideanLin W Ψ⟫_ℂ).re xW) φ = φ) :
    (⟪φ, toEuclideanLin (hierarchySum M h 0 + W) φ⟫_ℂ).re ≤
      (⟪Ψ, toEuclideanLin (hierarchySum M h 0 + W) Ψ⟫_ℂ).re +
        (hierarchySum (fun m _ ↦ x m) h 0 + xW) := by
  have hproj := isStarProjection_hierarchy P M _ x hP0 hstep hcomm hM
  obtain ⟨hQφ, hWφ⟩ :=
    abs_re_inner_sub_le_of_compressedWindowProjection (hproj h 0) hW _ hxW hφ
  have hT := re_inner_hierarchySum_le_add P M x hP0 hstep hcomm hM hx h 0 hφ1 hQφ
  rw [hφ1, one_pow, mul_one, mul_one] at hWφ
  simp only [map_add, LinearMap.add_apply, inner_add_right, Complex.add_re]
  linarith [le_abs_self ((⟪φ, toEuclideanLin W φ⟫_ℂ).re - (⟪Ψ, toEuclideanLin W Ψ⟫_ℂ).re)]

/-- **At most `2n` final states with the closing-link window.**
Hastings, arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 722–730. -/
theorem card_le_two_mul_re_trace_of_closingLink (hP0 : ∀ k, P 0 k = 1)
    {Ψ : EuclideanSpace ℂ ι}
    (hstep : ∀ m k, P (m + 1) k = compressedWindowProjection (P m (2 * k) * P m (2 * k + 1))
      (M m k) (⟪Ψ, toEuclideanLin (M m k) Ψ⟫_ℂ).re (x m))
    (hcomm : ∀ m k, Commute (P m (2 * k)) (P m (2 * k + 1)))
    (hM : ∀ m k, (M m k).IsHermitian) (hx : ∀ m, 0 ≤ x m) (h : ℕ) {W : Matrix ι ι ℂ}
    (hW : W.IsHermitian) {xW : ℝ} (hxW : 0 ≤ xW)
    {P₀ : Matrix ι ι ℂ} (hP₀ : IsStarProjection P₀) {E₀ ΔE : ℝ} (hΔ : 0 < ΔE)
    (hgap : ∀ v : EuclideanSpace ℂ ι,
      ΔE * (‖v‖ ^ 2 - (⟪v, toEuclideanLin P₀ v⟫_ℂ).re) ≤
        (⟪v, toEuclideanLin (hierarchySum M h 0 + W) v⟫_ℂ).re - E₀ * ‖v‖ ^ 2)
    (hE : (⟪Ψ, toEuclideanLin (hierarchySum M h 0 + W) Ψ⟫_ℂ).re +
      (hierarchySum (fun m _ ↦ x m) h 0 + xW) ≤ E₀ + ΔE / 2)
    {κ : Type*} {φ : κ → EuclideanSpace ℂ ι} (hφ : Orthonormal ℂ φ) (s : Finset κ)
    (hφP : ∀ j ∈ s, toEuclideanLin
      (compressedWindowProjection (P h 0) W (⟪Ψ, toEuclideanLin W Ψ⟫_ℂ).re xW) (φ j) = φ j) :
    (s.card : ℝ) ≤ 2 * (trace P₀).re :=
  card_le_two_mul_re_trace hP₀ hΔ hgap hφ s fun j hj ↦
    (re_inner_hierarchySum_add_le_add P M x hP0 hstep hcomm hM hx h hW hxW (hφ.1 j)
      (hφP j hj)).trans hE

/-! ## Comparing energies under operator-norm approximation -/

/-- Operator-norm approximation controls the difference of energy expectations.
Hastings, arXiv:cond-mat/0508554v3, lines 709–730. -/
theorem abs_re_inner_sub_le_norm_sub (H T : Matrix ι ι ℂ)
    (v : EuclideanSpace ℂ ι) :
    |(⟪v, toEuclideanLin H v⟫_ℂ).re - (⟪v, toEuclideanLin T v⟫_ℂ).re| ≤
      ‖H - T‖ * ‖v‖ ^ 2 := by
  rw [← Complex.sub_re, ← inner_sub_right, ← LinearMap.sub_apply, ← map_sub]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_)
  have hn : ‖toEuclideanLin (H - T) v‖ ≤ ‖H - T‖ * ‖v‖ :=
    (toEuclideanCLM (n := ι) (𝕜 := ℂ) (H - T)).le_opNorm v
  calc ‖v‖ * ‖toEuclideanLin (H - T) v‖ ≤ ‖v‖ * (‖H - T‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _ = ‖H - T‖ * ‖v‖ ^ 2 := by ring

/-- For a unit vector, the energy error is at most the operator-norm error.
Hastings, arXiv:cond-mat/0508554v3, lines 709–730. -/
theorem abs_re_inner_sub_le_of_norm_sub_le {H T : Matrix ι ι ℂ} {δ : ℝ}
    (hHT : ‖H - T‖ ≤ δ) {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1) :
    |(⟪v, toEuclideanLin H v⟫_ℂ).re - (⟪v, toEuclideanLin T v⟫_ℂ).re| ≤ δ := by
  simpa only [hv, one_pow, mul_one] using
    (abs_re_inner_sub_le_norm_sub H T v).trans
      (mul_le_mul_of_nonneg_right hHT (sq_nonneg ‖v‖))

/-- The gap of `H` suffices for the count of final states of an operator `T` with
`‖H - T‖ ≤ δ`. Hastings, arXiv:cond-mat/0508554v3, lines 709–730. -/
theorem card_le_two_mul_re_trace_of_approximation {H T P : Matrix ι ι ℂ}
    (hP : IsStarProjection P) {E₀ Δ δ η : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ v : EuclideanSpace ℂ ι,
      Δ * (‖v‖ ^ 2 - (⟪v, toEuclideanLin P v⟫_ℂ).re) ≤
        (⟪v, toEuclideanLin H v⟫_ℂ).re - E₀ * ‖v‖ ^ 2)
    {Ψ : EuclideanSpace ℂ ι} (hΨ : ‖Ψ‖ = 1)
    (hE₀ : (⟪Ψ, toEuclideanLin H Ψ⟫_ℂ).re = E₀) (hHT : ‖H - T‖ ≤ δ)
    (hbudget : 2 * δ + η ≤ Δ / 2)
    {κ : Type*} {φ : κ → EuclideanSpace ℂ ι} (hφ : Orthonormal ℂ φ) (s : Finset κ)
    (henergy : ∀ j ∈ s, (⟪φ j, toEuclideanLin T (φ j)⟫_ℂ).re ≤
      (⟪Ψ, toEuclideanLin T Ψ⟫_ℂ).re + η) :
    (s.card : ℝ) ≤ 2 * (trace P).re := by
  refine card_le_two_mul_re_trace hP hΔ hgap hφ s ?_
  intro j hj
  change (⟪φ j, toEuclideanLin H (φ j)⟫_ℂ).re ≤ E₀ + Δ / 2
  linarith [(abs_le.mp (abs_re_inner_sub_le_of_norm_sub_le hHT hΨ)).1,
    (abs_le.mp (abs_re_inner_sub_le_of_norm_sub_le hHT (hφ.1 j))).2, henergy j hj]

end Hierarchy

/-! ## Partitioning a family of operators by fibres -/

/-- Sum the elements of a family assigned to one fibre of `f`.
Hastings, arXiv:cond-mat/0508554v3, lines 609–639 and 745–756. -/
def edgePartition {α β A : Type*} [Fintype α] [DecidableEq β] [AddCommMonoid A]
    (f : α → β) (a : α → A) (j : β) : A := ∑ i with f i = j, a i

/-- Summing over all fibres recovers the original total sum. -/
theorem sum_edgePartition {α β A : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [AddCommMonoid A] (f : α → β) (a : α → A) :
    ∑ j, edgePartition f a j = ∑ i, a i := Finset.sum_fiberwise Finset.univ f a

/-- A fibre sum has norm at most the cardinality of the index type times a uniform bound. -/
theorem norm_edgePartition_le {α β E : Type*} [Fintype α] [DecidableEq β]
    [NormedAddCommGroup E] (f : α → β) (a : α → E) {J : ℝ} (hJ : 0 ≤ J)
    (ha : ∀ i, ‖a i‖ ≤ J) (j : β) : ‖edgePartition f a j‖ ≤ Fintype.card α * J := by
  unfold edgePartition
  calc
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), ‖a i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), J := Finset.sum_le_sum fun i _ ↦ ha i
    _ = ((Finset.univ.filter (fun i ↦ f i = j)).card : ℝ) * J := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) hJ

section EdgePartitionMatrices

variable {α β n : Type*} [Fintype α] [DecidableEq β] [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- Hermiticity passes from terms to every fibre sum. -/
theorem isHermitian_edgePartition (f : α → β) (a : α → Matrix n n ℂ)
    (ha : ∀ i, (a i).IsHermitian) (j : β) : (edgePartition f a j).IsHermitian := by
  change (edgePartition f a j).conjTranspose = edgePartition f a j
  simp only [edgePartition, conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (ha i).eq

/-- Centring at the expectation in a reference vector commutes with fibre sums. -/
theorem centered_edgePartition (f : α → β) (a : α → Matrix n n ℂ)
    (ψ : EuclideanSpace ℂ n) (j : β) :
    edgePartition f a j - ((⟪ψ, toEuclideanLin (edgePartition f a j) ψ⟫_ℂ).re : ℂ) • 1 =
      edgePartition f
        (fun i ↦ a i - ((⟪ψ, toEuclideanLin (a i) ψ⟫_ℂ).re : ℂ) • 1) j := by
  simp only [edgePartition, map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum,
    Finset.sum_sub_distrib, Complex.ofReal_sum, Finset.sum_smul]

/-- The residual of a fibre sum is bounded by the index cardinality times a uniform residual
bound. Hastings, arXiv:cond-mat/0508554v3, equation `low`, lines 628–639 and 745–756. -/
theorem residual_edgePartition_le (f : α → β) (a : α → Matrix n n ℂ)
    (ψ : EuclideanSpace ℂ n) {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ i, ‖toEuclideanLin
      (a i - ((⟪ψ, toEuclideanLin (a i) ψ⟫_ℂ).re : ℂ) • 1) ψ‖ ≤ ε) (j : β) :
    ‖toEuclideanLin
      (edgePartition f a j -
        ((⟪ψ, toEuclideanLin (edgePartition f a j) ψ⟫_ℂ).re : ℂ) • 1) ψ‖ ≤
      Fintype.card α * ε := by
  rw [centered_edgePartition]
  simp only [edgePartition, map_sum, LinearMap.sum_apply]
  exact norm_edgePartition_le f
    (fun i ↦ toEuclideanLin (a i - ((⟪ψ, toEuclideanLin (a i) ψ⟫_ℂ).re : ℂ) • 1) ψ) hε ha j

/-- Uniform centred-norm bounds give a centred-norm bound on every fibre sum. -/
theorem centeredNorm_edgePartition_le (f : α → β) (a : α → Matrix n n ℂ)
    (ψ : EuclideanSpace ℂ n) {K : ℝ} (hK : 0 ≤ K)
    (ha : ∀ i, ‖a i - ((⟪ψ, toEuclideanLin (a i) ψ⟫_ℂ).re : ℂ) • 1‖ ≤ K) (j : β) :
    ‖edgePartition f a j -
      ((⟪ψ, toEuclideanLin (edgePartition f a j) ψ⟫_ℂ).re : ℂ) • 1‖ ≤
      Fintype.card α * K := by
  rw [centered_edgePartition]
  exact norm_edgePartition_le f _ hK ha j

/-- Uniform operator-norm bounds give the centred-norm bound `2 |α| J` on every fibre sum.
Hastings, arXiv:cond-mat/0508554v3, lines 676–695 and 745–756. -/
theorem centeredNorm_edgePartition_le_two_mul (f : α → β) (a : α → Matrix n n ℂ)
    {ψ : EuclideanSpace ℂ n} (hψ : ‖ψ‖ = 1) {J : ℝ} (hJ : 0 ≤ J)
    (ha : ∀ i, ‖a i‖ ≤ J) (j : β) :
    ‖edgePartition f a j -
      ((⟪ψ, toEuclideanLin (edgePartition f a j) ψ⟫_ℂ).re : ℂ) • 1‖ ≤
      2 * Fintype.card α * J := by
  refine (norm_sub_smul_one_le_two_mul
    (abs_re_inner_toEuclideanLin_le (edgePartition f a j) hψ)).trans ?_
  linarith [norm_edgePartition_le f a hJ ha j]

end EdgePartitionMatrices

end Matrix
