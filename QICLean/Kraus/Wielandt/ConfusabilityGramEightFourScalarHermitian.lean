/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Hermitian.HermitianPartSum
public import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourScalarNormalForm
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Diagonal middle block in the scalar branch at \((8, 4)\)

The traceless normal form \([I_4; 0], [0; I_4], [M; N], [L; M] \in K\) can be transformed so that
\(M\) is a real diagonal matrix.

A unitary \(2 \times 2\) matrix acting on the two blocks replaces \(M\) by a multiple of
\(\Phi(s, z) = s M + z L - \bar z N\) with real \(s\) and complex \(z\). The parameters form a
real vector space of dimension \(3\), and so do the Hermitian matrices in the traceless part of
the Gram span. A real determinant of odd size changes sign under \(-1\), so that some
\(\Phi(s, z)\) with \((s, z) \ne 0\) is a unimodular multiple of a Hermitian matrix. A unitary
conjugation then diagonalizes it.

The use of these results for zero-error capacities is described in
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `LinearMap.exists_cos_smul_add_sin_smul_eq_zero_of_odd`: a combination
  \(\cos\theta\, f + \sin\theta\, g\) with a kernel, for real spaces of odd dimension.
* `Kraus.ScalarNormalForm.exists_hermitian_middle`
* `Kraus.ScalarNormalForm.exists_diagonal_middle`

## References

* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

@[expose] public section

noncomputable section

open scoped Matrix
open Matrix

/-- Let \(V\) be a real vector space of odd dimension and \(\dim W \le \dim V\). For linear maps
\(f, g : V \to W\) there are \(\theta\) and \(v \ne 0\) with
\(\cos\theta\, f(v) + \sin\theta\, g(v) = 0\): the determinant of
\(\cos\theta\, f + \sin\theta\, g\) changes sign between \(\theta = 0\) and
\(\theta = \pi\). -/
theorem LinearMap.exists_cos_smul_add_sin_smul_eq_zero_of_odd {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (hodd : Odd (Module.finrank ℝ V))
    (h : Module.finrank ℝ W ≤ Module.finrank ℝ V) (f g : V →ₗ[ℝ] W) :
    ∃ θ : ℝ, ∃ v : V, v ≠ 0 ∧ Real.cos θ • f v + Real.sin θ • g v = 0 := by
  rcases h.lt_or_eq with hlt | heq
  · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := f) hlt)
    exact ⟨0, v, hv0, by simpa using hv⟩
  let e : W ≃ₗ[ℝ] V := LinearEquiv.ofFinrankEq W V heq
  let b := Module.finBasis ℝ V
  let F : ℝ → V →ₗ[ℝ] V := fun θ ↦
    Real.cos θ • (e.toLinearMap ∘ₗ f) + Real.sin θ • (e.toLinearMap ∘ₗ g)
  have hcont : Continuous fun θ ↦ LinearMap.det (F θ) := by
    simp only [F, ← LinearMap.det_toMatrix b, map_add, map_smul]
    fun_prop
  have hπ : LinearMap.det (F Real.pi) = -LinearMap.det (F 0) := by
    have : F Real.pi = (-1 : ℝ) • F 0 := by simp [F]
    rw [this, LinearMap.det_smul, hodd.neg_one_pow, neg_one_mul]
  obtain ⟨θ, -, hθ⟩ : (0 : ℝ) ∈ (fun θ ↦ LinearMap.det (F θ)) '' Set.uIcc 0 Real.pi := by
    refine intermediate_value_uIcc hcont.continuousOn ?_
    rw [hπ, Set.mem_uIcc]
    rcases le_total (LinearMap.det (F 0)) 0 with h0 | h0
    · exact .inl ⟨h0, by linarith⟩
    · exact .inr ⟨by linarith, h0⟩
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.bot_lt_ker_of_det_eq_zero hθ).ne'
  refine ⟨θ, v, hv0, e.injective ?_⟩
  simpa [F] using hv

namespace Kraus

local notation "Mat4" => Matrix (Fin 4) (Fin 4) ℂ
local notation "Mat84" => Matrix (Fin 4 ⊕ Fin 4) (Fin 4) ℂ

/-! ### Transport of normal forms -/

/-- The unitary conjugate of a traceless normal form is a traceless normal form. -/
theorem ScalarNormalForm.conj {K : Submodule ℂ Mat84} {L M N U : Mat4}
    (h : ScalarNormalForm K L M N) (hU : U * Uᴴ = 1) :
    ∃ K' : Submodule ℂ Mat84,
      ScalarNormalForm K' (Uᴴ * L * U) (Uᴴ * M * U) (Uᴴ * N * U) := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  let W : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ := fromBlocks Uᴴ 0 0 Uᴴ
  have hW : Wᴴ * W = 1 := by simp [W, fromBlocks_conjTranspose, fromBlocks_multiply, hU]
  have hφ : ∀ X Y : Mat4, rectTwoSidedMul W U (fromRows X Y) =
      fromRows (Uᴴ * X * U) (Uᴴ * Y * U) := fun X Y ↦ by
    change W * fromRows X Y * U = _
    simp [W, fromBlocks_mul_fromRows]
  obtain ⟨-, hrank, hT, hno2⟩ := rank_hypotheses_transport hW hU h.rank_eq h.le_rank
  have htr : ∀ X : Mat4, X.trace = 0 → (Uᴴ * X * U).trace = 0 := fun X hX ↦ by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, hX]
  refine ⟨_, hrank, hT.trans h.finrank_le, hno2, ⟨_, h.mem₀, by simp [hφ, hU']⟩,
    ⟨_, h.mem₁, by simp [hφ, hU']⟩, ⟨_, h.mem₂, hφ _ _⟩, ⟨_, h.mem₃, hφ _ _⟩, htr _ h.trace_L,
    htr _ h.trace_M, htr _ h.trace_N, ?_⟩
  rw [← hφ, ← hφ]
  convert h.linearIndependent.map' _
    (LinearMap.ker_eq_bot.mpr (rectTwoSidedMul_injective hW hU)) using 1
  ext i : 1
  fin_cases i <;> rfl

/-- For real \(s\) and complex \(z\), not both zero, there are \(a, b\) with
\(|a|^2 + |b|^2 = 1\) and a real \(r\) with \(|a|^2 - |b|^2 = r s\) and \(a \bar b = r z\). -/
private lemma exists_spinor (s : ℝ) (z : ℂ) (hsz : s ≠ 0 ∨ z ≠ 0) :
    ∃ a b : ℂ, a * star a + b * star b = 1 ∧ ∃ r : ℝ,
      a * star a - b * star b = r * s ∧ a * star b = r * z := by
  suffices h : ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ ∃ r : ℝ,
      a * star a - b * star b = r * s ∧ a * star b = r * z by
    obtain ⟨a, b, hab, r, h1, h2⟩ := h
    let n : ℝ := Complex.normSq a + Complex.normSq b
    have hn : 0 < n := by
      rcases hab with ha | hb
      · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr ha) (Complex.normSq_nonneg b)
      · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg a) (Complex.normSq_pos.mpr hb)
    let c : ℝ := (√n)⁻¹
    have hc : (c : ℂ) * c = (n : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hn.le, Complex.ofReal_inv]
    have hnC : (n : ℂ) = a * star a + b * star b := by simp [n, Complex.mul_conj]
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hst : star (c : ℂ) = c := Complex.conj_ofReal c
    refine ⟨c * a, c * b, ?_, c * c * r, ?_, ?_⟩ <;> simp only [star_mul', hst, Complex.ofReal_mul]
    · linear_combination (a * star a + b * star b) * hc - (n : ℂ)⁻¹ * hnC + inv_mul_cancel₀ hn0
    · linear_combination (c * c : ℂ) * h1
    · linear_combination (c * c : ℂ) * h2
  let n : ℝ := √(s ^ 2 + 4 * Complex.normSq z)
  have hn : (n : ℂ) ^ 2 = s ^ 2 + 4 * (z * star z) := by
    rw [Complex.star_def, Complex.mul_conj]
    exact_mod_cast Real.sq_sqrt (by have := Complex.normSq_nonneg z; positivity)
  by_cases h : n + s = 0
  · have hz : z = 0 := by
      have hns : (n : ℂ) = -s := by exact_mod_cast eq_neg_of_add_eq_zero_left h
      have : z * star z = 0 := by rw [hns] at hn; linear_combination -hn / 4
      simpa using this
    have hs : (s : ℂ) ≠ 0 := by exact_mod_cast hsz.resolve_right (not_not.mpr hz)
    exact ⟨0, 1, .inr one_ne_zero, -s⁻¹, by push_cast; field_simp; simp, by simp [hz]⟩
  · refine ⟨(n + s : ℝ), 2 * star z, .inl (by exact_mod_cast h), 2 * (n + s), ?_, ?_⟩
    · simp only [Complex.star_def, Complex.conj_ofReal, map_mul, Complex.conj_conj, map_ofNat]
      rw [Complex.star_def] at hn
      push_cast
      linear_combination hn
    · simp only [star_mul', star_star, star_ofNat]
      push_cast
      ring

/-- **Hermitian middle block.** A traceless normal form can be rotated by a \(2 \times 2\) matrix
acting on the two blocks so that its middle block becomes Hermitian. -/
theorem ScalarNormalForm.exists_hermitian_middle {K : Submodule ℂ Mat84} {L M N : Mat4}
    (h : ScalarNormalForm K L M N) :
    ∃ K' : Submodule ℂ Mat84, ∃ L' M' N' : Mat4, ScalarNormalForm K' L' M' N' ∧ M'ᴴ = M' := by
  let T₀ : Submodule ℂ Mat4 := gramSpan K ⊓ LinearMap.ker (traceLinearMap (Fin 4) ℂ ℂ)
  have hT₀adj : ∀ X ∈ T₀, Xᴴ ∈ T₀ := fun X hX ↦
    ⟨conjTranspose_mem_gramSpan hX.1, by
      have : X.trace = 0 := hX.2
      simp [trace_conjTranspose, this]⟩
  have hL : L ∈ T₀ := ⟨by simpa using fromRows_gram_mem h.mem₀ h.mem₃, h.trace_L⟩
  have hM : M ∈ T₀ := ⟨by simpa using fromRows_gram_mem h.mem₀ h.mem₂, h.trace_M⟩
  have hN : N ∈ T₀ := ⟨by simpa using fromRows_gram_mem h.mem₁ h.mem₂, h.trace_N⟩
  let Φ : ℝ × ℂ → Mat4 := fun x ↦ (x.1 : ℂ) • M + x.2 • L - star x.2 • N
  have hΦ : ∀ x, Φ x ∈ T₀ := fun x ↦
    T₀.sub_mem (T₀.add_mem (T₀.smul_mem _ hM) (T₀.smul_mem _ hL)) (T₀.smul_mem _ hN)
  have hΦadd : ∀ x y, Φ (x + y) = Φ x + Φ y := fun x y ↦ by
    simp only [Φ, Prod.fst_add, Prod.snd_add, Complex.ofReal_add, star_add]; module
  have hΦsmul : ∀ (r : ℝ) x, Φ (r • x) = (r : ℂ) • Φ x := fun r x ↦ by
    simp only [Φ, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.ofReal_mul,
      Complex.real_smul, Complex.star_def, map_mul, Complex.conj_ofReal]; module
  let f : ℝ × ℂ →ₗ[ℝ] ↥(T₀.restrictScalars ℝ ⊓ selfAdjoint.submodule ℝ Mat4) :=
    { toFun := fun x ↦ ⟨Φ x + (Φ x)ᴴ, T₀.add_mem (hΦ x) (hT₀adj _ (hΦ x)),
      by change (Φ x + (Φ x)ᴴ)ᴴ = _; simp [add_comm]⟩
      map_add' := fun x y ↦ Subtype.ext <| by simp [hΦadd]; abel
      map_smul' := fun r x ↦ Subtype.ext <| by
        change _ = (r : ℂ) • (Φ x + (Φ x)ᴴ)
        simp [hΦsmul, conjTranspose_smul] }
  let g : ℝ × ℂ →ₗ[ℝ] ↥(T₀.restrictScalars ℝ ⊓ selfAdjoint.submodule ℝ Mat4) :=
    { toFun := fun x ↦ ⟨Complex.I • (Φ x - (Φ x)ᴴ),
        T₀.smul_mem _ (T₀.sub_mem (hΦ x) (hT₀adj _ (hΦ x))), by
          change (Complex.I • (Φ x - (Φ x)ᴴ))ᴴ = _
          simp [conjTranspose_smul, ← smul_neg]⟩
      map_add' := fun x y ↦ Subtype.ext <| by
        simp only [hΦadd, conjTranspose_add, Submodule.coe_add]; module
      map_smul' := fun r x ↦ Subtype.ext <| by
        change _ = (r : ℂ) • (Complex.I • (Φ x - (Φ x)ᴴ))
        simp only [hΦsmul, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]; module }
  have hdim3 : Module.finrank ℝ (ℝ × ℂ) = 3 := by
    rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]
  obtain ⟨θ, x, hx, hθ⟩ := LinearMap.exists_cos_smul_add_sin_smul_eq_zero_of_odd
    (by rw [hdim3]; decide) (by
      rw [hdim3, T₀.finrank_inf_selfAdjoint hT₀adj]
      exact finrank_gramSpan_inf_ker_trace_le h.mem₀ h.finrank_le) f g
  -- The phase that makes the combination Hermitian.
  let ζ : ℂ := Complex.I * (Real.cos θ + Real.sin θ * Complex.I)
  have hζ : ζ ≠ 0 := by
    rw [show ζ = Complex.I * Complex.exp (θ * Complex.I) by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]]
    exact mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
  have hherm : (ζ • Φ x)ᴴ = ζ • Φ x := by
    have h1 : (Real.cos θ : ℂ) • (Φ x + (Φ x)ᴴ) +
        (Real.sin θ : ℂ) • (Complex.I • (Φ x - (Φ x)ᴴ)) = 0 := congrArg Subtype.val hθ
    have hstar : star ζ = -Complex.I * (Real.cos θ - Real.sin θ * Complex.I) := by
      simp only [ζ, Complex.star_def, map_mul, map_add, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [conjTranspose_smul, hstar, ← sub_eq_zero]
    calc _ = -Complex.I • ((Real.cos θ : ℂ) • (Φ x + (Φ x)ᴴ) +
          (Real.sin θ : ℂ) • (Complex.I • (Φ x - (Φ x)ᴴ))) := by simp only [ζ]; module
      _ = 0 := by rw [h1, smul_zero]
  obtain ⟨a, b, hab, r, hr1, hr2⟩ := exists_spinor x.1 x.2 (by
    by_contra hne
    push Not at hne
    exact hx (Prod.ext hne.1 hne.2))
  have hr2' : b * star a = r * star x.2 := by simpa [mul_comm] using congrArg star hr2
  have hunit : ∀ X : Mat4, (a * star a + b * star b) • X = X := fun X ↦ by rw [hab, one_smul]
  let W : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ :=
    fromBlocks (a • 1) (-b • 1) (star b • 1) (star a • 1)
  have hW : Wᴴ * W = 1 := by
    rw [← fromBlocks_one, fromBlocks_conjTranspose, fromBlocks_multiply]
    simp only [conjTranspose_smul, conjTranspose_one, star_star, star_neg, Matrix.smul_mul,
      Matrix.one_mul]
    congr 1
    · exact Eq.trans (by module) (hunit 1)
    · module
    · module
    · exact Eq.trans (by module) (hunit 1)
  let φ : Mat84 →ₗ[ℂ] Mat84 := rectTwoSidedMul W 1
  have hφ : ∀ X Y : Mat4, φ (fromRows X Y) =
      fromRows (a • X - b • Y) (star b • X + star a • Y) := fun X Y ↦ by
    change W * fromRows X Y * (1 : Mat4) = _
    simp [W, fromBlocks_mul_fromRows, sub_eq_add_neg]
  obtain ⟨-, hrank, hT, hno2⟩ :=
    rank_hypotheses_transport hW (Matrix.one_mul (1 : Mat4)) h.rank_eq h.le_rank
  have hinj : Function.Injective φ := rectTwoSidedMul_injective hW (Matrix.one_mul (1 : Mat4))
  -- The four generators of the rotated space.
  have hcomb : ∀ {X₁ Y₁ X₂ Y₂ : Mat4}, fromRows X₁ Y₁ ∈ K → fromRows X₂ Y₂ ∈ K → ∀ s t : ℂ,
      ∀ X Y : Mat4, a • (s • X₁ + t • X₂) - b • (s • Y₁ + t • Y₂) = X →
        star b • (s • X₁ + t • X₂) + star a • (s • Y₁ + t • Y₂) = Y →
        φ (s • fromRows X₁ Y₁ + t • fromRows X₂ Y₂) = fromRows X Y ∧ fromRows X Y ∈ K.map φ :=
    fun {X₁ Y₁ X₂ Y₂} h₁ h₂ s t X Y hX hY ↦ by
      have he : φ (s • fromRows X₁ Y₁ + t • fromRows X₂ Y₂) = fromRows X Y := by
        rw [smul_fromRows, smul_fromRows, fromRows_add, hφ, hX, hY]
      exact ⟨he, he ▸ ⟨_, K.add_mem (K.smul_mem s h₁) (K.smul_mem t h₂), rfl⟩⟩
  have h₀ := (hcomb h.mem₀ h.mem₁ (star a) (-star b) 1 0
    (Eq.trans (by module) (hunit 1)) (by module)).2
  have h₁ := (hcomb h.mem₀ h.mem₁ b a 0 1 (by module)
    (Eq.trans (by module) (hunit 1))).2
  let M' : Mat4 := ζ • ((r : ℂ) • Φ x)
  have hM' : M' = ζ • ((a * star a - b * star b) • M + (a * star b) • L - (b * star a) • N) := by
    rw [hr1, hr2, hr2']; simp only [M', Φ]; module
  let L' : Mat4 := ζ • ((a * a) • L - (2 * (a * b)) • M + (b * b) • N)
  let N' : Mat4 := ζ • ((star b * star b) • L + (2 * (star a * star b)) • M + (star a * star a) • N)
  obtain ⟨hA, hAK⟩ := hcomb h.mem₂ h.mem₃ (ζ * star a) (ζ * star b) M' N'
    (by rw [hM']; module) (by simp only [N']; module)
  obtain ⟨hB, hBK⟩ := hcomb h.mem₂ h.mem₃ (ζ * -b) (ζ * a) L' M'
    (by simp only [L']; module) (by rw [hM']; module)
  refine ⟨K.map φ, L', M', N', ⟨hrank, hT.trans h.finrank_le, hno2, h₀, h₁, hAK, hBK,
    ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [L', h.trace_L, h.trace_M, h.trace_N]
  · simp [hM', h.trace_L, h.trace_M, h.trace_N]
  · simp [N', h.trace_L, h.trace_M, h.trace_N]
  · rw [LinearIndependent.pair_iff, ← hA, ← hB]
    intro s t hst
    rw [← φ.map_smul, ← φ.map_smul, ← φ.map_add, map_eq_zero_iff φ hinj] at hst
    have hst' : (ζ * (s * star a - t * b)) • fromRows M N +
        (ζ * (s * star b + t * a)) • fromRows L M = 0 := by rw [← hst]; module
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.mp h.linearIndependent _ _ hst'
    have h1' := (mul_eq_zero.mp h1).resolve_left hζ
    have h2' := (mul_eq_zero.mp h2).resolve_left hζ
    exact ⟨by linear_combination a * h1' + b * h2' - s * hab,
      by linear_combination star a * h2' - star b * h1' - t * hab⟩
  · have : M' = (r : ℂ) • (ζ • Φ x) := smul_comm _ _ _
    rw [this, conjTranspose_smul, hherm, Complex.star_def, Complex.conj_ofReal]

/-- **Diagonal middle block.** A traceless normal form can be transformed so that its middle block
is a real diagonal matrix. -/
theorem ScalarNormalForm.exists_diagonal_middle {K : Submodule ℂ Mat84} {L M N : Mat4}
    (h : ScalarNormalForm K L M N) :
    ∃ K' : Submodule ℂ Mat84, ∃ L' N' : Mat4, ∃ m : Fin 4 → ℝ,
      ScalarNormalForm K' L' (diagonal fun j ↦ (m j : ℂ)) N' := by
  obtain ⟨K₁, L₁, M₁, N₁, h₁, hM₁⟩ := h.exists_hermitian_middle
  have hM : M₁.IsHermitian := hM₁
  let U : Mat4 := hM.eigenvectorUnitary
  have hU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.property
  obtain ⟨K₂, h₂⟩ := h₁.conj hU
  have hdiag : Uᴴ * M₁ * U = diagonal fun j ↦ (hM.eigenvalues j : ℂ) := by
    simpa [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose, Function.comp_def] using
      hM.conjStarAlgAut_star_eigenvectorUnitary
  exact ⟨K₂, _, _, hM.eigenvalues, hdiag ▸ h₂⟩

end Kraus

end
