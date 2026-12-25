/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.ConeBaseNorm
import QICLean.Analysis.Real.BirkhoffContractionScalar
import QICLean.Analysis.Real.BirkhoffProjectiveGeometry
import QICLean.Analysis.ProjectiveFixedRay
public import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Contraction of base norms and negativities

For a cone \(C\) with a functional \(e\) positive off zero, the negativity of a difference
\(a-b\) of cone elements with \(e(b)\le e(a)\) is at most \(e(b)\tanh(h(a,b)/4)\), where \(h\) is
Hilbert's projective metric. Consequently a cone-preserving map \(T\) that preserves the
functional contracts negativities, and base norms of vectors in the kernel of \(e\), by
\(\tanh(\Delta(T)/4)\), and contracts the base norm of a vector whose image lies outside the cone
by \(\tanh(\Delta(T)/2)\).

These are Propositions 7, 8, 10, 12, 13 and 16 and Corollaries 9, 11 and 15 of Reeb, Kastoryano
and Wolf, arXiv:1102.5170.
-/

@[expose] public section

open scoped ENNReal

namespace ProperCone

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : ProperCone ℝ E} {K : ProperCone ℝ F}
    {e : StrongDual ℝ E} {e' : StrongDual ℝ F}

/-! ### Scalar inequalities -/

private theorem one_sub_mul_one_sub_le {l μ : ℝ} (hl : 0 ≤ l) (hμ : 0 ≤ μ) :
    (1 - l) * (1 - μ) ≤ (1 - √(l * μ)) ^ 2 := by
  have h : (√l - √μ) ^ 2 = l + μ - 2 * √(l * μ) := by
    rw [Real.sqrt_mul hl, sub_sq, Real.sq_sqrt hl, Real.sq_sqrt hμ]
    ring
  nlinarith [sq_nonneg (√l - √μ), Real.sq_sqrt (mul_nonneg hl hμ)]

private theorem ratio_bound {l μ A B : ℝ} (hl : 0 ≤ l) (hμ : 0 ≤ μ) (hl1 : l ≤ 1)
    (hp : l * μ < 1) (hB : 0 ≤ B) (hBA : B ≤ A) :
    (1 - l) * (B - μ * A) / (1 - l * μ) ≤ B * ((1 - √(l * μ)) / (1 + √(l * μ))) := by
  set r := √(l * μ)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = l * μ := Real.sq_sqrt (mul_nonneg hl hμ)
  have hr1 : r < 1 := by nlinarith
  have h₁ := one_sub_mul_one_sub_le hl hμ
  have h₂ : B - μ * A ≤ B * (1 - μ) := by nlinarith
  rw [← hr2, show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, ← mul_div_assoc,
    div_le_div_iff₀ (mul_pos (sub_pos.2 hr1) (by linarith)) (by linarith)]
  have h₃ : (1 - l) * (B - μ * A) ≤ B * (1 - r) ^ 2 := by
    calc _ ≤ (1 - l) * (B * (1 - μ)) := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.2 hl1)
      _ = B * ((1 - l) * (1 - μ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ hB
  nlinarith [mul_le_mul_of_nonneg_right h₃ (by linarith : 0 ≤ 1 + r)]

private theorem baseNorm_ratio_bound {l μ A B : ℝ} (hl : 0 ≤ l) (hμ : 0 ≤ μ)
    (hl1 : l ≤ 1) (hμ1 : μ ≤ 1)
    (hp : l * μ < 1) (hμA : μ * A ≤ B) (hA : 0 ≤ A) (hBA : B ≤ A) :
    A - B + 2 * ((1 - l) * (B - μ * A) / (1 - l * μ)) ≤
      (A + B) * ((1 - l * μ) / (1 + l * μ)) := by
  have hd : 0 < 1 - l * μ := sub_pos.2 hp
  have hp0 := mul_nonneg hl hμ
  have hr2 : √(l * μ) ^ 2 = l * μ := Real.sq_sqrt hp0
  have h₁ := one_sub_mul_one_sub_le hl hμ
  have hkey : (1 - l) * (1 - μ) * (1 + l * μ) ≤ (1 - l * μ) ^ 2 := by
    calc _ ≤ (1 - √(l * μ)) ^ 2 * (1 + l * μ) :=
          mul_le_mul_of_nonneg_right h₁ (by linarith)
      _ ≤ (1 - √(l * μ)) ^ 2 * (1 + √(l * μ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [Real.sqrt_nonneg (l * μ)]) (sq_nonneg _)
      _ = (1 - √(l * μ) ^ 2) ^ 2 := by ring
      _ = _ := by rw [hr2]
  have e₁ : A - B + 2 * ((1 - l) * (B - μ * A) / (1 - l * μ)) =
      ((A - B) * (1 - l * μ) + 2 * ((1 - l) * (B - μ * A))) / (1 - l * μ) := by
    field_simp
  rw [e₁, ← mul_div_assoc, div_le_div_iff₀ hd (by linarith)]
  have hμp : l * μ ≤ μ := mul_le_of_le_one_left hμ hl1
  have hg₁ : 0 ≤ (B - μ * A) * (2 * ((1 - l * μ) ^ 2 - (1 - l) * (1 - μ) * (1 + l * μ))) :=
    mul_nonneg (sub_nonneg.2 hμA) (by linarith)
  have hg₂ : 0 ≤ (A - B) * (2 * (1 - l * μ) * (μ - l * μ)) :=
    mul_nonneg (sub_nonneg.2 hBA) (mul_nonneg (by linarith) (sub_nonneg.2 hμp))
  rcases hμ1.eq_or_lt with rfl | hμ1
  · have hAB : A = B := by linarith
    subst hAB
    nlinarith [mul_nonneg hA (sq_nonneg (1 - l * 1))]
  · refine le_of_mul_le_mul_left ?_ (sub_pos.2 hμ1)
    linear_combination hg₁ + hg₂

private theorem contractionFactor_toReal {a b : E} (ha₀ : a ≠ 0) (hb₀ : b ≠ 0)
    (hl : 0 < C.lowerRatio a b) (hμ : 0 < C.lowerRatio b a)
    (hp : C.lowerRatio a b * C.lowerRatio b a ≤ 1) :
    (projectiveContractionFactor (C.projectiveEDist a b)).toReal =
        (1 - √(C.lowerRatio a b * C.lowerRatio b a)) /
          (1 + √(C.lowerRatio a b * C.lowerRatio b a)) ∧
      (projectiveContractionFactor (2 * C.projectiveEDist a b)).toReal =
        (1 - C.lowerRatio a b * C.lowerRatio b a) /
          (1 + C.lowerRatio a b * C.lowerRatio b a) := by
  set p := C.lowerRatio a b * C.lowerRatio b a
  have hp0 : 0 < p := mul_pos hl hμ
  have hd : C.projectiveEDist a b = ENNReal.ofReal (-Real.log p) :=
    projectiveEDist_eq_ofReal ha₀ hb₀ hl hμ
  have hlog : 0 ≤ -Real.log p := neg_nonneg.2 (Real.log_nonpos hp0.le hp)
  have htanh {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 hx) (Real.cosh_pos x).le
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (-Real.log p) = ENNReal.ofReal (2 * -Real.log p) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  rw [hd, h2, projectiveContractionFactor, projectiveContractionFactor,
    ite_eq_right ENNReal.ofReal_ne_top, ite_eq_right ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hlog, ENNReal.toReal_ofReal (mul_nonneg zero_le_two hlog),
    ENNReal.toReal_ofReal (htanh (div_nonneg hlog zero_le_four)),
    ENNReal.toReal_ofReal (htanh (div_nonneg (mul_nonneg zero_le_two hlog) zero_le_four))]
  have h₁ := Real.birkhoff_sqrt_ratio_eq_tanh hp0 one_pos
  have h₂ := Real.birkhoff_sqrt_ratio_eq_tanh (pow_pos hp0 2) one_pos
  rw [Real.sqrt_one, one_div, Real.log_inv] at h₁ h₂
  rw [Real.sqrt_sq hp0.le, Real.log_pow] at h₂
  refine ⟨h₁.symm, h₂.symm ▸ ?_⟩
  push_cast
  ring_nf

/-! ### Two cone elements -/

/-- The negativity of \(a-b\) vanishes when \(\inf(a/b)\ge1\). -/
private theorem sub_mem_of_one_le_lowerRatio (he : ∀ x ∈ C, x ≠ 0 → 0 < e x) {a b : E}
    (ha : a ∈ C) (hb : b ∈ C) (hb₀ : b ≠ 0) (hl : 1 ≤ C.lowerRatio a b) : a - b ∈ C := by
  have h := C.add_mem (lowerRatio_mem_of_salient (salient_of_pos_off_zero he) ha hb hb₀).2
    (C.smul_mem hb (sub_nonneg.2 hl))
  have e₁ : a - b = a - C.lowerRatio a b • b + (C.lowerRatio a b - 1) • b := by module
  rw [e₁]
  exact h

/-- The reversed lower ratio is at most the ratio of the functional values. -/
private theorem lowerRatio_mul_le (he : ∀ x ∈ C, x ≠ 0 → 0 < e x) {a b : E}
    (ha : a ∈ C) (hb : b ∈ C) (hb₀ : b ≠ 0) : C.lowerRatio a b * e b ≤ e a := by
  have h := nonneg_of_pos_off_zero he
    (lowerRatio_mem_of_salient (salient_of_pos_off_zero he) ha hb hb₀).2
  rw [map_sub, map_smul, smul_eq_mul] at h
  linarith

theorem negativity_of_mem (he : ∀ x ∈ C, x ≠ 0 → 0 < e x) {v : E} (hv : v ∈ C) :
    C.negativity e v = 0 := by
  have he₀ x (hx : x ∈ C) := nonneg_of_pos_off_zero he hx
  exact le_antisymm (by simpa using negativity_le he₀ C.zero_mem (by simpa using hv))
    (negativity_nonneg he₀ v)

/-- The decomposition behind the bounds: for \(\lambda=\inf(a/b)\) and \(\mu=\inf(b/a)\) with
\(\lambda\mu<1\) and \(\lambda,\mu\le1\), the negativity of \(a-b\) is at most
\((1-\lambda)(e(b)-\mu e(a))/(1-\lambda\mu)\). arXiv:1102.5170, Equation (25). -/
theorem negativity_sub_le_lowerRatio (he : ∀ x ∈ C, x ≠ 0 → 0 < e x) {a b : E}
    (ha : a ∈ C) (hb : b ∈ C) (ha₀ : a ≠ 0) (hb₀ : b ≠ 0) (hl : C.lowerRatio a b ≤ 1)
    (hμ : C.lowerRatio b a ≤ 1) (hp : C.lowerRatio a b * C.lowerRatio b a < 1) :
    C.negativity e (a - b) ≤ (1 - C.lowerRatio a b) * (e b - C.lowerRatio b a * e a) /
      (1 - C.lowerRatio a b * C.lowerRatio b a) := by
  have hs := salient_of_pos_off_zero he
  obtain ⟨_, hab⟩ := lowerRatio_mem_of_salient hs ha hb hb₀
  obtain ⟨_, hba⟩ := lowerRatio_mem_of_salient hs hb ha ha₀
  set l := C.lowerRatio a b
  set μ := C.lowerRatio b a
  have hd : 0 < 1 - l * μ := sub_pos.2 hp
  have h₁ := C.smul_mem hba (div_nonneg (sub_nonneg.2 hl) hd.le)
  have h₂ : a - b + ((1 - l) / (1 - l * μ)) • (b - μ • a) ∈ C := by
    have h := C.smul_mem hab (div_nonneg (sub_nonneg.2 hμ) hd.le)
    have e₁ : 1 - (1 - l) / (1 - l * μ) * μ = (1 - μ) / (1 - l * μ) := by field_simp; ring
    have e₂ : 1 - (1 - l) / (1 - l * μ) = (1 - μ) / (1 - l * μ) * l := by field_simp; ring
    have : a - b + ((1 - l) / (1 - l * μ)) • (b - μ • a) =
        (1 - (1 - l) / (1 - l * μ) * μ) • a - (1 - (1 - l) / (1 - l * μ)) • b := by module
    rw [this, e₁, e₂, mul_smul, ← smul_sub]
    exact h
  refine (negativity_le (fun x hx ↦ nonneg_of_pos_off_zero he hx) h₁ h₂).trans (le_of_eq ?_)
  rw [map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- **Negativity against Hilbert's projective metric**, arXiv:1102.5170, Proposition 7,
Equation (24): \(N(a-b)\le e(b)\tanh(h(a,b)/4)\) for cone elements with \(e(b)\le e(a)\). -/
theorem negativity_sub_le (he : ∀ x ∈ C, x ≠ 0 → 0 < e x) {a b : E}
    (ha : a ∈ C) (hb : b ∈ C) (hab : e b ≤ e a) :
    C.negativity e (a - b) ≤
      e b * (projectiveContractionFactor (C.projectiveEDist a b)).toReal := by
  have hs := salient_of_pos_off_zero he
  have he₀ x (hx : x ∈ C) := nonneg_of_pos_off_zero he hx
  by_cases hb₀ : b = 0
  · simp [hb₀, negativity_of_mem he ha]
  have ha₀ : a ≠ 0 := by
    rintro rfl
    exact (he b hb hb₀).not_ge (by simpa using hab)
  by_cases htop : C.projectiveEDist a b = ⊤
  · rw [htop]
    simpa [projectiveContractionFactor] using negativity_le he₀ hb (by simpa using ha)
  obtain ⟨hl, hμ⟩ := (projectiveEDist_ne_top_iff ha₀ hb₀).1 htop
  rw [(contractionFactor_toReal ha₀ hb₀ hl hμ
    (lowerRatio_mul_le_one_of_salient hs ha hb ha₀ hb₀)).1]
  have hμ1 : C.lowerRatio b a ≤ 1 := by
    have h := lowerRatio_mul_le he hb ha ha₀
    have := he a ha ha₀
    by_contra! hlt
    nlinarith
  rcases le_or_gt 1 (C.lowerRatio a b) with h1 | h1
  · rw [negativity_of_mem he (sub_mem_of_one_le_lowerRatio he ha hb hb₀ h1)]
    refine mul_nonneg (he₀ b hb) (div_nonneg (sub_nonneg.2 (Real.sqrt_le_one.2
      (lowerRatio_mul_le_one_of_salient hs ha hb ha₀ hb₀))) (by positivity))
  · have hp : C.lowerRatio a b * C.lowerRatio b a < 1 := by nlinarith
    exact (negativity_sub_le_lowerRatio he ha hb ha₀ hb₀ h1.le hμ1 hp).trans
      (ratio_bound hl.le hμ.le h1.le hp (he₀ b hb) hab)

/-- If \(a-b\) lies outside the cone and \(e(b)\le e(a)\), then
\(\lVert a-b\rVert\le(e(a)+e(b))\tanh(h(a,b)/2)\). This is the two-element case of
arXiv:1102.5170, Proposition 10. -/
theorem baseNorm_sub_le (he : ∀ x ∈ C, x ≠ 0 → 0 < e x) {a b : E}
    (ha : a ∈ C) (hb : b ∈ C) (hab : e b ≤ e a) (hn : a - b ∉ C) :
    C.baseNorm e (a - b) ≤
      (e a + e b) * (projectiveContractionFactor (2 * C.projectiveEDist a b)).toReal := by
  have hs := salient_of_pos_off_zero he
  have he₀ x (hx : x ∈ C) := nonneg_of_pos_off_zero he hx
  have hb₀ : b ≠ 0 := by
    rintro rfl
    exact hn (by simpa using ha)
  have ha₀ : a ≠ 0 := by
    rintro rfl
    exact (he b hb hb₀).not_ge (by simpa using hab)
  by_cases htop : C.projectiveEDist a b = ⊤
  · rw [htop, ENNReal.mul_top two_ne_zero]
    have h := negativity_le he₀ hb (by simpa using ha : a - b + b ∈ C)
    simp only [projectiveContractionFactor, ite_true, ENNReal.toReal_one, mul_one, baseNorm,
      map_sub]
    linarith
  obtain ⟨hl, hμ⟩ := (projectiveEDist_ne_top_iff ha₀ hb₀).1 htop
  rw [(contractionFactor_toReal ha₀ hb₀ hl hμ
    (lowerRatio_mul_le_one_of_salient hs ha hb ha₀ hb₀)).2]
  have h1 : C.lowerRatio a b < 1 := by
    by_contra! h1
    exact hn (sub_mem_of_one_le_lowerRatio he ha hb hb₀ h1)
  have h := lowerRatio_mul_le he hb ha ha₀
  have hμ1 : C.lowerRatio b a ≤ 1 := by
    have := he a ha ha₀
    by_contra! hlt
    nlinarith
  have hp : C.lowerRatio a b * C.lowerRatio b a < 1 := by nlinarith
  rw [baseNorm, map_sub]
  have h₂ := negativity_sub_le_lowerRatio he ha hb ha₀ hb₀ h1.le hμ1 hp
  exact le_trans (by linarith) (baseNorm_ratio_bound hl.le hμ.le h1.le hμ1 hp h
    (he₀ a ha) hab)

/-- For two elements of the base, half the base norm of the difference is the negativity and is
bounded by the chain of arXiv:1102.5170, Equations (26)–(28), written with
\(\lambda=\inf(b_1/b_2)\) and \(\mu=\inf(b_2/b_1)=1/\sup(b_1/b_2)\). -/
theorem negativity_sub_le_of_base (he : ∀ x ∈ C, x ≠ 0 → 0 < e x) {a b : E}
    (ha : a ∈ C) (hb : b ∈ C) (ha₁ : e a = 1) (hb₁ : e b = 1) :
    C.baseNorm e (a - b) / 2 = C.negativity e (a - b) ∧
    C.negativity e (a - b) ≤ (1 - C.lowerRatio a b) * (1 - C.lowerRatio b a) /
      (1 - C.lowerRatio a b * C.lowerRatio b a) ∧
    (1 - C.lowerRatio a b) * (1 - C.lowerRatio b a) / (1 - C.lowerRatio a b * C.lowerRatio b a) ≤
      1 / (1 + C.lowerRatio a b) - C.lowerRatio b a / (1 + C.lowerRatio b a) := by
  have hs := salient_of_pos_off_zero he
  have ha₀ : a ≠ 0 := by rintro rfl; simp at ha₁
  have hb₀ : b ≠ 0 := by rintro rfl; simp at hb₁
  have hl := (lowerRatio_mem_of_salient hs ha hb hb₀).1
  have hμ := (lowerRatio_mem_of_salient hs hb ha ha₀).1
  have hl1 := lowerRatio_mul_le he ha hb hb₀
  have hμ1 := lowerRatio_mul_le he hb ha ha₀
  rw [ha₁, hb₁, mul_one] at hl1 hμ1
  refine ⟨by rw [baseNorm, map_sub, ha₁, hb₁]; ring, ?_, ?_⟩
  · rcases hl1.eq_or_lt with h | h
    · rw [negativity_of_mem he (sub_mem_of_one_le_lowerRatio he ha hb hb₀ h.ge), h]
      simp
    · have hp : C.lowerRatio a b * C.lowerRatio b a < 1 := by nlinarith
      have h := negativity_sub_le_lowerRatio he ha hb ha₀ hb₀ h.le hμ1 hp
      rwa [ha₁, hb₁, mul_one] at h
  · set l := C.lowerRatio a b
    set μ := C.lowerRatio b a
    have e₁ : 1 / (1 + l) - μ / (1 + μ) = (1 - l * μ) / ((1 + l) * (1 + μ)) := by
      field_simp
      ring
    rw [e₁]
    have hp : l * μ ≤ 1 := by nlinarith
    rcases hp.eq_or_lt with h | h
    · simp [h]
    · rw [div_le_div_iff₀ (sub_pos.2 h) (by positivity)]
      nlinarith [sq_nonneg (l - μ)]

/-! ### Cone-preserving maps -/

/-- The bound for one cone-preserving map and one decomposition. -/
private theorem negativity_map_le_of_decomposition (he' : ∀ y ∈ K, y ≠ 0 → 0 < e' y)
    {T : E →ₗ[ℝ] F} (hT : ∀ x ∈ C, T x ∈ K) {v c : E} (hv : 0 ≤ e' (T v)) (hc : c ∈ C)
    (hvc : v + c ∈ C) :
    K.negativity e' (T v) ≤ e' (T c) *
      (projectiveContractionFactor (C.projectiveDiameterNonzeroInputs K T)).toReal := by
  have hle : e' (T c) ≤ e' (T (v + c)) := by rw [map_add, map_add]; linarith
  have hTv : T v = T (v + c) - T c := by simp
  by_cases hc₀ : T c = 0
  · have h : T v ∈ K := by
      rw [hTv, hc₀, sub_zero]
      exact hT _ hvc
    simp [negativity_of_mem he' h, hc₀]
  have hpos := he' _ (hT _ hc) hc₀
  have hc₁ : c ≠ 0 := fun h ↦ hc₀ (by simp [h])
  have hvc₁ : v + c ≠ 0 := fun h ↦ (hpos.trans_le hle).ne' (by simp [h])
  rw [hTv]
  refine (negativity_sub_le he' (hT _ hvc) (hT _ hc) hle).trans
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (projectiveContractionFactor_ne_top _)
      (projectiveContractionFactor_mono
        (projectiveEDist_map_le_diameter_nonzero_inputs hvc hvc₁ hc hc₁))) hpos.le)

/-- **Contraction of negativities under non-deterministic operations**, arXiv:1102.5170,
Proposition 13: cone-preserving maps \(T_i\) with \(\sum_ie_i(T_ix)\le e(x)\) on the cone satisfy
\(\sum_iN(T_iv)\le N(v)\tanh(\max_i\Delta(T_i)/4)\) if every \(e_i(T_iv)\) is nonnegative. -/
theorem sum_negativity_map_le {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)] {K : ∀ i, ProperCone ℝ (G i)}
    {f : ∀ i, StrongDual ℝ (G i)} (hC : (interior (C : Set E)).Nonempty)
    (hf : ∀ i, ∀ y ∈ K i, y ≠ 0 → 0 < f i y) {T : ∀ i, E →ₗ[ℝ] G i}
    (hT : ∀ i, ∀ x ∈ C, T i x ∈ K i) (hsum : ∀ x ∈ C, ∑ i, f i (T i x) ≤ e x)
    {v : E} (hv : ∀ i, 0 ≤ f i (T i v)) :
    ∑ i, (K i).negativity (f i) (T i v) ≤ C.negativity e v *
      (projectiveContractionFactor
        (⨆ i, C.projectiveDiameterNonzeroInputs (K i) (T i))).toReal := by
  refine le_negativity_mul hC ENNReal.toReal_nonneg fun c hc hvc ↦ ?_
  calc _ ≤ ∑ i, f i (T i c) * (projectiveContractionFactor
        (⨆ i, C.projectiveDiameterNonzeroInputs (K i) (T i))).toReal := by
        refine Finset.sum_le_sum fun i _ ↦
          (negativity_map_le_of_decomposition (hf i) (hT i) (hv i) hc hvc).trans
            (mul_le_mul_of_nonneg_left ?_ (nonneg_of_pos_off_zero (hf i) (hT i c hc)))
        exact ENNReal.toReal_mono (projectiveContractionFactor_ne_top _)
          (projectiveContractionFactor_mono
            (le_iSup (fun i ↦ C.projectiveDiameterNonzeroInputs (K i) (T i)) i))
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hsum c hc) ENNReal.toReal_nonneg

/-- The preceding bound for the normalized outputs \(T_i(v)=p_i\rho_i\), as printed in
arXiv:1102.5170, Proposition 13. -/
theorem sum_mul_negativity_le {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)] {K : ∀ i, ProperCone ℝ (G i)}
    {f : ∀ i, StrongDual ℝ (G i)} (hC : (interior (C : Set E)).Nonempty)
    (hK : ∀ i, (interior (K i : Set (G i))).Nonempty)
    (hf : ∀ i, ∀ y ∈ K i, y ≠ 0 → 0 < f i y) {T : ∀ i, E →ₗ[ℝ] G i}
    (hT : ∀ i, ∀ x ∈ C, T i x ∈ K i) (hsum : ∀ x ∈ C, ∑ i, f i (T i x) ≤ e x)
    {v : E} (hv : ∀ i, 0 ≤ f i (T i v)) {ρ : ∀ i, G i}
    (hρ : ∀ i, 0 < f i (T i v) → T i v = f i (T i v) • ρ i) :
    ∑ i, f i (T i v) * (K i).negativity (f i) (ρ i) ≤ C.negativity e v *
      (projectiveContractionFactor
        (⨆ i, C.projectiveDiameterNonzeroInputs (K i) (T i))).toReal := by
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (sum_negativity_map_le hC hf hT hsum hv)
  have he₀ y (hy : y ∈ K i) := nonneg_of_pos_off_zero (hf i) hy
  rcases (hv i).eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact negativity_nonneg he₀ _
  · rw [← negativity_smul (hK i) he₀ h, ← hρ i h]

/-- **Contraction of negativities**, arXiv:1102.5170, Proposition 8: a cone-preserving map with
\(e'(Tx)=e(x)\) on the cone satisfies \(N(Tv)\le N(v)\tanh(\Delta(T)/4)\) when \(e(v)\ge0\). -/
theorem negativity_map_le (hC : (interior (C : Set E)).Nonempty)
    (he' : ∀ y ∈ K, y ≠ 0 → 0 < e' y) {T : E →ₗ[ℝ] F} (hT : ∀ x ∈ C, T x ∈ K)
    (hTe : ∀ x ∈ C, e' (T x) = e x) {v : E} (hv : 0 ≤ e v) :
    K.negativity e' (T v) ≤ C.negativity e v *
      (projectiveContractionFactor (C.projectiveDiameterNonzeroInputs K T)).toReal := by
  refine le_negativity_mul hC ENNReal.toReal_nonneg fun c hc hvc ↦ ?_
  have h := hTe _ hvc
  rw [map_add, map_add, map_add, hTe c hc] at h
  rw [← hTe c hc]
  exact negativity_map_le_of_decomposition he' hT (by linarith) hc hvc

/-- A map preserving the functional on a generating cone preserves it everywhere. -/
theorem map_functional_eq (hC : (interior (C : Set E)).Nonempty) {T : E →ₗ[ℝ] F}
    (hTe : ∀ x ∈ C, e' (T x) = e x) (v : E) : e' (T v) = e v := by
  obtain ⟨c, hc, hvc⟩ := exists_mem_add_mem hC v
  have h := hTe _ hvc
  rw [map_add, map_add, map_add, hTe c hc] at h
  linarith

/-- **Contraction of base norm distances**, arXiv:1102.5170, Corollary 9, for \(v=v_1-v_2\) with
\(e(v)=0\). -/
theorem baseNorm_map_le (hC : (interior (C : Set E)).Nonempty)
    (he' : ∀ y ∈ K, y ≠ 0 → 0 < e' y) {T : E →ₗ[ℝ] F} (hT : ∀ x ∈ C, T x ∈ K)
    (hTe : ∀ x ∈ C, e' (T x) = e x) {v : E} (hv : e v = 0) :
    K.baseNorm e' (T v) ≤ C.baseNorm e v *
      (projectiveContractionFactor (C.projectiveDiameterNonzeroInputs K T)).toReal := by
  have h := negativity_map_le hC he' hT hTe hv.ge
  rw [baseNorm, baseNorm, map_functional_eq hC hTe, hv]
  linarith

/-- **Contraction of base norms outside the cone**, arXiv:1102.5170, Proposition 10: if
\(e(v)\ge0\) and \(Tv\) lies outside the output cone, then
\(\lVert Tv\rVert\le\lVert v\rVert\tanh(\Delta(T)/2)\). -/
theorem baseNorm_map_le_of_notMem (hC : (interior (C : Set E)).Nonempty)
    (he' : ∀ y ∈ K, y ≠ 0 → 0 < e' y) {T : E →ₗ[ℝ] F} (hT : ∀ x ∈ C, T x ∈ K)
    (hTe : ∀ x ∈ C, e' (T x) = e x) {v : E} (hv : 0 ≤ e v) (hTv : T v ∉ K) :
    K.baseNorm e' (T v) ≤ C.baseNorm e v *
      (projectiveContractionFactor (2 * C.projectiveDiameterNonzeroInputs K T)).toReal := by
  set τ := (projectiveContractionFactor (2 * C.projectiveDiameterNonzeroInputs K T)).toReal
  have hτ : 0 ≤ τ := ENNReal.toReal_nonneg
  have h := le_negativity_mul (e := e) hC (v := v) (a := K.baseNorm e' (T v) - e v * τ)
    (mul_nonneg zero_le_two hτ) fun c hc hvc ↦ by
      have hsub : T v = T (v + c) - T c := by simp
      have hle : e' (T c) ≤ e' (T (v + c)) := by
        rw [hTe c hc, hTe _ hvc, map_add]
        linarith
      have hc₁ : c ≠ 0 := by
        rintro rfl
        exact hTv (by simpa using hT _ hvc)
      have hvc₁ : v + c ≠ 0 := by
        intro h0
        have hc0 : e' (T c) ≤ 0 := by simpa [h0] using hle
        have hTc : T c = 0 := by
          by_contra hne
          exact (he' _ (hT _ hc) hne).not_ge hc0
        exact hTv (by rw [hsub, h0, hTc]; simp)
      have h₁ := baseNorm_sub_le he' (hT _ hvc) (hT _ hc) hle (hsub ▸ hTv)
      rw [← hsub, hTe c hc, hTe _ hvc, map_add] at h₁
      have h₂ : (projectiveContractionFactor (2 * K.projectiveEDist (T (v + c)) (T c))).toReal ≤
          τ := ENNReal.toReal_mono (projectiveContractionFactor_ne_top _)
        (projectiveContractionFactor_mono (mul_le_mul_right
          (projectiveEDist_map_le_diameter_nonzero_inputs hvc hvc₁ hc hc₁) 2))
      have h₃ : 0 ≤ e v + e c + e c := by
        have := nonneg_of_pos_off_zero he' (hT c hc)
        rw [hTe c hc] at this
        linarith
      nlinarith [mul_le_mul_of_nonneg_left h₂ h₃]
  have e₁ : C.baseNorm e v = e v + 2 * C.negativity e v := rfl
  rw [e₁]
  linarith

/-- **Contraction into the cone in finite time**, arXiv:1102.5170, Corollary 11, in the form
\(\lVert v\rVert\tanh(\Delta(T)/2)^n\le1\Rightarrow T^nv\in C\) for \(e(v)=1\). -/
theorem pow_apply_mem_of_baseNorm_mul_pow_le [FiniteDimensional ℝ E]
    (hC : (interior (C : Set E)).Nonempty) (he : ∀ x ∈ C, x ≠ 0 → 0 < e x) {T : E →ₗ[ℝ] E}
    (hT : ∀ x ∈ C, T x ∈ C) (hTe : ∀ x ∈ C, e (T x) = e x) {v : E} (hv : e v = 1) {n : ℕ}
    (hn : C.baseNorm e v * (projectiveContractionFactor
      (2 * C.projectiveDiameterNonzeroInputs C T)).toReal ^ n ≤ 1) :
    (T ^ n) v ∈ C := by
  have hen (k : ℕ) : e ((T ^ k) v) = 1 := by
    induction k with
    | zero => simpa using hv
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, map_functional_eq hC hTe, ih]
  by_contra hnot
  have hk (k : ℕ) (hkn : k ≤ n) : (T ^ k) v ∉ C := by
    intro hmem
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hkn
    refine hnot ?_
    rw [pow_add, mul_apply_eq_comp]
    generalize (T ^ k) v = w at hmem
    clear hkn hn hnot
    induction j with
    | zero => simpa using hmem
    | succ j ih => rw [pow_succ', mul_apply_eq_comp]; exact hT _ ih
  have hb (k : ℕ) (hkn : k ≤ n) : C.baseNorm e ((T ^ k) v) ≤ C.baseNorm e v *
      (projectiveContractionFactor (2 * C.projectiveDiameterNonzeroInputs C T)).toReal ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ := baseNorm_map_le_of_notMem hC he hT hTe (v := (T ^ k) v)
        (by rw [hen k]; exact zero_le_one)
        (by rw [← mul_apply_eq_comp, ← pow_succ']; exact hk _ hkn)
      rw [← mul_apply_eq_comp, ← pow_succ'] at h₁
      refine (h₁.trans (mul_le_mul_of_nonneg_right (ih (by omega)) ENNReal.toReal_nonneg)).trans
        (le_of_eq ?_)
      ring
  refine hnot ((baseNorm_eq_iff hC he _).1 (le_antisymm ?_ ?_))
  · rw [hen n]
    exact (hb n le_rfl).trans hn
  · exact (le_abs_self _).trans
      (abs_le_baseNorm hC (fun x hx ↦ nonneg_of_pos_off_zero he hx) _)

/-- For \(x\ge0\), \(\tanh(x/2)\le e^{-2e^{-x}}\). -/
private theorem tanh_half_le_exp {x : ℝ} (hx : 0 ≤ x) :
    Real.tanh (x / 2) ≤ Real.exp (-(2 * Real.exp (-x))) := by
  set p := Real.exp (-x)
  have hp : 0 < p := Real.exp_pos _
  have hp1 : p ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hx)
  have ht : Real.tanh (x / 2) = (1 - p) / (1 + p) := by
    have h := Real.birkhoff_sqrt_ratio_eq_tanh (pow_pos hp 2) one_pos
    rw [Real.sqrt_sq hp.le, Real.sqrt_one, one_div, Real.log_inv, Real.log_pow, Real.log_exp] at h
    rw [h]
    congr 1
    push_cast
    ring
  rw [ht]
  rcases hp1.eq_or_lt with h1 | h1
  · rw [h1, sub_self, zero_div]
    exact (Real.exp_pos _).le
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one (by rwa [abs_of_pos hp] : |p| < 1)
  have hle := hs.summable.sum_le_tsum {0} (fun k _ ↦ by positivity)
  rw [hs.tsum_eq] at hle
  norm_num at hle
  rw [← Real.log_le_iff_le_exp (div_pos (sub_pos.2 h1) (by positivity)),
    Real.log_div (sub_pos.2 h1).ne' (by positivity)]
  linarith

/-- The two printed step counts of arXiv:1102.5170, Corollary 11, for a finite projective
diameter \(\Delta\) and \(e(v)=1\): each of \(\log\lVert v\rVert\le-n\log\tanh(\Delta/2)\) and
\(\tfrac12e^\Delta\log\lVert v\rVert\le n\) gives \(T^nv\in C\). -/
theorem pow_apply_mem_of_log_le [FiniteDimensional ℝ E]
    (hC : (interior (C : Set E)).Nonempty) (he : ∀ x ∈ C, x ≠ 0 → 0 < e x) {T : E →ₗ[ℝ] E}
    (hT : ∀ x ∈ C, T x ∈ C) (hTe : ∀ x ∈ C, e (T x) = e x) {v : E} (hv : e v = 1) {n : ℕ}
    (hΔ : C.projectiveDiameterNonzeroInputs C T ≠ ⊤)
    (hn : Real.log (C.baseNorm e v) ≤
        n * -Real.log (Real.tanh ((C.projectiveDiameterNonzeroInputs C T).toReal / 2)) ∨
      Real.exp (C.projectiveDiameterNonzeroInputs C T).toReal / 2 * Real.log (C.baseNorm e v) ≤ n) :
    (T ^ n) v ∈ C := by
  refine pow_apply_mem_of_baseNorm_mul_pow_le hC he hT hTe hv ?_
  set δ := (C.projectiveDiameterNonzeroInputs C T).toReal
  have hδ : 0 ≤ δ := ENNReal.toReal_nonneg
  have ht : 0 ≤ Real.tanh (δ / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 (div_nonneg hδ zero_le_two)) (Real.cosh_pos _).le
  have hfac : (projectiveContractionFactor
      (2 * C.projectiveDiameterNonzeroInputs C T)).toReal = Real.tanh (δ / 2) := by
    rw [projectiveContractionFactor, ite_eq_right (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hΔ),
      ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      show 2 * (C.projectiveDiameterNonzeroInputs C T).toReal / 4 = δ / 2 by ring,
      ENNReal.toReal_ofReal ht]
  rw [hfac]
  have hN : 1 ≤ C.baseNorm e v :=
    hv ▸ (le_abs_self _).trans (abs_le_baseNorm hC (fun x hx ↦ nonneg_of_pos_off_zero he hx) v)
  have hN0 : 0 < C.baseNorm e v := zero_lt_one.trans_le hN
  rcases hn with hn | hn
  · rcases ht.eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero, neg_zero, mul_zero] at hn
      have h1 : C.baseNorm e v ≤ 1 := (Real.log_nonpos_iff hN0.le).1 hn
      rw [← h0]
      have h2 : (0 : ℝ) ^ n ≤ 1 := pow_le_one₀ le_rfl zero_le_one
      nlinarith [pow_nonneg (le_refl (0 : ℝ)) n]
    · rw [← Real.log_nonpos_iff (by positivity), Real.log_mul hN0.ne' (by positivity),
        Real.log_pow]
      linarith
  · calc _ ≤ C.baseNorm e v * Real.exp (-(2 * Real.exp (-δ))) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht (tanh_half_le_exp hδ) n) hN0.le
      _ = Real.exp (Real.log (C.baseNorm e v) - n * (2 * Real.exp (-δ))) := by
          rw [← Real.exp_natCast_mul, Real.exp_sub, Real.exp_log hN0, div_eq_mul_inv,
            ← Real.exp_neg]
          ring_nf
      _ ≤ 1 := by
          rw [Real.exp_le_one_iff, sub_nonpos]
          have h := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 2 * Real.exp (-δ))
          have h1 : Real.exp (-δ) * Real.exp δ = 1 := by rw [← Real.exp_add]; simp
          calc _ = 2 * Real.exp (-δ) * (Real.exp δ / 2 * Real.log (C.baseNorm e v)) := by
                linear_combination -Real.log (C.baseNorm e v) * h1
            _ ≤ _ := h
            _ = _ := by ring

/-! ### The contraction coefficient of a linear map -/

/-- The base norm is continuous in finite dimension. -/
theorem continuous_baseNorm [FiniteDimensional ℝ E] (hC : (interior (C : Set E)).Nonempty)
    (he : ∀ x ∈ C, 0 ≤ e x) : Continuous (C.baseNorm e) := by
  rw [← continuousOn_univ]
  refine ConvexOn.continuousOn isOpen_univ ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  refine (baseNorm_add_le hC he _ _).trans (le_of_eq ?_)
  rw [baseNorm_smul hC he, baseNorm_smul hC he, abs_of_nonneg ha, abs_of_nonneg hb]
  rfl

/-- **Base norm contraction coefficient**, arXiv:1102.5170, Proposition 12, for a linear map that
need not preserve any cone. The following are equivalent for \(\kappa\ge0\): the map contracts
every vector with \(e(v)=0\) by \(\kappa\); it contracts all differences of base elements by
\(\kappa\); images of base elements are at distance at most \(2\kappa\); images of extreme points
of the base are at distance at most \(2\kappa\). -/
theorem baseNorm_contraction_tfae [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hC : (interior (C : Set E)).Nonempty) (he : ∀ x ∈ C, x ≠ 0 → 0 < e x)
    (hK : (interior (K : Set F)).Nonempty) (he' : ∀ y ∈ K, y ≠ 0 → 0 < e' y)
    (T : E →ₗ[ℝ] F) {κ : ℝ} (hκ : 0 ≤ κ) :
    List.TFAE [∀ v, e v = 0 → K.baseNorm e' (T v) ≤ κ * C.baseNorm e v,
      ∀ x ∈ {x | x ∈ C ∧ e x = 1}, ∀ y ∈ {x | x ∈ C ∧ e x = 1},
        K.baseNorm e' (T x - T y) ≤ κ * C.baseNorm e (x - y),
      ∀ x ∈ {x | x ∈ C ∧ e x = 1}, ∀ y ∈ {x | x ∈ C ∧ e x = 1},
        K.baseNorm e' (T x - T y) ≤ 2 * κ,
      ∀ x ∈ Set.extremePoints ℝ {x | x ∈ C ∧ e x = 1},
        ∀ y ∈ Set.extremePoints ℝ {x | x ∈ C ∧ e x = 1},
          K.baseNorm e' (T x - T y) ≤ 2 * κ] := by
  have he₀ x (hx : x ∈ C) := nonneg_of_pos_off_zero he hx
  have he₀' y (hy : y ∈ K) := nonneg_of_pos_off_zero he' hy
  set B := {x | x ∈ C ∧ e x = 1}
  have hBnorm {x y : E} (hx : x ∈ B) (hy : y ∈ B) : C.baseNorm e (x - y) ≤ 2 := by
    have h := negativity_le he₀ hy.1 (by simpa using hx.1 : x - y + y ∈ C)
    rw [hy.2] at h
    rw [baseNorm, map_sub, hx.2, hy.2]
    linarith
  have hnn (w : F) : 0 ≤ K.baseNorm e' w := (abs_nonneg _).trans (abs_le_baseNorm hK he₀' w)
  have hdecomp v (hv : e v = 0) (hv₀ : v ≠ 0) : ∃ x ∈ B, ∃ y ∈ B, ∃ t : ℝ, 0 < t ∧
      v = t • (x - y) ∧ C.baseNorm e v = 2 * t := by
    obtain ⟨c, hc, hvc, h⟩ := exists_negativity_eq hC he v
    have hc₀ : c ≠ 0 := by
      rintro rfl
      exact (he v (by simpa using hvc) hv₀).ne' hv
    have hp := he c hc hc₀
    refine ⟨(e c)⁻¹ • (v + c), ⟨C.smul_mem hvc (inv_nonneg.2 hp.le), ?_⟩,
      (e c)⁻¹ • c, ⟨C.smul_mem hc (inv_nonneg.2 hp.le), ?_⟩, e c, hp, ?_, ?_⟩
    · simp [hv, hp.ne']
    · simp [hp.ne']
    · rw [← smul_sub, smul_smul, mul_inv_cancel₀ hp.ne']
      simp
    · rw [baseNorm, h, hv, zero_add]
  tfae_have 1 → 2 := fun h x hx y hy ↦ by
    rw [← map_sub]
    exact h _ (by rw [map_sub, hx.2, hy.2, sub_self])
  tfae_have 2 → 3 := fun h x hx y hy ↦ by
    linarith [h x hx y hy, mul_le_mul_of_nonneg_left (hBnorm hx hy) hκ]
  tfae_have 3 → 4 := fun h x hx y hy ↦ h x hx.1 y hy.1
  tfae_have 4 → 3 := fun h ↦ by
    have hcomp : IsCompact B := isCompact_functional_one_slice he
    have hconv : Convex ℝ B := (C : ConvexCone ℝ E).convex.inter
      ((convex_singleton (1 : ℝ)).linear_preimage e.toLinearMap)
    have key (w : F) (hw : ∀ x ∈ Set.extremePoints ℝ B, K.baseNorm e' (T x - w) ≤ 2 * κ) :
        ∀ x ∈ B, K.baseNorm e' (T x - w) ≤ 2 * κ := by
      have hcl : IsClosed {x : E | K.baseNorm e' (T x - w) ≤ 2 * κ} :=
        isClosed_le ((continuous_baseNorm hK he₀').comp
          (T.continuous_of_finiteDimensional.sub continuous_const)) continuous_const
      have hcv : Convex ℝ {x : E | K.baseNorm e' (T x - w) ≤ 2 * κ} := by
        intro x hx y hy a b ha hb hab
        have hx' : K.baseNorm e' (T x - w) ≤ 2 * κ := hx
        have hy' : K.baseNorm e' (T y - w) ≤ 2 * κ := hy
        have e₁ : T (a • x + b • y) - w = a • (T x - w) + b • (T y - w) := by
          rw [map_add, map_smul, map_smul]
          have : w = (a + b) • w := by rw [hab, one_smul]
          conv_lhs => rw [this]
          module
        change K.baseNorm e' (T (a • x + b • y) - w) ≤ 2 * κ
        rw [e₁]
        refine (baseNorm_add_le hK he₀' _ _).trans ?_
        rw [baseNorm_smul hK he₀', baseNorm_smul hK he₀', abs_of_nonneg ha, abs_of_nonneg hb]
        calc _ ≤ a * (2 * κ) + b * (2 * κ) := by gcongr
          _ = _ := by rw [← add_mul, hab, one_mul]
      intro x hx
      rw [← closure_convexHull_extremePoints hcomp hconv] at hx
      exact closure_minimal (convexHull_min (fun z hz ↦ hw z hz) hcv) hcl hx
    intro x hx y hy
    refine key (T y) (fun z hz ↦ ?_) x hx
    rw [← neg_sub, baseNorm_neg hK he₀']
    exact key (T z) (fun u hu ↦ h u hu z hz) y hy
  tfae_have 3 → 1 := fun h v hv ↦ by
    by_cases hv₀ : v = 0
    · rw [hv₀, map_zero, (baseNorm_eq_zero_iff hK he' (0 : F)).2 rfl,
        (baseNorm_eq_zero_iff hC he (0 : E)).2 rfl, mul_zero]
    obtain ⟨x, hx, y, hy, t, ht, rfl, hn⟩ := hdecomp v hv hv₀
    rw [hn, map_smul, map_sub, baseNorm_smul hK he₀', abs_of_pos ht]
    linarith [mul_le_mul_of_nonneg_left (h x hx y hy) ht.le]
  tfae_finish

end ProperCone
