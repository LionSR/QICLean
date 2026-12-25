/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.DistinguishabilityNorm
public import QICLean.Analysis.Real.PowerMeanCosh
import QICLean.Analysis.Real.BirkhoffProjectiveGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Fidelity restricted to a set of measurements

Let \(\mathbb M\) be a set of finite families \((E_i)\) of functionals with \(\sum_iE_i=e\). The
fidelity of two vectors restricted to \(\mathbb M\) is
\(F(b_1,b_2)=\inf\sum_i\sqrt{E_i(b_1)E_i(b_2)}\), and their distinguishability norm is
\(\sup\sum_i\lvert E_i(b_1-b_2)\rvert\). If all \(E_i\) are nonnegative on a cone containing
\(b_1,b_2\), then
\[1-F\le\tfrac12\lVert b_1-b_2\rVert\le\sqrt{1-F^2}\le\tanh(h(b_1,b_2)/4).\]
This is Proposition 19 of Reeb, Kastoryano and Wolf, arXiv:1102.5170.
-/

@[expose] public section

open scoped ENNReal

/-! ### Two probability distributions -/

/-- For two probability distributions, one minus the fidelity is at most half the \(\ell^1\)
distance, which is at most \(\sqrt{1-F^2}\). -/
theorem Real.one_sub_fidelity_le_and_le_sqrt {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    1 - ∑ i, √(p i * q i) ≤ (∑ i, |p i - q i|) / 2 ∧
      (∑ i, |p i - q i|) / 2 ≤ √(1 - (∑ i, √(p i * q i)) ^ 2) := by
  set F := ∑ i, √(p i * q i)
  have hfac i : p i - q i = (√(p i) - √(q i)) * (√(p i) + √(q i)) := by
    linear_combination -(Real.sq_sqrt (hp i)) + Real.sq_sqrt (hq i)
  have hminus : ∑ i, (√(p i) - √(q i)) ^ 2 = 2 - 2 * F := by
    have e i : (√(p i) - √(q i)) ^ 2 = p i + q i - 2 * √(p i * q i) := by
      rw [Real.sqrt_mul (hp i), sub_sq, Real.sq_sqrt (hp i), Real.sq_sqrt (hq i)]
      ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp1, hq1, ← Finset.mul_sum]
    ring
  have hplus : ∑ i, (√(p i) + √(q i)) ^ 2 = 2 + 2 * F := by
    have e i : (√(p i) + √(q i)) ^ 2 = p i + q i + 2 * √(p i * q i) := by
      rw [Real.sqrt_mul (hp i), add_sq, Real.sq_sqrt (hp i), Real.sq_sqrt (hq i)]
      ring
    simp only [e, Finset.sum_add_distrib, hp1, hq1, ← Finset.mul_sum]
    ring
  constructor
  · have h : ∑ i, (√(p i) - √(q i)) ^ 2 ≤ ∑ i, |p i - q i| := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hs := add_nonneg (Real.sqrt_nonneg (p i)) (Real.sqrt_nonneg (q i))
      rw [hfac i, abs_mul, abs_of_nonneg hs, ← sq_abs, sq]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) <;>
        linarith [Real.sqrt_nonneg (p i), Real.sqrt_nonneg (q i)]
    linarith
  · refine Real.le_sqrt_of_sq_le ?_
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i ↦ |√(p i) - √(q i)|) (fun i ↦ √(p i) + √(q i))
    simp only [sq_abs, hminus, hplus] at h
    have e i : |p i - q i| = |√(p i) - √(q i)| * (√(p i) + √(q i)) := by
      rw [hfac i, abs_mul, abs_of_nonneg
        (add_nonneg (Real.sqrt_nonneg (p i)) (Real.sqrt_nonneg (q i)))]
    simp only [e]
    linarith

/-- If \(lq_i\le p_i\) and \(\mu p_i\le q_i\) with \(l,\mu>0\), then the fidelity of the two
distributions is at least \(1/\cosh(\tfrac14\log\tfrac1{l\mu})\). -/
theorem Real.one_le_cosh_mul_fidelity {ι : Type*} [Fintype ι] {p q : ι → ℝ} {l μ : ℝ}
    (hl : 0 < l) (hμ : 0 < μ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hp1 : ∑ i, p i = 1)
    (hq1 : ∑ i, q i = 1) (hlq : ∀ i, l * q i ≤ p i) (hμp : ∀ i, μ * p i ≤ q i) :
    1 ≤ Real.cosh (-Real.log (l * μ) / 4) * ∑ i, √(p i * q i) := by
  have hl1 : l ≤ 1 := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hlq i
    rwa [← Finset.mul_sum, hp1, hq1, mul_one] at h
  have hμ1 : μ ≤ 1 := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hμp i
    rwa [← Finset.mul_sum, hp1, hq1, mul_one] at h
  let x i := if q i = 0 then 1 else p i / q i
  have hqx i : q i * x i = p i := by
    by_cases h : q i = 0
    · have h0 : p i = 0 := by nlinarith [hp i, hμp i]
      simp [h, h0]
    · simp [x, h, mul_div_cancel₀]
  have hx i : x i ∈ Set.Icc l μ⁻¹ := by
    by_cases h : q i = 0
    · simp only [x, h, ite_true]
      exact ⟨hl1, (one_le_inv₀ hμ).2 hμ1⟩
    · have hpos : 0 < q i := lt_of_le_of_ne (hq i) (Ne.symm h)
      simp only [x, h, ite_false]
      refine ⟨(le_div_iff₀ hpos).2 (hlq i), (div_le_iff₀ hpos).2 ?_⟩
      rw [le_inv_mul_iff₀ hμ]
      exact hμp i
  have h := Real.one_le_cosh_mul_sum_mul_rpow hl hq hq1 hx (by simp only [hqx, hp1])
    (s := 1 / 2) ⟨by norm_num, by norm_num⟩
  have e₁ : Real.log (μ⁻¹ / l) = -Real.log (l * μ) := by
    rw [← Real.log_inv, mul_inv, mul_comm, div_eq_mul_inv]
  have e₂ i : q i * x i ^ (1 / 2 : ℝ) = √(p i * q i) := by
    rw [← Real.sqrt_eq_rpow, ← hqx i, show q i * x i * q i = q i ^ 2 * x i by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hq i)]
  simpa only [e₁, e₂] using h

namespace ProperCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ProperCone ℝ E} {e : StrongDual ℝ E}

/-- The fidelity of two vectors restricted to a set of finite families of functionals.
arXiv:1102.5170, Equation (77). -/
noncomputable def measurementFidelity (𝕄 : Set (Σ n, Fin n → StrongDual ℝ E)) (a b : E) : ℝ :=
  sInf ((fun m : Σ n, Fin n → StrongDual ℝ E ↦ ∑ i, √(m.2 i a * m.2 i b)) '' 𝕄)

/-- The effects obtained by grouping the outcomes of the measurements in a set and passing to the
closed convex hull. arXiv:1102.5170, Equation (76). -/
noncomputable def groupedEffects (𝕄 : Set (Σ n, Fin n → StrongDual ℝ E)) : Set (StrongDual ℝ E) :=
  closure (convexHull ℝ {f | ∃ m ∈ 𝕄, ∃ s : Finset (Fin m.1), f = ∑ i ∈ s, m.2 i})

/-- The distinguishability norm of the grouped effects is the largest \(\ell^1\) norm of the
values of a measurement, arXiv:1102.5170, Equation (78). -/
theorem distinguishabilityNorm_groupedEffects {𝕄 : Set (Σ n, Fin n → StrongDual ℝ E)}
    (hne : 𝕄.Nonempty) (hsum : ∀ m ∈ 𝕄, ∑ i, m.2 i = e) {v : E}
    (hbdd : BddAbove ((fun m : Σ n, Fin n → StrongDual ℝ E ↦ ∑ i, |m.2 i v|) '' 𝕄)) :
    distinguishabilityNorm (groupedEffects 𝕄) e v =
      sSup ((fun m : Σ n, Fin n → StrongDual ℝ E ↦ ∑ i, |m.2 i v|) '' 𝕄) := by
  classical
  set S := sSup ((fun m : Σ n, Fin n → StrongDual ℝ E ↦ ∑ i, |m.2 i v|) '' 𝕄)
  have hev m (hm : m ∈ 𝕄) : ∑ i, m.2 i v = e v := by rw [← hsum m hm, sum_apply]
  have hle : ∀ f ∈ groupedEffects 𝕄, 2 * f v - e v ≤ S := by
    let L : StrongDual ℝ E →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have hcl : IsClosed {f : StrongDual ℝ E | 2 * f v - e v ≤ S} :=
      isClosed_le ((continuous_const.mul L.continuous).sub continuous_const) continuous_const
    have hcv : Convex ℝ {f : StrongDual ℝ E | 2 * f v - e v ≤ S} := by
      intro f hf g hg s t hs ht hst
      have hf' : 2 * f v - e v ≤ S := hf
      have hg' : 2 * g v - e v ≤ S := hg
      change 2 * (s * f v + t * g v) - e v ≤ S
      have e₁ : 2 * (s * f v + t * g v) - e v =
          s * (2 * f v - e v) + t * (2 * g v - e v) := by linear_combination e v * hst
      rw [e₁]
      calc _ ≤ s * S + t * S := by gcongr
        _ = S := by rw [← add_mul, hst, one_mul]
    refine fun f hf ↦ closure_minimal (convexHull_min ?_ hcv) hcl hf
    rintro _ ⟨m, hm, s, rfl⟩
    change 2 * (∑ i ∈ s, m.2 i) v - e v ≤ S
    refine le_trans ?_ (le_csSup hbdd ⟨m, hm, rfl⟩ : ∑ i, |m.2 i v| ≤ S)
    rw [sum_apply, ← hev m hm, ← Finset.sum_add_sum_compl s fun i ↦ m.2 i v,
      ← Finset.sum_add_sum_compl s fun i ↦ |m.2 i v|]
    have h₁ : ∑ i ∈ s, m.2 i v ≤ ∑ i ∈ s, |m.2 i v| := Finset.sum_le_sum fun i _ ↦ le_abs_self _
    have h₂ : ∑ i ∈ sᶜ, -(m.2 i v) ≤ ∑ i ∈ sᶜ, |m.2 i v| :=
      Finset.sum_le_sum fun i _ ↦ neg_le_abs _
    rw [Finset.sum_neg_distrib] at h₂
    linarith
  have hmem {m} (hm : m ∈ 𝕄) (s : Finset (Fin m.1)) : ∑ i ∈ s, m.2 i ∈ groupedEffects 𝕄 :=
    subset_closure (subset_convexHull ℝ _ ⟨m, hm, s, rfl⟩)
  obtain ⟨m₀, hm₀⟩ := hne
  refine le_antisymm (csSup_le ⟨_, _, hmem hm₀ ∅, rfl⟩ ?_) (csSup_le ⟨_, m₀, hm₀, rfl⟩ ?_)
  · rintro _ ⟨f, hf, rfl⟩
    exact hle f hf
  · rintro _ ⟨m, hm, rfl⟩
    refine le_csSup ⟨S, ?_⟩ ⟨_, hmem hm (Finset.univ.filter fun i ↦ 0 ≤ m.2 i v), ?_⟩
    · rintro _ ⟨f, hf, rfl⟩
      exact hle f hf
    · change 2 * (∑ i with 0 ≤ m.2 i v, m.2 i) v - e v = ∑ i, |m.2 i v|
      rw [sum_apply, ← hev m hm, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i ↦ 0 ≤ m.2 i v) fun i ↦ m.2 i v,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 ≤ m.2 i v)
          fun i ↦ |m.2 i v|,
        Finset.sum_congr rfl fun i hi ↦ abs_of_nonneg (Finset.mem_filter.1 hi).2,
        Finset.sum_congr rfl fun i hi ↦
          abs_of_neg (not_le.1 (Finset.mem_filter.1 hi).2), Finset.sum_neg_distrib]
      ring

/-- **Restricted fidelity, distinguishability and Hilbert's projective metric**,
arXiv:1102.5170, Proposition 19: for \(a,b\) in the base of a salient cone on which all
measurement functionals are nonnegative,
\(1-F\le\tfrac12\lVert a-b\rVert\le\sqrt{1-F^2}\le\tanh(h(a,b)/4)\). -/
theorem one_sub_measurementFidelity_le {𝕄 : Set (Σ n, Fin n → StrongDual ℝ E)}
    (hs : (C : ConvexCone ℝ E).Salient) (hne : 𝕄.Nonempty) (hsum : ∀ m ∈ 𝕄, ∑ i, m.2 i = e)
    (hpos : ∀ m ∈ 𝕄, ∀ i, ∀ x ∈ C, 0 ≤ m.2 i x) {a b : E} (ha : a ∈ C) (hb : b ∈ C)
    (ha₁ : e a = 1) (hb₁ : e b = 1) :
    1 - measurementFidelity 𝕄 a b ≤
        distinguishabilityNorm (groupedEffects 𝕄) e (a - b) / 2 ∧
      distinguishabilityNorm (groupedEffects 𝕄) e (a - b) / 2 ≤
        √(1 - measurementFidelity 𝕄 a b ^ 2) ∧
      √(1 - measurementFidelity 𝕄 a b ^ 2) ≤
        (projectiveContractionFactor (C.projectiveEDist a b)).toReal := by
  have hev {x : E} (hx : e x = 1) m (hm : m ∈ 𝕄) : ∑ i, m.2 i x = 1 := by
    rw [← hx, ← hsum m hm, sum_apply]
  have hcl m (hm : m ∈ 𝕄) := Real.one_sub_fidelity_le_and_le_sqrt
    (fun i ↦ hpos m hm i a ha) (fun i ↦ hpos m hm i b hb) (hev ha₁ m hm) (hev hb₁ m hm)
  have hsub (m : Σ n, Fin n → StrongDual ℝ E) :
      ∑ i, |m.2 i (a - b)| = ∑ i : Fin m.1, |m.2 i a - m.2 i b| := by
    simp only [map_sub]
  have hbdd : BddAbove
      ((fun m : Σ n, Fin n → StrongDual ℝ E ↦ ∑ i, |m.2 i (a - b)|) '' 𝕄) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨m, hm, rfl⟩
    change ∑ i, |m.2 i (a - b)| ≤ 2
    rw [hsub]
    have h := (hcl m hm).2.trans (Real.sqrt_le_one.2 (sub_le_self 1 (sq_nonneg _)))
    linarith
  rw [distinguishabilityNorm_groupedEffects hne hsum hbdd]
  set D := sSup ((fun m : Σ n, Fin n → StrongDual ℝ E ↦ ∑ i, |m.2 i (a - b)|) '' 𝕄)
  have hFnn (m : Σ n, Fin n → StrongDual ℝ E) : 0 ≤ ∑ i : Fin m.1, √(m.2 i a * m.2 i b) :=
    Finset.sum_nonneg fun i _ ↦ Real.sqrt_nonneg _
  have hF0 : 0 ≤ measurementFidelity 𝕄 a b := by
    refine Real.sInf_nonneg ?_
    rintro _ ⟨m, _, rfl⟩
    exact hFnn m
  have hFle m (hm : m ∈ 𝕄) : measurementFidelity 𝕄 a b ≤ ∑ i, √(m.2 i a * m.2 i b) := by
    refine csInf_le ⟨0, ?_⟩ ⟨m, hm, rfl⟩
    rintro _ ⟨m, _, rfl⟩
    exact hFnn m
  refine ⟨?_, ?_, ?_⟩
  · have h : 1 - D / 2 ≤ measurementFidelity 𝕄 a b := by
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨m, hm, rfl⟩
      have h₁ := (hcl m hm).1
      have h₂ : ∑ i, |m.2 i (a - b)| ≤ D := le_csSup hbdd ⟨m, hm, rfl⟩
      rw [hsub] at h₂
      change _ ≤ ∑ i, √(m.2 i a * m.2 i b)
      linarith
    linarith
  · rw [div_le_iff₀ two_pos]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨m, hm, rfl⟩
    change ∑ i, |m.2 i (a - b)| ≤ _
    rw [hsub, ← div_le_iff₀ two_pos]
    exact (hcl m hm).2.trans (Real.sqrt_le_sqrt
      (sub_le_sub_left (pow_le_pow_left₀ hF0 (hFle m hm) 2) 1))
  · have ha₀ : a ≠ 0 := by rintro rfl; simp at ha₁
    have hb₀ : b ≠ 0 := by rintro rfl; simp at hb₁
    by_cases htop : C.projectiveEDist a b = ⊤
    · rw [htop]
      simpa [projectiveContractionFactor] using
        Real.sqrt_le_one.2 (sub_le_self 1 (sq_nonneg (measurementFidelity 𝕄 a b)))
    obtain ⟨hl, hμ⟩ := (projectiveEDist_ne_top_iff ha₀ hb₀).1 htop
    have hp := lowerRatio_mul_le_one_of_salient hs ha hb ha₀ hb₀
    have hlog : 0 ≤ -Real.log (C.lowerRatio a b * C.lowerRatio b a) :=
      neg_nonneg.2 (Real.log_nonpos (mul_pos hl hμ).le hp)
    set t := -Real.log (C.lowerRatio a b * C.lowerRatio b a) / 4
    have ht : 0 ≤ t := div_nonneg hlog zero_le_four
    have htanh : 0 ≤ Real.tanh t := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.2 ht) (Real.cosh_pos t).le
    have hfac : (projectiveContractionFactor (C.projectiveEDist a b)).toReal = Real.tanh t := by
      rw [projectiveContractionFactor, ite_eq_right htop,
        ENNReal.toReal_ofReal]
      all_goals rw [projectiveEDist_eq_ofReal ha₀ hb₀ hl hμ, finiteProjectiveDistance,
        ENNReal.toReal_ofReal hlog]
      exact htanh
    have hF : (Real.cosh t)⁻¹ ≤ measurementFidelity 𝕄 a b := by
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨m, hm, rfl⟩
      refine (inv_le_iff_one_le_mul₀' (Real.cosh_pos t)).2 (Real.one_le_cosh_mul_fidelity hl hμ
        (fun i ↦ hpos m hm i a ha) (fun i ↦ hpos m hm i b hb) (hev ha₁ m hm) (hev hb₁ m hm)
        (fun i ↦ ?_) fun i ↦ ?_)
      · have h := hpos m hm i _ (lowerRatio_mem_of_salient hs ha hb hb₀).2
        rw [map_sub, map_smul, smul_eq_mul] at h
        linarith
      · have h := hpos m hm i _ (lowerRatio_mem_of_salient hs hb ha ha₀).2
        rw [map_sub, map_smul, smul_eq_mul] at h
        linarith
    rw [hfac]
    refine Real.sqrt_le_iff.2 ⟨htanh, ?_⟩
    have h₁ : Real.tanh t ^ 2 = 1 - (Real.cosh t)⁻¹ ^ 2 := by
      have hc := (Real.cosh_pos t).ne'
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp
      linarith [Real.cosh_sq t]
    rw [h₁]
    exact sub_le_sub_left (pow_le_pow_left₀ (inv_nonneg.2 (Real.cosh_pos t).le) hF 2) 1

end ProperCone
