/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.DistinguishabilityNorm
import QICLean.Analysis.Real.BirkhoffContractionScalar
import QICLean.Analysis.Real.BirkhoffProjectiveGeometry
import QICLean.Analysis.Real.ConeBaseNormContraction
import QICLean.Analysis.Real.ProjectiveMixtures

/-!
# Optimality of the contraction factors for negativities and base norms

Let \(C\) and \(K\) be proper cones with bases of at least two points and let
\(0<\Delta<\infty\). There is a base-preserving map \(T\) of projective diameter \(\Delta\) that
contracts some negativity by exactly \(\tanh(\Delta/4)\), and for every \(q<\tanh(\Delta/2)\) there
are such a map and a vector \(v\) with \(Tv\notin K\) whose base norm is contracted by a factor
larger than \(q\).

This is Appendix C of Reeb, Kastoryano and Wolf, arXiv:1102.5170. Its construction sends the base of
\(C\) to a segment in the base of \(K\).
-/

@[expose] public section

open scoped ENNReal

namespace ProperCone

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {C : ProperCone ℝ E} {K : ProperCone ℝ F} {e : StrongDual ℝ E} {e' : StrongDual ℝ F}

/-- A base with two points contains two points of the largest possible base-norm distance, and an
effect separating them perfectly. -/
theorem exists_base_pair_effect (hC : (interior (C : Set E)).Nonempty)
    (he : ∀ x ∈ C, x ≠ 0 → 0 < e x) {a b : E} (ha₁ : e a = 1) (hb₁ : e b = 1)
    (hab : a ≠ b) :
    ∃ b₁ ∈ C, ∃ b₂ ∈ C, ∃ f ∈ C.effectInterval e,
      e b₁ = 1 ∧ e b₂ = 1 ∧ f b₁ = 1 ∧ f b₂ = 0 := by
  have he₀ x (hx : x ∈ C) := nonneg_of_pos_off_zero he hx
  obtain ⟨c, hc, hvc, hN⟩ := exists_negativity_eq hC he (a - b)
  have hev : e (a - b) = 0 := by rw [map_sub, ha₁, hb₁, sub_self]
  have hpos : 0 < e c := by
    refine he c hc fun h0 ↦ hab ?_
    rw [h0, add_zero] at hvc
    by_contra hne
    exact (he _ hvc (sub_ne_zero.2 hne)).ne' hev
  obtain ⟨f, hf, hfv⟩ := (isGreatest_effectInterval_apply hC he (a - b)).1
  have hi := (inv_pos.2 hpos).le
  have hfv' : f (a - b) = e c := by
    change f (a - b) = _ at hfv
    rw [hfv, baseNorm, hev, hN]
    ring
  have h₁ := (hf _ hvc).2
  have h₂ := (hf _ hc).1
  have hecv : e (a - b + c) = e c := by rw [map_add, hev, zero_add]
  rw [map_add, hfv', hecv] at h₁
  have hfc : f c = 0 := by linarith
  refine ⟨(e c)⁻¹ • (a - b + c), C.smul_mem hvc hi, (e c)⁻¹ • c, C.smul_mem hc hi, f, hf,
    ?_, ?_, ?_, ?_⟩
  · rw [map_smul, hecv, smul_eq_mul, inv_mul_cancel₀ hpos.ne']
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne']
  · rw [map_smul, map_add, hfv', hfc, add_zero, smul_eq_mul, inv_mul_cancel₀ hpos.ne']
  · rw [map_smul, hfc, smul_zero]

omit [FiniteDimensional ℝ E] in
/-- For perfectly distinguishable base points, \(N(\alpha b_1-\beta b_2)=\beta\). -/
theorem negativity_smul_sub_smul (he : ∀ x ∈ C, 0 ≤ e x) {b₁ b₂ : E} (h₁ : b₁ ∈ C)
    (h₂ : b₂ ∈ C) {f : StrongDual ℝ E} (hf : f ∈ C.effectInterval e) (he₂ : e b₂ = 1)
    (he₁ : e b₁ = 1) (hf₁ : f b₁ = 1) (hf₂ : f b₂ = 0) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    C.negativity e (α • b₁ - β • b₂) = β := by
  have hmem : α • b₁ - β • b₂ + β • b₂ ∈ C := by
    rw [sub_add_cancel]
    exact C.smul_mem h₁ hα
  refine le_antisymm ?_ (le_csInf ⟨_, β • b₂, C.smul_mem h₂ hβ, hmem, rfl⟩ ?_)
  · have h := negativity_le he (C.smul_mem h₂ hβ) hmem
    rwa [map_smul, he₂, smul_eq_mul, mul_one] at h
  · rintro _ ⟨c, hc, hvc, rfl⟩
    have h := (hf _ hvc).2
    have h' := (hf _ hc).1
    simp only [map_add, map_sub, map_smul, he₁, he₂, hf₁, hf₂, smul_eq_mul, mul_one, mul_zero]
      at h
    linarith

omit [FiniteDimensional ℝ F] in
/-- The largest \(t\) with \(t(p'b_1+q'b_2)\le pb_1+qb_2\) is \(q/q'\) when
\(q/q'\le p/p'\). -/
theorem lowerRatio_segment {b₁ b₂ : F} (h₁ : b₁ ∈ K) {f : StrongDual ℝ F}
    (hf : f ∈ K.effectInterval e') (he₁ : e' b₁ = 1) (he₂ : e' b₂ = 1) (hf₁ : f b₁ = 1)
    (hf₂ : f b₂ = 0) {p q p' q' : ℝ} (hq : 0 ≤ q) (hq' : 0 < q')
    (h : q * p' ≤ p * q') :
    K.lowerRatio (p • b₁ + q • b₂) (p' • b₁ + q' • b₂) = q / q' := by
  have hsub (t : ℝ) : p • b₁ + q • b₂ - t • (p' • b₁ + q' • b₂) =
      (p - t * p') • b₁ + (q - t * q') • b₂ := by module
  refine IsGreatest.csSup_eq ⟨⟨by positivity, ?_⟩, fun t ⟨_, ht⟩ ↦ ?_⟩
  · rw [hsub, div_mul_cancel₀ _ hq'.ne', sub_self, zero_smul, add_zero]
    refine K.smul_mem h₁ (sub_nonneg.2 ?_)
    rwa [div_mul_eq_mul_div, div_le_iff₀ hq']
  · rw [hsub] at ht
    have h := (hf _ ht).2
    simp only [map_add, map_smul, he₁, he₂, hf₁, hf₂, smul_eq_mul, mul_one, mul_zero] at h
    rw [le_div_iff₀ hq']
    linarith

/-- The map sending the base of \(C\) to the segment between
\(c_i=(1-\mu_i)b_1'+\mu_ib_2'\), \(\mu_2=(M-1)/(M-m)\), \(\mu_1=m\mu_2\), has projective diameter
\(\log(M/m)\) for \(0<m<1<M\). -/
theorem exists_segment_map (hC : (interior (C : Set E)).Nonempty)
    (he : ∀ x ∈ C, x ≠ 0 → 0 < e x) (hK : (interior (K : Set F)).Nonempty)
    (he' : ∀ y ∈ K, y ≠ 0 → 0 < e' y)
    (hCb : ∃ a ∈ C, ∃ b ∈ C, e a = 1 ∧ e b = 1 ∧ a ≠ b)
    (hKb : ∃ a ∈ K, ∃ b ∈ K, e' a = 1 ∧ e' b = 1 ∧ a ≠ b) {m M : ℝ} (hm : 0 < m) (hm1 : m < 1)
    (hM : 1 < M) :
    ∃ T : E →ₗ[ℝ] F, (∀ x ∈ C, T x ∈ K) ∧ (∀ x, e' (T x) = e x) ∧
      C.projectiveDiameterNonzeroInputs K T = ENNReal.ofReal (Real.log (M / m)) ∧
      ∃ b₁ ∈ C, ∃ b₂ ∈ C, e b₁ = 1 ∧ e b₂ = 1 ∧
        K.projectiveEDist (T b₁) (T b₂) = ENNReal.ofReal (Real.log (M / m)) ∧
        ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → C.negativity e (α • b₁ - β • b₂) = β ∧
          (β - α * m) * ((M - 1) / (M - m)) ≤ K.negativity e' (T (α • b₁ - β • b₂)) := by
  obtain ⟨a, -, b, -, ha₁, hb₁, hab⟩ := hCb
  obtain ⟨a', -, b', -, ha₁', hb₁', hab'⟩ := hKb
  obtain ⟨b₁, h₁, b₂, h₂, f, hf, he₁, he₂, hf₁, hf₂⟩ :=
    exists_base_pair_effect hC he ha₁ hb₁ hab
  obtain ⟨d₁, hd₁, d₂, hd₂, g, hg, hed₁, hed₂, hg₁, hg₂⟩ :=
    exists_base_pair_effect hK he' ha₁' hb₁' hab'
  have he₀ x (hx : x ∈ C) := nonneg_of_pos_off_zero he hx
  have hsK := salient_of_pos_off_zero he'
  have hMm : 0 < M - m := by linarith
  set μ := (M - 1) / (M - m) with hμ
  have hμ₀ : 0 < μ := div_pos (by linarith) hMm
  have hμ₁ : 1 - μ = (1 - m) / (M - m) := by rw [hμ]; field_simp; ring
  have hμ₂ : 1 - m * μ = M * ((1 - m) / (M - m)) := by rw [hμ]; field_simp; ring
  have hν : 0 < (1 - m) / (M - m) := div_pos (by linarith) hMm
  set ν := (1 - m) / (M - m)
  set c₁ := (M * ν) • d₁ + (m * μ) • d₂ with hc₁
  set c₂ := ν • d₁ + μ • d₂ with hc₂
  have hc₁K : c₁ ∈ K :=
    K.add_mem (K.smul_mem hd₁ (by positivity)) (K.smul_mem hd₂ (by positivity))
  have hc₂K : c₂ ∈ K := K.add_mem (K.smul_mem hd₁ hν.le) (K.smul_mem hd₂ hμ₀.le)
  have hec₁ : e' c₁ = 1 := by
    simp only [hc₁, map_add, map_smul, hed₁, hed₂, smul_eq_mul, mul_one, ← hμ₂]
    ring
  have hec₂ : e' c₂ = 1 := by
    simp only [hc₂, map_add, map_smul, hed₁, hed₂, smul_eq_mul, mul_one, ← hμ₁]
    ring
  have hne₁ : c₁ ≠ 0 := by rintro h; simp [h] at hec₁
  have hne₂ : c₂ ≠ 0 := by rintro h; simp [h] at hec₂
  have hl₁ : K.lowerRatio c₁ c₂ = m := by
    rw [hc₁, hc₂, lowerRatio_segment hd₁ hg hed₁ hed₂ hg₁ hg₂ (by positivity) hμ₀,
      mul_div_cancel_right₀ _ hμ₀.ne']
    nlinarith [mul_pos hν hμ₀]
  have hg' : e' - g ∈ K.effectInterval e' := fun y hy ↦ by
    have h := hg y hy
    rw [sub_apply]
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hl₂ : K.lowerRatio c₂ c₁ = M⁻¹ := by
    rw [hc₁, hc₂, add_comm (ν • d₁), add_comm ((M * ν) • d₁),
      lowerRatio_segment hd₂ hg' hed₂ hed₁ (by simp [hed₂, hg₂]) (by simp [hed₁, hg₁])
        hν.le (by positivity)]
    · field_simp
    · nlinarith [mul_pos hν hμ₀]
  have hdist : K.projectiveEDist c₁ c₂ = ENNReal.ofReal (Real.log (M / m)) := by
    rw [projectiveEDist_eq_ofReal hne₁ hne₂ (hl₁ ▸ hm) (hl₂ ▸ by positivity),
      finiteProjectiveDistance, hl₁, hl₂, ← Real.log_inv, mul_inv, inv_inv, mul_comm,
      div_eq_mul_inv]
  have hself {c : F} (hc : c ∈ K) (hc₀ : c ≠ 0) : K.projectiveEDist c c = 0 :=
    (projectiveEDist_eq_zero_iff_exists_pos_smul hsK hc hc hc₀ hc₀).2
      ⟨1, one_pos, (one_smul ℝ c).symm⟩
  let T : E →ₗ[ℝ] F := f.toLinearMap.smulRight c₁ + (e - f).toLinearMap.smulRight c₂
  have hT x : T x = f x • c₁ + (e x - f x) • c₂ := rfl
  have hTb₁ : T b₁ = c₁ := by simp [hT, hf₁, he₁]
  have hTb₂ : T b₂ = c₂ := by simp [hT, hf₂, he₂]
  refine ⟨T, fun x hx ↦ ?_, fun x ↦ ?_, le_antisymm ?_ ?_, b₁, h₁, b₂, h₂, he₁, he₂, ?_,
    fun α β hα hβ ↦ ⟨negativity_smul_sub_smul he₀ h₁ h₂ hf he₂ he₁ hf₁ hf₂ hα hβ, ?_⟩⟩
  · rw [hT]
    exact K.add_mem (K.smul_mem hc₁K (hf x hx).1) (K.smul_mem hc₂K (sub_nonneg.2 (hf x hx).2))
  · simp only [hT, map_add, map_smul, hec₁, hec₂, smul_eq_mul, mul_one]
    ring
  · have hform x : T x = ∑ i : Fin 2, ![f x, e x - f x] i • ![c₁, c₂] i := by
      simp [hT, Fin.sum_univ_two]
    have hw {x : E} (hx : x ∈ C) (hx₀ : x ≠ 0) :
        (∀ i, 0 ≤ ![f x, e x - f x] i) ∧ ∃ i, 0 < ![f x, e x - f x] i := by
      have hfx := hf x hx
      refine ⟨Fin.forall_fin_two.2 ⟨hfx.1, sub_nonneg.2 hfx.2⟩, ?_⟩
      by_contra! h
      have h0 := h 0
      have h1 := h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      linarith [he x hx hx₀]
    refine iSup_le fun ⟨x, hx, hx₀⟩ ↦ iSup_le fun ⟨y, hy, hy₀⟩ ↦ ?_
    change K.projectiveEDist (T x) (T y) ≤ _
    rw [hform, hform]
    refine projectiveEDist_sum_smul_sum_smul_le hsK _ _ (Fin.forall_fin_two.2 ⟨hc₁K, hc₂K⟩)
      (Fin.forall_fin_two.2 ⟨hne₁, hne₂⟩) (hw hx hx₀).1 (hw hx hx₀).2 _ _
      (Fin.forall_fin_two.2 ⟨hc₁K, hc₂K⟩) (Fin.forall_fin_two.2 ⟨hne₁, hne₂⟩) (hw hy hy₀).1
      (hw hy hy₀).2 (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩,
        Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩)
    · exact (hself hc₁K hne₁).trans_le bot_le
    · exact hdist.le
    · exact (projectiveEDist_comm K c₂ c₁).trans_le hdist.le
    · exact (hself hc₂K hne₂).trans_le bot_le
  · rw [← hdist, ← hTb₁, ← hTb₂]
    exact projectiveEDist_map_le_diameter_nonzero_inputs h₁
      (by rintro rfl; simp at he₁) h₂ (by rintro rfl; simp at he₂)
  · rw [hTb₁, hTb₂, hdist]
  · obtain ⟨c₀, hc₀, hvc₀⟩ := exists_mem_add_mem hK (T (α • b₁ - β • b₂))
    refine le_csInf ⟨_, c₀, hc₀, hvc₀, rfl⟩ ?_
    rintro _ ⟨c, hc, hvc, rfl⟩
    have h := (hg _ hvc).2
    have h' := (hg _ hc).1
    rw [map_sub, map_smul, map_smul, hTb₁, hTb₂, hc₁, hc₂] at h
    simp only [map_add, map_sub, map_smul, hed₁, hed₂, hg₁, hg₂, smul_eq_mul, mul_one, mul_zero,
      add_zero] at h
    linarith

/-- **The factor \(\tanh(\Delta/4)\) is optimal** (arXiv:1102.5170, Appendix C): for every
\(0<\Delta<\infty\) some base-preserving map of projective diameter \(\Delta\) sends two base points
of base-norm distance two to base points of Hilbert distance \(\Delta\) and base-norm distance
\(2\tanh(\Delta/4)\). So the bounds of Propositions 7 and 8 and Corollary 9 are attained. -/
theorem exists_negativity_map_eq_tanh (hC : (interior (C : Set E)).Nonempty)
    (he : ∀ x ∈ C, x ≠ 0 → 0 < e x) (hK : (interior (K : Set F)).Nonempty)
    (he' : ∀ y ∈ K, y ≠ 0 → 0 < e' y)
    (hCb : ∃ a ∈ C, ∃ b ∈ C, e a = 1 ∧ e b = 1 ∧ a ≠ b)
    (hKb : ∃ a ∈ K, ∃ b ∈ K, e' a = 1 ∧ e' b = 1 ∧ a ≠ b) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ T : E →ₗ[ℝ] F, (∀ x ∈ C, T x ∈ K) ∧ (∀ x, e' (T x) = e x) ∧
      C.projectiveDiameterNonzeroInputs K T = ENNReal.ofReal Δ ∧
      ∃ b₁ ∈ C, ∃ b₂ ∈ C, e b₁ = 1 ∧ e b₂ = 1 ∧
        K.projectiveEDist (T b₁) (T b₂) = ENNReal.ofReal Δ ∧
        C.negativity e (b₁ - b₂) = 1 ∧
        K.negativity e' (T (b₁ - b₂)) = Real.tanh (Δ / 4) := by
  obtain ⟨T, hT, hTe, hdiam, b₁, h₁, b₂, h₂, he₁, he₂, hdist, hN⟩ :=
    exists_segment_map hC he hK he' hCb hKb (Real.exp_pos (-(Δ / 2)))
      (Real.exp_lt_one_iff.2 (by linarith)) (Real.one_lt_exp_iff.2 (by linarith : 0 < Δ / 2))
  have hlog : Real.log (Real.exp (Δ / 2) / Real.exp (-(Δ / 2))) = Δ := by
    rw [← Real.exp_sub, Real.log_exp]
    ring
  rw [hlog] at hdiam hdist
  obtain ⟨hn, hn'⟩ := hN 1 1 zero_le_one zero_le_one
  rw [one_smul, one_smul] at hn hn'
  refine ⟨T, hT, hTe, hdiam, b₁, h₁, b₂, h₂, he₁, he₂, hdist, hn, le_antisymm ?_ ?_⟩
  · have h := negativity_map_le hC he' hT (fun x _ ↦ hTe x) (v := b₁ - b₂)
      (by rw [map_sub, he₁, he₂, sub_self])
    rwa [hn, one_mul, hdiam, projectiveContractionFactor, ite_eq_right ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hΔ.le, ENNReal.toReal_ofReal (by
        simpa using Real.birkhoff_tanh_quarter_mono hΔ.le)] at h
  · refine le_of_eq_of_le ?_ hn'
    have ht : 1 < Real.exp (Δ / 4) := Real.one_lt_exp_iff.2 (by linarith)
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg,
      show Δ / 2 = Δ / 4 + Δ / 4 by ring, Real.exp_add]
    set t := Real.exp (Δ / 4)
    have h2 : 0 < t * t - (t * t)⁻¹ := by
      have : (t * t)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
      nlinarith
    have h4 : 0 < t ^ 4 - 1 := by nlinarith [sq_nonneg (t ^ 2 - 1), sq_nonneg (t - 1)]
    rw [div_div_div_cancel_right₀ two_ne_zero, mul_div_assoc',
      div_eq_div_iff (by positivity) h2.ne']
    field_simp
    ring

/-- **The factor \(\tanh(\Delta/2)\) is optimal** (arXiv:1102.5170, Appendix C): no smaller number
bounds the base-norm contraction ratio of Proposition 10 for all base-preserving maps of projective
diameter \(\Delta\). -/
theorem exists_lt_baseNorm_map (hC : (interior (C : Set E)).Nonempty)
    (he : ∀ x ∈ C, x ≠ 0 → 0 < e x) (hK : (interior (K : Set F)).Nonempty)
    (he' : ∀ y ∈ K, y ≠ 0 → 0 < e' y)
    (hCb : ∃ a ∈ C, ∃ b ∈ C, e a = 1 ∧ e b = 1 ∧ a ≠ b)
    (hKb : ∃ a ∈ K, ∃ b ∈ K, e' a = 1 ∧ e' b = 1 ∧ a ≠ b) {Δ q : ℝ} (hΔ : 0 < Δ)
    (hq : q < Real.tanh (Δ / 2)) :
    ∃ T : E →ₗ[ℝ] F, (∀ x ∈ C, T x ∈ K) ∧ (∀ x, e' (T x) = e x) ∧
      C.projectiveDiameterNonzeroInputs K T = ENNReal.ofReal Δ ∧
      ∃ v, 0 ≤ e v ∧ T v ∉ K ∧ q * C.baseNorm e v < K.baseNorm e' (T v) := by
  set r := Real.exp (-(Δ / 2)) with hr
  have hr₀ : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hqr : q * (1 + r ^ 2) < 1 - r ^ 2 := by
    have h : Real.tanh (Δ / 2) = (1 - r ^ 2) / (1 + r ^ 2) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, div_div_div_cancel_right₀
        two_ne_zero, ← hr, show Real.exp (Δ / 2) = r⁻¹ by rw [hr, Real.exp_neg, inv_inv]]
      field_simp
    rwa [h, lt_div_iff₀ (by positivity)] at hq
  obtain ⟨ρ, ⟨hρr, hρ1⟩, hqρ⟩ : ∃ ρ ∈ Set.Ioo r 1, q * (1 + ρ ^ 2) < 1 - ρ ^ 2 := by
    have hc : ∀ᶠ ρ in nhdsWithin r (Set.Ioi r), q * (1 + ρ ^ 2) < 1 - ρ ^ 2 :=
      (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) hqr).filter_mono nhdsWithin_le_nhds
    exact (Filter.Eventually.and (Ioo_mem_nhdsGT hr1) hc).exists
  have hρ₀ : 0 < ρ := hr₀.trans hρr
  have hm1 : r * ρ < 1 := by nlinarith
  have hM : 1 < r⁻¹ * ρ := by rwa [inv_mul_eq_div, one_lt_div hr₀]
  obtain ⟨T, hT, hTe, hdiam, b₁, h₁, b₂, h₂, he₁, he₂, -, hN⟩ :=
    exists_segment_map hC he hK he' hCb hKb (mul_pos hr₀ hρ₀) hm1 hM
  have hlog : Real.log (r⁻¹ * ρ / (r * ρ)) = Δ := by
    rw [mul_div_mul_right _ _ hρ₀.ne', hr, ← Real.exp_neg, ← Real.exp_sub, Real.log_exp]
    ring
  rw [hlog] at hdiam
  obtain ⟨hn, hn'⟩ := hN 1 (ρ ^ 2) zero_le_one (sq_nonneg ρ)
  have hpos : 0 < K.negativity e' (T ((1 : ℝ) • b₁ - ρ ^ 2 • b₂)) := by
    refine lt_of_lt_of_le (mul_pos ?_ (div_pos (by linarith) (by linarith))) hn'
    nlinarith
  have hev : e ((1 : ℝ) • b₁ - ρ ^ 2 • b₂) = 1 - ρ ^ 2 := by
    simp only [map_sub, map_smul, he₁, he₂, smul_eq_mul, mul_one]
  refine ⟨T, hT, hTe, hdiam, (1 : ℝ) • b₁ - ρ ^ 2 • b₂, ?_, fun hmem ↦ ?_, ?_⟩
  · rw [hev]
    nlinarith
  · exact hpos.ne' (negativity_of_mem he' hmem)
  · rw [baseNorm, baseNorm, hTe, hev, hn]
    linarith

end ProperCone
