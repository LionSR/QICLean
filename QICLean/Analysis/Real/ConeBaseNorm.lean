/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.ProjectiveDiameterConventions
import QICLean.Analysis.ProjectiveFixedRay
import QICLean.Analysis.Real.BirkhoffContractionScalar
import QICLean.Analysis.Real.BirkhoffProjectiveGeometry
import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Base norms and negativities of a cone

Let \(C\) be a closed cone and \(e\) a functional that is strictly positive on \(C\setminus\{0\}\).
The negativity of \(v\) is the least value \(e(c_-)\) over decompositions \(v=c_+-c_-\) with
\(c_\pm\in C\); the base norm is \(\lVert v\rVert=e(v)+2N(v)\), the least value of
\(e(c_+)+e(c_-)\). For the positive semidefinite cone and the trace this is the trace norm.

The results are those of Reeb, Kastoryano and Wolf, arXiv:1102.5170, Sections 3–5: the comparison
with Hilbert's projective metric, the contraction of negativities and base norms under positive
maps, and the duality with the functionals \(0\le E\le e\).
-/

@[expose] public section

open scoped ENNReal Pointwise

namespace ProperCone

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : ProperCone ℝ E} {K : ProperCone ℝ F}

/-- The negativity of a vector: the infimum of \(e(c)\) over \(c\in C\) with \(v+c\in C\).
arXiv:1102.5170, Equation (18). -/
noncomputable def negativity (C : ProperCone ℝ E) (e : StrongDual ℝ E) (v : E) : ℝ :=
  sInf {r | ∃ c ∈ C, v + c ∈ C ∧ r = e c}

/-- The base norm \(e(v)+2N(v)\). arXiv:1102.5170, Equations (15)–(18). -/
noncomputable def baseNorm (C : ProperCone ℝ E) (e : StrongDual ℝ E) (v : E) : ℝ :=
  e v + 2 * C.negativity e v

variable {e : StrongDual ℝ E} {e' : StrongDual ℝ F}

/-- A functional positive off zero is nonnegative on the cone. -/
theorem nonneg_of_pos_off_zero (he : ∀ x ∈ C, x ≠ 0 → 0 < e x) {x : E} (hx : x ∈ C) :
    0 ≤ e x := by
  by_cases h : x = 0
  · simp [h]
  · exact (he x hx h).le

/-- A cone with a functional positive off zero is salient. -/
theorem salient_of_pos_off_zero (he : ∀ x ∈ C, x ≠ 0 → 0 < e x) :
    (C : ConvexCone ℝ E).Salient := fun x hx hne hnx ↦ by
  have h₁ := he x hx hne
  have h₂ := nonneg_of_pos_off_zero he (x := -x) hnx
  rw [map_neg] at h₂
  linarith

theorem negativity_nonneg (he : ∀ x ∈ C, 0 ≤ e x) (v : E) : 0 ≤ C.negativity e v :=
  Real.sInf_nonneg fun _ ⟨_, hc, _, hr⟩ ↦ hr ▸ he _ hc

/-- Every decomposition bounds the negativity. -/
theorem negativity_le (he : ∀ x ∈ C, 0 ≤ e x) {v c : E} (hc : c ∈ C) (hvc : v + c ∈ C) :
    C.negativity e v ≤ e c :=
  csInf_le ⟨0, fun _ ⟨_, hc, _, hr⟩ ↦ hr ▸ he _ hc⟩ ⟨c, hc, hvc, rfl⟩

/-- An optimal decomposition computes the negativity. -/
theorem negativity_eq_of_forall_le (he : ∀ x ∈ C, 0 ≤ e x) {v c : E} (hc : c ∈ C)
    (hvc : v + c ∈ C) (h : ∀ d ∈ C, v + d ∈ C → e c ≤ e d) : C.negativity e v = e c :=
  (negativity_le he hc hvc).antisymm
    (le_csInf ⟨_, c, hc, hvc, rfl⟩ fun _ ⟨d, hd, hvd, hr⟩ ↦ hr ▸ h d hd hvd)

/-- A cone with nonempty interior is generating. -/
theorem exists_mem_add_mem (hC : (interior (C : Set E)).Nonempty) (v : E) :
    ∃ c ∈ C, v + c ∈ C := by
  obtain ⟨u, hu⟩ := hC
  have hlim : Filter.Tendsto (fun t : ℝ ↦ u + t • v) (nhdsWithin 0 (Set.Ioi 0)) (nhds u) := by
    have h : Filter.Tendsto (fun t : ℝ ↦ u + t • v) (nhds 0) (nhds (u + (0 : ℝ) • v)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    rw [zero_smul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨t, htC, ht⟩ := ((hlim.eventually (mem_interior_iff_mem_nhds.1 hu)).and
    self_mem_nhdsWithin).exists
  have ht' : (0 : ℝ) < t := ht
  refine ⟨t⁻¹ • u, C.smul_mem (interior_subset hu) (inv_nonneg.2 ht'.le), ?_⟩
  have h := C.smul_mem htC (inv_nonneg.2 ht'.le)
  rwa [smul_add, smul_smul, inv_mul_cancel₀ ht'.ne', one_smul, add_comm] at h

/-- A bound by a multiple of every decomposition passes to the negativity. -/
theorem le_negativity_mul (hC : (interior (C : Set E)).Nonempty) {v : E} {a k : ℝ} (hk : 0 ≤ k)
    (h : ∀ c ∈ C, v + c ∈ C → a ≤ e c * k) : a ≤ C.negativity e v * k := by
  obtain ⟨c₀, hc₀, hvc₀⟩ := exists_mem_add_mem hC v
  rcases hk.eq_or_lt with rfl | hk
  · simpa using h c₀ hc₀ hvc₀
  rw [← div_le_iff₀ hk]
  refine le_csInf ⟨_, c₀, hc₀, hvc₀, rfl⟩ ?_
  rintro _ ⟨c, hc, hvc, rfl⟩
  exact (div_le_iff₀ hk).2 (h c hc hvc)

theorem negativity_add_le (hC : (interior (C : Set E)).Nonempty) (he : ∀ x ∈ C, 0 ≤ e x)
    (v w : E) : C.negativity e (v + w) ≤ C.negativity e v + C.negativity e w := by
  have h₁ := le_negativity_mul (e := e) hC (v := v)
    (a := C.negativity e (v + w) - C.negativity e w) zero_le_one fun c hc hvc ↦ by
      have h₂ := le_negativity_mul (e := e) hC (v := w)
        (a := C.negativity e (v + w) - e c) zero_le_one fun c' hc' hwc' ↦ by
          have h := negativity_le he (C.add_mem hc hc')
            (show v + w + (c + c') ∈ C by
              rw [add_add_add_comm]; exact C.add_mem hvc hwc')
          rw [map_add] at h
          linarith
      linarith
  linarith

theorem negativity_smul (hC : (interior (C : Set E)).Nonempty) (he : ∀ x ∈ C, 0 ≤ e x)
    {t : ℝ} (ht : 0 < t) (v : E) : C.negativity e (t • v) = t * C.negativity e v := by
  have key {s : ℝ} (hs : 0 < s) (w : E) : C.negativity e (s • w) ≤ s * C.negativity e w := by
    rw [mul_comm]
    refine le_negativity_mul hC hs.le fun c hc hwc ↦ ?_
    have h := negativity_le he (C.smul_mem hc hs.le)
      (show s • w + s • c ∈ C by rw [← smul_add]; exact C.smul_mem hwc hs.le)
    rwa [map_smul, smul_eq_mul, mul_comm] at h
  refine le_antisymm (key ht v) ?_
  have h := key (inv_pos.2 ht) (t • v)
  rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at h
  calc _ ≤ t * (t⁻¹ * C.negativity e (t • v)) := mul_le_mul_of_nonneg_left h ht.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]

/-- In finite dimension an optimal decomposition exists. -/
theorem exists_negativity_eq [FiniteDimensional ℝ E] (hC : (interior (C : Set E)).Nonempty)
    (he : ∀ x ∈ C, x ≠ 0 → 0 < e x) (v : E) :
    ∃ c ∈ C, v + c ∈ C ∧ C.negativity e v = e c := by
  obtain ⟨c₀, hc₀, hvc₀⟩ := exists_mem_add_mem hC v
  have he₀ x (hx : x ∈ C) := nonneg_of_pos_off_zero he hx
  let S : Set E := {c | c ∈ C ∧ e c ≤ e c₀}
  have hS : IsCompact S := by
    have himg : IsCompact ((fun p : ℝ × E ↦ p.1 • p.2) ''
        (Set.Icc 0 (e c₀) ×ˢ ((C : Set E) ∩ e ⁻¹' ({1} : Set ℝ)))) :=
      (isCompact_Icc.prod (isCompact_functional_one_slice he)).image
        (continuous_fst.smul continuous_snd)
    refine (himg.insert 0).of_isClosed_subset
      (C.isClosed.inter (isClosed_le e.continuous continuous_const)) ?_
    rintro c ⟨hc, hcR⟩
    by_cases h0 : c = 0
    · exact Or.inl h0
    have hp := he c hc h0
    refine Or.inr ⟨(e c, (e c)⁻¹ • c), ⟨⟨hp.le, hcR⟩, C.smul_mem hc (inv_nonneg.2 hp.le), ?_⟩, ?_⟩
    · simp [hp.ne']
    · simp [smul_smul, hp.ne']
  have hS' : IsCompact (S ∩ {c | v + c ∈ C}) :=
    hS.inter_right (C.isClosed.preimage (continuous_const.add continuous_id))
  obtain ⟨c, ⟨⟨hc, _⟩, hvc⟩, hmin⟩ :=
    hS'.exists_isMinOn ⟨c₀, ⟨hc₀, le_rfl⟩, hvc₀⟩ e.continuous.continuousOn
  refine ⟨c, hc, hvc, le_antisymm (negativity_le he₀ hc hvc) ?_⟩
  refine le_csInf ⟨_, c₀, hc₀, hvc₀, rfl⟩ ?_
  rintro _ ⟨c', hc', hvc', rfl⟩
  by_cases h : e c' ≤ e c₀
  · exact hmin ⟨⟨hc', h⟩, hvc'⟩
  · exact (hmin ⟨⟨hc₀, le_rfl⟩, hvc₀⟩).trans (le_of_not_ge h)

/-- The negativity vanishes exactly on the cone. -/
theorem negativity_eq_zero_iff [FiniteDimensional ℝ E] (hC : (interior (C : Set E)).Nonempty)
    (he : ∀ x ∈ C, x ≠ 0 → 0 < e x) (v : E) : C.negativity e v = 0 ↔ v ∈ C := by
  obtain ⟨c, hc, hvc, h⟩ := exists_negativity_eq hC he v
  constructor
  · intro h0
    have hc0 : c = 0 := by
      by_contra hne
      exact (he c hc hne).ne' (h ▸ h0)
    simpa [hc0] using hvc
  · intro hv
    have he₀ x (hx : x ∈ C) := nonneg_of_pos_off_zero he hx
    exact le_antisymm (by simpa using negativity_le he₀ C.zero_mem (by simpa using hv))
      (negativity_nonneg he₀ v)

/-- The base norm is even. -/
theorem baseNorm_neg (hC : (interior (C : Set E)).Nonempty) (he : ∀ x ∈ C, 0 ≤ e x) (v : E) :
    C.baseNorm e (-v) = C.baseNorm e v := by
  have key (w : E) : e w + C.negativity e w ≤ C.negativity e (-w) := by
    have h := le_negativity_mul (e := e) hC (v := -w) (a := e w + C.negativity e w) zero_le_one
      fun c hc hwc ↦ by
        have h := negativity_le he hwc (by simpa using hc : w + (-w + c) ∈ C)
        rw [map_add, map_neg] at h
        linarith
    linarith
  have h₁ := key v
  have h₂ := key (-v)
  rw [neg_neg, map_neg] at h₂
  simp only [baseNorm, map_neg]
  linarith

theorem baseNorm_add_le (hC : (interior (C : Set E)).Nonempty) (he : ∀ x ∈ C, 0 ≤ e x)
    (v w : E) : C.baseNorm e (v + w) ≤ C.baseNorm e v + C.baseNorm e w := by
  have h := negativity_add_le hC he v w
  simp only [baseNorm, map_add]
  linarith

theorem baseNorm_smul (hC : (interior (C : Set E)).Nonempty) (he : ∀ x ∈ C, 0 ≤ e x)
    (t : ℝ) (v : E) : C.baseNorm e (t • v) = |t| * C.baseNorm e v := by
  have hpos {t : ℝ} (ht : 0 < t) (v : E) : C.baseNorm e (t • v) = t * C.baseNorm e v := by
    simp only [baseNorm, negativity_smul hC he ht, map_smul, smul_eq_mul]
    ring
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [← baseNorm_neg hC he, ← neg_smul, hpos (neg_pos.2 ht), abs_of_neg ht]
  · have h0 : C.negativity e 0 = 0 :=
      le_antisymm (by simpa using negativity_le he C.zero_mem (by simp))
        (negativity_nonneg he 0)
    simp [baseNorm, h0]
  · rw [hpos ht, abs_of_pos ht]

/-- The absolute value of the functional is at most the base norm. -/
theorem abs_le_baseNorm (hC : (interior (C : Set E)).Nonempty) (he : ∀ x ∈ C, 0 ≤ e x) (v : E) :
    |e v| ≤ C.baseNorm e v := by
  have h₁ := negativity_nonneg he v
  have h₂ := negativity_nonneg he (-v)
  have h₃ := baseNorm_neg hC he v
  simp only [baseNorm, map_neg] at h₃ ⊢
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- On the cone the base norm is the functional, and only there.
arXiv:1102.5170, discussion after Equation (18). -/
theorem baseNorm_eq_iff [FiniteDimensional ℝ E] (hC : (interior (C : Set E)).Nonempty)
    (he : ∀ x ∈ C, x ≠ 0 → 0 < e x) (v : E) : C.baseNorm e v = e v ↔ v ∈ C := by
  rw [← negativity_eq_zero_iff hC he v, baseNorm]
  constructor <;> intro h <;> linarith

/-- The base norm is definite. -/
theorem baseNorm_eq_zero_iff [FiniteDimensional ℝ E] (hC : (interior (C : Set E)).Nonempty)
    (he : ∀ x ∈ C, x ≠ 0 → 0 < e x) (v : E) : C.baseNorm e v = 0 ↔ v = 0 := by
  have he₀ x (hx : x ∈ C) := nonneg_of_pos_off_zero he hx
  constructor
  · intro h
    have hv : e v = 0 := abs_nonpos_iff.1 (h ▸ abs_le_baseNorm hC he₀ v)
    have hvC := (baseNorm_eq_iff hC he v).1 (h.trans hv.symm)
    by_contra hne
    exact (he v hvC hne).ne' hv
  · rintro rfl
    simpa using baseNorm_smul hC he₀ 0 (0 : E)

/-- In finite dimension the base norm is attained by a decomposition \(v=c_+-c_-\) into cone
elements. arXiv:1102.5170, Equation (16). -/
theorem isLeast_baseNorm [FiniteDimensional ℝ E] (hC : (interior (C : Set E)).Nonempty)
    (he : ∀ x ∈ C, x ≠ 0 → 0 < e x) (v : E) :
    IsLeast {r | ∃ c₁ ∈ C, ∃ c₂ ∈ C, v = c₁ - c₂ ∧ r = e c₁ + e c₂} (C.baseNorm e v) := by
  obtain ⟨c, hc, hvc, h⟩ := exists_negativity_eq hC he v
  refine ⟨⟨v + c, hvc, c, hc, by simp, ?_⟩, ?_⟩
  · rw [baseNorm, h, map_add]
    ring
  · rintro _ ⟨c₁, hc₁, c₂, hc₂, rfl, rfl⟩
    have he₀ x (hx : x ∈ C) := nonneg_of_pos_off_zero he hx
    have h := negativity_le he₀ hc₂ (by simpa using hc₁ : c₁ - c₂ + c₂ ∈ C)
    rw [baseNorm, map_sub]
    linarith

/-- The unit ball of the base norm is the convex hull of the base and its negative.
arXiv:1102.5170, Equation (15). -/
theorem baseNorm_le_iff_mem_smul_convexHull [FiniteDimensional ℝ E] [Nontrivial E]
    (hC : (interior (C : Set E)).Nonempty) (he : ∀ x ∈ C, x ≠ 0 → 0 < e x) {v : E} {r : ℝ}
    (hr : 0 < r) : C.baseNorm e v ≤ r ↔
      r⁻¹ • v ∈ convexHull ℝ ({x | x ∈ C ∧ e x = 1} ∪ -{x | x ∈ C ∧ e x = 1}) := by
  have he₀ x (hx : x ∈ C) := nonneg_of_pos_off_zero he hx
  set B := {x | x ∈ C ∧ e x = 1}
  constructor
  · intro h
    obtain ⟨b₀, hb₀⟩ : ∃ b, b ∈ B := by
      obtain ⟨w, hw⟩ := exists_ne (0 : E)
      obtain ⟨c, hc, hwc⟩ := exists_mem_add_mem hC w
      obtain ⟨c', hc', hne⟩ : ∃ c' ∈ C, c' ≠ 0 := by
        by_cases h0 : c = 0
        · exact ⟨w + c, hwc, by simpa [h0] using hw⟩
        · exact ⟨c, hc, h0⟩
      have hp := he c' hc' hne
      exact ⟨(e c')⁻¹ • c', C.smul_mem hc' (inv_nonneg.2 hp.le), by simp [hp.ne']⟩
    have hnorm c (hc : c ∈ C) : ∃ b ∈ B, c = e c • b := by
      by_cases h0 : c = 0
      · exact ⟨b₀, hb₀, by simp [h0]⟩
      · have hp := he c hc h0
        exact ⟨(e c)⁻¹ • c, ⟨C.smul_mem hc (inv_nonneg.2 hp.le), by simp [hp.ne']⟩,
          by simp [smul_smul, hp.ne']⟩
    let K := convexHull ℝ (B ∪ -B)
    have hK : Convex ℝ K := convex_convexHull ℝ _
    have hpos {b : E} (hb : b ∈ B) : b ∈ K := subset_convexHull ℝ _ (Or.inl hb)
    have hneg {b : E} (hb : b ∈ B) : -b ∈ K :=
      subset_convexHull ℝ _ (Or.inr (by simpa using hb))
    have h0 : (0 : E) ∈ K := by
      have h := hK (hpos hb₀) (hneg hb₀) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      simpa using h
    obtain ⟨⟨c₁, hc₁, c₂, hc₂, hv, hn⟩, _⟩ := isLeast_baseNorm hC he v
    obtain ⟨b₁, hb₁, hcb₁⟩ := hnorm c₁ hc₁
    obtain ⟨b₂, hb₂, hcb₂⟩ := hnorm c₂ hc₂
    have hri := inv_nonneg.2 hr.le
    have hsum : r⁻¹ * e c₁ + r⁻¹ * e c₂ ≤ 1 := by
      rw [← mul_add, ← hn, inv_mul_le_iff₀ hr, mul_one]
      exact h
    have hmem := hK.sum_mem (t := Finset.univ)
      (w := ![r⁻¹ * e c₁, r⁻¹ * e c₂, 1 - r⁻¹ * e c₁ - r⁻¹ * e c₂]) (z := ![b₁, -b₂, 0])
      (by
        intro i _
        fin_cases i
        · exact mul_nonneg hri (he₀ _ hc₁)
        · exact mul_nonneg hri (he₀ _ hc₂)
        · change 0 ≤ 1 - r⁻¹ * e c₁ - r⁻¹ * e c₂
          linarith)
      (by simp [Fin.sum_univ_three])
      (by
        intro i _
        fin_cases i
        · exact hpos hb₁
        · exact hneg hb₂
        · exact h0)
    have hv' : r⁻¹ • v = (r⁻¹ * e c₁) • b₁ + (r⁻¹ * e c₂) • -b₂ := by
      rw [mul_smul, mul_smul, smul_neg, ← hcb₁, ← hcb₂, hv]
      module
    rw [hv']
    simpa [Fin.sum_univ_three] using hmem
  · intro h
    have hconv : Convex ℝ {x | C.baseNorm e x ≤ 1} := by
      intro x hx y hy a b ha hb hab
      have hx' : C.baseNorm e x ≤ 1 := hx
      have hy' : C.baseNorm e y ≤ 1 := hy
      refine (baseNorm_add_le hC he₀ _ _).trans ?_
      rw [baseNorm_smul hC he₀, baseNorm_smul hC he₀, abs_of_nonneg ha, abs_of_nonneg hb]
      nlinarith
    have hB {x : E} (hx : x ∈ B) : C.baseNorm e x = 1 :=
      ((baseNorm_eq_iff hC he x).2 hx.1).trans hx.2
    have h' : C.baseNorm e (r⁻¹ • v) ≤ 1 := convexHull_min (s := B ∪ -B)
      (Set.union_subset (fun x hx ↦ (hB hx).le) fun x hx ↦ by
        change C.baseNorm e x ≤ 1
        rw [← baseNorm_neg hC he₀, hB hx]) hconv h
    rw [baseNorm_smul hC he₀, abs_of_pos (inv_pos.2 hr)] at h'
    rwa [inv_mul_le_iff₀ hr, mul_one] at h'

/-- **Duality of base norms and distinguishability norms**, arXiv:1102.5170, Theorem 14, for the
full set of functionals \(0\le E\le e\): the largest value of \(-E(v)\) is the negativity. -/
theorem exists_functional_eq_neg_negativity [FiniteDimensional ℝ E]
    (hC : (interior (C : Set E)).Nonempty) (he : ∀ x ∈ C, 0 ≤ e x) (v : E) :
    ∃ f : StrongDual ℝ E, (∀ x ∈ C, 0 ≤ f x ∧ f x ≤ e x) ∧ f v = -C.negativity e v := by
  have hcone c (hc : c ∈ C) : C.negativity e c ≤ 0 := by
    simpa using negativity_le he C.zero_mem (by simpa using hc)
  have hneg c (hc : c ∈ C) : C.negativity e (-c) ≤ e c :=
    negativity_le he hc (by simp)
  obtain ⟨g, hgv, hg⟩ : ∃ g : E →ₗ[ℝ] ℝ, g v = C.negativity e v ∧
      ∀ x, g x ≤ C.negativity e x := by
    by_cases hv : v = 0
    · refine ⟨0, ?_, fun x ↦ negativity_nonneg he x⟩
      rw [hv]
      exact le_antisymm (negativity_nonneg he 0) (hcone 0 C.zero_mem)
    obtain ⟨g, h₁, h₂⟩ := exists_extension_of_le_sublinear
      (LinearPMap.mkSpanSingleton v (C.negativity e v) hv) (C.negativity e)
      (fun t ht x ↦ negativity_smul hC he ht x) (negativity_add_le hC he) (by
        rintro ⟨x, hx⟩
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
        change LinearPMap.mkSpanSingleton v (C.negativity e v) hv ⟨t • v, hx⟩ ≤ _
        have h : LinearPMap.mkSpanSingleton v (C.negativity e v) hv ⟨t • v, hx⟩ =
            t * C.negativity e v := LinearPMap.mkSpanSingleton'_apply _ _ _ t hx
        rw [h]
        rcases lt_or_ge 0 t with ht | ht
        · exact (negativity_smul hC he ht v).ge
        · exact (mul_nonpos_of_nonpos_of_nonneg ht (negativity_nonneg he v)).trans
            (negativity_nonneg he _))
    refine ⟨g, ?_, h₂⟩
    exact (h₁ ⟨v, Submodule.mem_span_singleton_self v⟩).trans
      (LinearPMap.mkSpanSingleton_apply ℝ ℝ hv (C.negativity e v))
  refine ⟨-g.toContinuousLinearMap, fun x hx ↦ ⟨?_, ?_⟩, by simp [hgv]⟩
  · simpa using (hg x).trans (hcone x hx)
  · have h := (hg (-x)).trans (hneg x hx)
    simpa using h

/-- **Duality of base norms and distinguishability norms**, arXiv:1102.5170, Theorem 14,
Equation (51): the base norm is the largest value of \(2E(v)-e(v)\) over functionals
\(0\le E\le e\). -/
theorem isGreatest_baseNorm [FiniteDimensional ℝ E] (hC : (interior (C : Set E)).Nonempty)
    (he : ∀ x ∈ C, x ≠ 0 → 0 < e x) (v : E) :
    IsGreatest {r | ∃ f : StrongDual ℝ E, (∀ x ∈ C, 0 ≤ f x ∧ f x ≤ e x) ∧ r = 2 * f v - e v}
      (C.baseNorm e v) := by
  have he₀ x (hx : x ∈ C) := nonneg_of_pos_off_zero he hx
  constructor
  · obtain ⟨f, hf, hfv⟩ := exists_functional_eq_neg_negativity hC he₀ v
    refine ⟨e - f, fun x hx ↦ ?_, ?_⟩
    · have := hf x hx
      simp only [sub_apply]
      constructor <;> linarith
    · simp only [sub_apply, hfv, baseNorm]
      ring
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨c, hc, hvc, h⟩ := exists_negativity_eq hC he v
    have h₁ := (hf _ hvc).2
    have h₂ := (hf _ hc).1
    rw [map_add, map_add] at h₁
    rw [baseNorm, h]
    linarith

end ProperCone
