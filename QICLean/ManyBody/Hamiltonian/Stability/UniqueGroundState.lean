/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Stability.Defs
public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Dynamics.DecayFunction
import QICLean.Algebra.PerronFrobenius.RankOne
import QICLean.Analysis.Norm.ApproximateProjector
import QICLean.Spectral.Eigenvalue.GlobalGap
import QICLean.Spectral.LowEnergy.HierarchicalProjection
import QICLean.ManyBody.Hamiltonian.Stability.RegionProjection
import QICLean.ManyBody.Hamiltonian.Stability.GapStability
import QICLean.ManyBody.Dynamics.RapidDecay
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Stability of a unique gapped ground state

If the frustration-free Hamiltonian of the stability theorem has a nondegenerate ground state, the
patch of the spectrum that the theorem provides is one eigenvalue. So the perturbed Hamiltonian has
a nondegenerate ground state and a gap at least `γ / 4` on every system that is large enough. On the
finitely many smaller sizes the perturbation is small in norm, and the conclusion is the same. Both
cases compare the quadratic form at one unit vector with its values on the orthogonal complement.

## Main results

* `ManyBody.exists_isGapped_of_form`: a gapped ground line from the quadratic form.
* `ManyBody.exists_isGapped_of_patch`: a patch with one state is a ground state.
* `ManyBody.exists_isGapped_add_of_norm_le`: a perturbation small in norm.
* `ManyBody.IsGapped.exists_isGapped_add`: the same for a ground space spanned by one vector.
* `ManyBody.exists_gap_stability_of_unique`: stability of a unique gapped ground state.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Theorem `thm:main_result`.
* Cirac, Michalakis, Pérez-García and Schuch, arXiv:1306.4003, Theorem `thm:ltqo-stable`.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace

namespace ManyBody

section Patch

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The real part of `⟪w, r w⟫` for real `r`. -/
private theorem re_inner_smul_self (r : ℝ) (w : EuclideanSpace ℂ n) :
    (⟪w, (r : ℂ) • w⟫_ℂ).re = r * ‖w‖ ^ 2 := by
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
  norm_cast

/-- **A gapped ground line from the quadratic form.** Let `ψ` be a unit vector whose energy is at
most `a`, and let the energy of every unit vector orthogonal to `ψ` be at least `c > a`. Then the
ground space of `K` is a line, its energy is at most `a`, and every other eigenvalue is at least
`c`: a space on which the form stays below `c` meets the complement of `ψ` in zero only, so its
dimension is at most one. -/
theorem exists_isGapped_of_form {K : Matrix n n ℂ} (hK : K.IsHermitian)
    {ψ : EuclideanSpace ℂ n} (hψ : ‖ψ‖ = 1) {a c : ℝ} (hac : a < c)
    (ha : (⟪ψ, toEuclideanLin K ψ⟫_ℂ).re ≤ a)
    (hc : ∀ w, ⟪ψ, w⟫_ℂ = 0 → c * ‖w‖ ^ 2 ≤ (⟪w, toEuclideanLin K w⟫_ℂ).re) :
    ∃ (E : ℝ) (φ : EuclideanSpace ℂ n), E ≤ a ∧ ‖φ‖ = 1 ∧ IsGapped K E (c - E) ∧
      groundSpace K E = Submodule.span ℂ {φ} := by
  have : Nonempty n := by
    by_contra h
    have := not_nonempty_iff.mp h
    simp [Subsingleton.elim ψ 0] at hψ
  set b := hK.eigenvectorBasis
  have heig (i) : toEuclideanLin K (b i) = (hK.eigenvalues i : ℂ) • b i :=
    mem_groundSpace_iff.mp (eigenvectorBasis_mem_groundSpace hK rfl)
  obtain ⟨k, hk⟩ := Finite.exists_min hK.eigenvalues
  have hka : hK.eigenvalues k ≤ a := by
    refine le_trans ?_ ha
    have h := (isPositive_toEuclideanLin_iff.mpr
      (hK.posSemidef_sub_smul_one_of_le_eigenvalues hk)).re_inner_nonneg_right ψ
    rw [map_sub, LinearMap.sub_apply, inner_sub_right, map_sub, map_smul, toLpLin_one,
      LinearMap.smul_apply, LinearMap.id_apply, RCLike.re_to_complex, RCLike.re_to_complex,
      re_inner_smul_self, hψ, one_pow, mul_one] at h
    linarith
  have hmem {j : n} {t : ℝ} (hj : hK.eigenvalues j ≤ t) :
      b j ∈ Submodule.spectralSpanLE b hK.eigenvalues t := Submodule.subset_span ⟨j, hj, rfl⟩
  -- the spectral space below `c` is the line through `b k`
  have hline {t : ℝ} (ht : hK.eigenvalues k ≤ t) (htc : t < c) :
      Submodule.spectralSpanLE b hK.eigenvalues t = Submodule.span ℂ {b k} := by
    refine (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (hmem ht)) ?_).symm
    rw [finrank_span_singleton (b.orthonormal.ne_zero k), ← finrank_span_singleton (K := ℂ)
      (norm_ne_zero_iff.mp (hψ.trans_ne one_ne_zero))]
    refine Submodule.finrank_le_finrank_of_quadratic_window (toEuclideanLin K) _ _ (μ := 0) htc
      (fun w hw ↦ ?_) fun v hv ↦ ?_
    · rw [zero_add]
      exact hc w (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw)
    · rw [zero_add]
      exact Submodule.re_inner_apply_le_of_mem_spectralSpanLE b hK.eigenvalues _ heig t hv
  have hgs : groundSpace K (hK.eigenvalues k) = Submodule.span ℂ {b k} := by
    refine le_antisymm (fun w hw ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (mem_groundSpace_iff.mpr (heig k)))
    rw [← hline le_rfl (hka.trans_lt hac), Submodule.mem_spectralSpanLE_iff]
    intro j hj
    rw [b.repr_apply_apply]
    exact inner_eq_zero_of_mem_groundSpace hK hj.ne' (hK.mulVec_eigenvectorBasis j) hw
  refine ⟨hK.eigenvalues k, b k, hka, b.orthonormal.1 k,
    (isGapped_iff_eigenvalues hK).mpr ⟨(Submodule.ne_bot_iff _).mpr
      ⟨b k, eigenvectorBasis_mem_groundSpace hK rfl, b.orthonormal.ne_zero k⟩, fun j ↦ ?_⟩, hgs⟩
  by_cases hj : c ≤ hK.eigenvalues j
  · right; linarith
  have h : b j ∈ Submodule.span ℂ {b k} := by
    rw [← hline (hk j) (not_le.mp hj)]
    exact hmem le_rfl
  rw [← hgs, mem_groundSpace_iff, heig] at h
  exact Or.inl (Complex.ofReal_injective (smul_left_injective ℂ (b.orthonormal.ne_zero j) h))

omit [DecidableEq n] in
/-- A projection of trace one is the projection onto the line through a unit vector. -/
private theorem exists_unit_eq_vecMulVec {P : Matrix n n ℂ} (hP : IsStarProjection P)
    (htr : P.trace = 1) :
    ∃ ψ : EuclideanSpace ℂ n, ‖ψ‖ = 1 ∧
      P = vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ)) := by
  obtain ⟨a, b, hab⟩ :=
    hasRankOneFactorization_of_mul_self_eq_self hP.isIdempotentElem htr
  set r : ℝ := ‖WithLp.toLp 2 b‖
  have hr : b ⬝ᵥ star b = (r : ℂ) * r := by
    have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 b)
    rw [EuclideanSpace.inner_eq_star_dotProduct, sq] at this
    exact this
  have h : P = vecMulVec ((r : ℂ) • a) (star ((r : ℂ) • a)) := by
    calc P = P * Pᴴ := by rw [← star_eq_conjTranspose, hP.isSelfAdjoint.star_eq,
          hP.isIdempotentElem.eq]
      _ = _ := by
        rw [hab, conjTranspose_vecMulVec, vecMulVec_mul_vecMulVec, hr, star_smul,
          vecMulVec_smul, vecMulVec_smul, smul_vecMulVec, smul_smul]
        simp
  refine ⟨WithLp.toLp 2 ((r : ℂ) • a), ?_, h⟩
  have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 ((r : ℂ) • a))
  rw [EuclideanSpace.inner_eq_star_dotProduct, ← trace_vecMulVec, ← h, htr] at h1
  have h2 : ‖WithLp.toLp 2 ((r : ℂ) • a)‖ ^ 2 = 1 := Complex.ofReal_injective (by
    rw [Complex.ofReal_pow, Complex.ofReal_one]; exact h1.symm)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2

/-- **A patch with one state is a gapped ground state.** Let `P` be a projection of trace one that
commutes with `H`. If `H` is within `η` of `e` on the range of `P` and at least `e + δ` on its
complement, with `η < δ`, then `P` is the projection onto the ground space of `H`, the ground
energy is within `η` of `e`, and the gap is at least `δ - η`. -/
theorem exists_isGapped_of_patch {H P : Matrix n n ℂ} (hH : H.IsHermitian)
    (hP : IsStarProjection P) (hc : Commute H P) (htr : P.trace = 1) {e η δ : ℝ}
    (h1 : ‖(H - (e : ℂ) • 1) * P‖ ≤ η)
    (h2 : ((e + δ : ℝ) : ℂ) • (1 - P) ≤ H * (1 - P)) (hηδ : η < δ) :
    ∃ E : ℝ, |E - e| ≤ η ∧ IsGapped H E (δ - η) ∧
      Module.finrank ℂ (groundSpace H E) = 1 := by
  obtain ⟨ψ, hψ, hPψ⟩ := exists_unit_eq_vecMulVec hP htr
  have hP' (w : EuclideanSpace ℂ n) : toEuclideanLin P w = ⟪ψ, w⟫_ℂ • ψ := by
    rw [hPψ, toEuclideanLin_vecMulVec_star_self_apply]
  have hψψ : toEuclideanLin P ψ = ψ := by simp [hP', inner_self_eq_norm_sq_to_K, hψ]
  -- `H` maps the line of `P` to itself
  set E := (⟪ψ, toEuclideanLin H ψ⟫_ℂ).re
  have hHψ : toEuclideanLin H ψ = (E : ℂ) • ψ := by
    have h3 : toEuclideanLin H ψ = ⟪ψ, toEuclideanLin H ψ⟫_ℂ • ψ := by
      rw [← hP', ← LinearMap.comp_apply, ← toLpLin_mul_same, ← hc.eq, toLpLin_mul_same,
        LinearMap.comp_apply, hψψ]
    rw [h3]
    congr 1
    exact ((isSymmetric_toEuclideanLin_iff.mpr hH).coe_re_inner_self_apply ψ).symm
  have hEe : |E - e| ≤ η := by
    refine le_trans (le_of_eq ?_) ((abs_re_inner_toEuclideanLin_le _ hψ).trans h1)
    rw [toLpLin_mul_same, LinearMap.comp_apply, hψψ, map_sub, map_smul, toLpLin_one,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_right,
      Complex.sub_re, re_inner_smul_self, hψ, one_pow, mul_one]
  have hEδ : E < e + δ := by linarith [(abs_le.mp hEe).2]
  obtain ⟨E', φ, hE', hφ, hgap, hline⟩ := exists_isGapped_of_form hH hψ hEδ le_rfl fun w hw ↦ by
    have h3 := (isPositive_toEuclideanLin_iff.mpr (Matrix.le_iff.mp h2)).re_inner_nonneg_right w
    have h4 : toEuclideanLin (1 - P) w = w := by simp [hP', hw, toLpLin_one]
    rw [map_sub, map_smul, toLpLin_mul_same, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, h4, inner_sub_right, map_sub, RCLike.re_to_complex,
      RCLike.re_to_complex, re_inner_smul_self] at h3
    linarith
  have hEE : E' = E := by
    have h3 : Module.End.HasEigenvalue (toEuclideanLin H) (E : ℂ) :=
      Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr
        ⟨mem_groundSpace_iff.mpr hHψ, norm_ne_zero_iff.mp (hψ.trans_ne one_ne_zero)⟩)
    rcases hgap.2 _ h3 with h4 | h4
    · exact (Complex.ofReal_injective h4).symm
    · linarith [Complex.real_le_real.mp h4]
  rw [hEE] at hgap hline
  exact ⟨E, hEe, hgap.mono (by linarith [(abs_le.mp hEe).2]), by
    rw [hline, finrank_span_singleton (norm_ne_zero_iff.mp (hφ.trans_ne one_ne_zero))]⟩

/-- The quadratic form of a perturbation of norm at most `η`. -/
private theorem abs_re_inner_le {V : Matrix n n ℂ} {η : ℝ} (hV : ‖V‖ ≤ η)
    (w : EuclideanSpace ℂ n) : |(⟪w, toEuclideanLin V w⟫_ℂ).re| ≤ η * ‖w‖ ^ 2 :=
  calc _ ≤ ‖w‖ * ‖toEuclideanLin V w‖ :=
        (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ ‖w‖ * (η * ‖w‖) := by
        gcongr
        exact (Matrix.norm_toEuclideanLin_apply_le V w).trans (by gcongr)
    _ = _ := by ring

/-- **A small perturbation of a unique gapped ground state.** Let `P` be a projection of trace one
that `H` annihilates, with `H ≥ γ (1 - P)`. If `‖V‖ ≤ η` and `2η < γ`, then `H + V` has a
nondegenerate ground state and a gap at least `γ - 2η`. -/
theorem exists_isGapped_add_of_norm_le {H V P : Matrix n n ℂ} (hH : H.IsHermitian)
    (hV : V.IsHermitian) (hP : IsStarProjection P) (htr : P.trace = 1) (hHP : H * P = 0)
    {γ η : ℝ} (hγ : (γ : ℂ) • (1 - P) ≤ H) (hVη : ‖V‖ ≤ η) (hη : 2 * η < γ) :
    ∃ E : ℝ, IsGapped (H + V) E (γ - 2 * η) ∧ Module.finrank ℂ (groundSpace (H + V) E) = 1 := by
  obtain ⟨ψ, hψ, hPψ⟩ := exists_unit_eq_vecMulVec hP htr
  have hP' (w : EuclideanSpace ℂ n) : toEuclideanLin P w = ⟪ψ, w⟫_ℂ • ψ := by
    rw [hPψ, toEuclideanLin_vecMulVec_star_self_apply]
  have hHψ : toEuclideanLin H ψ = 0 := by
    have h : toEuclideanLin P ψ = ψ := by simp [hP', inner_self_eq_norm_sq_to_K, hψ]
    rw [← h, ← LinearMap.comp_apply, ← toLpLin_mul_same, hHP, map_zero, LinearMap.zero_apply]
  obtain ⟨E, φ, hE, hφ, hgap, hline⟩ := exists_isGapped_of_form (hH.add hV) hψ
    (a := η) (c := γ - η) (by linarith) (by
      have := (abs_le.mp (abs_re_inner_le hVη ψ)).2
      rw [map_add, LinearMap.add_apply, hHψ, zero_add]
      simpa [hψ] using this) fun w hw ↦ by
    have h1 := (isPositive_toEuclideanLin_iff.mpr (Matrix.le_iff.mp hγ)).re_inner_nonneg_right w
    have h2 := (abs_le.mp (abs_re_inner_le hVη w)).1
    have h4 : toEuclideanLin (1 - P) w = w := by simp [hP', hw, toLpLin_one]
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h4,
      inner_sub_right, map_sub, RCLike.re_to_complex, RCLike.re_to_complex,
      re_inner_smul_self] at h1
    rw [map_add, LinearMap.add_apply, inner_add_right, Complex.add_re]
    linarith
  exact ⟨E, hgap.mono (by linarith), by
    rw [hline, finrank_span_singleton (norm_ne_zero_iff.mp (hφ.trans_ne one_ne_zero))]⟩

/-- **A unique gapped ground state is stable under perturbations small in norm.** Let the ground
space of `H` be spanned by a unit vector, with a gap at least `δ`. If `‖V‖ ≤ η` and `2η < δ`, then
the ground space of `H + V` is spanned by a unit vector, with a gap at least `δ - 2η`. -/
theorem IsGapped.exists_isGapped_add {H V : Matrix n n ℂ} (hH : H.IsHermitian)
    (hV : V.IsHermitian) {E δ : ℝ} (h : IsGapped H E δ) {ψ : EuclideanSpace ℂ n} (hψ : ‖ψ‖ = 1)
    (hline : groundSpace H E = Submodule.span ℂ {ψ}) {η : ℝ} (hVη : ‖V‖ ≤ η) (hη : 2 * η < δ) :
    ∃ (E' : ℝ) (φ : EuclideanSpace ℂ n), ‖φ‖ = 1 ∧ IsGapped (H + V) E' (δ - 2 * η) ∧
      groundSpace (H + V) E' = Submodule.span ℂ {φ} := by
  have hHψ : toEuclideanLin H ψ = (E : ℂ) • ψ :=
    mem_groundSpace_iff.mp (hline ▸ Submodule.mem_span_singleton_self ψ)
  obtain ⟨E', φ, hE, hφ, hgap, hline'⟩ := exists_isGapped_of_form (hH.add hV) hψ
    (a := E + η) (c := E + δ - η) (by linarith) (by
      have := (abs_le.mp (abs_re_inner_le hVη ψ)).2
      rw [map_add, LinearMap.add_apply, hHψ, inner_add_right, Complex.add_re,
        re_inner_smul_self]
      simpa [hψ] using this) fun w hw ↦ by
    have h1 := (h.posSemidef_sub_smul_one hH hψ hline).gap_le w
    have h2 := (abs_le.mp (abs_re_inner_le hVη w)).1
    rw [hw, norm_zero] at h1
    rw [map_add, LinearMap.add_apply, inner_add_right, Complex.add_re]
    linarith
  exact ⟨E', φ, hφ, hgap.mono (by linarith), hline'⟩

end Patch

universe uV uX uk

/-- **Stability of a unique gapped ground state.** Under the hypotheses of `exists_gap_stability`,
let the ground space of the frustration-free Hamiltonian be a line. For all perturbations on balls
with terms of norm at most `J f r`, `J ≤ J₀`, the ground space of the perturbed Hamiltonian is a
line and its gap is at least `γ / 4`. Michalakis and Zwolak, arXiv:1109.1588, Theorem
`thm:main_result`. The system need not be large: on the systems below the size in that theorem the
norm of the perturbation is at most a constant times `J`. -/
theorem exists_gap_stability_of_unique (R vR : ℕ) (b₀ Kg : ℝ) (kg m : ℕ) {γ g₀ : ℝ} (hγ : 0 < γ)
    (hg₀ : 0 < g₀) {Δ : ℕ → ℝ} (hΔ : HasRapidDecay Δ) {f : ℕ → ℝ} (hf : HasRapidDecay f)
    (hf0 : ∀ r, 0 ≤ f r) :
    ∃ J₀ : ℝ, 0 < J₀ ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), IsUniformlyLocal G Φ R vR b₀ Kg kg →
        (∀ i, (Φ.term i).PosSemidef) → Φ.zeroSpace ≠ ⊥ →
        (Φ.regionGroundProjection Finset.univ).trace = 1 →
        (γ : ℂ) • (1 - Φ.regionGroundProjection Finset.univ) ≤ Φ.hamiltonian →
        ∀ M : ℕ, (Fintype.card V : ℝ) ≤ Kg * ((M : ℝ) + 1) ^ kg → Φ.HasLocalTQO G Δ M →
        Φ.HasLocalGap G (fun r ↦ g₀ / ((r : ℝ) + 1) ^ m) M →
        ∀ (N : ℕ) (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))) (J : ℝ),
        0 ≤ J → J ≤ J₀ → (∀ k, (Ψ.term k).IsHermitian) → (∀ k, ‖Ψ.term k‖ ≤ J * f k.2) →
        ∃ E : ℝ, IsGapped (Φ.hamiltonian + Ψ.hamiltonian) E (γ / 4) ∧
          Module.finrank ℂ (groundSpace (Φ.hamiltonian + Ψ.hamiltonian) E) = 1 := by
  obtain ⟨J₀, hJ₀, ε, hε, M₁, h⟩ := exists_gap_stability.{uV, uX, uk} R vR b₀ Kg kg m hγ hg₀ hΔ
    hf hf0
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp (hε.eventually_le_const (by linarith : 0 < γ / 4))
  set M₀ := max M₁ M₂
  obtain ⟨F, -, -, hF0, hFs, -⟩ := hf.exists_antitone_tail hf0
  -- on the systems of linear size less than `M₀` the perturbation is small in norm
  set B : ℝ := |Kg| * ((M₀ : ℝ) + 1) ^ kg * F 0 with hB
  have hf1 := hF0 0
  have hB0 : 0 ≤ B := by positivity
  refine ⟨min J₀ (γ / (8 * (B + 1))), lt_min hJ₀ (by positivity), ?_⟩
  intro V _ _ X _ _ ι _ T G Φ hΦ hΦp hΦ0 htr hΦγ M hV hTQO hLG N Ψ J hJ hJ1 hΨh hΨ
  have hΦh := Interaction.isHermitian_hamiltonian fun i ↦ (hΦp i).isHermitian
  have hΨH := Interaction.isHermitian_hamiltonian hΨh
  obtain hM | hM := le_or_gt M₀ M
  · obtain ⟨P, e, hP, hc, hPtr, h1, h2⟩ := h G Φ hΦ hΦp hΦ0 hΦγ M ((le_max_left _ _).trans hM) hV
      hTQO hLG N Ψ J hJ (hJ1.trans (min_le_left _ _)) hΨh hΨ
    obtain ⟨E, -, hE, hE1⟩ := exists_isGapped_of_patch (hΦh.add hΨH) hP hc (hPtr.trans htr)
      (h1.trans (hM₂ M ((le_max_right _ _).trans hM))) h2 (by linarith)
    exact ⟨E, by convert hE using 1; ring, hE1⟩
  have hcard : (Fintype.card V : ℝ) ≤ |Kg| * ((M₀ : ℝ) + 1) ^ kg :=
    hV.trans (by gcongr; exact le_abs_self Kg)
  have hΨn : ‖Ψ.hamiltonian‖ ≤ γ / 8 := by
    calc ‖Ψ.hamiltonian‖ ≤ ∑ k, ‖Ψ.term k‖ := norm_sum_le _ _
      _ ≤ ∑ k : V × Fin N, J * f k.2 := Finset.sum_le_sum fun k _ ↦ hΨ k
      _ = J * (Fintype.card V * ∑ r ∈ Finset.range N, f r) := by
        rw [Fintype.sum_prod_type]
        simp [← Finset.mul_sum, Finset.sum_range]
        ring
      _ ≤ J * B := by
        rw [hB]
        gcongr
        · exact Finset.sum_nonneg fun r _ ↦ hf0 r
        · simpa using hFs 0 N
      _ ≤ γ / (8 * (B + 1)) * (B + 1) := by
        gcongr
        · exact hJ1.trans (min_le_right _ _)
        · linarith
      _ = γ / 8 := by field_simp
  have hHP : Φ.hamiltonian * Φ.regionGroundProjection Finset.univ = 0 := by
    simpa using Interaction.partialHamiltonian_mul_regionGroundProjection hΦp Finset.univ
  obtain ⟨E, hE, hE1⟩ := exists_isGapped_add_of_norm_le
    hΦh hΨH (Φ.isStarProjection_regionGroundProjection _) htr
    hHP hΦγ hΨn (by linarith)
  exact ⟨E, hE.mono (by linarith), hE1⟩

end ManyBody
