/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.Irreducible
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import QICLean.Analysis.Order.LowEnergyPerturbation
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Small positive eigenvalues from a Rayleigh bound

A positive operator `T` on a finite-dimensional complex inner product space, with a vector `v`
orthogonal to its kernel whose Rayleigh quotient `Re ⟨T v, v⟩ / ‖v‖²` is below `ε`, has a
positive eigenvalue below `ε`: expanding `v` in an eigenvector basis of `T`, its coordinates on
the kernel vanish, and if every positive eigenvalue were at least `ε` the energy would be at
least `ε ‖v‖²`. For an arbitrary trial vector the kernel component is subtracted first; this
keeps the energy and removes the squared norm of the projection onto the kernel.

## Main results

* `LinearMap.IsPositive.exists_pos_eigenvalue_lt_of_rayleigh` — a vector orthogonal to the
  kernel with Rayleigh quotient below `ε`.
* `LinearMap.IsPositive.exists_pos_eigenvalue_lt_of_projection_bound` — an arbitrary vector, with
  the squared norm of its kernel projection subtracted.

## References

* arXiv:1210.6613, proof of Theorem `thm:gapless`, lines 1302–1314, the spectral step for the
  uncle Hamiltonians.

Also includes the merged declarations for: Low Rayleigh–Ritz subspaces.
-/

@[expose] public section

section PositiveRayleighEigenvalueSection

open scoped InnerProductSpace

namespace LinearMap.IsPositive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- A positive operator on a finite-dimensional space has a positive eigenvalue below `ε` when
some vector orthogonal to its kernel has Rayleigh quotient below `ε`. arXiv:1210.6613, proof of
`thm:gapless`, lines 1302–1314. -/
theorem exists_pos_eigenvalue_lt_of_rayleigh {T : E →ₗ[ℂ] E} (hT : T.IsPositive) (v : E)
    (hv : v ∈ (LinearMap.ker T)ᗮ) (ε : ℝ) (hRayleigh : (⟪T v, v⟫_ℂ).re < ε * ‖v‖ ^ 2) :
    ∃ μ : ℝ, 0 < μ ∧ μ < ε ∧ Module.End.HasEigenvalue T (μ : ℂ) := by
  classical
  let b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E :=
    hT.isSymmetric.eigenvectorBasis rfl
  let lam : Fin (Module.finrank ℂ E) → ℝ := hT.isSymmetric.eigenvalues rfl
  have hnonneg (i) : 0 ≤ lam i := hT.nonneg_eigenvalues rfl i
  have heig (i) : Module.End.HasEigenvalue T (lam i : ℂ) :=
    hT.isSymmetric.hasEigenvalue_eigenvalues rfl i
  have hcoord_zero (i) (hi : lam i = 0) : b.repr v i = 0 := by
    have hker : b i ∈ LinearMap.ker T := by
      rw [LinearMap.mem_ker]
      change T (hT.isSymmetric.eigenvectorBasis rfl i) = 0
      rw [hT.isSymmetric.apply_eigenvectorBasis]
      change (lam i : ℂ) • b i = 0
      rw [hi, Complex.ofReal_zero, zero_smul]
    rw [b.repr_apply_apply]
    exact ((LinearMap.ker T).mem_orthogonal v).mp hv (b i) hker
  have hnorm : ‖v‖ ^ 2 = ∑ i, ‖b.repr v i‖ ^ 2 := by
    rw [← b.repr.norm_map v, PiLp.norm_sq_eq_of_L2]
  have henergy : (⟪T v, v⟫_ℂ).re = ∑ i, lam i * ‖b.repr v i‖ ^ 2 := by
    rw [← b.repr.inner_map_map (T v) v, PiLp.inner_apply]
    change Complex.reCLM (∑ i, inner ℂ (b.repr (T v) i) (b.repr v i)) = _
    rw [map_sum Complex.reCLM]
    apply Finset.sum_congr rfl
    intro i _
    have hdia : b.repr (T v) i = (lam i : ℂ) * b.repr v i :=
      hT.isSymmetric.eigenvectorBasis_apply_self_apply rfl v i
    rw [hdia]
    change (inner ℂ ((lam i : ℂ) • b.repr v i) (b.repr v i)).re = _
    rw [inner_smul_left, Complex.conj_ofReal]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact congrArg (lam i * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) (b.repr v i))
  suffices ∃ i, 0 < lam i ∧ lam i < ε by
    obtain ⟨i, hi, hε⟩ := this
    exact ⟨lam i, hi, hε, heig i⟩
  by_contra hnone
  have hweight (i) : ε * ‖b.repr v i‖ ^ 2 ≤ lam i * ‖b.repr v i‖ ^ 2 := by
    by_cases hi : lam i = 0
    · rw [hcoord_zero i hi]
      simp
    · have hpos : 0 < lam i := lt_of_le_of_ne (hnonneg i) (Ne.symm hi)
      have hlarge : ε ≤ lam i := not_lt.mp fun hlt ↦ hnone ⟨i, hpos, hlt⟩
      exact mul_le_mul_of_nonneg_right hlarge (sq_nonneg _)
  have hlower : ε * ‖v‖ ^ 2 ≤ (⟪T v, v⟫_ℂ).re := by
    rw [hnorm, henergy, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hweight i
  exact (not_lt_of_ge hlower) hRayleigh

/-- The variational step for an arbitrary trial vector of a positive operator on a
finite-dimensional space. Subtracting the projection of the vector onto the kernel keeps the
energy and removes exactly the squared norm of that projection, so the vector need not be
orthogonal to the kernel. arXiv:1210.6613, proof of `thm:gapless`, lines 1302–1314. -/
theorem exists_pos_eigenvalue_lt_of_projection_bound {T : E →ₗ[ℂ] E} (hT : T.IsPositive)
    (v : E) (ε : ℝ)
    (hRayleigh : (⟪T v, v⟫_ℂ).re <
      ε * (‖v‖ ^ 2 - ‖(LinearMap.ker T).starProjection v‖ ^ 2)) :
    ∃ μ : ℝ, 0 < μ ∧ μ < ε ∧ Module.End.HasEigenvalue T (μ : ℂ) := by
  let K := LinearMap.ker T
  let w := v - K.starProjection v
  have hw : w ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal (K := K) v
  have hkill : T (K.starProjection v) = 0 :=
    LinearMap.mem_ker.mp (K.starProjection_apply_mem v)
  have hTw : T w = T v := by
    change T (v - K.starProjection v) = T v
    rw [map_sub, hkill, sub_zero]
  have hcross : inner ℂ (T v) (K.starProjection v) = 0 := by
    rw [hT.isSymmetric v (K.starProjection v), hkill, inner_zero_right]
  have henergy : (⟪T w, w⟫_ℂ).re = (⟪T v, v⟫_ℂ).re := by
    rw [hTw]
    change (inner ℂ (T v) (v - K.starProjection v)).re = _
    rw [inner_sub_right, hcross, sub_zero]
  have hnorm : ‖w‖ ^ 2 = ‖v‖ ^ 2 - ‖K.starProjection v‖ ^ 2 := by
    have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection v K
    have horth : Kᗮ.starProjection v = w :=
      Submodule.starProjection_orthogonal_val (K := K) v
    rw [horth] at hpyth
    linarith
  apply hT.exists_pos_eigenvalue_lt_of_rayleigh w hw ε
  rw [henergy, hnorm]
  exact hRayleigh

end LinearMap.IsPositive

end PositiveRayleighEigenvalueSection

section RitzSubspaceSection

open scoped InnerProductSpace

private theorem finrank_span_basis_image {n : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℂ E] (b : Module.Basis (Fin n) ℂ E) (A : Set (Fin n)) :
    Module.finrank ℂ (Submodule.span ℂ (b '' A)) = Nat.card A := by
  classical
  let : Fintype A := Fintype.ofFinite A
  let : Fintype (b '' A) := ((Set.toFinite A).image b).fintype
  rw [Nat.card_eq_fintype_card]
  rw [finrank_span_set_eq_card (b.linearIndepOn A).id_image]
  simpa only [Set.toFinset_card] using
    (Fintype.card_congr (Equiv.Set.image b A b.injective)).symm

namespace LinearMap.IsSymmetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {H : E →ₗ[ℂ] E} {n : ℕ}

/-- A trial-space quadratic-form bound controls the corresponding ordered
low eigenvalue of the actual symmetric operator. This is the min–max step
supporting ALVV, arXiv:1602.08828v2, `fig:algo1`, lines 1620–1643, and
`t:alg1`, lines 1811–1817; no extracted space is assumed. -/
theorem eigenvalue_le_of_trial_subspace (hH : H.IsSymmetric)
    (hn : Module.finrank ℂ E = n) (V : Submodule ℂ E) (e : ℝ)
    (hV : ∀ x ∈ V, (inner ℂ x (H x)).re ≤ e * ‖x‖ ^ 2)
    (i : Fin n) (hi : n - i.val ≤ Module.finrank ℂ V) :
    hH.eigenvalues hn i ≤ e := by
  classical
  let b := hH.eigenvectorBasis hn
  let P := Submodule.span ℂ (b '' Set.Iic i)
  have hdimP : Module.finrank ℂ P = i.val + 1 := by
    change Module.finrank ℂ (Submodule.span ℂ (b.toBasis '' Set.Iic i)) = i.val + 1
    rw [finrank_span_basis_image]
    simp
  have hneg (j : Fin n) : (-H) (b j) = ((-hH.eigenvalues hn j : ℝ) : ℂ) • b j := by
    have heigen : H (b j) = (hH.eigenvalues hn j : ℂ) • b j :=
      hH.apply_eigenvectorBasis hn j
    change -(H (b j)) = _
    rw [heigen, Complex.ofReal_neg, neg_smul]
  have hP : P ≤ Submodule.spectralSpanLE b (fun j ↦ -hH.eigenvalues hn j)
      (-hH.eigenvalues hn i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    apply Submodule.subset_span
    exact ⟨j, neg_le_neg (hH.eigenvalues_antitone hn hj), rfl⟩
  have hPlower (x : E) (hx : x ∈ P) :
      hH.eigenvalues hn i * ‖x‖ ^ 2 ≤ (inner ℂ x (H x)).re := by
    have hbound := Submodule.re_inner_apply_le_of_mem_spectralSpanLE b
      (fun j ↦ -hH.eigenvalues hn j) (-H) hneg (-hH.eigenvalues hn i) (hP hx)
    simpa only [LinearMap.neg_apply, inner_neg_right, Complex.neg_re, neg_mul,
      neg_le_neg_iff] using hbound
  have hnotdisjoint : ¬ Disjoint P V := by
    intro hdisjoint
    have hdimension := Submodule.finrank_add_finrank_le_of_disjoint hdisjoint
    rw [hdimP, hn] at hdimension
    omega
  have hbot : ⊥ < P ⊓ V := by
    apply bot_lt_iff_ne_bot.mpr
    intro heq
    exact hnotdisjoint (disjoint_iff.mpr heq)
  obtain ⟨x, hx⟩ := Submodule.nonzero_mem_of_bot_lt hbot
  have hxE : (x : E) ≠ 0 := by
    intro heq
    exact hx (Subtype.ext heq)
  have henergy := (hPlower x x.property.1).trans (hV x x.property.2)
  exact _root_.le_of_mul_le_mul_right henergy (sq_pos_of_pos (norm_pos_iff.mpr hxE))

/-- The span of the actual r smallest ordered eigenvectors, counting
multiplicity. The definition retains the whole space when r exceeds its
dimension. This is the spectral selection in ALVV, arXiv:1602.08828v2,
Figure `fig:algo1`, lines 1620–1643. -/
noncomputable def ritzSubspace (hH : H.IsSymmetric) (r : ℕ) : Submodule ℂ E :=
  let n := Module.finrank ℂ E
  let b := hH.eigenvectorBasis (n := n) rfl
  Submodule.span ℂ (b '' {j : Fin n | n - r ≤ j.val})

/-- Selecting r actual lowest eigenvectors has dimension r whenever that
many vectors are available. This is the dimension assertion for the
spectral selection in ALVV, arXiv:1602.08828v2, Figure `fig:algo1`,
lines 1641–1643; repeated eigenvalues and r=0 are included. -/
theorem finrank_ritzSubspace (hH : H.IsSymmetric) (r : ℕ)
    (hr : r ≤ Module.finrank ℂ E) :
    Module.finrank ℂ (hH.ritzSubspace r) = r := by
  classical
  let n := Module.finrank ℂ E
  let b := hH.eigenvectorBasis (n := n) rfl
  change Module.finrank ℂ
    (Submodule.span ℂ (b.toBasis '' {j : Fin n | n - r ≤ j.val})) = r
  rw [finrank_span_basis_image]
  by_cases hr0 : r = 0
  · subst r
    have hset : {j : Fin n | n ≤ j.val} = ∅ := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      omega
    simp [hset]
  · let i : Fin n := ⟨n - r, by dsimp only [n]; omega⟩
    have hset : {j : Fin n | n - r ≤ j.val} = Set.Ici i := by
      ext j
      rfl
    rw [hset]
    simp [i, n, Nat.sub_sub_self hr]

/-- The span of the actual dim(V) lowest eigenvectors has no larger
quadratic form than a uniform trial-space bound. The conclusion concerns
every vector in the selected span, not only its eigenbasis. This is the
variational selection in ALVV, arXiv:1602.08828v2, Figure `fig:algo1`,
lines 1641–1643, and `t:alg1`, lines 1811–1817. -/
theorem re_inner_apply_le_of_mem_ritzSubspace (hH : H.IsSymmetric)
    (V : Submodule ℂ E) (e : ℝ)
    (hV : ∀ x ∈ V, (inner ℂ x (H x)).re ≤ e * ‖x‖ ^ 2)
    {x : E} (hx : x ∈ hH.ritzSubspace (Module.finrank ℂ V)) :
    (inner ℂ x (H x)).re ≤ e * ‖x‖ ^ 2 := by
  classical
  let n := Module.finrank ℂ E
  let r := Module.finrank ℂ V
  let b := hH.eigenvectorBasis (n := n) rfl
  have hr : r ≤ n := Submodule.finrank_le V
  have hR : hH.ritzSubspace r ≤
      Submodule.spectralSpanLE b (hH.eigenvalues (n := n) rfl) e := by
    change Submodule.span ℂ (b '' {j : Fin n | n - r ≤ j.val}) ≤ _
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change n - r ≤ j.val at hj
    have hr0 : 0 < r := by omega
    let i : Fin n := ⟨n - r, by omega⟩
    have heigenvalue : hH.eigenvalues (n := n) rfl i ≤ e :=
      hH.eigenvalue_le_of_trial_subspace rfl V e hV i (by
        change n - (n - r) ≤ r
        omega)
    apply Submodule.subset_span
    exact ⟨j, (hH.eigenvalues_antitone rfl (show i ≤ j from hj)).trans heigenvalue, rfl⟩
  have hb (j : Fin n) : H (b j) = (hH.eigenvalues (n := n) rfl j : ℂ) • b j :=
    hH.apply_eigenvectorBasis rfl j
  exact Submodule.re_inner_apply_le_of_mem_spectralSpanLE b
    (hH.eigenvalues (n := n) rfl) H hb e (hR hx)

end LinearMap.IsSymmetric

end RitzSubspaceSection
