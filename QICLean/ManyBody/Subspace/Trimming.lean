/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Subspace.ViableSubspaceCoordinates
public import QICLean.ManyBody.Entropy.Cut.CutEnvironment
import QICLean.Channel.Schmidt.Threshold
import QICLean.Channel.Schmidt.TrimmingEnergy
import QICLean.Channel.Schmidt.TrimmedWitness
import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues

/-!
# Trimming a viable subspace cut by cut

Arad, Landau, Vazirani and Vidick reduce the Schmidt rank of a viable subspace by trimming it
collectively, cut by cut (arXiv:1602.08828v2, `local_alg_arxiv_v2.tex`, Definition
`def:trimming`, lines 642–656). Let `S ⊆ H_A` have the orthonormal basis `u_1, …, u_s` and form
`ψ = ∑_i u_i ⊗ |i⟩ ∈ H_A ⊗ ℂ^s`. Cut by cut from the left, `P^j` projects onto the left Schmidt
vectors of the partially trimmed `ψ` with Schmidt coefficient at least `ξ`, and
`Trim_ξ(S)` is the span of `(P^1 ⊗ 1) ⋯ (P^m ⊗ 1) u_i`.

Here `H_A = ℂ^σ` with `σ = (∀ v, Fin (n v))` the configurations of a finite set of sites, and the
cuts are a monotone family of regions `D 0 ⊆ D 1 ⊆ ⋯`; the cut `j` puts the sites of `D j` on the
left. For a chain `H_A = H_A^1 ⊗ ⋯ ⊗ H_A^ℓ`, `D j` is the first `j + 1` factors and there are
`m = ℓ - 1` cuts. The target `T` lives in `ℂ^{σ × β}`, the environment `H_B = ℂ^β` sitting on
the right of every cut.

## The projections

`trimProj D ξ u j` is `(P^1 ⊗ 1) ⋯ (P^j ⊗ 1)` with the source's order of the factors, and
`trimStep D ξ u j` is the projection `P^{j+1}` of the cut `D j`, the spectral projection onto
`[ξ², ∞)` of the left marginal of the partially trimmed `ψ`. Because a spectral projection with a
positive threshold lies in the range of the vector it is computed from, the projections are
nested: `trimProj (j + 1)` is the lift of `trimStep j` (`trimProj_succ_eq_localLift`), and
`trimProj j` decreases in `j` (`trimProj_mul_trimProj_of_le`).

## Lemma `lem:trimming`

`isCloseTo_prodExt_trimSubspace`: if `S` is `δ`-viable for `T` and every vector of `T` has
Schmidt rank at most `b` across each of the `m` cuts, then `Trim_ξ(S)` is
`(δ + ξ √(m b))`-viable for `T`. Let `w` be the projection of `t ∈ T` onto the extension of `S`,
and let `Q` be the product of the trimming projections. By the source's telescoping the part of `w`
removed at the cut `j` pairs with `t` to at most `ξ √b ‖w‖ ‖w_j‖`, where the `w_j` are the
orthogonal pieces of `t` removed at the successive cuts; so `(1 - Q) w` pairs with `t` to at most
`ε ‖w‖ ‖(1 - Q) t‖` with `ε = ξ √(m b)`. The overlap can drop by the full `ε ‖w‖` only if most of
`t` is removed, and then `Q w` pairs with what is left of `t`; weighing the two by
Cauchy–Schwarz (`sq_le_sq_add_mul_of_split`) bounds the loss of the squared overlap by `ε ‖t‖²`.

`isCloseTo_prodExt_trimSubspace_printed`: the source's bound `δ' ≤ δ + √(ℓ b s) ξ`, a
consequence because `m = ℓ - 1` and `s ≥ 1`. The printed proof stops at the bound for the overlap,
whose square gives only `δ + 2 ξ √(m b)`; the step that completes it is recorded in
`docs/paper-gaps/alvv16_trimming_constant.tex`.

`schmidtRank_cutVector_trimmed_le`: every spanning vector `trimProj m u_i` has Schmidt rank at
most `s / ξ²` across each cut (the second statement of the lemma; its running time is out of
scope).

## Main definitions

* `Entropy.stackVector`: the vector `ψ = ∑_i u_i ⊗ |i⟩`.
* `Entropy.trimProj`, `Entropy.trimStep`: the projections of the trimming.
* `Entropy.trimSubspace`: the trimmed subspace `Trim_ξ(S)`.

## Main results

* `Entropy.trimProj_succ_eq_localLift`, `Entropy.trimProj_mul_trimProj_of_le`: nesting.
* `Entropy.isCloseTo_prodExt_trimSubspace`, `Entropy.isCloseTo_prodExt_trimSubspace_printed`:
  Lemma `lem:trimming`, viability.
* `Entropy.schmidtRank_cutVector_trimmed_le`: Lemma `lem:trimming`, the Schmidt ranks.

## References

* I. Arad, Z. Landau, U. Vazirani, T. Vidick, *Rigorous RG algorithms and area laws for low
  energy eigenstates in 1D*, arXiv:1602.08828v2, `local_alg_arxiv_v2.tex`: Definition
  `def:trimming`, lines 642–656; Lemma `lem:trimming` and its proof, lines 660–697.
-/

@[expose] public section

open Matrix Module
open scoped InnerProductSpace ComplexOrder

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

/-- A projection fixing a bipartite vector fixes its threshold projections: if
`(M ⊗ 1) ψ = ψ` and `b > 0`, then `M P = P` for the spectral projection `P` of the left marginal
onto `[b, ∞)`. Indeed `P = ρ g(ρ)` with `g t = t⁻¹` on `[b, ∞)`, and `M ρ = ρ`. -/
theorem mul_spectralProjectionGE_leftMarginal_of_leftApply_eq {M : Matrix m m ℂ}
    {ψ : EuclideanSpace ℂ (m × n)} (hM : leftApply M ψ = ψ) {b : ℝ} (hb : 0 < b) :
    M * spectralProjectionGE (leftMarginal ψ) b = spectralProjectionGE (leftMarginal ψ) b := by
  set C := schmidtCoeffMatrix (WithLp.ofLp ψ)
  have hMC : M * C = C := by
    have h := congrArg (fun v ↦ schmidtCoeffMatrix (WithLp.ofLp v)) hM
    simpa only [schmidtCoeffMatrix_ofLp_leftApply] using h
  have hsa : IsSelfAdjoint (leftMarginal ψ) := (posSemidef_leftMarginal ψ).isHermitian
  have hcont : ContinuousOn (fun t : ℝ ↦ if b ≤ t then t⁻¹ else 0)
      (spectrum ℝ (leftMarginal ψ)) := by
    rw [continuousOn_iff_continuous_domRestrict]; fun_prop
  have hfac : spectralProjectionGE (leftMarginal ψ) b =
      leftMarginal ψ * cfc (fun t : ℝ ↦ if b ≤ t then t⁻¹ else 0) (leftMarginal ψ) := by
    conv_rhs => lhs; rw [← cfc_id' ℝ (leftMarginal ψ) hsa]
    rw [← cfc_mul (fun t : ℝ ↦ t) _ _ (by fun_prop) hcont]
    unfold spectralProjectionGE
    congr 1
    funext t
    split_ifs with h
    · exact (mul_inv_cancel₀ (by linarith)).symm
    · simp
  rw [hfac, ← Matrix.mul_assoc]
  congr 1
  change M * (C * Cᴴ) = C * Cᴴ
  rw [← Matrix.mul_assoc, hMC]

omit [DecidableEq m] in
/-- `(A ⊗ 1)` is adjoint to `(Aᴴ ⊗ 1)`. -/
theorem inner_leftApply_left (A : Matrix m m ℂ) (x y : EuclideanSpace ℂ (m × n)) :
    inner ℂ (leftApply A x) y = inner ℂ x (leftApply Aᴴ y) := by
  rw [inner_eq_trace_schmidtCoeffMatrix, inner_eq_trace_schmidtCoeffMatrix,
    schmidtCoeffMatrix_ofLp_leftApply, schmidtCoeffMatrix_ofLp_leftApply, conjTranspose_mul,
    Matrix.mul_assoc]

omit [DecidableEq m] in
/-- `(1 ⊗ Q)` is adjoint to `(1 ⊗ Qᴴ)`. -/
theorem inner_rightApply_left {n' : Type*} [Fintype n'] (Q : Matrix n' n ℂ)
    (x : EuclideanSpace ℂ (m × n)) (y : EuclideanSpace ℂ (m × n')) :
    inner ℂ (rightApply Q x) y = inner ℂ x (rightApply Qᴴ y) := by
  rw [inner_eq_trace_schmidtCoeffMatrix, inner_eq_trace_schmidtCoeffMatrix,
    schmidtCoeffMatrix_ofLp_rightApply, schmidtCoeffMatrix_ofLp_rightApply, conjTranspose_mul,
    Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  congr 2

omit [DecidableEq m] in
/-- `‖(1 ⊗ N) y‖² ≤ (∑ |N k l|²) ‖y‖²`, by Cauchy–Schwarz in each entry. -/
theorem norm_rightApply_sq_le {n' : Type*} [Fintype n'] (N : Matrix n' n ℂ)
    (y : EuclideanSpace ℂ (m × n)) :
    ‖rightApply N y‖ ^ 2 ≤ (∑ k, ∑ l, ‖N k l‖ ^ 2) * ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  have hentry (i : m) (k : n') : ‖(rightApply N y) (i, k)‖ ^ 2 ≤
      (∑ l, ‖N k l‖ ^ 2) * ∑ l, ‖y (i, l)‖ ^ 2 := by
    change ‖∑ l, y (i, l) * N k l‖ ^ 2 ≤ _
    calc ‖∑ l, y (i, l) * N k l‖ ^ 2 ≤ (∑ l, ‖y (i, l)‖ * ‖N k l‖) ^ 2 := by
          gcongr
          exact (norm_sum_le _ _).trans (by simp)
      _ ≤ (∑ l, ‖y (i, l)‖ ^ 2) * ∑ l, ‖N k l‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = _ := mul_comm _ _
  calc ∑ i, ∑ k, ‖(rightApply N y) (i, k)‖ ^ 2
      ≤ ∑ i, ∑ k, (∑ l, ‖N k l‖ ^ 2) * ∑ l, ‖y (i, l)‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hentry i k
    _ = (∑ k, ∑ l, ‖N k l‖ ^ 2) * ∑ i, ∑ l, ‖y (i, l)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]

omit [Fintype n] [DecidableEq m] in
theorem leftApply_add (A B : Matrix m m ℂ) (x : EuclideanSpace ℂ (m × n)) :
    leftApply (A + B) x = leftApply A x + leftApply B x := by
  ext ⟨i, j⟩
  simp [leftApply, toEuclid, Matrix.add_mul]

omit [Fintype n] [DecidableEq m] in
theorem leftApply_sub (A B : Matrix m m ℂ) (x : EuclideanSpace ℂ (m × n)) :
    leftApply (A - B) x = leftApply A x - leftApply B x := by
  ext ⟨i, j⟩
  simp [leftApply, toEuclid, Matrix.sub_mul]

omit [Fintype n] [DecidableEq m] in
theorem leftApply_zero (x : EuclideanSpace ℂ (m × n)) : leftApply (0 : Matrix m m ℂ) x = 0 := by
  ext ⟨i, j⟩
  simp [leftApply, toEuclid]

omit [Fintype n] in
theorem leftApply_one (x : EuclideanSpace ℂ (m × n)) : leftApply (1 : Matrix m m ℂ) x = x := by
  ext ⟨i, j⟩
  simp [leftApply, toEuclid]

omit [DecidableEq m] in
/-- An orthogonal projection on the first factor does not increase the norm. -/
theorem norm_leftApply_le_of_isHermitian_idem {P : Matrix m m ℂ} (hPh : P.IsHermitian)
    (hPi : P * P = P) (x : EuclideanSpace ℂ (m × n)) : ‖leftApply P x‖ ≤ ‖x‖ := by
  have h : ‖leftApply P x‖ ^ 2 = RCLike.re (inner ℂ x (leftApply P x)) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_leftApply_left, hPh.eq, leftApply_leftApply,
      hPi]
  have h2 : RCLike.re (inner ℂ x (leftApply P x)) ≤ ‖x‖ * ‖leftApply P x‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  rcases eq_or_lt_of_le (norm_nonneg (leftApply P x)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · nlinarith only [h, h2, hpos]

/-- An orthogonal projection on the first factor splits the squared norm. -/
theorem norm_leftApply_sq_add_norm_leftApply_one_sub_sq {P : Matrix m m ℂ}
    (hPh : P.IsHermitian) (hPi : P * P = P) (x : EuclideanSpace ℂ (m × n)) :
    ‖leftApply P x‖ ^ 2 + ‖leftApply (1 - P) x‖ ^ 2 = ‖x‖ ^ 2 := by
  have horth : inner ℂ (leftApply P x) (leftApply (1 - P) x) = 0 := by
    rw [inner_leftApply_left, hPh.eq, leftApply_leftApply, Matrix.mul_sub, Matrix.mul_one, hPi,
      sub_self, leftApply_zero, inner_zero_right]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [← leftApply_add, add_sub_cancel, leftApply_one] at h
  simpa only [sq] using h.symm

end Matrix

namespace Entropy

/-- **Loss of overlap under a projection.** Let `w` be the projection of `t` onto a subspace,
let `a = ‖w‖`, and let an orthogonal projection `Q` split `w` into parts of norms `X` and `r`.
If the removed parts of `w` and `t` pair to `β ≤ r q` and `β ≤ ε a q`, with `q` the norm of the
removed part of `t`, and the kept part of `w` pairs with `t` to at most `X μ`, then
`a² ≤ μ² + ε (μ² + q²)`. The fraction `s` of `w` that has to be removed for the loss `β` is at
most `ε`, and with `c = √(1 - s²)` one gets `a ≤ c μ + s q`. By Cauchy–Schwarz the excess
`(c μ + s q)² - μ² = s (2 c μ q + s (q² - μ²))` is at most `s (μ² + q²)`. -/
private theorem sq_le_sq_add_mul_of_split {a X r μ q ε β : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hμ : 0 ≤ μ) (hε : 0 ≤ ε) (hsplit : X ^ 2 + r ^ 2 = a ^ 2)
    (h : a ^ 2 ≤ X * μ + β) (hβr : β ≤ r * q) (hβε : β ≤ ε * a * q) :
    a ^ 2 ≤ μ ^ 2 + ε * (μ ^ 2 + q ^ 2) := by
  rcases ha.eq_or_lt with rfl | ha
  · nlinarith [sq_nonneg μ, mul_nonneg hε (add_nonneg (sq_nonneg μ) (sq_nonneg q))]
  -- `s ≤ ε` is the smallest fraction removed that is compatible with the two bounds
  set s := min (r / a) ε
  have hs0 : 0 ≤ s := le_min (by positivity) hε
  have hsr : s * a ≤ r := (le_div_iff₀ ha).mp (min_le_left _ _)
  have hβs : β ≤ s * a * q := by
    rcases min_choice (r / a) ε with hs | hs
    · rw [show s = r / a from hs, div_mul_cancel₀ _ ha.ne']; exact hβr
    · rw [show s = ε from hs]; exact hβε
  have hs1 : s ^ 2 ≤ 1 := by
    have : (s * a) ^ 2 ≤ a ^ 2 := by nlinarith [mul_nonneg hs0 ha.le]
    nlinarith [sq_pos_of_pos ha]
  have hc := Real.sq_sqrt (sub_nonneg.mpr hs1)
  set c := √(1 - s ^ 2)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hXc : X ≤ c * a := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [mul_nonneg hs0 ha.le]
  have hac : a ≤ c * μ + s * q := by
    refine le_of_mul_le_mul_left ?_ ha
    nlinarith [mul_le_mul_of_nonneg_right hXc hμ]
  -- Cauchy–Schwarz for `(c, s)` and `(2μq, q² - μ²)`
  have hcs : 2 * c * (μ * q) + s * (q ^ 2 - μ ^ 2) ≤ μ ^ 2 + q ^ 2 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [sq_nonneg (c * (q ^ 2 - μ ^ 2) - s * (2 * (μ * q)))]
  have hsε : s ≤ ε := min_le_right _ _
  calc a ^ 2 ≤ (c * μ + s * q) ^ 2 := pow_le_pow_left₀ ha.le hac 2
    _ = μ ^ 2 + s * (2 * c * (μ * q) + s * (q ^ 2 - μ ^ 2)) := by linear_combination μ ^ 2 * hc
    _ ≤ μ ^ 2 + s * (μ ^ 2 + q ^ 2) := by gcongr
    _ ≤ _ := by gcongr

variable {V : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ} {s : ℕ}

/-- The vector `ψ = ∑_i u_i ⊗ |i⟩` of `ℂ^σ ⊗ ℂ^s` stacking a family of vectors
(arXiv:1602.08828v2, `local_alg_arxiv_v2.tex`, Definition `def:trimming`, line 647). -/
def stackVector (u : Fin s → EuclideanSpace ℂ (∀ v, Fin (n v))) :
    EuclideanSpace ℂ ((∀ v, Fin (n v)) × Fin s) :=
  WithLp.toLp 2 fun p ↦ u p.2 p.1

/-- The product `(P^1 ⊗ 1) ⋯ (P^j ⊗ 1)` of the first `j` trimming projections
(arXiv:1602.08828v2, `local_alg_arxiv_v2.tex`, Definition `def:trimming`, lines 647–655). The
projection added at the cut `D j` is the spectral projection onto `[ξ², ∞)` of the left marginal,
across that cut, of the partially trimmed stacked vector: the projection onto its left Schmidt
vectors with Schmidt coefficient at least `ξ`. -/
noncomputable def trimProj (D : ℕ → Finset V) (ξ : ℝ)
    (u : Fin s → EuclideanSpace ℂ (∀ v, Fin (n v))) :
    ℕ → Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ
  | 0 => 1
  | j + 1 => trimProj D ξ u j * ManyBody.place (D j) (spectralProjectionGE
      (leftMarginal (cutEnvVector (D j) (leftApply (trimProj D ξ u j) (stackVector u)))) (ξ ^ 2))

/-- The projection `P^{j+1}` of the cut `D j`: the spectral projection onto `[ξ², ∞)` of the left
marginal of the partially trimmed stacked vector. -/
noncomputable def trimStep (D : ℕ → Finset V) (ξ : ℝ)
    (u : Fin s → EuclideanSpace ℂ (∀ v, Fin (n v))) (j : ℕ) :
    Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (D j))
        (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (D j)) ℂ :=
  spectralProjectionGE
    (leftMarginal (cutEnvVector (D j) (leftApply (trimProj D ξ u j) (stackVector u)))) (ξ ^ 2)

theorem trimProj_zero (D : ℕ → Finset V) (ξ : ℝ) (u : Fin s → EuclideanSpace ℂ (∀ v, Fin (n v))) :
    trimProj D ξ u 0 = 1 :=
  rfl

theorem trimProj_succ (D : ℕ → Finset V) (ξ : ℝ) (u : Fin s → EuclideanSpace ℂ (∀ v, Fin (n v)))
    (j : ℕ) : trimProj D ξ u (j + 1) = trimProj D ξ u j * ManyBody.place (D j) (trimStep D ξ u j) :=
  rfl

/-- The `ξ`-trimmed subspace `Trim_ξ(S)` after `m` cuts: the span of the trimmed basis vectors
(arXiv:1602.08828v2, `local_alg_arxiv_v2.tex`, Definition `def:trimming`,
eq. `def-viable-trim`, line 654). -/
noncomputable def trimSubspace (D : ℕ → Finset V) (ξ : ℝ)
    (u : Fin s → EuclideanSpace ℂ (∀ v, Fin (n v))) (m : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v))) :=
  Submodule.span ℂ (Set.range fun i ↦ toEuclideanLin (trimProj D ξ u m) (u i))

theorem trimStep_isStarProjection (D : ℕ → Finset V) (ξ : ℝ)
    (u : Fin s → EuclideanSpace ℂ (∀ v, Fin (n v))) (j : ℕ) :
    IsStarProjection (trimStep D ξ u j) :=
  (posSemidef_leftMarginal _).isHermitian.isStarProjection_spectralProjectionGE _

variable {D : ℕ → Finset V} {ξ : ℝ} {u : Fin s → EuclideanSpace ℂ (∀ v, Fin (n v))}

/-- The lift of an orthogonal projection is an orthogonal projection. -/
theorem localLift_isHermitian_of_isStarProjection {E : Finset V}
    {P : Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) E)
        (ManyBody.RegionConfig (fun v ↦ Fin (n v)) E) ℂ} (hP : IsStarProjection P) :
    (ManyBody.place E P).IsHermitian :=
  hP.isSelfAdjoint.isHermitian.apply_of_map_conjTranspose ManyBody.place_conjTranspose

theorem localLift_mul_self_of_isStarProjection {E : Finset V}
    {P : Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) E)
        (ManyBody.RegionConfig (fun v ↦ Fin (n v)) E) ℂ} (hP : IsStarProjection P) :
    ManyBody.place E P * ManyBody.place E P = ManyBody.place E P := by
  rw [← ManyBody.place_mul, hP.isIdempotentElem.eq]

/-- **Nesting of the trimming projections.** `trimProj` is an orthogonal projection supported
in `D j`, and the next factor lies in its range, so `trimProj (j + 1)` is the lift of the
projection `trimStep j`. -/
theorem trimProj_props (hD : Monotone D) (hξ : 0 < ξ) (σ₀ : (∀ v, Fin (n v))) (j : ℕ) :
    (trimProj D ξ u j).IsHermitian ∧ trimProj D ξ u j * trimProj D ξ u j = trimProj D ξ u j ∧
      ManyBody.IsSupportedOn (trimProj D ξ u j) (D j) ∧
      trimProj D ξ u (j + 1) = ManyBody.place (D j) (trimStep D ξ u j) := by
  have key : ∀ j, (trimProj D ξ u j).IsHermitian ∧
      trimProj D ξ u j * trimProj D ξ u j = trimProj D ξ u j ∧
      ManyBody.IsSupportedOn (trimProj D ξ u j) (D j) := by
    intro j
    induction j with
    | zero =>
      refine ⟨isHermitian_one, Matrix.mul_one _, ?_⟩
      rw [trimProj_zero, ← ManyBody.place_one (D := D 0)]
      exact ManyBody.place_mem_supportedOperators _
    | succ j ih =>
      obtain ⟨hh, hi, hs⟩ := ih
      have heq := trimProj_succ_eq_aux hD hξ σ₀ j hh hi hs
      rw [heq]
      exact ⟨localLift_isHermitian_of_isStarProjection (trimStep_isStarProjection D ξ u j),
        localLift_mul_self_of_isStarProjection (trimStep_isStarProjection D ξ u j),
        (ManyBody.place_mem_supportedOperators _).mono (hD (Nat.le_succ j))⟩
  obtain ⟨hh, hi, hs⟩ := key j
  exact ⟨hh, hi, hs, trimProj_succ_eq_aux hD hξ σ₀ j hh hi hs⟩
where
  /-- The inductive step of the nesting. -/
  trimProj_succ_eq_aux (hD : Monotone D) (hξ : 0 < ξ) (σ₀ : (∀ v, Fin (n v))) (j : ℕ)
      (hh : (trimProj D ξ u j).IsHermitian)
      (hi : trimProj D ξ u j * trimProj D ξ u j = trimProj D ξ u j)
      (hs : ManyBody.IsSupportedOn (trimProj D ξ u j) (D j)) :
      trimProj D ξ u (j + 1) = ManyBody.place (D j) (trimStep D ξ u j) := by
    obtain ⟨K, hK⟩ := ManyBody.exists_eq_place_of_mem_supportedOperators hs
    set ψj := leftApply (trimProj D ξ u j) (stackVector u)
    have hfix : leftApply K (cutEnvVector (D j) ψj) = cutEnvVector (D j) ψj := by
      rw [← cutEnvVector_leftApply_of_cutOperator_eq_kronecker_one (D j)
        (X := trimProj D ξ u j) (by rw [hK]; exact ManyBody.cutOperator_place K),
            leftApply_leftApply,
        hi]
    have hKP : K * trimStep D ξ u j = trimStep D ξ u j :=
      mul_spectralProjectionGE_leftMarginal_of_leftApply_eq hfix (by positivity)
    rw [trimProj_succ, hK, ← ManyBody.place_mul, hKP]

/-- **The trimming projections decrease.** For `k ≤ j`, `trimProj k * trimProj j = trimProj j`
and `trimProj j * trimProj k = trimProj j`. -/
theorem trimProj_mul_trimProj_of_le (hD : Monotone D) (hξ : 0 < ξ) (σ₀ : (∀ v, Fin (n v)))
    {k j : ℕ} (hkj : k ≤ j) :
    trimProj D ξ u k * trimProj D ξ u j = trimProj D ξ u j ∧
      trimProj D ξ u j * trimProj D ξ u k = trimProj D ξ u j := by
  induction j, hkj using Nat.le_induction with
  | base =>
    have := (trimProj_props (u := u) hD hξ σ₀ k).2.1
    exact ⟨this, this⟩
  | succ j hkj ih =>
    obtain ⟨hh, hi, -, hsucc⟩ := trimProj_props (u := u) hD hξ σ₀ j
    obtain ⟨hh', -, -, -⟩ := trimProj_props (u := u) hD hξ σ₀ (j + 1)
    -- `trimProj j * trimProj (j + 1) = trimProj (j + 1)`
    have h1 : trimProj D ξ u j * trimProj D ξ u (j + 1) = trimProj D ξ u (j + 1) := by
      rw [trimProj_succ, ← Matrix.mul_assoc, hi]
    have h2 : trimProj D ξ u (j + 1) * trimProj D ξ u j = trimProj D ξ u (j + 1) := by
      have := congrArg conjTranspose h1
      rwa [conjTranspose_mul, hh.eq, hh'.eq] at this
    constructor
    · rw [← h1, ← Matrix.mul_assoc, ih.1]
    · rw [← h2, Matrix.mul_assoc, ih.2]

/-- The difference of consecutive trimming projections. -/
noncomputable def trimDiff (D : ℕ → Finset V) (ξ : ℝ)
    (u : Fin s → EuclideanSpace ℂ (∀ v, Fin (n v))) (j : ℕ) :
    Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ :=
  trimProj D ξ u j - trimProj D ξ u (j + 1)

theorem trimDiff_isHermitian (hD : Monotone D) (hξ : 0 < ξ) (σ₀ : (∀ v, Fin (n v))) (j : ℕ) :
    (trimDiff D ξ u j).IsHermitian :=
  (trimProj_props hD hξ σ₀ j).1.sub (trimProj_props hD hξ σ₀ (j + 1)).1

theorem trimDiff_mul_self (hD : Monotone D) (hξ : 0 < ξ) (σ₀ : (∀ v, Fin (n v))) (j : ℕ) :
    trimDiff D ξ u j * trimDiff D ξ u j = trimDiff D ξ u j := by
  obtain ⟨h1, h2⟩ := trimProj_mul_trimProj_of_le (u := u) hD hξ σ₀ (Nat.le_succ j)
  have hi := (trimProj_props (u := u) hD hξ σ₀ j).2.1
  have hi' := (trimProj_props (u := u) hD hξ σ₀ (j + 1)).2.1
  simp only [trimDiff, Matrix.sub_mul, Matrix.mul_sub, hi, hi', h1, h2]
  abel

/-- `(1 - trimProj j) * trimDiff j = 0`. -/
theorem one_sub_trimProj_mul_trimDiff (hD : Monotone D) (hξ : 0 < ξ) (σ₀ : (∀ v, Fin (n v)))
    (j : ℕ) : (1 - trimProj D ξ u j) * trimDiff D ξ u j = 0 := by
  obtain ⟨h1, -⟩ := trimProj_mul_trimProj_of_le (u := u) hD hξ σ₀ (Nat.le_succ j)
  have hi := (trimProj_props (u := u) hD hξ σ₀ j).2.1
  simp only [trimDiff, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, hi, h1]
  abel

/-- `trimDiff j = lift (1 - P^{j+1}) * trimProj j`: the part removed at the cut `D j`. -/
theorem trimDiff_eq (hD : Monotone D) (hξ : 0 < ξ) (σ₀ : (∀ v, Fin (n v))) (j : ℕ) :
    trimDiff D ξ u j = ManyBody.place (D j) (1 - trimStep D ξ u j) * trimProj D ξ u j := by
  obtain ⟨-, h2⟩ := trimProj_mul_trimProj_of_le (u := u) hD hξ σ₀ (Nat.le_succ j)
  rw [localLift_sub_one_mul, ← (trimProj_props (u := u) hD hξ σ₀ j).2.2.2, h2, trimDiff]
where
  localLift_sub_one_mul :
      ManyBody.place (D j) (1 - trimStep D ξ u j) * trimProj D ξ u j =
        trimProj D ξ u j - ManyBody.place (D j) (trimStep D ξ u j) * trimProj D ξ u j := by
    rw
        [show
        (1 : Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (D j))
        (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (D j)) ℂ) - trimStep D ξ u j =
        1 + (-1 : ℂ) • trimStep D ξ u j by rw [neg_one_smul, sub_eq_add_neg],
      ManyBody.place_add, ManyBody.place_one, ManyBody.place_smul, Matrix.add_mul, Matrix.one_mul,
      Matrix.smul_mul, neg_one_smul, sub_eq_add_neg]

variable {β : Type*} [Fintype β] [DecidableEq β]

omit [DecidableEq β] in
/-- The pieces of `t` removed at the successive cuts are orthogonal and add up to the part of `t`
removed by all of them: `∑_{j < m} ‖(trimDiff j ⊗ 1) t‖² = ‖((1 - trimProj m) ⊗ 1) t‖²`. -/
theorem sum_norm_leftApply_trimDiff_sq (hD : Monotone D) (hξ : 0 < ξ) (σ₀ : (∀ v, Fin (n v)))
    (m : ℕ) (t : EuclideanSpace ℂ ((∀ v, Fin (n v)) × β)) :
    ∑ j ∈ Finset.range m, ‖leftApply (trimDiff D ξ u j) t‖ ^ 2 =
      ‖leftApply (1 - trimProj D ξ u m) t‖ ^ 2 := by
  symm
  induction m with
  | zero => simp [trimProj_zero, leftApply_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hsplit : leftApply (1 - trimProj D ξ u (m + 1)) t =
        leftApply (1 - trimProj D ξ u m) t + leftApply (trimDiff D ξ u m) t := by
      rw [← leftApply_add, trimDiff]
      congr 1
      abel
    have horth : inner ℂ (leftApply (1 - trimProj D ξ u m) t)
        (leftApply (trimDiff D ξ u m) t) = 0 := by
      have hh := (trimProj_props (u := u) hD hξ σ₀ m).1
      rw [inner_leftApply_left, conjTranspose_sub, conjTranspose_one, hh.eq,
        leftApply_leftApply, one_sub_trimProj_mul_trimDiff hD hξ σ₀ m]
      rw [leftApply_zero, inner_zero_right]
    rw [hsplit]
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [sq, this, sq, sq]

omit [DecidableEq β] in
/-- The removed pieces of `t` at the successive cuts are together no longer than `t`:
`∑_{j < m} ‖(trimDiff j ⊗ 1) t‖² ≤ ‖t‖²`. -/
theorem sum_norm_leftApply_trimDiff_sq_le (hD : Monotone D) (hξ : 0 < ξ) (σ₀ : (∀ v, Fin (n v)))
    (m : ℕ) (t : EuclideanSpace ℂ ((∀ v, Fin (n v)) × β)) :
    ∑ j ∈ Finset.range m, ‖leftApply (trimDiff D ξ u j) t‖ ^ 2 ≤ ‖t‖ ^ 2 := by
  obtain ⟨hh, hi, -⟩ := trimProj_props (u := u) hD hξ σ₀ m
  rw [sum_norm_leftApply_trimDiff_sq hD hξ σ₀,
    ← norm_leftApply_sq_add_norm_leftApply_one_sub_sq hh hi t]
  exact le_add_of_nonneg_left (sq_nonneg _)

omit [DecidableEq β] in
/-- A vector of `S ⊗ ℂ^β` in the stacked form: with an orthonormal basis `u_i` of `S`,
`w = ∑_i u_i ⊗ c_i` where `c_i b = ⟪u_i, w (·, b)⟫`, that is `w = (1 ⊗ C) ψ`. -/
theorem eq_rightApply_stackVector {S : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v)))}
    (bS : OrthonormalBasis (Fin s) ℂ S) {w : EuclideanSpace ℂ ((∀ v, Fin (n v)) × β)}
    (hw : w ∈ Submodule.prodExt S β) :
    w = rightApply (Matrix.of fun b i ↦ inner ℂ (bS i : EuclideanSpace ℂ (∀ v, Fin (n v)))
        (WithLp.toLp 2 fun a ↦ w (a, b))) (stackVector fun i ↦ (bS i : _)) := by
  ext ⟨a, b⟩
  have hrep := bS.sum_repr' ⟨_, hw b⟩
  have h := congrArg (fun x : S ↦ (x : EuclideanSpace ℂ (∀ v, Fin (n v))) a) hrep
  simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_inner] at h
  change w (a, b) = ∑ i, (stackVector fun i ↦ (bS i : _)) (a, i) * _
  simp only [stackVector, Matrix.of_apply, transpose_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

omit [DecidableEq β] in
/-- The squared Frobenius norm of the coefficients `⟪u_i, w (·, b)⟫` of a vector of `S ⊗ ℂ^β` is
`‖w‖²`. -/
theorem sum_norm_inner_sq_eq {S : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v)))}
    (bS : OrthonormalBasis (Fin s) ℂ S) {w : EuclideanSpace ℂ ((∀ v, Fin (n v)) × β)}
    (hw : w ∈ Submodule.prodExt S β) :
    ∑ b, ∑ i, ‖inner ℂ (bS i : EuclideanSpace ℂ (∀ v, Fin (n v)))
      (WithLp.toLp 2 fun a ↦ w (a, b))‖ ^ 2 = ‖w‖ ^ 2 := by
  calc ∑ b, ∑ i, ‖inner ℂ (bS i : EuclideanSpace ℂ (∀ v, Fin (n v)))
        (WithLp.toLp 2 fun a ↦ w (a, b))‖ ^ 2
      = ∑ b, ‖(WithLp.toLp 2 fun a ↦ w (a, b) : EuclideanSpace ℂ (∀ v, Fin (n v)))‖ ^ 2 := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have h := bS.sum_sq_norm_inner_right (⟨_, hw b⟩ : S)
        rw [show ‖(⟨_, hw b⟩ : S)‖ = ‖(WithLp.toLp 2 fun a ↦ w (a, b) :
          EuclideanSpace ℂ (∀ v, Fin (n v)))‖ from rfl] at h
        simpa only [Submodule.coe_inner] using h
    _ = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq w, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq]

omit [DecidableEq β] in
/-- **The part removed at one cut** (arXiv:1602.08828v2, `local_alg_arxiv_v2.tex`, proof of Lemma
`lem:trimming`, lines 666–680). Let `w ∈ S ⊗ ℂ^β` and let `t` have Schmidt rank at most `b` across
the cut `D j`. The part `(trimDiff j ⊗ 1) w` of `w` removed at that cut pairs with `t` to at most
`ξ √b ‖w‖ ‖(trimDiff j ⊗ 1) t‖`. -/
theorem norm_inner_leftApply_trimDiff_le (hD : Monotone D) (hξ : 0 < ξ) (σ₀ : (∀ v, Fin (n v)))
    {S : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v)))} (bS : OrthonormalBasis (Fin s) ℂ S)
    {w t : EuclideanSpace ℂ ((∀ v, Fin (n v)) × β)} (hw : w ∈ Submodule.prodExt S β) {b : ℕ}
    (j : ℕ) (ht : Matrix.schmidtRank (WithLp.ofLp (cutEnvVector (D j) t)) ≤ b) :
    ‖inner ℂ (leftApply (trimDiff D ξ (fun i ↦ (bS i : _)) j) w) t‖ ≤
      ξ * √b * ‖w‖ * ‖leftApply (trimDiff D ξ (fun i ↦ (bS i : _)) j) t‖ := by
  set u : Fin s → EuclideanSpace ℂ (∀ v, Fin (n v)) := fun i ↦ (bS i : _) with hu
  set Δ := trimDiff D ξ u j
  set C : Matrix β (Fin s) ℂ := Matrix.of fun b i ↦
    inner ℂ (bS i : EuclideanSpace ℂ (∀ v, Fin (n v))) (WithLp.toLp 2 fun a ↦ w (a, b))
  have hΔh : Δ.IsHermitian := trimDiff_isHermitian (u := u) hD hξ σ₀ j
  have hΔi : Δ * Δ = Δ := trimDiff_mul_self (u := u) hD hξ σ₀ j
  have hΔe : Δ = ManyBody.place (D j) (1 - trimStep D ξ u j) * trimProj D ξ u j :=
    trimDiff_eq hD hξ σ₀ j
  have hwC : w = rightApply C (stackVector u) := eq_rightApply_stackVector bS hw
  -- move `Δ` onto `t`, and `C` onto the other side
  have h1 : inner ℂ (leftApply Δ w) t =
      inner ℂ (leftApply Δ (stackVector u)) (rightApply Cᴴ (leftApply Δ t)) := by
    rw [← hΔi, ← leftApply_leftApply, inner_leftApply_left, hΔh.eq, hΔi, hwC,
      leftApply_rightApply, inner_rightApply_left]
  -- the part removed from the stacked vector is the discarded part at the cut
  obtain ⟨K, hK⟩ := ManyBody.exists_eq_place_of_mem_supportedOperators
      ((trimProj_props (u := u) hD hξ σ₀ j).2.2.1)
  have hΔeq : Δ = ManyBody.place (D j) ((1 - trimStep D ξ u j) * K) := by
    rw [ManyBody.place_mul, ← hK]
    exact hΔe
  have h2 : cutEnvVector (D j) (leftApply Δ (stackVector u)) =
      leftApply (1 - trimStep D ξ u j)
        (cutEnvVector (D j) (leftApply (trimProj D ξ u j) (stackVector u))) := by
    rw [hΔe, ← leftApply_leftApply, cutEnvVector_leftApply_localLift]
  -- the rank of the paired vector
  have hrank : Matrix.schmidtRank (WithLp.ofLp (cutEnvVector (D j)
      (rightApply Cᴴ (leftApply Δ t)))) ≤ b := by
    refine (schmidtRank_cutEnvVector_rightApply_le (D j) Cᴴ _).trans ?_
    rw [hΔeq, cutEnvVector_leftApply_localLift]
    exact (schmidtRank_leftApply_le _ _).trans ht
  -- the norm of the paired vector
  have hnorm : ‖rightApply Cᴴ (leftApply Δ t)‖ ≤ ‖w‖ * ‖leftApply Δ t‖ := by
    have h := norm_rightApply_sq_le Cᴴ (leftApply Δ t)
    have hF : ∑ k, ∑ l, ‖Cᴴ k l‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [← sum_norm_inner_sq_eq bS hw, Finset.sum_comm]
      simp only [C, conjTranspose_apply, of_apply, norm_star]
    rw [hF, ← mul_pow] at h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h
  rw [h1, ← (cutEnvVector (D j)).inner_map_map, h2]
  calc ‖inner ℂ (leftApply (1 - trimStep D ξ u j) _) _‖
      ≤ √(ξ ^ 2 * b) * ‖cutEnvVector (D j) (rightApply Cᴴ (leftApply Δ t))‖ :=
        norm_inner_leftApply_one_sub_spectralProjectionGE_le _ (sq_nonneg ξ) hrank
    _ = ξ * √b * ‖rightApply Cᴴ (leftApply Δ t)‖ := by
        rw [LinearIsometryEquiv.norm_map, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hξ.le]
    _ ≤ ξ * √b * (‖w‖ * ‖leftApply Δ t‖) := by gcongr
    _ = _ := by ring

omit [DecidableEq β] in
/-- The trimmed vector lies in the trimmed extension: `(trimProj m ⊗ 1) w ∈ Trim_ξ(S) ⊗ ℂ^β`
for `w ∈ S ⊗ ℂ^β`. -/
theorem leftApply_trimProj_mem_prodExt {S : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v)))}
    (bS : OrthonormalBasis (Fin s) ℂ S) {w : EuclideanSpace ℂ ((∀ v, Fin (n v)) × β)}
    (hw : w ∈ Submodule.prodExt S β) (m : ℕ) :
    leftApply (trimProj D ξ (fun i ↦ (bS i : _)) m) w ∈
      Submodule.prodExt (trimSubspace D ξ (fun i ↦ (bS i : _)) m) β := by
  intro b
  have hrep := bS.sum_repr' ⟨_, hw b⟩
  have hslice : (WithLp.toLp 2 fun a ↦
      leftApply (trimProj D ξ (fun i ↦ (bS i : _)) m) w (a, b) : EuclideanSpace ℂ _) =
      toEuclideanLin (trimProj D ξ (fun i ↦ (bS i : _)) m)
        (WithLp.toLp 2 fun a ↦ w (a, b)) := by
    ext a
    simp [leftApply, toEuclid, Matrix.mul_apply, mulVec, dotProduct]
  rw [hslice]
  have hcoe := congrArg (fun x : S ↦ (x : EuclideanSpace ℂ (∀ v, Fin (n v)))) hrep
  simp only [Submodule.coe_sum, Submodule.coe_smul] at hcoe
  rw [← hcoe, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

omit [DecidableEq β] in
/-- **Lemma `lem:trimming`, viability, with a sharper constant** (arXiv:1602.08828v2,
`local_alg_arxiv_v2.tex`, lines 660–697). Let `S ⊆ ℂ^σ` have the orthonormal
basis `u = bS`, let `S ⊗ ℂ^β` be `δ`-close to `T ⊆ ℂ^{σ × β}`, and let every vector of `T` have
Schmidt rank at most `b` across each of the cuts `D 0, …, D (m - 1)`. Then for `ξ > 0` the
trimmed subspace `Trim_ξ(S)` after the `m` cuts satisfies: `Trim_ξ(S) ⊗ ℂ^β` is
`(δ + ξ √(m b))`-close to `T`. -/
theorem isCloseTo_prodExt_trimSubspace (hD : Monotone D) (hξ : 0 < ξ)
    {S : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v)))} (bS : OrthonormalBasis (Fin s) ℂ S)
    {T : Submodule ℂ (EuclideanSpace ℂ ((∀ v, Fin (n v)) × β))} {δ : ℝ}
    (hT : Submodule.IsCloseTo δ (Submodule.prodExt S β) T) {m b : ℕ}
    (hb : ∀ t ∈ T, ∀ j < m, Matrix.schmidtRank (WithLp.ofLp (cutEnvVector (D j) t)) ≤ b) :
    Submodule.IsCloseTo (δ + ξ * √(m * b)) (Submodule.prodExt
      (trimSubspace D ξ (fun i ↦ (bS i : _)) m) β) T := by
  rw [Submodule.isCloseTo_iff] at hT ⊢
  intro t ht
  rcases isEmpty_or_nonempty (∀ v, Fin (n v)) with hσ | ⟨⟨σ₀⟩⟩
  · have : t = 0 := by ext ⟨a, _⟩; exact isEmptyElim a
    simp [this]
  set u : Fin s → EuclideanSpace ℂ (∀ v, Fin (n v)) := fun i ↦ (bS i : _)
  set ε := ξ * √(m * b) with hε
  set K := Submodule.prodExt S β
  set w := K.starProjection t with hwdef
  have hwK : w ∈ K := K.starProjection_apply_mem t
  have hwt : RCLike.re (inner ℂ w t) = ‖w‖ ^ 2 := by
    have e : inner ℂ w t = inner ℂ (K.starProjection w) t := by
      rw [K.starProjection_eq_self_iff.mpr hwK]
    rw [e, K.inner_starProjection_left_eq_right, ← hwdef, inner_self_eq_norm_sq]
  -- `Q` keeps the part `x` of `w` and removes the part `y`
  set Q := trimProj D ξ u m
  obtain ⟨hQ, hQi, -⟩ : Q.IsHermitian ∧ Q * Q = Q ∧ _ := trimProj_props (u := u) hD hξ σ₀ m
  have hQ' : (1 - Q).IsHermitian := isHermitian_one.sub hQ
  have hQi' : (1 - Q) * (1 - Q) = 1 - Q := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hQi]; abel
  have hpair : ∀ {P : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ}, P.IsHermitian → P * P = P →
      ‖inner ℂ (leftApply P w) t‖ ≤ ‖leftApply P w‖ * ‖leftApply P t‖ := fun {P} hP hPi ↦ by
    rw [← hPi, ← leftApply_leftApply, inner_leftApply_left, hP.eq, leftApply_leftApply, hPi]
    exact norm_inner_le_norm _ _
  -- the removed parts of `w` and `t` pair to at most `ε ‖w‖ ‖(1 - Q) t‖`
  have htel : leftApply (1 - Q) w = ∑ j ∈ Finset.range m, leftApply (trimDiff D ξ u j) w := by
    have : ∀ m, leftApply (1 - trimProj D ξ u m) w =
        ∑ j ∈ Finset.range m, leftApply (trimDiff D ξ u j) w := by
      intro m
      induction m with
      | zero => simp [trimProj_zero, leftApply_zero]
      | succ m ih => rw [Finset.sum_range_succ, ← ih, trimDiff, ← leftApply_add,
          sub_add_sub_cancel]
    exact this m
  have hremoved : ‖inner ℂ (leftApply (1 - Q) w) t‖ ≤ ε * ‖w‖ * ‖leftApply (1 - Q) t‖ := by
    rw [htel, sum_inner]
    calc ‖∑ j ∈ Finset.range m, inner ℂ (leftApply (trimDiff D ξ u j) w) t‖
        ≤ ∑ j ∈ Finset.range m, ξ * √b * ‖w‖ * ‖leftApply (trimDiff D ξ u j) t‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦
            norm_inner_leftApply_trimDiff_le hD hξ σ₀ bS hwK j
              (hb t ht j (Finset.mem_range.mp hj)))
      _ = ξ * √b * ‖w‖ * ∑ j ∈ Finset.range m, ‖leftApply (trimDiff D ξ u j) t‖ := by
          rw [Finset.mul_sum]
      _ ≤ ξ * √b * ‖w‖ * (√m * ‖leftApply (1 - Q) t‖) := by
          gcongr
          -- Cauchy–Schwarz and orthogonality of the removed pieces
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m) (fun _ ↦ (1 : ℝ))
            (fun j ↦ ‖leftApply (trimDiff D ξ u j) t‖)
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_one, sum_norm_leftApply_trimDiff_sq hD hξ σ₀] at hcs
          refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            (by positivity) two_ne_zero).mp ?_
          rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      _ = ε * ‖w‖ * ‖leftApply (1 - Q) t‖ := by
          rw [hε, Real.sqrt_mul (Nat.cast_nonneg _)]
          ring
  -- the kept part of `w` lies in the trimmed extension
  set K' := Submodule.prodExt (trimSubspace D ξ u m) β
  have hxmem : leftApply Q w ∈ K' := leftApply_trimProj_mem_prodExt bS hwK m
  have hkept : ‖inner ℂ (leftApply Q w) t‖ ≤ ‖leftApply Q w‖ * ‖K'.starProjection t‖ := by
    rw [← K'.starProjection_eq_self_iff.mpr hxmem, K'.inner_starProjection_left_eq_right,
      K'.starProjection_eq_self_iff.mpr hxmem]
    exact norm_inner_le_norm _ _
  have hsplit : ‖w‖ ^ 2 = RCLike.re (inner ℂ (leftApply Q w) t) +
      RCLike.re (inner ℂ (leftApply (1 - Q) w) t) := by
    rw [← hwt, ← map_add, ← inner_add_left, ← leftApply_add, add_sub_cancel, leftApply_one]
  have hre := fun z : ℂ ↦ RCLike.re_le_norm (K := ℂ) z
  set μ := min ‖leftApply Q t‖ ‖K'.starProjection t‖
  have hloss := sq_le_sq_add_mul_of_split (norm_nonneg w) (norm_nonneg (leftApply (1 - Q) w))
    (le_min (norm_nonneg _) (norm_nonneg _) : 0 ≤ μ) (by positivity : 0 ≤ ε)
    (norm_leftApply_sq_add_norm_leftApply_one_sub_sq hQ hQi w)
    (hsplit.le.trans (add_le_add_left ((hre _).trans (by
      rw [mul_min_of_nonneg _ _ (norm_nonneg _)]
      exact le_min (hpair hQ hQi) hkept)) _))
    ((hre _).trans (hpair hQ' hQi')) ((hre _).trans hremoved)
  have hμQ : μ ^ 2 + ‖leftApply (1 - Q) t‖ ^ 2 ≤ ‖t‖ ^ 2 := by
    rw [← norm_leftApply_sq_add_norm_leftApply_one_sub_sq hQ hQi t]
    gcongr
    exact min_le_left _ _
  have hμK : μ ^ 2 ≤ ‖K'.starProjection t‖ ^ 2 := by
    gcongr
    exact min_le_right _ _
  have hε0 : 0 ≤ ε := by positivity
  linarith [hT t ht, mul_le_mul_of_nonneg_left hμQ hε0]

omit [DecidableEq β] in
/-- **Lemma `lem:trimming`, viability, as printed** (arXiv:1602.08828v2,
`local_alg_arxiv_v2.tex`, lines 660–661): the trimmed subspace is
`(δ + √(ℓ b s) ξ)`-viable, where the `ℓ - 1 = m` cuts are those of a chain of `ℓ` factors and
`s = dim S`. -/
theorem isCloseTo_prodExt_trimSubspace_printed (hD : Monotone D) (hξ : 0 < ξ)
    {S : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v)))} (bS : OrthonormalBasis (Fin s) ℂ S)
    {T : Submodule ℂ (EuclideanSpace ℂ ((∀ v, Fin (n v)) × β))} {δ : ℝ}
    (hT : Submodule.IsCloseTo δ (Submodule.prodExt S β) T) {m b : ℕ}
    (hb : ∀ t ∈ T, ∀ j < m, Matrix.schmidtRank (WithLp.ofLp (cutEnvVector (D j) t)) ≤ b) :
    Submodule.IsCloseTo (δ + √((m + 1 : ℕ) * b * s) * ξ) (Submodule.prodExt
      (trimSubspace D ξ (fun i ↦ (bS i : _)) m) β) T := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · -- for `S = 0` the hypothesis already forces `δ ≥ 1` or `T = 0`
    have hS : S = ⊥ := Submodule.finrank_eq_zero.mp (by
      simpa using Module.finrank_eq_card_basis bS.toBasis)
    rw [Submodule.isCloseTo_iff] at hT ⊢
    intro t ht
    have h0 : (Submodule.prodExt S β).starProjection t = 0 := by
      have h := (Submodule.prodExt S β).starProjection_apply_mem t
      ext ⟨a, c⟩
      exact congrArg (fun v : EuclideanSpace ℂ (∀ v, Fin (n v)) ↦ v a)
        ((Submodule.mem_bot ℂ).mp (hS.le (h c)))
    have := hT t ht
    rw [h0] at this
    simp only [Nat.cast_zero, mul_zero, Real.sqrt_zero, zero_mul, add_zero]
    exact this.trans (by simp)
  · refine (isCloseTo_prodExt_trimSubspace hD hξ bS hT hb).of_le ?_
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
    rw [mul_comm ξ]
    refine add_le_add_right (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hξ.le) δ
    calc (m : ℝ) * b ≤ (m + 1 : ℕ) * b := by gcongr; simp
      _ ≤ (m + 1 : ℕ) * b * s := le_mul_of_one_le_right (by positivity) hs'

/-- **Lemma `lem:trimming`, Schmidt ranks** (arXiv:1602.08828v2, `local_alg_arxiv_v2.tex`,
lines 662–663 and 690–692). Every spanning vector `trimProj m u_i` of `Trim_ξ(S)` has Schmidt
rank at most `s / ξ²` across each cut `D k`, `k < m`: `ξ² · rank ≤ s`. -/
theorem schmidtRank_cutVector_trimmed_le (hD : Monotone D) (hξ : 0 < ξ)
    {S : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v)))} (bS : OrthonormalBasis (Fin s) ℂ S)
    {m k : ℕ} (hk : k < m) (i : Fin s) :
    ξ ^ 2 * Matrix.schmidtRank (WithLp.ofLp (ManyBody.cutVector (D k)
      (toEuclideanLin (trimProj D ξ (fun i ↦ (bS i : _)) m)
        ((bS i : S) : EuclideanSpace ℂ (∀ v, Fin (n v)))))) ≤ s := by
  rcases isEmpty_or_nonempty (∀ v, Fin (n v)) with hσ | ⟨⟨σ₀⟩⟩
  · have : Matrix.schmidtRank (WithLp.ofLp (ManyBody.cutVector (D k)
        (toEuclideanLin (trimProj D ξ (fun i ↦ (bS i : _)) m)
          ((bS i : S) : EuclideanSpace ℂ (∀ v, Fin (n v)))))) = 0 := by
      rw [Matrix.schmidtRank, show schmidtCoeffMatrix _ = 0 from by
        ext x y; exact isEmptyElim ((ManyBody.cutEquiv (fun v ↦ Fin (n v)) (D k)).symm (x, y))]
      exact Matrix.rank_zero
    rw [this]; simp
  set u : Fin s → EuclideanSpace ℂ (∀ v, Fin (n v)) := fun i ↦ (bS i : _)
  set ψ := stackVector u
  set Q := trimProj D ξ u m
  -- the trimmed vector is a slice of the trimmed stacked vector
  have hslice : toEuclideanLin Q (u i) =
      (WithLp.toLp 2 fun a ↦ leftApply Q ψ (a, i) : EuclideanSpace ℂ _) := by
    ext a
    simp [ψ, stackVector, leftApply, toEuclid, Matrix.mul_apply, Matrix.ofLp_toLpLin, mulVec,
      dotProduct]
  rw [hslice]
  refine le_trans (b := ξ ^ 2 * ((trimStep D ξ u k).rank : ℝ)) ?_ ?_
  · gcongr
    refine (schmidtRank_cutVector_slice_le (D k) _ i).trans ?_
    -- `Q = lift P_k * Q`
    have hQ : Q = ManyBody.place (D k) (trimStep D ξ u k) * Q := by
      rw [← (trimProj_props (u := u) hD hξ σ₀ k).2.2.2]
      exact ((trimProj_mul_trimProj_of_le (u := u) hD hξ σ₀ (Nat.succ_le_of_lt hk)).1).symm
    rw [hQ, ← leftApply_leftApply, cutEnvVector_leftApply_localLift, Matrix.schmidtRank,
      schmidtCoeffMatrix_ofLp_leftApply]
    exact rank_mul_le_left _ _
  · have h := mul_rank_spectralProjectionGE_leftMarginal_le
      (cutEnvVector (D k) (leftApply (trimProj D ξ u k) ψ)) (ξ ^ 2)
    rw [LinearIsometryEquiv.norm_map] at h
    refine h.trans ?_
    have hψ : ‖ψ‖ ^ 2 = s := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
      have : ∀ i : Fin s, ∑ a, ‖ψ (a, i)‖ ^ 2 = 1 := fun i ↦ by
        have h1 := bS.orthonormal.1 i
        rw [← Submodule.norm_coe, EuclideanSpace.norm_eq] at h1
        rw [← Real.sqrt_eq_one, ← h1]
        rfl
      simp [this]
    rw [← hψ]
    gcongr
    exact norm_leftApply_le_of_isHermitian_idem (trimProj_props (u := u) hD hξ σ₀ k).1
      (trimProj_props (u := u) hD hξ σ₀ k).2.1 ψ

end Entropy

section ViableSubspaceReferenceTrimming

/-!
# Collective trimming relative to a nearby reference space

ALVV, arXiv:1602.08828v2, proof of Theorem `t:alg1`, lines 1801–1813, uses
an approximating space of bounded Schmidt rank to control collective trimming
of a viable subspace. Weighted robustness keeps the coefficient of the
initial viability error arbitrarily close to one. The estimate below uses
the actual collective trimming projections; it does not require the entire
trimmed image to remain close to the entire untrimmed space.

The estimate below carries the trimming increment `2 ξ √(m b)`, twice the one of
`isCloseTo_prodExt_trimSubspace`.
-/

open Matrix

namespace Entropy

variable {V β : Type*} [Fintype V] [DecidableEq V] [Fintype β]
  {n : V → ℕ} {s : ℕ}

/-- Target-relative collective trimming with a free positive robustness weight.
The reference has bounded Schmidt rank across each actual cut. This refines
ALVV, arXiv:1602.08828v2, proof of `t:alg1`, lines 1801–1813. -/
theorem isCloseTo_prodExt_trimSubspace_of_reference_weighted
    {D : ℕ → Finset V} {ξ δ ε θ : ℝ} (hD : Monotone D) (hξ : 0 < ξ)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hθ : 0 < θ)
    {S : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v)))}
    (bS : OrthonormalBasis (Fin s) ℂ S)
    {T R : Submodule ℂ (EuclideanSpace ℂ ((∀ v, Fin (n v)) × β))}
    (hS : Submodule.IsCloseTo δ (Submodule.prodExt S β) T)
    (hTR : Submodule.IsCloseTo ε T R) (hRT : Submodule.IsCloseTo ε R T)
    {m b : ℕ}
    (hb : ∀ t ∈ R, ∀ j < m, Matrix.schmidtRank (WithLp.ofLp (cutEnvVector (D j) t)) ≤ b) :
    Submodule.IsCloseTo
      ((1 + θ) * ((1 + θ) * δ + (1 + 1 / θ) * ε + 2 * (ξ * √(m * b))) +
        (1 + 1 / θ) * ε)
      (Submodule.prodExt (trimSubspace D ξ (fun i ↦ (bS i : _)) m) β) T := by
  have hSR := hS.trans_weighted hTR hδ hθ
  have ht := (isCloseTo_prodExt_trimSubspace hD hξ bS hSR hb).of_le
    (add_le_add_right (le_mul_of_one_le_left (by positivity) one_le_two) _)
  exact ht.trans_weighted hRT (by positivity) hθ

end Entropy

end ViableSubspaceReferenceTrimming
