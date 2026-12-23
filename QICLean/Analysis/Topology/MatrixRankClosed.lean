/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.UnitInterval
public import QICLean.Init.Irreducible

/-!
# Closedness of bounded-rank matrices and compactness criteria

The set of complex matrices of rank at most `k` is closed in the topology of entrywise
convergence, so matrix rank is lower semicontinuous. This module also collects related
compactness and convergence criteria on finite-dimensional and compact parameter spaces:
uniform local-to-global bounds on compact sets, uniform upper bounds from convergence along
all selections, compactness of finite convex weights, and eventual linear independence from
Gram-matrix convergence.

## Main results

* `Matrix.isClosed_setOf_rank_le`: the set `{A | A.rank ≤ k}` of complex matrices is
  closed.
* `Matrix.lowerSemicontinuous_rank`: matrix rank over `ℂ` is lower semicontinuous.
* `isLocallyConstant_pair_of_lowerSemicontinuous_nat_mul_eq`: two lower-semicontinuous
  natural-valued functions with fixed positive product are locally constant.
* `IsCompact.exists_uniform_pos_nat_bounds`: a positive constant and a threshold, valid
  locally at every point of a compact set, chosen uniformly.
* `Filter.eventually_forall_le_of_tendsto_all_selections`: uniform upper bounds from
  convergence along all selections.
* `exists_convex_weights_subsequence`, `exists_convex_weights_of_approximate_evaluations`:
  compactness of finite convex weights.
* `Matrix.eventually_linearIndependent_of_gram_tendsto_nondegenerate`,
  `Matrix.eventually_linearIndependent_of_gram_tendsto_id`: eventual linear independence
  from Gram-matrix convergence.

The closedness result underlies the compactness of the set of states of Schmidt number
at most `r` (Wolf, *Quantum Channels & Operations*, Proposition 3.3). The locally-constant
results isolate the topological argument in arXiv:1703.09188, lines 813–817.
-/

@[expose] public section

section MatrixRankClosed

open Filter Matrix Module Submodule Set
open scoped Topology

namespace Matrix

variable {m n : Type*} [Finite m] [Finite n]

/-- **Lower semicontinuity of rank.** The set of complex matrices of rank at most `k`
is closed in the topology of entrywise convergence. Equivalently, having rank greater
than `k` is an open condition. -/
theorem isClosed_setOf_rank_le (k : ℕ) :
    IsClosed {A : Matrix m n ℂ | A.rank ≤ k} := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  rw [← isOpen_compl_iff]
  let e : Matrix m n ℂ ≃L[ℂ] ((n → ℂ) →L[ℂ] (m → ℂ)) :=
    (Matrix.toLin' ≪≫ₗ LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  have hopen := (isOpen_setOfPred_nat_le_rank (𝕜 := ℂ)
    (E := n → ℂ) (F := m → ℂ) (k + 1)).preimage e.continuous
  convert hopen using 1
  ext A
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_preimage]
  change k < A.rank ↔ ↑(k + 1) ≤ Module.rank ℂ (Matrix.toLin' A).range
  rw [← Module.finrank_eq_rank, Matrix.toLin'_apply', Matrix.finrank_range_mulVecLin]
  exact Nat.succ_le_iff.symm.trans (by exact_mod_cast (Iff.rfl : k + 1 ≤ A.rank ↔ _))

/-- Matrix rank over finite complex matrices is lower semicontinuous.

This packages `isClosed_setOf_rank_le` in Mathlib's semicontinuity API. -/
theorem lowerSemicontinuous_rank :
    LowerSemicontinuous fun A : Matrix m n ℂ => A.rank := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro k
  change IsClosed {A : Matrix m n ℂ | A.rank ≤ k}
  exact isClosed_setOf_rank_le (m := m) (n := n) k

end Matrix

/-- The rank along a continuous path of finite complex matrices is lower semicontinuous. -/
theorem Continuous.lowerSemicontinuous_matrix_rank
    {X m n : Type*} [TopologicalSpace X] [Finite m] [Finite n]
    {A : X → Matrix m n ℂ} (hA : Continuous A) :
    LowerSemicontinuous fun x => (A x).rank := by
  simpa only [Function.comp_def] using
    (Matrix.lowerSemicontinuous_rank (m := m) (n := n)).comp hA

section FixedPositiveProduct

variable {X : Type*} [TopologicalSpace X]

/-- Two lower-semicontinuous natural-valued functions with a fixed positive product are
locally constant.

Indeed, lower semicontinuity makes both factors weakly increase near any point. Since
both factors are positive and their product is fixed, neither factor can increase.
This is the numerical topological step in arXiv:1703.09188, lines 813–817. -/
theorem isLocallyConstant_pair_of_lowerSemicontinuous_nat_mul_eq
    {r l : X → ℕ} {c : ℕ} (hr : LowerSemicontinuous r) (hl : LowerSemicontinuous l)
    (hc : 0 < c) (hmul : ∀ x, r x * l x = c) :
    IsLocallyConstant r ∧ IsLocallyConstant l := by
  have hpair : IsLocallyConstant fun x => (r x, l x) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun x => by
      have hr_pos : 0 < r x := Nat.pos_of_mul_pos_right (hmul x ▸ hc)
      have hl_pos : 0 < l x := Nat.pos_of_mul_pos_left (hmul x ▸ hc)
      have hr_ge : ∀ᶠ y in 𝓝 x, r x ≤ r y :=
        (hr x (r x - 1) (by omega)).mono fun y hy => by omega
      have hl_ge : ∀ᶠ y in 𝓝 x, l x ≤ l y :=
        (hl x (l x - 1) (by omega)).mono fun y hy => by omega
      filter_upwards [hr_ge, hl_ge] with y hry hly
      have hprod : r x * l x = r y * l y := (hmul x).trans (hmul y).symm
      have hle : r y * l x ≤ r x * l x := by
        calc
          r y * l x ≤ r y * l y := Nat.mul_le_mul_left _ hly
          _ = r x * l x := hprod.symm
      have hr_eq : r x = r y := Nat.eq_of_mul_eq_mul_right hl_pos <|
        le_antisymm (Nat.mul_le_mul_right _ hry) hle
      have hl_eq : l x = l y := Nat.eq_of_mul_eq_mul_left hr_pos <| by
        simpa only [hr_eq] using hprod
      exact Prod.ext hr_eq.symm hl_eq.symm
  exact ⟨hpair.comp Prod.fst, hpair.comp Prod.snd⟩

/-- On a preconnected set, lower-semicontinuous natural-valued functions with a fixed
positive product take the same pair of values at every two points of the set. -/
theorem eq_of_lowerSemicontinuous_nat_mul_eq_of_isPreconnected
    {r l : X → ℕ} {c : ℕ} (hr : LowerSemicontinuous r) (hl : LowerSemicontinuous l)
    (hc : 0 < c) (hmul : ∀ x, r x * l x = c) {s : Set X} (hs : IsPreconnected s)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) : r x = r y ∧ l x = l y := by
  obtain ⟨hr_local, hl_local⟩ :=
    isLocallyConstant_pair_of_lowerSemicontinuous_nat_mul_eq hr hl hc hmul
  exact ⟨hr_local.apply_eq_of_isPreconnected hs hx hy,
    hl_local.apply_eq_of_isPreconnected hs hx hy⟩

/-- On a preconnected space, lower-semicontinuous natural-valued functions with a fixed
positive product are constant. -/
theorem eq_of_lowerSemicontinuous_nat_mul_eq
    [PreconnectedSpace X] {r l : X → ℕ} {c : ℕ} (hr : LowerSemicontinuous r)
    (hl : LowerSemicontinuous l) (hc : 0 < c) (hmul : ∀ x, r x * l x = c)
    (x y : X) : r x = r y ∧ l x = l y :=
  eq_of_lowerSemicontinuous_nat_mul_eq_of_isPreconnected hr hl hc hmul
    isPreconnected_univ trivial trivial

end FixedPositiveProduct

end MatrixRankClosed

section CompactUniformBounds

open scoped Topology

namespace IsCompact

/-- A positive constant and a natural-number threshold, valid locally at
every point of a compact set, can be chosen uniformly when the assertion is
monotone under weakening these bounds. Source: arXiv:1010.3732, Appendix A. -/
theorem exists_uniform_pos_nat_bounds {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsCompact S) (P : ℝ → ℕ → X → Prop)
    (hδ : ∀ {δ δ' : ℝ} {N : ℕ} {x : X}, δ ≤ δ' → P δ' N x → P δ N x)
    (hN : ∀ {δ : ℝ} {N N' : ℕ} {x : X}, N ≤ N' → P δ N x → P δ N' x)
    (hlocal : ∀ x ∈ S, ∃ δ : ℝ, 0 < δ ∧
      ∃ N : ℕ, ∀ᶠ y in 𝓝 x, P δ N y) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ x ∈ S, P δ N x := by
  let U : { δ : ℝ // 0 < δ } × ℕ → Set X := fun p ↦ interior {y | P p.fst.val p.snd y}
  have : Nonempty ({ δ : ℝ // 0 < δ } × ℕ) := ⟨(⟨1, zero_lt_one⟩, 0)⟩
  have hcover : S ⊆ ⋃ p, U p := fun x hx ↦ by
    obtain ⟨δ, hδpos, N, hnear⟩ := hlocal x hx
    exact Set.mem_iUnion.mpr ⟨(⟨δ, hδpos⟩, N), mem_interior_iff_mem_nhds.mpr hnear⟩
  have hdir : Directed (· ⊆ ·) U := fun ⟨⟨δ₁, h₁⟩, N₁⟩ ⟨⟨δ₂, h₂⟩, N₂⟩ ↦
    ⟨(⟨min δ₁ δ₂, lt_min h₁ h₂⟩, max N₁ N₂),
      interior_mono fun _ hy ↦ hN (le_max_left _ _) (hδ (min_le_left _ _) hy),
      interior_mono fun _ hy ↦ hN (le_max_right _ _) (hδ (min_le_right _ _) hy)⟩
  obtain ⟨⟨⟨δ, hδpos⟩, N⟩, hsub⟩ :=
    hS.elim_directed_cover U (fun _ ↦ isOpen_interior) hcover hdir
  exact ⟨δ, hδpos, N, fun x hx ↦ interior_subset (hsub hx)⟩

end IsCompact

end CompactUniformBounds

section UniformSelectionBounds

namespace Filter

/-- Convergence to zero along every choice of the auxiliary parameter gives
an eventual uniform upper bound. Neither countability of the parameter space
nor nonnegativity of the family is required. Source: the uniform projection
comparison in Nachtergaele, arXiv:cond-mat/9410110, Lemma commutation (ii),
lines 2442--2531; this is the elementary selection implication used there. -/
theorem eventually_forall_le_of_tendsto_all_selections
    {ι X : Type*} [Nonempty X] {f : Filter ι}
    (e : ι → X → ℝ)
    (h : ∀ x : ι → X, Tendsto (fun i => e i (x i)) f (nhds 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in f, ∀ x, e i x ≤ ε := by
  classical
  have hChoice : ∀ i, ∃ x, e i x ≤ ε → ∀ y, e i y ≤ ε := by
    intro i
    by_cases hi : ∀ y, e i y ≤ ε
    · exact ⟨Classical.arbitrary X, fun _ => hi⟩
    · rcases not_forall.mp hi with ⟨x, hx⟩
      exact ⟨x, fun hle => (hx hle).elim⟩
  choose x hx using hChoice
  exact ((h x).eventually (Iio_mem_nhds hε)).mono fun i hi => hx i hi.le

end Filter

end UniformSelectionBounds

section ConvexWeightsCompactness

open Filter
open scoped Topology

variable {ι : Type*} [Fintype ι]

/-- Eventually bounded nonnegative weights with asymptotic total mass one
have a subsequence converging to normalized convex weights. -/
theorem exists_convex_weights_subsequence
    (w : ℕ → ι → ℝ)
    (hw : ∀ᶠ n in atTop, ∀ j, 0 ≤ w n j ∧ w n j ≤ 1)
    (hsum : Tendsto (fun n => ∑ j, w n j) atTop (𝓝 1)) :
    ∃ p : ι → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (w ∘ s) atTop (𝓝 p) := by
  obtain ⟨p, hp, s, hs, hlim⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : ι → ℝ) 1)).tendsto_subseq'
      (hw.mono (fun n hn => ⟨fun j => (hn j).left, fun j => (hn j).right⟩)).frequently
  refine ⟨p, hp.left, ?_, s, hs, hlim⟩
  have hsumlim : Tendsto (fun n => ∑ j, w (s n) j) atTop (𝓝 (∑ j, p j)) :=
    tendsto_finsetSum _ (fun j _ => (continuous_apply j).tendsto p |>.comp hlim)
  exact tendsto_nhds_unique hsumlim (hsum.comp hs.tendsto_atTop)

/-- Approximation of every test evaluation by the same finite sequence of
weights yields one exact convex representation for all tests. -/
theorem exists_convex_weights_of_approximate_evaluations
    {α : Type*} (f : α → ℂ) (g : ι → α → ℂ) (w : ℕ → ι → ℝ)
    (hw : ∀ᶠ n in atTop, ∀ j, 0 ≤ w n j ∧ w n j ≤ 1)
    (hsum : Tendsto (fun n => ∑ j, w n j) atTop (𝓝 1))
    (heval : ∀ x, Tendsto (fun n => f x - ∑ j, (w n j : ℂ) * g j x)
      atTop (𝓝 0)) :
    ∃ p : ι → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
      ∀ x, f x = ∑ j, (p j : ℂ) * g j x := by
  obtain ⟨p, hp, hpsum, s, hs, hlim⟩ := exists_convex_weights_subsequence w hw hsum
  refine ⟨p, hp, hpsum, ?_⟩
  intro x
  have hsumlim : Tendsto (fun n => ∑ j, (w (s n) j : ℂ) * g j x) atTop
      (𝓝 (∑ j, (p j : ℂ) * g j x)) :=
    tendsto_finsetSum _ (fun j _ =>
      (Complex.continuous_ofReal.tendsto (p j) |>.comp
        ((continuous_apply j).tendsto p |>.comp hlim)).mul_const (g j x))
  exact sub_eq_zero.mp (tendsto_nhds_unique
    (tendsto_const_nhds.sub hsumlim) ((heval x).comp hs.tendsto_atTop))

end ConvexWeightsCompactness

section GramMatrixLI

open scoped BigOperators InnerProductSpace
open Filter

namespace Matrix

/--
**Generalized Gram-matrix criterion**: eventual linear independence from
Gram-matrix convergence to any matrix with nonzero determinant.

If the Gram matrix entries converge `⟪v i N, v j N⟫_ℂ → L i j` as `N → ∞`
and `L.det ≠ 0`, then for `N` large enough the Gram matrix is invertible and
the vectors `{v i N}` are linearly independent.
-/
theorem eventually_linearIndependent_of_gram_tendsto_nondegenerate
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (v : ι → ℕ → V) (L : Matrix ι ι ℂ) (hL : L.det ≠ 0)
    (h : ∀ i j, Tendsto (fun N => ⟪v i N, v j N⟫_ℂ) atTop (nhds (L i j))) :
    ∀ᶠ N in atTop, LinearIndependent ℂ (fun i => v i N) := by
  let G : ℕ → Matrix ι ι ℂ := fun N => Matrix.gram ℂ fun i => v i N
  have hG : Tendsto G atTop (nhds L) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => by
      simpa [G] using h i j
  have hdet : Tendsto (fun N => (G N).det) atTop (nhds L.det) :=
    ((continuous_id.matrix_det).tendsto L).comp hG
  have hdet_ne : ∀ᶠ N in atTop, (G N).det ≠ 0 := hdet.eventually_ne hL
  exact hdet_ne.mono fun N hN =>
    (Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℂ) (v := fun i => v i N)).mp hN

/--
**Convergence form of the eventual-independence criterion**, the limit form in
which Lemma Lem1 of arXiv:1606.00608 / arXiv:1708.00029 is applied: eventual
linear independence from Gram-matrix convergence to the identity.

Special case of `eventually_linearIndependent_of_gram_tendsto_nondegenerate`
where the limit matrix is the identity. For a finite family of vectors
`v i N` in a complex inner product space, if `⟪v i N, v j N⟫_ℂ → δ_{ij}`,
then for `N` large enough the vectors are linearly independent.

The source Lem1 (arXiv:1708.00029, labels Lem1/Lem1t) is the uniform-ε statement:
given g, a single ε > 0 makes any g vectors with |⟪wᵢ, wⱼ⟫| ≤ ε (for i ≠ j)
and |⟪wᵢ, wᵢ⟫| ≥ 1 − ε linearly independent for every m ≥ g. This declaration
is the convergence corollary in which that lemma is used, not the uniform-ε
statement itself.
-/
theorem eventually_linearIndependent_of_gram_tendsto_id
    {ι : Type*} [Finite ι] [DecidableEq ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (v : ι → ℕ → V)
    (h : ∀ i j, Tendsto (fun N => ⟪v i N, v j N⟫_ℂ) atTop
             (nhds (if i = j then (1 : ℂ) else 0))) :
    ∀ᶠ N in atTop, LinearIndependent ℂ (fun i => v i N) := by
  cases nonempty_fintype ι
  exact eventually_linearIndependent_of_gram_tendsto_nondegenerate v 1
    (by simp) (fun i j => by simpa [Matrix.one_apply] using h i j)

end Matrix

end GramMatrixLI
