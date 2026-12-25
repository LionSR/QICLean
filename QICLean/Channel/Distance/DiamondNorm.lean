/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.TraceNorm.KroneckerTraceNorm
public import QICLean.Channel.Distance.InducedTraceNorm
public import QICLean.Channel.Schmidt.ReferenceTraceNorm

/-!
# The diamond norm of super-operators

The diamond norm of a super-operator `T` on the matrices indexed by `m` is the induced trace
norm of `T ⊗ id` with an ancilla of the same size,
$\lVert T\rVert_\diamond=\lVert T\otimes\mathrm{id}_{m}\rVert_{1\to1}$.

## Main definitions

* `Matrix.diamondNorm` — $\lVert T\rVert_\diamond$.

## Main results

* `Matrix.exists_unit_rectangularTraceNorm_tensorMapIdLM_eq` — a rank-one test on an ancilla
  of any size equals one on an ancilla of the system's size, pure tests staying pure.
* `Matrix.superopTraceNorm_tensorMapIdLM_le_diamondNorm` — an ancilla of any size gives at
  most the diamond norm (the Remark after Definition 2.4).
* `Matrix.superopTraceNorm_le_diamondNorm` — $\lVert T\rVert_{1\to1}\le\lVert T\rVert_\diamond$.
* `Matrix.diamondNorm_add_le`, `Matrix.diamondNorm_comp_le` — the triangle inequality and
  submultiplicativity (Properties 1 and 2).
* `Matrix.diamondNorm_le_one_of_isKrausCP`, `Matrix.diamondNorm_eq_one_of_isKrausCP` —
  Property 3 and its equality form.
* `Matrix.rectangularTraceNorm_list_prod_apply_sub_le` — the telescoping error bound for
  noisy circuits, Eq. (2.5) and the estimate after it.

## References

* R. Trivedi, *NAT3045: Quantum error correction and fault tolerance* (Summer 2026),
  Preliminaries: Quantum Information, Section 2.2, Definition 2.4, the Remarks and
  Properties after it, and "Perturbation theory for quantum circuits".
* J. Watrous, *The Theory of Quantum Information*, Section 3.3.2, for the Schmidt
  reduction of the ancilla.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Kronecker

noncomputable section

namespace Matrix

variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype p] [DecidableEq p]

/-! ### Tensoring with the identity is linear in the map -/

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
/-- Tensoring with the identity preserves sums of maps. -/
theorem tensorMapIdLM_add {δ : Type*} (S T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    tensorMapIdLM (δ := δ) (S + T) = tensorMapIdLM S + tensorMapIdLM T := by
  apply LinearMap.ext
  intro X
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rfl

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
/-- Tensoring with the identity preserves scalar multiples of maps. -/
theorem tensorMapIdLM_smul {δ : Type*} (c : ℂ) (T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    tensorMapIdLM (δ := δ) (c • T) = c • tensorMapIdLM T := by
  apply LinearMap.ext
  intro X
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rfl

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
/-- Tensoring with the identity preserves differences of maps. -/
theorem tensorMapIdLM_sub {δ : Type*} (S T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    tensorMapIdLM (δ := δ) (S - T) = tensorMapIdLM S - tensorMapIdLM T := by
  apply LinearMap.ext
  intro X
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rfl

/-! ### The diamond norm -/

/-- **Diamond norm** $\lVert T\rVert_\diamond=\lVert T\otimes\mathrm{id}_m\rVert_{1\to1}$ of a
super-operator on the matrices indexed by `m`, with an ancilla of the same size as the input.

Source: Trivedi, NAT3045 (2026), Preliminaries, Definition 2.4. -/
def diamondNorm (T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : ℝ :=
  superopTraceNorm (tensorMapIdLM (δ := m) T)

/-- The diamond norm is nonnegative. -/
theorem diamondNorm_nonneg (T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : 0 ≤ diamondNorm T :=
  superopTraceNorm_nonneg _

omit [DecidableEq m] in
/-- A unit vector has unit squared length in the dot-product form. -/
private theorem star_dotProduct_ofLp_self_of_norm_eq_one {ι : Type*} [Fintype ι]
    {u : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) : star u.ofLp ⬝ᵥ u.ofLp = 1 := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
    hu]
  simp

omit [DecidableEq m] in
/-- Conversely, unit squared length in the dot-product form gives a unit vector. -/
private theorem norm_toLp_eq_one_of_star_dotProduct_self {ι : Type*} [Fintype ι]
    {w : ι → ℂ} (hw : star w ⬝ᵥ w = 1) : ‖(WithLp.toLp 2 w : EuclideanSpace ℂ ι)‖ = 1 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 w : EuclideanSpace ℂ ι)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  change star w ⬝ᵥ w = _ at h
  rw [hw] at h
  change (1 : ℂ) = ((‖(WithLp.toLp 2 w : EuclideanSpace ℂ ι)‖ : ℝ) : ℂ) ^ 2 at h
  have h' : ‖(WithLp.toLp 2 w : EuclideanSpace ℂ ι)‖ ^ 2 = 1 := by exact_mod_cast h.symm
  nlinarith [norm_nonneg (WithLp.toLp 2 w : EuclideanSpace ℂ ι)]

omit [Fintype m] in
/-- An isometry preserves the squared length of a vector. -/
private theorem star_mulVec_dotProduct_mulVec_of_isometry {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq ι] {K : Matrix κ ι ℂ} (hK : Kᴴ * K = 1) (w : ι → ℂ) :
    star (K *ᵥ w) ⬝ᵥ (K *ᵥ w) = star w ⬝ᵥ w := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hK, one_mulVec]

/-- **Schmidt reduction of the ancilla.** Every vector on `m × r` is the image under an
isometry `1 ⊗ V` of a vector of the same length on `m × Fin k`, `k = min |m| |r|`. -/
private theorem exists_reference_isometry_mulVec {r : Type*} [Fintype r]
    (u : EuclideanSpace ℂ (m × r)) :
    ∃ (V : Matrix r (Fin (min (Fintype.card m) (Fintype.card r))) ℂ)
      (w : m × Fin (min (Fintype.card m) (Fintype.card r)) → ℂ),
      Vᴴ * V = 1 ∧ ((1 : Matrix m m ℂ) ⊗ₖ V) *ᵥ w = u.ofLp := by
  classical
  obtain ⟨l, E, V, _, _, hV, hrepr, _⟩ := exists_schmidtFrames u
  refine ⟨V, fun q ↦ (Real.sqrt (l q.2) : ℂ) * E q.1 q.2, hV, ?_⟩
  ext ⟨x, i⟩
  rw [← hrepr]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type_right, kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    schmidtFrameVector]
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq m] in
/-- An isometric embedding of `Fin k` into `m` when `k ≤ |m|`. -/
private theorem exists_isometry_of_card_le {k : ℕ} (hk : k ≤ Fintype.card m) :
    ∃ J : Matrix m (Fin k) ℂ, Jᴴ * J = 1 := by
  classical
  have hne : Nonempty (Fin k ↪ m) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hk)
  obtain ⟨ι⟩ := hne
  refine ⟨(1 : Matrix m m ℂ).submatrix id ι, ?_⟩
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply, ι.injective.eq_iff]

/-- **Schmidt reduction of a rank-one test.** For unit vectors `u, v` on `m × r`, an ancilla
of any finite size `r`, there are unit vectors `w, z` on `m × m` with
$\lVert(T\otimes\mathrm{id}_r)(|u\rangle\langle v|)\rVert_1=
\lVert(T\otimes\mathrm{id}_m)(|w\rangle\langle z|)\rVert_1$; when `u = v` one may take
`w = z`, so a pure test stays a pure test. A unit vector on `m × r` has Schmidt rank at most
`|m|`. No positivity or Hermiticity preservation of `T` is assumed.

Source: Trivedi, NAT3045 (2026), Preliminaries, Remark after Definition 2.4; the proof is
the Schmidt argument of Watrous, Section 3.3.2. -/
theorem exists_unit_rectangularTraceNorm_tensorMapIdLM_eq {r : Type*} [Fintype r]
    [DecidableEq r] (T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (u v : EuclideanSpace ℂ (m × r))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ w z : EuclideanSpace ℂ (m × m), ‖w‖ = 1 ∧ ‖z‖ = 1 ∧ (u = v → w = z) ∧
      rectangularTraceNorm (tensorMapIdLM (δ := r) T (euclideanOuterProduct u v)) =
        rectangularTraceNorm (tensorMapIdLM (δ := m) T (euclideanOuterProduct w z)) := by
  classical
  set k := min (Fintype.card m) (Fintype.card r)
  obtain ⟨J, hJ⟩ := exists_isometry_of_card_le (m := m) (min_le_left _ (Fintype.card r))
  set KJ := (1 : Matrix m m ℂ) ⊗ₖ J
  have hKJ : KJᴴ * KJ = 1 := one_kronecker_reference_isometry J hJ
  have houter (K L : Matrix (m × r) (m × Fin k) ℂ) (x y : m × Fin k → ℂ) :
      vecMulVec (K *ᵥ x) (star (L *ᵥ y)) = K * vecMulVec x (star y) * Lᴴ := by
    rw [mul_vecMulVec, vecMulVec_mul, star_mulVec, vecMul_conjTranspose, star_star]
  have houter' (x y : m × Fin k → ℂ) :
      vecMulVec (KJ *ᵥ x) (star (KJ *ᵥ y)) = KJ * vecMulVec x (star y) * KJᴴ := by
    rw [mul_vecMulVec, vecMulVec_mul, star_mulVec, vecMul_conjTranspose, star_star]
  -- The reduction, for given Schmidt isometries of the two vectors.
  have key (V W : Matrix r (Fin k) ℂ) (w z : m × Fin k → ℂ) (hV : Vᴴ * V = 1)
      (hW : Wᴴ * W = 1) (hw : ((1 : Matrix m m ℂ) ⊗ₖ V) *ᵥ w = u.ofLp)
      (hz : ((1 : Matrix m m ℂ) ⊗ₖ W) *ᵥ z = v.ofLp) :
      ‖(WithLp.toLp 2 (KJ *ᵥ w) : EuclideanSpace ℂ (m × m))‖ = 1 ∧
      ‖(WithLp.toLp 2 (KJ *ᵥ z) : EuclideanSpace ℂ (m × m))‖ = 1 ∧
      rectangularTraceNorm (tensorMapIdLM (δ := r) T (euclideanOuterProduct u v)) =
        rectangularTraceNorm (tensorMapIdLM (δ := m) T
          (euclideanOuterProduct (WithLp.toLp 2 (KJ *ᵥ w)) (WithLp.toLp 2 (KJ *ᵥ z)))) := by
    have hKV := one_kronecker_reference_isometry (a := m) V hV
    have hKW := one_kronecker_reference_isometry (a := m) W hW
    have hw1 : star w ⬝ᵥ w = 1 := by
      rw [← star_mulVec_dotProduct_mulVec_of_isometry hKV w, hw]
      exact star_dotProduct_ofLp_self_of_norm_eq_one hu
    have hz1 : star z ⬝ᵥ z = 1 := by
      rw [← star_mulVec_dotProduct_mulVec_of_isometry hKW z, hz]
      exact star_dotProduct_ofLp_self_of_norm_eq_one hv
    refine ⟨norm_toLp_eq_one_of_star_dotProduct_self
      ((star_mulVec_dotProduct_mulVec_of_isometry hKJ w).trans hw1),
      norm_toLp_eq_one_of_star_dotProduct_self
      ((star_mulVec_dotProduct_mulVec_of_isometry hKJ z).trans hz1), ?_⟩
    simp only [tensorMapIdLM_apply, euclideanOuterProduct]
    rw [← hw, ← hz, houter, tensorMapId_reference_sandwich,
      rectangularTraceNorm_isometry_sandwich _ _ _ (one_kronecker_reference_isometry V hV)
        (one_kronecker_reference_isometry W hW)]
    rw [houter', tensorMapId_reference_sandwich,
      rectangularTraceNorm_isometry_sandwich _ _ _ (one_kronecker_reference_isometry J hJ)
        (one_kronecker_reference_isometry J hJ)]
  by_cases huv : u = v
  · subst huv
    obtain ⟨V, w, hV, hw⟩ := exists_reference_isometry_mulVec u
    obtain ⟨h1, -, h2⟩ := key V V w w hV hV hw hw
    exact ⟨_, _, h1, h1, fun _ ↦ rfl, h2⟩
  · obtain ⟨V, w, hV, hw⟩ := exists_reference_isometry_mulVec u
    obtain ⟨W, z, hW, hz⟩ := exists_reference_isometry_mulVec v
    obtain ⟨h1, h1', h2⟩ := key V W w z hV hW hw hz
    exact ⟨_, _, h1, h1', fun h ↦ (huv h).elim, h2⟩

/-- **Stability under enlarging the ancilla.** For an ancilla of any finite size `r`,
$\lVert T\otimes\mathrm{id}_r\rVert_{1\to1}\le\lVert T\rVert_\diamond$. A unit vector on
`m × r` has Schmidt rank at most `|m|`, so every rank-one test on the larger ancilla is
isometric to one on an ancilla of size `|m|`. No positivity or Hermiticity preservation
of `T` is assumed.

Source: Trivedi, NAT3045 (2026), Preliminaries, Remark after Definition 2.4
($\lVert S\otimes\mathrm{id}_{H_n}\rVert_{1\to1}\le\lVert S\rVert_\diamond$); the proof is
the Schmidt argument of Watrous, Section 3.3.2. -/
theorem superopTraceNorm_tensorMapIdLM_le_diamondNorm {r : Type*} [Fintype r]
    [DecidableEq r] (T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    superopTraceNorm (tensorMapIdLM (δ := r) T) ≤ diamondNorm T := by
  rw [superopTraceNorm_le_iff_unit_dyads _ (diamondNorm_nonneg T)]
  intro u v hu hv
  obtain ⟨w, z, hw, hz, -, heq⟩ := exists_unit_rectangularTraceNorm_tensorMapIdLM_eq T u v hu hv
  rw [heq]
  have h := rectangularTraceNorm_map_le_superopTraceNorm (tensorMapIdLM (δ := m) T)
    (euclideanOuterProduct w z)
  rwa [rectangularTraceNorm_euclideanOuterProduct_of_unit _ _ hw hz, mul_one] at h

/-- The induced trace norm is at most the diamond norm,
$\lVert T\rVert_{1\to1}\le\lVert T\rVert_\diamond$: embed `X` as `X ⊗ |i⟩⟨i|`.

Source: Trivedi, NAT3045 (2026), Preliminaries, Section 2.2; used in the second step of the
estimate after Eq. (2.5). -/
theorem superopTraceNorm_le_diamondNorm (T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    superopTraceNorm T ≤ diamondNorm T := by
  apply superopTraceNorm_le _ (diamondNorm_nonneg T)
  intro X
  rcases isEmpty_or_nonempty m with hm | ⟨⟨i⟩⟩
  · have hX : X = 0 := Subsingleton.elim _ _
    simp [hX, rectangularTraceNorm_zero]
  · set e : m → ℂ := Pi.single i 1
    set P : Matrix m m ℂ := vecMulVec e (star e)
    have hP : rectangularTraceNorm P = 1 := by
      rw [rectangularTraceNorm_eq_re_trace_of_posSemidef (posSemidef_vecMulVec_self_star e)]
      simp [e, trace_vecMulVec]
    have h := rectangularTraceNorm_map_le_superopTraceNorm (tensorMapIdLM (δ := m) T)
      (X ⊗ₖ P)
    rwa [tensorMapIdLM_apply, tensorMapId_kronecker, rectangularTraceNorm_kronecker,
      rectangularTraceNorm_kronecker, hP, mul_one, mul_one] at h

/-- **Triangle inequality** for the diamond norm (Property 1).

Source: Trivedi, NAT3045 (2026), Preliminaries, Properties of the diamond norm, item 1. -/
theorem diamondNorm_add_le (S T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    diamondNorm (S + T) ≤ diamondNorm S + diamondNorm T := by
  rw [diamondNorm, tensorMapIdLM_add]
  exact superopTraceNorm_add_le _ _

/-- The diamond norm is absolutely homogeneous. -/
theorem diamondNorm_smul (c : ℂ) (T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    diamondNorm (c • T) = ‖c‖ * diamondNorm T := by
  rw [diamondNorm, tensorMapIdLM_smul, superopTraceNorm_smul, diamondNorm]

/-- Exchanging the two maps does not change the diamond norm of their difference. -/
theorem diamondNorm_sub_comm (S T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    diamondNorm (S - T) = diamondNorm (T - S) := by
  rw [diamondNorm, diamondNorm, tensorMapIdLM_sub, tensorMapIdLM_sub, superopTraceNorm_sub_comm]

/-- **Submultiplicativity** of the diamond norm (Property 2),
$\lVert S\circ T\rVert_\diamond\le\lVert S\rVert_\diamond\lVert T\rVert_\diamond$, also between
matrix algebras of different sizes.

Source: Trivedi, NAT3045 (2026), Preliminaries, Properties of the diamond norm, item 2. -/
theorem diamondNorm_comp_le (S : Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ)
    (T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    diamondNorm (S ∘ₗ T) ≤ diamondNorm S * diamondNorm T := by
  rw [diamondNorm, tensorMapIdLM_comp]
  exact (superopTraceNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (superopTraceNorm_tensorMapIdLM_le_diamondNorm S)
      (diamondNorm_nonneg T))

/-- Tensoring a completely positive map with an identity keeps a Kraus representation. -/
theorem _root_.IsKrausCP.tensorMapIdLM {δ : Type*} [Fintype δ] [DecidableEq δ]
    {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hT : IsKrausCP T) :
    IsKrausCP (tensorMapIdLM (δ := δ) T) := by
  obtain ⟨r, A, hA⟩ := hT
  refine ⟨r, fun i ↦ A i ⊗ₖ (1 : Matrix δ δ ℂ), fun X ↦ ?_⟩
  ext ⟨x, u⟩ ⟨y, v⟩
  rw [tensorMapIdLM_apply, tensorMapId_apply, hA]
  simp only [Matrix.sum_apply, Matrix.mul_apply, kroneckerMap_apply, conjTranspose_apply,
    bipartiteSlice_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, apply_ite (star : ℂ → ℂ),
    star_zero]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

omit [DecidableEq m] [DecidableEq n] in
/-- Tensoring a trace-preserving map with an identity is trace preserving. -/
theorem trace_tensorMapIdLM {δ : Type*} [Fintype δ]
    {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (htp : ∀ X, (T X).trace = X.trace)
    (X : Matrix (m × δ) (m × δ) ℂ) : (tensorMapIdLM (δ := δ) T X).trace = X.trace := by
  have h (u : δ) : (T (bipartiteSlice X u u)).trace = (bipartiteSlice X u u).trace := htp _
  simp only [trace, diag, tensorMapIdLM_apply, tensorMapId_apply, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun u _ ↦ by simpa [trace, diag] using h u

/-- **Property 3**: a completely positive trace-preserving map has diamond norm at most one.

Source: Trivedi, NAT3045 (2026), Preliminaries, Properties of the diamond norm, item 3. -/
theorem diamondNorm_le_one_of_isKrausCP {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hcp : IsKrausCP T) (htp : ∀ X, (T X).trace = X.trace) : diamondNorm T ≤ 1 :=
  superopTraceNorm_le_one_of_isKrausCP hcp.tensorMapIdLM (trace_tensorMapIdLM htp)

/-- A completely positive trace-preserving map on a nonzero input algebra has diamond norm
exactly one.

Source: Trivedi, NAT3045 (2026), Preliminaries, Properties of the diamond norm, item 3. -/
theorem diamondNorm_eq_one_of_isKrausCP [Nonempty m] {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hcp : IsKrausCP T) (htp : ∀ X, (T X).trace = X.trace) : diamondNorm T = 1 :=
  superopTraceNorm_eq_one_of_isKrausCP hcp.tensorMapIdLM (trace_tensorMapIdLM htp)

/-! ### Perturbation theory for noisy circuits -/

section Circuits

/-- A product of completely positive trace-preserving maps sends a density matrix to a
density matrix. -/
private theorem list_prod_apply_density (L : List (Module.End ℂ (Matrix m m ℂ)))
    (hL : ∀ E ∈ L, IsKrausCP E ∧ ∀ X, (E X).trace = X.trace)
    {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) :
    (L.prod ρ).PosSemidef ∧ (L.prod ρ).trace = 1 := by
  induction L with
  | nil => exact ⟨hρ, hρtr⟩
  | cons E L ih =>
    obtain ⟨hpsd, htr⟩ := ih fun F hF ↦ hL F (List.mem_cons_of_mem E hF)
    obtain ⟨hE, hEtr⟩ := hL E List.mem_cons_self
    rw [List.prod_cons, mul_apply_eq_comp]
    exact ⟨hE.map_posSemidef hpsd, (hEtr _).trans htr⟩

/-- **Telescoping bound for noisy circuits** (Eq. (2.5) and the estimate after it). Let the
ideal circuit be the product of channels $\mathcal U_T\cdots\mathcal U_1$ and the noisy one
$\mathcal E_T\cdots\mathcal E_1$, listed as pairs $(\mathcal U_k,\mathcal E_k)$ with the last
gate first. For every state $\rho$,
$$\lVert \mathcal U_T\cdots\mathcal U_1(\rho)-\mathcal E_T\cdots\mathcal E_1(\rho)\rVert_1
\le\sum_k\lVert\mathcal U_k-\mathcal E_k\rVert_\diamond.$$

Source: Trivedi, NAT3045 (2026), Preliminaries, Section 2.2, "Perturbation theory for quantum
circuits", Eq. (2.5). -/
theorem rectangularTraceNorm_list_prod_apply_sub_le
    (L : List (Module.End ℂ (Matrix m m ℂ) × Module.End ℂ (Matrix m m ℂ)))
    (hU : ∀ x ∈ L, IsKrausCP x.1 ∧ ∀ X, (x.1 X).trace = X.trace)
    (hE : ∀ x ∈ L, IsKrausCP x.2 ∧ ∀ X, (x.2 X).trace = X.trace)
    {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) :
    rectangularTraceNorm ((L.map Prod.fst).prod ρ - (L.map Prod.snd).prod ρ) ≤
      (L.map fun x ↦ diamondNorm (x.1 - x.2)).sum := by
  induction L with
  | nil => simp [rectangularTraceNorm_zero]
  | cons x L ih =>
    have hU' : ∀ y ∈ L, IsKrausCP y.1 ∧ ∀ X, (y.1 X).trace = X.trace :=
      fun y hy ↦ hU y (List.mem_cons_of_mem x hy)
    have hE' : ∀ y ∈ L, IsKrausCP y.2 ∧ ∀ X, (y.2 X).trace = X.trace :=
      fun y hy ↦ hE y (List.mem_cons_of_mem x hy)
    obtain ⟨hUx, hUxtr⟩ := hU x List.mem_cons_self
    set P := (L.map Prod.fst).prod
    set Q := (L.map Prod.snd).prod
    have hQ : rectangularTraceNorm (Q ρ) = 1 := by
      obtain ⟨hpsd, htr⟩ := list_prod_apply_density (L.map Prod.snd)
        (fun F hF ↦ by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hF
          exact hE' y hy) hρ hρtr
      rw [rectangularTraceNorm_eq_re_trace_of_posSemidef hpsd, htr, Complex.one_re]
    have hsplit : x.1 (P ρ) - x.2 (Q ρ) = x.1 (P ρ - Q ρ) + (x.1 - x.2) (Q ρ) := by
      simp only [map_sub, LinearMap.sub_apply]
      abel
    simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_apply_eq_comp]
    rw [hsplit]
    calc
      rectangularTraceNorm (x.1 (P ρ - Q ρ) + (x.1 - x.2) (Q ρ))
          ≤ rectangularTraceNorm (x.1 (P ρ - Q ρ)) +
              rectangularTraceNorm ((x.1 - x.2) (Q ρ)) := rectangularTraceNorm_add_le _ _
      _ ≤ rectangularTraceNorm (P ρ - Q ρ) + diamondNorm (x.1 - x.2) := by
        refine add_le_add (rectangularTraceNorm_map_le_of_isKrausCP hUx hUxtr _) ?_
        have h := (rectangularTraceNorm_map_le_superopTraceNorm (x.1 - x.2) (Q ρ)).trans
          (mul_le_mul_of_nonneg_right (superopTraceNorm_le_diamondNorm (x.1 - x.2))
            (rectangularTraceNorm_nonneg _))
        rwa [hQ, mul_one] at h
      _ ≤ (L.map fun x ↦ diamondNorm (x.1 - x.2)).sum + diamondNorm (x.1 - x.2) :=
        add_le_add_left (ih hU' hE') _
      _ = diamondNorm (x.1 - x.2) + (L.map fun x ↦ diamondNorm (x.1 - x.2)).sum := add_comm _ _

/-- **Uniform gate errors.** If every gate error satisfies
$\lVert\mathcal U_k-\mathcal E_k\rVert_\diamond\le\delta$, the output states of a circuit of
`T` gates differ by at most $T\delta$ in trace norm.

Source: Trivedi, NAT3045 (2026), Preliminaries, Section 2.2, "Perturbation theory for quantum
circuits", the bound $T\delta$ after Eq. (2.5). -/
theorem rectangularTraceNorm_list_prod_apply_sub_le_length_mul
    (L : List (Module.End ℂ (Matrix m m ℂ) × Module.End ℂ (Matrix m m ℂ)))
    (hU : ∀ x ∈ L, IsKrausCP x.1 ∧ ∀ X, (x.1 X).trace = X.trace)
    (hE : ∀ x ∈ L, IsKrausCP x.2 ∧ ∀ X, (x.2 X).trace = X.trace)
    {δ : ℝ} (hδ : ∀ x ∈ L, diamondNorm (x.1 - x.2) ≤ δ)
    {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) :
    rectangularTraceNorm ((L.map Prod.fst).prod ρ - (L.map Prod.snd).prod ρ) ≤
      L.length * δ := by
  refine (rectangularTraceNorm_list_prod_apply_sub_le L hU hE hρ hρtr).trans ?_
  have h := List.sum_le_length_nsmul (L.map fun x ↦ diamondNorm (x.1 - x.2)) δ
    (fun a ha ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      exact hδ x hx)
  simpa [nsmul_eq_mul] using h

end Circuits

end Matrix
