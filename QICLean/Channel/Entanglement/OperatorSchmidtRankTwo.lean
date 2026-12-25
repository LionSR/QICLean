/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.OperatorSchmidt.Basic
public import QICLean.Channel.Entanglement.EntanglementBreaking
import QICLean.Algebra.Kronecker.KroneckerFactorPositivity
import QICLean.Algebra.Matrix.MatrixRankBaseChange
import QICLean.Algebra.Module.FinSpanOfFinrank

/-!
# Separability from operator Schmidt rank two

A positive semidefinite bipartite matrix that is a sum of two product terms, with arbitrary
factors, is a sum of two product terms with positive semidefinite factors. This is Theorem 1 of
De las Cuevas, Drescher and Netzer, arXiv:1903.05373 (first proved by Cariello).

The source uses free spectrahedra. Here the cone of the positive semidefinite matrices in a space
`V` of dimension at most two is described directly. If it is not a ray or zero, then `V` is spanned
by some `G ≥ 0` of trace one and a traceless Hermitian `X`. The `x` with `G + x X ≥ 0` form a
bounded closed interval, and the matrices at its two ends generate the cone.

## Main statements

* `Matrix.exists_posSemidef_pair_of_finrank_le_two`: two positive semidefinite matrices of `V`
  serve as right factors for every positive semidefinite matrix whose blocks lie in `V`.
* `Matrix.PosSemidef.exists_posSemidef_factors_of_operatorSchmidtRank_le_two`: the theorem of the
  source, for arbitrary finite index types.
* `Matrix.PosSemidef.isSeparable_of_operatorSchmidtRank_le_two`: the matrix is separable.
* `Matrix.isEntanglementBreaking_of_finrank_range_le_two`: a completely positive map with an image
  of dimension at most two is entanglement breaking.
* `Matrix.exists_nonneg_factors_of_rank_le_two`: a matrix with nonnegative entries and rank at most
  two has a nonnegative factorization through two columns.

## References

* G. De las Cuevas, T. Drescher and T. Netzer, *Separability for mixed states with operator Schmidt
  rank two*, arXiv:1903.05373, Theorem 1.
-/

public section

open scoped ComplexOrder Kronecker

namespace Matrix

variable {m n : Type*}

/-- For `G ≥ 0` and a nonzero traceless Hermitian `X`, there is a largest `b` with `G + b X ≥ 0`,
and `s ≤ b r` whenever `r G + s X ≥ 0` with `r ≥ 0`. -/
private theorem PosSemidef.exists_max_add_smul [Fintype n] {G X : Matrix n n ℂ} (hG : G.PosSemidef)
    (hX : X.IsHermitian) (htr : X.trace = 0) (hX0 : X ≠ 0) :
    ∃ b : ℝ, (G + (b : ℂ) • X).PosSemidef ∧ ∀ r s : ℝ, 0 ≤ r →
      ((r : ℂ) • G + (s : ℂ) • X).PosSemidef → s ≤ b * r := by
  let S : Set ℝ := {x | (G + (x : ℂ) • X).PosSemidef}
  have h0 : (0 : ℝ) ∈ S := by simpa [S] using hG
  have hcl : IsClosed S := isClosed_setOfPred_posSemidef.preimage (by fun_prop)
  obtain ⟨w, hw⟩ : ∃ w : n → ℂ, (star w ⬝ᵥ X *ᵥ w).re < 0 := by
    by_contra! h
    refine hX0 ((PosSemidef.trace_eq_zero_iff (posSemidef_iff_dotProduct_mulVec.2
      ⟨hX, fun w ↦ Complex.nonneg_iff.2 ⟨h w, ?_⟩⟩)).1 htr)
    exact (hX.im_star_dotProduct_mulVec_self w).symm
  have hbdd : BddAbove S := by
    refine ⟨(star w ⬝ᵥ G *ᵥ w).re / -(star w ⬝ᵥ X *ᵥ w).re, fun x hx ↦ ?_⟩
    have := (Complex.nonneg_iff.1 ((posSemidef_iff_dotProduct_mulVec.1 hx).2 w)).1
    rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, Complex.add_re,
      Complex.re_ofReal_mul] at this
    rw [le_div_iff₀ (by linarith)]
    linarith
  refine ⟨sSup S, hcl.csSup_mem ⟨0, h0⟩ hbdd, fun r s hr h ↦ ?_⟩
  obtain rfl | hr := hr.eq_or_lt
  · have hs : (s : ℂ) • X = 0 := by
      simpa [htr] using h.trace_eq_zero_iff
    simp [Complex.ofReal_eq_zero.1 ((smul_eq_zero.1 hs).resolve_right hX0)]
  · rw [← div_le_iff₀ hr]
    refine le_csSup hbdd ?_
    have := h.smul (a := ((r⁻¹ : ℝ) : ℂ)) (by exact_mod_cast (inv_pos.2 hr).le)
    rwa [smul_add, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hr.ne', Complex.ofReal_one, one_smul, inv_mul_eq_div] at this

/-- The positive semidefinite matrices in a space `V` of dimension at most two are the nonnegative
combinations of two of them, with coefficients given by linear functionals. -/
private theorem exists_generators_of_finrank_le_two [Finite n]
    (V : Submodule ℂ (Matrix n n ℂ))
    (hV : Module.finrank ℂ V ≤ 2) :
    ∃ (σ : Fin 2 → Matrix n n ℂ) (φ : Fin 2 → Matrix n n ℂ →ₗ[ℂ] ℂ),
      (∀ t, σ t ∈ V ∧ (σ t).PosSemidef) ∧
      ∀ Z ∈ V, Z.PosSemidef → (∀ t, 0 ≤ φ t Z) ∧ Z = ∑ t, φ t Z • σ t := by
  classical
  have := Fintype.ofFinite n
  by_cases h : ∃ G ∈ V, G.PosSemidef ∧ ∀ Z ∈ V, Z.PosSemidef → Z = Z.trace • G
  · obtain ⟨G, hGV, hG, h⟩ := h
    refine ⟨![G, 0], ![traceLinearMap n ℂ ℂ, 0], ?_, fun Z hZV hZ ↦ ⟨?_, ?_⟩⟩
    · simp [Fin.forall_fin_two, hGV, hG, PosSemidef.zero]
    · simp [Fin.forall_fin_two, hZ.trace_nonneg]
    · simpa using h Z hZV hZ
  push Not at h
  obtain ⟨Z₁, hZ₁V, hZ₁, hZ₁0⟩ := h 0 V.zero_mem PosSemidef.zero
  rw [smul_zero] at hZ₁0
  have ht₁ : Z₁.trace ≠ 0 := fun h ↦ hZ₁0 (hZ₁.trace_eq_zero_iff.1 h)
  let G := Z₁.trace⁻¹ • Z₁
  have hGV : G ∈ V := V.smul_mem _ hZ₁V
  have hG : G.PosSemidef := hZ₁.smul (inv_nonneg.2 hZ₁.trace_nonneg)
  have hGt : G.trace = 1 := by simp [G, trace_smul, ht₁]
  obtain ⟨Z₀, hZ₀V, hZ₀, hne⟩ := h G hGV hG
  let X := Z₀ - Z₀.trace • G
  have hreal {Z : Matrix n n ℂ} (hZ : Z.PosSemidef) : ((Z.trace.re : ℝ) : ℂ) = Z.trace :=
    (Complex.eq_re_of_ofReal_le hZ.trace_nonneg).symm
  have hXV : X ∈ V := V.sub_mem hZ₀V (V.smul_mem _ hGV)
  have hX0 : X ≠ 0 := sub_ne_zero.2 hne
  have hXt : X.trace = 0 := by simp [X, trace_sub, trace_smul, hGt]
  have hX : X.IsHermitian := hZ₀.isHermitian.sub (hG.smul hZ₀.trace_nonneg).isHermitian
  obtain ⟨b, hb, hbmax⟩ := hG.exists_max_add_smul hX hXt hX0
  obtain ⟨a, ha, hamax⟩ := hG.exists_max_add_smul hX.neg (by simp [hXt]) (neg_ne_zero.2 hX0)
  have hb0 : 0 < b := by
    have h1 := hbmax Z₀.trace.re 1 (Complex.nonneg_iff.1 hZ₀.trace_nonneg).1
      (by simpa [hreal hZ₀, X] using hZ₀)
    exact pos_of_mul_pos_left (one_pos.trans_le h1) (Complex.nonneg_iff.1 hZ₀.trace_nonneg).1
  have ha0 : 0 ≤ a := by simpa using hamax 1 0 zero_le_one (by simpa using hG)
  have hc : (X * X).trace ≠ 0 := by
    simpa only [hX.eq] using (trace_conjTranspose_mul_self_eq_zero_iff (A := X)).not.2 hX0
  -- the coordinate along `X`, which vanishes at `G`
  let ψ : Matrix n n ℂ →ₗ[ℂ] ℂ := (X * X).trace⁻¹ •
    (traceLinearMap n ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ X - (X * G).trace • traceLinearMap n ℂ ℂ)
  have hψG : ψ G = 0 := by simp [ψ, hGt]
  have hψX : ψ X = 1 := by simp [ψ, hXt, hc]
  have hspan : Submodule.span ℂ (Set.range ![G, X]) = V := by
    refine LinearIndependent.span_range_eq_of_finrank_le ?_ (by simp [Fin.forall_fin_two, *])
      (by simpa using hV)
    refine LinearIndependent.pair_iff.2 fun s t h ↦ ?_
    have h1 := congrArg trace h
    have h2 := congrArg ψ h
    simp only [trace_add, trace_smul, hGt, hXt, trace_zero, map_add, map_smul, hψG, hψX,
      map_zero, smul_eq_mul] at h1 h2
    exact ⟨by simpa using h1, by simpa using h2⟩
  have hcoord {Z : Matrix n n ℂ} (hZ : Z ∈ V) : Z = Z.trace • G + ψ Z • X := by
    rw [← hspan] at hZ
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hZ
    simp [Fin.sum_univ_two, trace_add, trace_smul, hGt, hXt, hψG, hψX]
  have hab : ((a + b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  refine ⟨![G + (a : ℂ) • -X, G + (b : ℂ) • X],
    ![((a + b : ℝ) : ℂ)⁻¹ • ((b : ℂ) • traceLinearMap n ℂ ℂ - ψ),
      ((a + b : ℝ) : ℂ)⁻¹ • ((a : ℂ) • traceLinearMap n ℂ ℂ + ψ)], ?_, fun Z hZV hZ ↦ ?_⟩
  · simp only [Fin.forall_fin_two, cons_val_zero, cons_val_one]
    exact ⟨⟨V.add_mem hGV (V.smul_mem _ (V.neg_mem hXV)), ha⟩,
      V.add_mem hGV (V.smul_mem _ hXV), hb⟩
  have hZe := hcoord hZV
  obtain ⟨s, hs⟩ : ∃ s : ℝ, (s : ℂ) = ψ Z := by
    have h1 : (ψ Z • X).IsHermitian := by
      rw [show ψ Z • X = Z - Z.trace • G from eq_sub_of_add_eq' hZe.symm]
      exact hZ.isHermitian.sub (hG.smul hZ.trace_nonneg).isHermitian
    rw [IsHermitian, conjTranspose_smul, hX.eq] at h1
    exact ⟨_, Complex.conj_eq_iff_re.1 (smul_left_injective ℂ hX0 h1)⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (r : ℂ) = Z.trace := ⟨_, hreal hZ⟩
  have hr0 : 0 ≤ r := by simpa [← hr] using hZ.trace_nonneg
  have h1 := hbmax r s hr0 (by rwa [hr, hs, ← hZe])
  have h2 := hamax r (-s) hr0 (by
    rwa [Complex.ofReal_neg, smul_neg, neg_smul, neg_neg, hr, hs, ← hZe])
  constructor
  · simp only [Fin.forall_fin_two, cons_val_zero, cons_val_one, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.add_apply, traceLinearMap_apply, smul_eq_mul, ← hr, ← hs]
    norm_cast
    exact ⟨mul_nonneg (by positivity) (by linarith), mul_nonneg (by positivity) (by linarith)⟩
  · conv_lhs => rw [hZe]
    simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.add_apply, traceLinearMap_apply, smul_eq_mul]
    push_cast at hab ⊢
    match_scalars <;> field_simp <;> ring

/-- **Two right factors for a whole space.** Let `V` be a space of matrices of dimension at most
two. There are positive semidefinite `σ₀, σ₁` in `V` such that every positive semidefinite
bipartite matrix with all its blocks in `V` is `τ₀ ⊗ σ₀ + τ₁ ⊗ σ₁` with positive semidefinite
`τ₀, τ₁`. The factors `σ₀, σ₁` depend only on `V`; compare the remark on fixed local matrices in
the proof of arXiv:1903.05373, Theorem 2. -/
theorem exists_posSemidef_pair_of_finrank_le_two [Finite m] [Finite n]
    (V : Submodule ℂ (Matrix n n ℂ))
    (hV : Module.finrank ℂ V ≤ 2) :
    ∃ σ : Fin 2 → Matrix n n ℂ, (∀ t, σ t ∈ V ∧ (σ t).PosSemidef) ∧
      ∀ ρ : Matrix (m × n) (m × n) ℂ, ρ.PosSemidef → (∀ i j, operatorBlock ρ i j ∈ V) →
        ∃ τ : Fin 2 → Matrix m m ℂ, (∀ t, (τ t).PosSemidef) ∧ ρ = ∑ t, τ t ⊗ₖ σ t := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  obtain ⟨σ, φ, hσ, hφ⟩ := exists_generators_of_finrank_le_two V hV
  refine ⟨σ, hσ, fun ρ hρ hblock ↦ ?_⟩
  -- the contraction of `ρ` with a vector `w` of the left factor
  let C (w : m → ℂ) : Matrix n n ℂ := ∑ i, ∑ j, (star (w i) * w j) • operatorBlock ρ i j
  have hCV (w) : C w ∈ V := V.sum_mem fun i _ ↦ V.sum_mem fun j _ ↦ V.smul_mem _ (hblock i j)
  have hC (w) : (C w).PosSemidef := by
    convert hρ.conjTranspose_mul_mul_same (of fun (p : m × n) l ↦ if p.2 = l then w p.1 else 0)
    ext k l
    simp only [C, Matrix.sum_apply, Matrix.smul_apply, operatorBlock_apply, smul_eq_mul,
      Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type, apply_ite star,
      star_zero, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hquad (w : m → ℂ) (A : Matrix m m ℂ) :
      star w ⬝ᵥ A *ᵥ w = ∑ i, ∑ j, star (w i) * w j * A i j := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  let τ (t : Fin 2) : Matrix m m ℂ := of fun i j ↦ φ t (operatorBlock ρ i j)
  have hτ (t w) : star w ⬝ᵥ τ t *ᵥ w = φ t (C w) := by
    simp [hquad, C, τ, map_sum]
  refine ⟨τ, fun t ↦ posSemidef_iff_dotProduct_mulVec_of_complex.2 fun w ↦ ?_, ?_⟩
  · rw [hτ]
    exact (hφ _ (hCV w) (hC w)).1 t
  -- the two sides have the same contractions, hence the same entries
  ext ⟨i, k⟩ ⟨j, l⟩
  have h0 : (of fun i j ↦ ρ (i, k) (j, l) - ∑ t, τ t i j * σ t k l) = (0 : Matrix m m ℂ) := by
    refine eq_zero_of_forall_star_dotProduct_mulVec_eq_zero fun w ↦ ?_
    have h1 := congrFun (congrFun (hφ _ (hCV w) (hC w)).2 k) l
    simp only [← hτ, hquad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h1
    simp only [C, Matrix.sum_apply, Matrix.smul_apply, operatorBlock_apply, smul_eq_mul] at h1
    simpa only [hquad, of_apply, mul_sub, Finset.sum_sub_distrib, sub_eq_zero, Fin.sum_univ_two,
      mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc] using h1
  simpa [Matrix.sum_apply, sub_eq_zero] using congrFun (congrFun h0 i) j

/-- **Operator Schmidt rank two implies separability** (arXiv:1903.05373, Theorem 1). A positive
semidefinite bipartite matrix that is a sum of two product terms, with arbitrary factors, is a sum
of two product terms with positive semidefinite factors. -/
theorem PosSemidef.exists_posSemidef_factors_of_operatorSchmidtRank_le_two
    [Fintype m] [Finite n] {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.PosSemidef)
    (h : operatorSchmidtRank ρ ≤ 2) :
    ∃ (τ : Fin 2 → Matrix m m ℂ) (σ : Fin 2 → Matrix n n ℂ),
      (∀ t, (τ t).PosSemidef ∧ (σ t).PosSemidef) ∧ ρ = ∑ t, τ t ⊗ₖ σ t := by
  rw [operatorSchmidtRank_eq_finrank_operatorBlockSpan] at h
  obtain ⟨σ, hσ, H⟩ := exists_posSemidef_pair_of_finrank_le_two (m := m) _ h
  obtain ⟨τ, hτ, hρτ⟩ := H ρ hρ fun i j ↦ Submodule.subset_span ⟨(i, j), rfl⟩
  exact ⟨τ, σ, fun t ↦ ⟨hτ t, (hσ t).2⟩, hρτ⟩

/-- A positive semidefinite matrix of operator Schmidt rank at most two is separable
(arXiv:1903.05373, Theorem 1). -/
theorem PosSemidef.isSeparable_of_operatorSchmidtRank_le_two {d d' : ℕ}
    {ρ : Matrix (Fin d × Fin d') (Fin d × Fin d') ℂ} (hρ : ρ.PosSemidef)
    (h : operatorSchmidtRank ρ ≤ 2) : IsSeparable ρ :=
  let ⟨τ, σ, hτσ, hρτ⟩ := hρ.exists_posSemidef_factors_of_operatorSchmidtRank_le_two h
  ⟨Fin 2, inferInstance, τ, σ, hτσ, hρτ⟩

/-- **A completely positive map whose image has dimension at most two is entanglement breaking**
(arXiv:1903.05373, corollary on channels of rank two and the note after it). -/
theorem isEntanglementBreaking_of_finrank_range_le_two {a b : ℕ}
    {T : Matrix (Fin a) (Fin a) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ} (hT : IsCPMap T)
    (h : Module.finrank ℂ (LinearMap.range T) ≤ 2) : IsEntanglementBreaking T := by
  refine isEntanglementBreaking_of_isSeparable_choiMatrix
    (((ChoiRectangular.isCPMap_iff_choiMatrix_posSemidef T).1
      hT).isSeparable_of_operatorSchmidtRank_le_two (le_trans ?_ h))
  let B := Module.finBasis ℂ (LinearMap.range T)
  have hB : Submodule.span ℂ (Set.range fun t ↦ (B t : Matrix (Fin b) (Fin b) ℂ)) =
      LinearMap.range T := by
    have := congrArg (Submodule.map (LinearMap.range T).subtype) B.span_eq
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at this
  obtain ⟨A, hA⟩ := exists_right_factors_of_left_blocks_mem_span (ChoiRectangular.choiMatrix T)
    (fun t ↦ (B t : Matrix (Fin b) (Fin b) ℂ)) fun i j ↦ by
      rw [hB]
      exact ⟨bipartiteSlice (omegaProj a) i j, by
        ext k l; exact (ChoiRectangular.choiMatrix_apply ..).symm⟩
  exact operatorSchmidtRank_le_of_hasOperatorSchmidtDecomposition ⟨_, A, hA⟩

/-- **A nonnegative matrix of rank at most two has nonnegative rank at most two**
(arXiv:1903.05373, proposition on nonnegative matrices, from Fawzi, Gouveia, Parrilo, Robinson and
Thomas): the case of diagonal matrices in the theorem on operator Schmidt rank two. -/
theorem exists_nonneg_factors_of_rank_le_two [Finite m] [Finite n] {M : Matrix m n ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (h : M.rank ≤ 2) :
    ∃ (W : Matrix m (Fin 2) ℝ) (H : Matrix (Fin 2) n ℝ),
      (∀ i t, 0 ≤ W i t) ∧ (∀ t j, 0 ≤ H t j) ∧ M = W * H := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  let C : Matrix m n ℂ := M.map (algebraMap ℝ ℂ)
  let ρ : Matrix (m × n) (m × n) ℂ := diagonal fun p ↦ C p.1 p.2
  have hρ : ρ.PosSemidef := PosSemidef.diagonal fun p ↦ Complex.zero_le_real.2 (hM p.1 p.2)
  have hr : operatorSchmidtRank ρ ≤ 2 := by
    refine le_trans ?_ ((rank_map_algebraMap (L := ℂ) M).le.trans h)
    rw [operatorSchmidtRank_eq_finrank_operatorBlockSpan, ← finrank_span_range_row]
    refine (Submodule.finrank_mono (Submodule.span_le.2 ?_)).trans
      (Submodule.finrank_map_le (diagonalLinearMap n ℂ ℂ) _)
    rintro _ ⟨⟨i, j⟩, rfl⟩
    by_cases hij : i = j
    · refine ⟨_, Submodule.subset_span ⟨i, rfl⟩, ?_⟩
      ext k l
      simp [ρ, C, hij, diagonal_apply, row]
    · have h0 : operatorBlock ρ i j = 0 := by ext k l; simp [ρ, hij]
      simp only [h0, SetLike.mem_coe, Submodule.zero_mem]
  obtain ⟨τ, σ, hτσ, H⟩ := hρ.exists_posSemidef_factors_of_operatorSchmidtRank_le_two hr
  refine ⟨of fun i t ↦ (τ t i i).re, of fun t j ↦ (σ t j j).re,
    fun i t ↦ (Complex.nonneg_iff.1 (hτσ t).1.diag_nonneg).1,
    fun t j ↦ (Complex.nonneg_iff.1 (hτσ t).2.diag_nonneg).1, ?_⟩
  ext i j
  have h1 := congrArg Complex.re (congrFun (congrFun H (i, j)) (i, j))
  have h2 (t) : (τ t i i).im = 0 := (Complex.nonneg_iff.1 (hτσ t).1.diag_nonneg).2.symm
  simpa [ρ, C, Matrix.sum_apply, Matrix.mul_apply, h2] using h1
end Matrix
