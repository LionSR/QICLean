/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Algebra.Matrix.TraceFormDuality
import QICLean.Kraus.Wielandt.ConfusabilitySpan

/-!
# Rank-one spectral obstruction and low-dimensional zero-error dichotomy

For a trace-preserving positivity-improving Kraus map \(E_K\) on \(M_D(\mathbb{C})\) in any
dimension \(D\), this file proves that no Hermitian matrix \(Z \in S(K)^\perp\) orthogonal to
the confusability span \(S(K)\) can have positive or negative spectral part of rank one.

When \(D \le 3\), every nonzero traceless Hermitian matrix has either a unique strictly positive
eigenvalue or a unique strictly negative eigenvalue, so the obstruction forces
\(S(K) = M_D(\mathbb{C})\) and hence \(C_0(E_K) = 0\). Passing to blocked powers yields the
unconditional regularized zero-error dichotomy at the exact positivity-improving index \(q(E)\)
for all \(1 \le D \le 3\).

**Scope restriction (general dimension \(D \ge 6\)):** the unconditional regularized dichotomy
at \(q(E)\) established here covers \(D \le 3\),
`QICLean/Kraus/Wielandt/ConfusabilityMultiShotBound.lean` extends all-shot and regularized
vanishing to \(\operatorname{codim}_{\mathbb{C}} S(K^{[n]}) \le 8\) (equivalently
\(\dim_{\mathbb{C}} S(K^{[n]}) \ge D^2 - 8\)) in every dimension, and
`QICLean/Kraus/Wielandt/ConfusabilityKrausRankBound.lean` closes all-shot and regularized
vanishing unconditionally for all \(D \le 5\) (including the regularized dichotomy at \(q(E)\)
for \(1 \le D \le 5\)) and two-shot vanishing unconditionally for all \(D \le 7\) (with
\(\dim_{\mathbb{C}} S(K^{[n]})^\perp \le (D - 2)^2 + 1 - \lfloor\sqrt{2D - 2}\rfloor\) for
\(D \ge 3\)). Regularized vanishing in the intermediate window \(q(E) \le n < i(K)\) when
\(D \ge 6\) and \(\dim_{\mathbb{C}} S(K^{[n]}) \le D^2 - 9\) (with non-commuting
\(S(K^{[n]})^\perp\) of dimension at least \(9\), and \(k = 2\) open only for \(D \ge 8\) with
\(\operatorname{codim}_{\mathbb{C}} S(K^{[n]}) \ge 24\)) remains open; see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.card_pos_eigenvalues_ne_one_of_orth_confusabilitySpan`: no Hermitian matrix in
  \(S(K)^\perp\) has exactly one positive or exactly one negative eigenvalue when \(E_K\) is
  trace-preserving and positivity-improving.
* `Kraus.confusabilitySpan_eq_top_of_isPositivityImproving_of_le_three`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_of_isPositivityImproving_of_le_three`: full
  confusability span and \(C_0(E_K) = 0\) for all trace-preserving positivity-improving channels
  with \(D \le 3\).
* `Kraus.regularizedZeroError_dichotomy_positivityImprovingIndex_of`,
  `Kraus.regularizedZeroError_dichotomy_positivityImprovingIndex_of_le_three`: parameterized
  regularized zero-error dichotomy at \(q(E)\) and its unconditional instantiation for
  \(1 \le D \le 3\).

## References

* R. Duan, *Super-Activation of Zero-Error Capacity of Noisy Quantum Channels*,
  arXiv:0906.2527, Lemma 1.
* T. S. Cubitt, J. Chen, A. W. Harrow, *Superactivation of the asymptotic zero-error classical
  capacity of a quantum channel*, arXiv:0906.2547.
* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix

namespace Kraus

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-! ### Spectral decomposition helpers -/

private lemma hermitian_eq_sum_eigenvalues_vecMulVec {Z : Mat} (hZ : Z.IsHermitian) :
    Z = ∑ r : Fin D, ((hZ.eigenvalues r : ℝ) : ℂ) •
      vecMulVec (fun a ↦ (hZ.eigenvectorUnitary : Mat) a r)
        (star fun a ↦ (hZ.eigenvectorUnitary : Mat) a r) := by
  let U : Mat := hZ.eigenvectorUnitary
  have hspec : Z = U * Matrix.diagonal (RCLike.ofReal ∘ hZ.eigenvalues) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hZ.spectral_theorem
  conv_lhs => rw [hspec]
  ext a b
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
    Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma sum_eigenvalues_eq_zero_of_trace_eq_zero {Z : Mat} (hZ : Z.IsHermitian)
    (htr : Z.trace = 0) : ∑ r : Fin D, hZ.eigenvalues r = 0 := by
  have h1 := hZ.trace_eq_sum_eigenvalues
  rw [htr] at h1
  simpa only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_sum,
    Complex.ofReal_eq_zero] using h1.symm

private lemma trace_conjTranspose_mul_mul_vecMulVec (A B : Mat) (v : Fin D → ℂ) :
    (Aᴴ * B * vecMulVec v (star v)).trace = dotProduct (star (A *ᵥ v)) (B *ᵥ v) := by
  rw [Matrix.trace_mul_comm, Matrix.trace_vecMulVec_mul, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

private lemma dotProduct_star_self_eq_sum_norm_sq {n : Type*} [Fintype n] (v : n → ℂ) :
    dotProduct (star v) v = ((∑ a : n, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-! ### Rank-one spectral obstruction in \(S(K)^\perp\) -/

private lemma not_card_pos_eq_one_of_weighted_spread_zero {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (e : Fin D → Fin D → ℂ)
    (horth_e : ∀ r s : Fin D, dotProduct (star (e r)) (e s) = if r = s then 1 else 0)
    (f : Fin D → ℝ) (hf_sum : ∑ r : Fin D, f r = 0)
    (hquad : ∀ c : ι → ℂ,
      ∑ r : Fin D, f r * (∑ a : Fin D, ‖(∑ i : ι, c i • (K i *ᵥ e r)) a‖ ^ 2) = 0) :
    (Finset.univ.filter fun r : Fin D ↦ 0 < f r).card ≠ 1 := by
  classical
  intro hcard1
  obtain ⟨r₀, hr₀set⟩ := Finset.card_eq_one.mp hcard1
  have hr₀pos : 0 < f r₀ :=
    (Finset.mem_filter.mp (show r₀ ∈ Finset.univ.filter (fun r : Fin D ↦ 0 < f r) from
      hr₀set ▸ Finset.mem_singleton_self r₀)).2
  have hle0_of_ne : ∀ r : Fin D, r ≠ r₀ → f r ≤ 0 := fun r hr ↦ by
    by_contra hpos; push Not at hpos
    exact hr (Finset.mem_singleton.mp
      (hr₀set ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ r, hpos⟩))
  obtain ⟨r₁, hr₁neg⟩ : ∃ r₁ : Fin D, f r₁ < 0 := by
    by_contra hall; push Not at hall
    have := Finset.sum_pos' (fun r _ ↦ hall r) ⟨r₀, Finset.mem_univ r₀, hr₀pos⟩
    linarith
  have hr₁ne : r₁ ≠ r₀ := fun h ↦ by subst h; linarith
  let L : (Fin D → ℂ) → ((ι → ℂ) →ₗ[ℂ] (Fin D → ℂ)) := fun x ↦
    { toFun := fun c ↦ ∑ i : ι, c i • (K i *ᵥ x)
      map_add' := fun c d ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun s c ↦ by simp [Finset.smul_sum, smul_smul] }
  have hker : LinearMap.ker (L (e r₀)) ≤ LinearMap.ker (L (e r₁)) := by
    intro c hc; rw [LinearMap.mem_ker] at hc ⊢
    have hq := hquad c
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)] at hq
    have hc' : ∑ i : ι, c i • (K i *ᵥ e r₀) = 0 := hc
    rw [hc'] at hq; simp only [Pi.zero_apply, norm_zero, zero_pow two_ne_zero,
      Finset.sum_const_zero, mul_zero, zero_add] at hq
    have hsum_neg : ∑ r ∈ Finset.univ.erase r₀,
        (-f r) * (∑ a : Fin D, ‖(L (e r) c) a‖ ^ 2) = 0 := by
      simp only [neg_mul, Finset.sum_neg_distrib, neg_eq_zero]; exact hq
    have hterm1 := (Finset.sum_eq_zero_iff_of_nonneg fun r hr ↦
      mul_nonneg (neg_nonneg.mpr (hle0_of_ne r (Finset.ne_of_mem_erase hr)))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hsum_neg r₁
      (Finset.mem_erase.mpr ⟨hr₁ne, Finset.mem_univ r₁⟩)
    have hsq0 : ∑ a : Fin D, ‖(L (e r₁) c) a‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hterm1).resolve_left (neg_pos.mpr hr₁neg).ne'
    ext a; exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq0 a (Finset.mem_univ a)))
  have hrange_eq_top : ∀ x : Fin D → ℂ, x ≠ 0 → LinearMap.range (L x) = ⊤ := by
    intro x hx
    have hspread : vectorSpreadSpan K x 1 = ⊤ :=
      (isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan K 1).mp
        (by simpa only [pow_one] using hPI) x hx
    rw [eq_top_iff, ← hspread, vectorSpreadSpan, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    exact ⟨Pi.single (w 0) (1 : ℂ), by simp [L, evalWord, List.ofFn_succ]⟩
  have he₀ne : e r₀ ≠ 0 := fun h0 ↦ by have := horth_e r₀ r₀; simp [h0] at this
  obtain ⟨R, hR⟩ :=
    (L (e r₀)).exists_rightInverse_of_surjective (hrange_eq_top (e r₀) he₀ne)
  let T : Module.End ℂ (Fin D → ℂ) := (L (e r₁)).comp R
  have hT_factor : ∀ c : ι → ℂ, T (L (e r₀) c) = L (e r₁) c := fun c ↦ by
    have hd : L (e r₁) (R (L (e r₀) c) - c) = 0 := hker <| by
      rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hR, LinearMap.id_apply, sub_self]
    exact sub_eq_zero.mp (map_sub (L (e r₁)) _ _ ▸ hd)
  have : Nontrivial (Fin D → ℂ) := ⟨⟨e r₀, 0, he₀ne⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  let S : Module.End ℂ (Fin D → ℂ) := T - μ • LinearMap.id
  have hS_range_ne_top : LinearMap.range S ≠ ⊤ := fun htop ↦
    hv.2 (((LinearMap.injective_iff_surjective (f := S)).mpr (LinearMap.range_eq_top.mp htop))
      (by simp [S, hv.apply_eq_smul]))
  let w : Fin D → ℂ := e r₁ - μ • e r₀
  have hwne : w ≠ 0 := fun hw0 ↦ by
    have hdot : dotProduct (star (e r₁)) w = 1 := by
      simp [w, dotProduct_sub, dotProduct_smul, horth_e r₁ r₁, horth_e r₁ r₀, hr₁ne]
    rw [hw0, dotProduct_zero] at hdot; exact zero_ne_one hdot
  have hLw_le : LinearMap.range (L w) ≤ LinearMap.range S := by
    rintro _ ⟨c, rfl⟩; refine ⟨L (e r₀) c, ?_⟩
    dsimp only [S]
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hT_factor]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, w, Matrix.mulVec_sub, Matrix.mulVec_smul,
      smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
  exact hS_range_ne_top (top_unique (hrange_eq_top w hwne ▸ hLw_le))

/-- **No rank-one positive or negative spectral part in \(S(K)^\perp\) (all dimensions).**
If \(K\) is a trace-preserving Kraus family whose channel \(E_K\) is positivity-improving, then
no Hermitian matrix \(Z\) orthogonal to the confusability span \(S(K)\) has exactly one positive
eigenvalue or exactly one negative eigenvalue. -/
theorem card_pos_eigenvalues_ne_one_of_orth_confusabilitySpan {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hTP : IsTP K) (hPI : IsPositivityImproving (mapLM K))
    {Z : Mat} (hZ : Z.IsHermitian)
    (hZorth : ∀ X ∈ confusabilitySpan K, (X * Z).trace = 0) :
    (Finset.univ.filter fun r : Fin D ↦ 0 < hZ.eigenvalues r).card ≠ 1 ∧
      (Finset.univ.filter fun r : Fin D ↦ hZ.eigenvalues r < 0).card ≠ 1 := by
  let U : Mat := hZ.eigenvectorUnitary
  let e : Fin D → Fin D → ℂ := fun r a ↦ U a r
  have horth_e : ∀ r s : Fin D, dotProduct (star (e r)) (e s) = if r = s then 1 else 0 := by
    intro r s
    have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hZ.eigenvectorUnitary.property
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, dotProduct, e] using
      congrFun (congrFun hUhU r) s
  have hf_sum : ∑ r : Fin D, hZ.eigenvalues r = 0 :=
    sum_eigenvalues_eq_zero_of_trace_eq_zero hZ
      (by simpa using hZorth 1 (one_mem_confusabilitySpan_of_isTP K hTP))
  have hZeq : Z =
      ∑ r : Fin D, ((hZ.eigenvalues r : ℝ) : ℂ) • vecMulVec (e r) (star (e r)) :=
    hermitian_eq_sum_eigenvalues_vecMulVec hZ
  have hpair : ∀ i j : ι,
      ∑ r : Fin D, ((hZ.eigenvalues r : ℝ) : ℂ) *
        dotProduct (star (K i *ᵥ e r)) (K j *ᵥ e r) = 0 := by
    intro i j
    have h0 := hZorth (confusabilityKraus K (i, j)) (Submodule.subset_span ⟨(i, j), rfl⟩)
    rw [hZeq] at h0
    simpa only [confusabilityKraus, Finset.mul_sum, Matrix.mul_smul, trace_sum, Matrix.trace_smul,
      smul_eq_mul, trace_conjTranspose_mul_mul_vecMulVec] using h0
  have hquad : ∀ c : ι → ℂ,
      ∑ r : Fin D, hZ.eigenvalues r *
        (∑ a : Fin D, ‖(∑ i : ι, c i • (K i *ᵥ e r)) a‖ ^ 2) = 0 := fun c ↦ by
    have hC : ∑ r : Fin D, ((hZ.eigenvalues r : ℝ) : ℂ) *
        dotProduct (star (∑ i : ι, c i • (K i *ᵥ e r)))
          (∑ j : ι, c j • (K j *ᵥ e r)) = 0 := by
      have hexp : ∀ r : Fin D,
          dotProduct (star (∑ i : ι, c i • (K i *ᵥ e r)))
            (∑ j : ι, c j • (K j *ᵥ e r)) =
            ∑ i : ι, ∑ j : ι, star (c i) * c j *
              dotProduct (star (K i *ᵥ e r)) (K j *ᵥ e r) := fun r ↦ by
        rw [star_sum, sum_dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [dotProduct_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
      simp_rw [hexp, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hfactor : ∑ r : Fin D, ((hZ.eigenvalues r : ℝ) : ℂ) *
          (star (c i) * c j * dotProduct (star (K i *ᵥ e r)) (K j *ᵥ e r)) =
          star (c i) * c j * ∑ r : Fin D, ((hZ.eigenvalues r : ℝ) : ℂ) *
            dotProduct (star (K i *ᵥ e r)) (K j *ᵥ e r) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hfactor, hpair i j, mul_zero]
    simp_rw [dotProduct_star_self_eq_sum_norm_sq] at hC; exact_mod_cast hC
  refine ⟨not_card_pos_eq_one_of_weighted_spread_zero K hPI e horth_e hZ.eigenvalues hf_sum hquad,
    ?_⟩
  have hneg := not_card_pos_eq_one_of_weighted_spread_zero K hPI e horth_e
    (fun r ↦ -hZ.eigenvalues r) (by simp [hf_sum])
    (fun c ↦ by simp only [neg_mul, Finset.sum_neg_distrib, neg_eq_zero]; exact hquad c)
  simpa only [Left.neg_pos_iff] using hneg

/-! ### Unconditional \(D \le 3\) resolution -/

private lemma card_pos_ge_one_of_sum_eq_zero_of_ne_zero {f : Fin D → ℝ}
    (hsum : ∑ r : Fin D, f r = 0) (hne : ∃ r : Fin D, f r ≠ 0) :
    1 ≤ (Finset.univ.filter fun r : Fin D ↦ 0 < f r).card := by
  refine Finset.card_pos.mpr ?_
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hle0 : ∀ r : Fin D, f r ≤ 0 := fun r ↦ by
    by_contra hlt; push Not at hlt
    exact Finset.notMem_empty r (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlt⟩)
  obtain ⟨r₀, hr₀⟩ := hne
  have hpos : 0 < ∑ r : Fin D, (-f r) := Finset.sum_pos' (fun r _ ↦ neg_nonneg.mpr (hle0 r))
    ⟨r₀, Finset.mem_univ r₀, neg_pos.mpr (lt_of_le_of_ne (hle0 r₀) hr₀)⟩
  simp only [Finset.sum_neg_distrib, hsum, neg_zero] at hpos; exact lt_irrefl 0 hpos

/-- **Full confusability span for positivity-improving channels with \(D \le 3\).**
Every trace-preserving positivity-improving finite Kraus family on \(M_D(\mathbb{C})\) with
\(D \le 3\) has full confusability span \(S(K) = M_D(\mathbb{C})\). -/
theorem confusabilitySpan_eq_top_of_isPositivityImproving_of_le_three (hD : D ≤ 3)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hTP : IsTP K)
    (hPI : IsPositivityImproving (mapLM K)) :
    confusabilitySpan K = ⊤ := by
  refine Matrix.eq_top_of_trace_separating fun Z hZorth ↦ ?_
  by_contra hZne
  have hZmem : Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro X hX; rw [Matrix.traceBilinForm_apply, Matrix.trace_mul_comm]; exact hZorth X hX
  obtain ⟨H, hHmem, hHH, hHne⟩ :=
    exists_hermitian_ne_zero_of_mem_orthogonal_confusabilitySpan K hZmem hZne
  have hHorth : ∀ X ∈ confusabilitySpan K, (X * H).trace = 0 :=
    (LinearMap.BilinForm.mem_orthogonal_iff).mp hHmem
  obtain ⟨hpos1, hneg1⟩ :=
    card_pos_eigenvalues_ne_one_of_orth_confusabilitySpan K hTP hPI hHH hHorth
  have hsum0 : ∑ r : Fin D, hHH.eigenvalues r = 0 :=
    sum_eigenvalues_eq_zero_of_trace_eq_zero hHH
      (by simpa using hHorth 1 (one_mem_confusabilitySpan_of_isTP K hTP))
  have hne_eig : ∃ r : Fin D, hHH.eigenvalues r ≠ 0 := by
    by_contra hall; push Not at hall; apply hHne
    rw [hermitian_eq_sum_eigenvalues_vecMulVec hHH]
    exact Finset.sum_eq_zero fun r _ ↦ by simp [hall r]
  let Spos := Finset.univ.filter fun r : Fin D ↦ 0 < hHH.eigenvalues r
  let Sneg := Finset.univ.filter fun r : Fin D ↦ hHH.eigenvalues r < 0
  have hpos_card : 1 ≤ Spos.card := card_pos_ge_one_of_sum_eq_zero_of_ne_zero hsum0 hne_eig
  have hneg_card : 1 ≤ Sneg.card := by
    have h := card_pos_ge_one_of_sum_eq_zero_of_ne_zero (f := fun r ↦ -hHH.eigenvalues r)
      (by simp [hsum0]) (hne_eig.imp fun _ hr ↦ neg_ne_zero.mpr hr)
    simpa only [Sneg, Left.neg_pos_iff] using h
  have hdisj : Disjoint Spos Sneg := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hcard_le : Spos.card + Sneg.card ≤ D := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact (Finset.card_le_univ _).trans (by simp)
  change Spos.card ≠ 1 at hpos1; change Sneg.card ≠ 1 at hneg1; omega

/-- Every trace-preserving positivity-improving channel on \(M_D(\mathbb{C})\) with \(D \le 3\)
has zero regularized zero-error classical capacity: \(C_0(E_K) = 0\). -/
theorem not_hasRegularizedZeroErrorCapacity_of_isPositivityImproving_of_le_three (hD : D ≤ 3)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hTP : IsTP K)
    (hPI : IsPositivityImproving (mapLM K)) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) :=
  not_hasRegularizedZeroErrorCapacity_of_confusabilitySpan_eq_top K
    (confusabilitySpan_eq_top_of_isPositivityImproving_of_le_three hD K hTP hPI)

open Classical in
/-- **Parameterized regularized zero-error dichotomy at the exact positivity-improving index
\(q(E)\).** For a trace-preserving finite Kraus family of Kraus rank
\(r = \dim_{\mathbb{C}} S_1(K)\) (`Module.finrank ℂ (wordSpan K 1)`) on \(M_D(\mathbb{C})\)
whose channel \(E\) has a full-rank fixed point, whenever every positivity-improving power \(E^n\)
has zero regularized zero-error classical capacity, either every power \(E^n\) has nonzero
regularized zero-error capacity, or \(E\) is irreducible and primitive with
\(q(E) \le i(K) \le (D^2 - r + 1) D^2\), \(E^{q(E)}\) is positivity-improving, and every power
\(E^n\) with \(n \ge q(E)\) satisfies \(C_0(E^n) = 0\). -/
theorem regularizedZeroError_dichotomy_positivityImprovingIndex_of
    [NeZero D] {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hTP : IsTP K)
    {ρ : Mat} (hρ : IsUnit ρ) (hρfix : mapLM K ρ = ρ)
    (hvanish : ∀ n : ℕ, IsPositivityImproving ((mapLM K) ^ n) →
      ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n)) :
    (∀ n : ℕ, HasRegularizedZeroErrorCapacity ((mapLM K) ^ n)) ∨
      (IsIrreducibleMap (mapLM K) ∧
        IsPrimitive (mapLM K) ∧
        IsPositivityImproving ((mapLM K) ^ positivityImprovingIndex (mapLM K)) ∧
        positivityImprovingIndex (mapLM K) ≤ wielandtIndex K ∧
        wielandtIndex K ≤ (D ^ 2 - krausRank K + 1) * D ^ 2 ∧
        ∀ n ≥ positivityImprovingIndex (mapLM K),
          ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n)) := by
  rcases zeroError_dichotomy_positivityImprovingIndex K hTP hρ hρfix with
    hbit | ⟨hIrr, hPrim, hPIq, hqle, hile, _⟩
  · exact Or.inl fun n ↦ hasRegularizedZeroErrorCapacity_of_hasOneShotZeroErrorBit (hbit n)
  · refine Or.inr ⟨hIrr, hPrim, hPIq, hqle, hile, fun n hn ↦ ?_⟩
    have hCh : IsChannel (mapLM K) := isChannel_mapLM K hTP
    exact hvanish n (hPIq.pow_of_ge hCh.pos hCh.tp hn)

open Classical in
/-- **Unconditional regularized zero-error dichotomy at the exact positivity-improving index
\(q(E)\) for \(D \le 3\).** For a trace-preserving finite Kraus family of Kraus rank
\(r = \dim_{\mathbb{C}} S_1(K)\) (`Module.finrank ℂ (wordSpan K 1)`) on \(M_D(\mathbb{C})\)
with \(1 \le D \le 3\) whose channel \(E\) has a full-rank fixed point, either every power
\(E^n\) has nonzero regularized zero-error classical capacity, or \(E\) is irreducible and
primitive with \(q(E) \le i(K) \le (D^2 - r + 1) D^2\), \(E^{q(E)}\) is positivity-improving,
and every power \(E^n\) with \(n \ge q(E)\) satisfies \(C_0(E^n) = 0\).
Source: arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`), proved unconditionally for
\(D \le 3\). -/
theorem regularizedZeroError_dichotomy_positivityImprovingIndex_of_le_three
    [NeZero D] (hD : D ≤ 3) {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hTP : IsTP K)
    {ρ : Mat} (hρ : IsUnit ρ) (hρfix : mapLM K ρ = ρ) :
    (∀ n : ℕ, HasRegularizedZeroErrorCapacity ((mapLM K) ^ n)) ∨
      (IsIrreducibleMap (mapLM K) ∧
        IsPrimitive (mapLM K) ∧
        IsPositivityImproving ((mapLM K) ^ positivityImprovingIndex (mapLM K)) ∧
        positivityImprovingIndex (mapLM K) ≤ wielandtIndex K ∧
        wielandtIndex K ≤ (D ^ 2 - krausRank K + 1) * D ^ 2 ∧
        ∀ n ≥ positivityImprovingIndex (mapLM K),
          ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n)) :=
  regularizedZeroError_dichotomy_positivityImprovingIndex_of K hTP hρ hρfix fun n hPIn ↦ by
    rw [← transferMap_block K n] at hPIn ⊢
    exact not_hasRegularizedZeroErrorCapacity_of_isPositivityImproving_of_le_three
      hD (block K n) (hTP.block n) hPIn

end Kraus

end
