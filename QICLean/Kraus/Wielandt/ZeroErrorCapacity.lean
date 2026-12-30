/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ZeroErrorDichotomy
public import QICLean.Kraus.Wielandt.Stochastic
import QICLean.Algebra.Matrix.MatrixSingleSpan
import QICLean.Channel.Schwarz.Closure
import Mathlib.Analysis.InnerProductSpace.Positive
import QICLean.Algebra.Hermitian.FrameOperator
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Kraus.Blocking
import QICLean.Kraus.Wielandt.Primitivity.VectorSpreadPositivity
import QICLean.Kraus.Wielandt.Primitivity.VectorSpreadToPrimitive

/-!
# Positivity-improving index and zero-error capacity dichotomies

This file develops the positivity-improving index \(q(E)\), its comparison with the
full-word-span index \(i(K)\) (Propositions 1 and 2 of Sanz, Pérez-García, Wolf and Cirac,
arXiv:0909.5347), the three-Pauli strict separation \(q(E) = 1 < 2 = i(K)\), the
source-faithful one-shot zero-error dichotomy at \(q(E)\) (Theorem 2 footnote), and
regularized (tensor-power) zero-error classical capacity vanishing for all \(n \ge i(K)\).

**Scope restriction (regularized capacity in the intermediate window):** in
`Kraus.regularizedZeroError_dichotomy_eventually`, regularized zero-error vanishing is
proved for all \(n \ge i(K)\) via full Kraus span of tensor powers. The modules
`QICLean/Kraus/Wielandt/Confusability*.lean` extend this to the window \(q(E) \le n < i(K)\):
unconditionally for \(D \le 5\)
(`Kraus.regularizedZeroError_dichotomy_positivityImprovingIndex_of_le_five`), and for \(D \ge 6\)
only under further hypotheses. See `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main definitions

* `IsPositivityImproving`, `positivityImprovingIndex`: positivity improvement and \(q(E)\).
* `tensorPowMatrix`, `tensorPowLinearMap`, `Kraus.tensorPowKraus`: \(k\)-fold tensor powers.
* `HasKShotZeroErrorBit`, `HasRegularizedZeroErrorCapacity`: \(k\)-shot and regularized
  zero-error classical transmission.
* `Kraus.threePauliKraus`: the three-Pauli qubit Kraus family.

## Main results

* `IsPositivityImproving.pow_of_ge`: persistence of positivity improvement.
* `Kraus.positivityImprovingIndex_le_wielandtIndex`: Proposition 1 of arXiv:0909.5347.
* `Kraus.stochasticFamily_indices_eq_positivePowerIndex`: Proposition 2 of arXiv:0909.5347.
* `Kraus.threePauliKraus_strict_index_separation`: \(q(E) = 1 < 2 = i(K)\).
* `Kraus.zeroError_dichotomy_positivityImprovingIndex`: one-shot dichotomy at \(q(E)\).
* `Kraus.regularizedZeroError_dichotomy_eventually`: regularized dichotomy at \(i(K)\).

## References

* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Propositions 1--2 (lines 447--499) and Theorem 2
  (lines 736--771 of `main.tex`).
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix

/-! ## Positivity-improving maps and their index -/

section PositivityImproving

variable {n : Type*}

/-- A linear map on \(M_n(\mathbb{C})\) is **positivity-improving** if it sends every
nonzero positive semidefinite matrix to a positive definite matrix.
Source: arXiv:0909.5347, Section II(a), lines 403--412. -/
def IsPositivityImproving (E : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∀ X : Matrix n n ℂ, X.PosSemidef → X ≠ 0 → (E X).PosDef

/-- On \(M_D(\mathbb{C})\) with \(D > 0\), positivity improvement is equivalent to mapping
every density matrix to a positive definite matrix. -/
theorem isPositivityImproving_iff_densityMatrices {D : ℕ}
    (E : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) :
    IsPositivityImproving E ↔ ∀ ρ ∈ densityMatrices D, (E ρ).PosDef := by
  constructor
  · intro hE ρ hρ
    refine hE ρ hρ.1 fun h0 ↦ ?_
    have htr := hρ.2; rw [h0, trace_zero] at htr; exact zero_ne_one htr
  · intro hE X hX hXne
    have htr : (0 : ℂ) < X.trace :=
      lt_of_le_of_ne hX.trace_nonneg (Ne.symm fun h ↦ hXne (hX.trace_eq_zero_iff.mp h))
    have hpd : ((X.trace)⁻¹ • E X).PosDef := by
      simpa only [map_smul] using hE _ (hX.inv_trace_smul_mem_densityMatrices hXne)
    simpa only [smul_smul, mul_inv_cancel₀ htr.ne', one_smul] using hpd.smul htr

/-- **Persistence of positivity improvement.** If \(E\) is positive and trace-preserving
and \(E^m\) is positivity-improving, then \(E^k\) is positivity-improving for every
\(k \ge m\). Source: arXiv:0909.5347, Section II(a), lines 409--412. -/
theorem IsPositivityImproving.pow_of_ge [Fintype n] {E : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hPos : IsPositiveMap E) (hTP : IsTracePreservingMap E)
    {m : ℕ} (hm : IsPositivityImproving (E ^ m)) {k : ℕ} (hmk : m ≤ k) :
    IsPositivityImproving (E ^ k) := by
  intro X hX hXne
  rw [← Nat.add_sub_of_le hmk, pow_add, mul_apply_eq_comp]
  refine hm _ (hPos.pow (k - m) X hX) fun h0 ↦ hXne (hX.trace_eq_zero_iff.mp ?_)
  rw [← hTP.pow (k - m) X, h0, trace_zero]

/-- The positivity-improving index \(q(E)\): the least \(q\) for which \(E^q\) is
positivity-improving (or \(0\) when no power is positivity-improving).
Source: arXiv:0909.5347, Section II(a), lines 408--409. -/
def positivityImprovingIndex (E : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : ℕ :=
  sInf {q : ℕ | IsPositivityImproving (E ^ q)}

/-- If some iterate of \(E\) is positivity-improving, then the iterate at
`positivityImprovingIndex E` is positivity-improving. -/
theorem isPositivityImproving_pow_positivityImprovingIndex
    {E : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (h : ∃ q : ℕ, IsPositivityImproving (E ^ q)) :
    IsPositivityImproving (E ^ positivityImprovingIndex E) :=
  Nat.sInf_mem (s := {q : ℕ | IsPositivityImproving (E ^ q)}) h

/-- Every positivity-improving iterate bounds `positivityImprovingIndex E` from above. -/
theorem positivityImprovingIndex_le (E : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    {q : ℕ} (hq : IsPositivityImproving (E ^ q)) :
    positivityImprovingIndex E ≤ q :=
  Nat.sInf_le hq

/-- For a positive trace-preserving map with a positivity-improving iterate, every power
at or above `positivityImprovingIndex E` is positivity-improving. -/
theorem isPositivityImproving_pow_of_ge_positivityImprovingIndex [Fintype n]
    {E : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hPos : IsPositiveMap E) (hTP : IsTracePreservingMap E)
    (h : ∃ q : ℕ, IsPositivityImproving (E ^ q))
    {k : ℕ} (hk : positivityImprovingIndex E ≤ k) :
    IsPositivityImproving (E ^ k) :=
  (isPositivityImproving_pow_positivityImprovingIndex h).pow_of_ge hPos hTP hk

/-- On a finite space of dimension at least two, the identity map is not
positivity-improving. -/
theorem not_isPositivityImproving_one [Finite n] [Nontrivial n] :
    ¬ IsPositivityImproving (1 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) := by
  classical
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne n
  let X : Matrix n n ℂ := vecMulVec (Pi.single a (1 : ℂ)) (star (Pi.single a (1 : ℂ)))
  have hXne : X ≠ 0 := fun h0 ↦ by
    have h1 : X a a = 0 := by rw [h0]; rfl
    simp [X, vecMulVec_apply] at h1
  have hpd : X.PosDef := by simpa using h X (posSemidef_vecMulVec_self_star _) hXne
  have hdiag : (0 : ℂ) < X b b := hpd.diag_pos (i := b)
  have hzero : X b b = 0 := by simp [X, vecMulVec_apply, Pi.single_eq_of_ne hab.symm]
  exact lt_irrefl _ (hzero ▸ hdiag)

end PositivityImproving

/-! ## Propositions 1--2 and the three-Pauli strict separation -/

namespace Kraus

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- A finite Kraus-map iterate is positivity-improving if and only if its fixed-length
vector spread is full for every nonzero vector.
Source: arXiv:0909.5347, Section II(a), lines 394--408. -/
theorem isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan {ι : Type*} [Fintype ι]
    (K : ι → Mat) (q : ℕ) :
    IsPositivityImproving ((mapLM K) ^ q) ↔
      ∀ φ : Fin D → ℂ, φ ≠ 0 → vectorSpreadSpan K φ q = ⊤ := by
  constructor
  · intro hPI φ hφ
    have hne : vecMulVec φ (star φ) ≠ 0 := fun h0 ↦ hφ <| funext fun i ↦ by
      have hii : φ i * star (φ i) = 0 := by
        simpa [vecMulVec_apply] using congrFun (congrFun h0 i) i
      exact (mul_eq_zero.mp hii).elim id fun hs ↦ by simpa using congrArg star hs
    have hpd := hPI (vecMulVec φ (star φ)) (posSemidef_vecMulVec_self_star φ) hne
    rw [mapLM_pow_rankOne_eq_sum] at hpd
    exact (Matrix.posDef_sum_vecMulVec_iff_span_eq_top _).mp hpd
  · intro hspread X hX hXne
    exact mapLM_pow_positivityImproving_of_vectorSpreadSpan_eq_top K hspread hX hXne

/-- **Proposition 1 of arXiv:0909.5347.** For every trace-preserving finite Kraus family,
the positivity-improving index is bounded above by the full-word-span index:
\(q(E_K) \le i(K)\). Source: arXiv:0909.5347, Proposition 1, lines 447--458. -/
theorem positivityImprovingIndex_le_wielandtIndex [NeZero D] {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hTP : IsTP K) :
    positivityImprovingIndex (mapLM K) ≤ wielandtIndex K := by
  by_cases hEx : ∃ q : ℕ, IsPositivityImproving ((mapLM K) ^ q)
  · obtain ⟨q, hq⟩ := hEx
    have hspread := (isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan K q).mp hq
    have hFull : IsNormal K := isNormal_of_isIrreducibleMap_of_isPrimitive K hTP
      (isIrreducibleMap_mapLM_of_vectorSpreadSpan_eq_top K hspread)
      (isPrimitive_mapLM_of_isTP_of_vectorSpreadSpan_eq_top K hTP hspread)
    have hTop : wordSpan K (wielandtIndex K) = ⊤ :=
      hasFullWordSpanFrom_wielandtIndex K hFull _ le_rfl
    exact positivityImprovingIndex_le (mapLM K)
      ((isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan K _).mpr fun φ hφ ↦
        vectorSpreadSpan_eq_top_of_wordSpan_eq_top K hTop φ hφ)
  · have hemp : {q : ℕ | IsPositivityImproving ((mapLM K) ^ q)} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun q hq ↦ hEx ⟨q, hq⟩
    simp [positivityImprovingIndex, hemp]

/-- **Exact indices from two adjacent powers.** A full word span at step `n+1`
and failure of positivity improvement at step `n` sandwich both indices at `n+1`. -/
theorem indices_eq_succ_of_wordSpan_eq_top_of_not_isPositivityImproving
    [NeZero D] {ι : Type*} [Fintype ι] (K : ι → Mat) (hTP : IsTP K) {n : ℕ}
    (hfull : wordSpan K (n + 1) = ⊤) (hprev : ¬ IsPositivityImproving (mapLM K ^ n)) :
    positivityImprovingIndex (mapLM K) = n + 1 ∧ wielandtIndex K = n + 1 := by
  have hCh := isChannel_mapLM K hTP
  have h₁ : IsPositivityImproving (mapLM K ^ (n + 1)) :=
    (isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan _ _).mpr
      (vectorSpreadSpan_eq_top_of_wordSpan_eq_top K hfull)
  have h₂ : ¬ positivityImprovingIndex (mapLM K) ≤ n := fun h ↦ hprev
    (isPositivityImproving_pow_of_ge_positivityImprovingIndex hCh.pos hCh.tp ⟨n + 1, h₁⟩ h)
  have := positivityImprovingIndex_le_wielandtIndex K hTP
  have := wielandtIndex_le_of_wordSpan_eq_top_of_isTP K hTP hfull
  omega

/-- **Proposition 2 of arXiv:0909.5347.** For a primitive column-stochastic matrix \(a\)
with \(2 \le D\), the embedded channel \(E_a\) satisfies \(q(E_a) = p(a) = i(a)\).
Source: arXiv:0909.5347, Proposition 2, lines 478--494. -/
theorem stochasticFamily_indices_eq_positivePowerIndex (hD : 2 ≤ D)
    (a : Matrix (Fin D) (Fin D) ℝ) (ha : a ∈ Matrix.colStochastic ℝ (Fin D))
    (hPrim : ∃ n : ℕ, 0 < n ∧ ∀ i j : Fin D, 0 < (a ^ n) i j) :
    positivityImprovingIndex (mapLM (stochasticFamily a)) = a.positivePowerIndex ∧
      wielandtIndex (stochasticFamily a) = a.positivePowerIndex := by
  have : NeZero D := ⟨by omega⟩
  have : Nontrivial (Fin D) := Fin.nontrivial_iff_two_le.mpr hD
  have ha_nn : ∀ i j, 0 ≤ a i j := fun i j ↦ Matrix.nonneg_of_mem_colStochastic ha
  have hTP : IsTP (stochasticFamily a) := stochasticFamily_isTP a ha
  have hSetEq :
      {q : ℕ | IsPositivityImproving ((mapLM (stochasticFamily a)) ^ q)} =
        {n : ℕ | 0 < n ∧ ∀ i j : Fin D, 0 < (a ^ n) i j} := by
    ext n
    cases n with
    | zero =>
        simp only [Set.mem_ofPred_eq, pow_zero, lt_self_iff_false, false_and, iff_false]
        exact not_isPositivityImproving_one
    | succ m =>
        simp only [Set.mem_ofPred_eq, Nat.succ_pos, true_and]
        rw [isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan,
          stochasticFamily_vectorSpreadSpan_succ_iff a ha_nn m]
  have hq_eq : positivityImprovingIndex (mapLM (stochasticFamily a)) = a.positivePowerIndex := by
    rw [positivityImprovingIndex, Matrix.positivePowerIndex, hSetEq]
  have hp_mem : a.positivePowerIndex ∈ {n : ℕ | 0 < n ∧ ∀ i j : Fin D, 0 < (a ^ n) i j} :=
    Nat.sInf_mem hPrim
  have hi_le : wielandtIndex (stochasticFamily a) ≤ a.positivePowerIndex := by
    rcases Nat.exists_eq_succ_of_ne_zero hp_mem.1.ne' with ⟨m, hm⟩
    have hpos : ∀ i j : Fin D, 0 < (a ^ (m + 1)) i j := by simpa [hm] using hp_mem.2
    rw [hm]
    exact wielandtIndex_le_of_wordSpan_eq_top_of_isTP (stochasticFamily a) hTP
      ((stochasticFamily_wordSpan_succ_eq_top_iff a ha_nn m).mpr hpos)
  exact ⟨hq_eq, le_antisymm hi_le
    (hq_eq ▸ positivityImprovingIndex_le_wielandtIndex (stochasticFamily a) hTP)⟩

/-! ### Three-Pauli strict separation witness -/

/-- The three-Pauli Kraus family \((\sigma_x/\sqrt{3}, \sigma_y/\sqrt{3},
\sigma_z/\sqrt{3})\) on \(M_2(\mathbb{C})\).
Source: arXiv:0909.5347, remark after Proposition 2, lines 496--499. -/
def threePauliKraus : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => ((Real.sqrt 3 : ℂ)⁻¹) • !![0, 1; 1, 0]
  | ⟨1, _⟩ => ((Real.sqrt 3 : ℂ)⁻¹) • !![0, -Complex.I; Complex.I, 0]
  | ⟨2, _⟩ => ((Real.sqrt 3 : ℂ)⁻¹) • !![1, 0; 0, -1]

private lemma sqrt_three_sq : ((Real.sqrt 3 : ℂ)) ^ 2 = (3 : ℂ) := by
  rw [sq]; exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)

/-- The three-Pauli Kraus family is trace-preserving. -/
theorem threePauliKraus_isTP : IsTP threePauliKraus := by
  unfold IsTP; rw [Fin.sum_univ_three]; ext a b
  fin_cases a <;> fin_cases b <;>
    simp [threePauliKraus, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [sqrt_three_sq] <;> norm_num

/-- Closed-form action of the three-Pauli channel:
\(E(X) = \frac{1}{3}(2 (\operatorname{tr} X) I - X)\). -/
theorem threePauliKraus_mapLM_apply (X : Matrix (Fin 2) (Fin 2) ℂ) :
    mapLM threePauliKraus X = (3 : ℂ)⁻¹ • ((2 * X.trace) • 1 - X) := by
  rw [mapLM_apply, map_apply, Fin.sum_univ_three]; ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
    smul_eq_mul, threePauliKraus]
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    ring_nf <;> simp [sqrt_three_sq] <;> ring

/-- The three-Pauli channel is unital, so the identity matrix is a full-rank fixed point. -/
theorem threePauliKraus_mapLM_one : mapLM threePauliKraus 1 = 1 := by
  rw [threePauliKraus_mapLM_apply]; ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.trace, Matrix.diag] <;> norm_num

private theorem two_one_sub_posDef_of_mem_densityMatrices {ρ : Mat}
    (hρ : ρ ∈ densityMatrices D) : ((2 : ℂ) • (1 : Mat) - ρ).PosDef := by
  have hH : ρ.IsHermitian := hρ.1.isHermitian
  have htr : ∑ i : Fin D, hH.eigenvalues i = 1 := by
    have h1 := hH.trace_eq_sum_eigenvalues; rw [hρ.2] at h1
    exact_mod_cast (by simpa using h1.symm : ((∑ i : Fin D, hH.eigenvalues i : ℝ) : ℂ) = 1)
  have hdiag : (Matrix.diagonal fun i : Fin D ↦ ((2 - hH.eigenvalues i : ℝ) : ℂ)).PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i
    have hle : hH.eigenvalues i ≤ 1 := htr ▸
      Finset.single_le_sum (fun j _ ↦ hρ.1.eigenvalues_nonneg j) (Finset.mem_univ i)
    exact_mod_cast (show (0 : ℝ) < 2 - hH.eigenvalues i by linarith)
  let U : Mat := hH.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
  have hspec : ρ = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  have heq : (2 : ℂ) • (1 : Mat) - ρ =
      U * Matrix.diagonal (fun i : Fin D ↦ ((2 - hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    have h2 : (2 : ℂ) • (1 : Mat) = U * Matrix.diagonal (fun _ : Fin D ↦ (2 : ℂ)) * Uᴴ := by
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
    conv_lhs => rw [hspec, h2]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    congr 2; ext i; simp
  exact heq ▸
    hdiag.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit Unitary.isUnit_coe)

/-- The three-Pauli channel is positivity-improving in a single step. -/
theorem threePauliKraus_isPositivityImproving :
    IsPositivityImproving (mapLM threePauliKraus) := by
  rw [isPositivityImproving_iff_densityMatrices]; intro ρ hρ
  rw [threePauliKraus_mapLM_apply, hρ.2, mul_one]
  exact (two_one_sub_posDef_of_mem_densityMatrices hρ).smul (by rw [Complex.pos_iff]; norm_num)

/-- Every matrix in the one-letter span of `threePauliKraus` is traceless, so
\(S_1(\text{threePauliKraus}) \neq M_2(\mathbb{C})\). -/
theorem threePauliKraus_wordSpan_one_ne_top : wordSpan threePauliKraus 1 ≠ ⊤ := by
  intro htop
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ Submodule.span ℂ (Set.range threePauliKraus) := by
    rw [← wordSpan_one, htop]; exact Submodule.mem_top
  have htr0 : ∀ X ∈ Submodule.span ℂ (Set.range threePauliKraus), X.trace = 0 := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem _ hx =>
        obtain ⟨i, rfl⟩ := hx; fin_cases i <;> simp [threePauliKraus, Matrix.trace, Matrix.diag]
    | zero => simp
    | add _ _ _ _ hx hy => simp [hx, hy]
    | smul _ _ _ hx => simp [hx]
  have htwo := htr0 1 h1
  simp [Matrix.trace, Matrix.diag] at htwo

/-- The length-two Kraus words of `threePauliKraus` span all of \(M_2(\mathbb{C})\). -/
theorem threePauliKraus_wordSpan_two_eq_top : wordSpan threePauliKraus 2 = ⊤ := by
  rw [eq_top_iff]; intro X _
  have hscaled : ∀ (c : ℂ) (i j : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ),
      M = c • (threePauliKraus i * threePauliKraus j) → M ∈ wordSpan threePauliKraus 2 := by
    intro c i j M hM
    have hp : threePauliKraus i * threePauliKraus j =
        evalWord threePauliKraus (List.ofFn ![i, j]) := by simp [evalWord, List.ofFn_succ]
    exact hM ▸ Submodule.smul_mem _ c (hp ▸ Submodule.subset_span ⟨![i, j], rfl⟩)
  have hI : (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) ∈ wordSpan threePauliKraus 2 :=
    hscaled 3 0 0 _ (by ext a b; fin_cases a <;> fin_cases b <;>
      simp [threePauliKraus] <;> ring_nf <;> simp [sqrt_three_sq])
  have hX0 : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ wordSpan threePauliKraus 2 :=
    hscaled (-3 * Complex.I) 1 2 _ (by ext a b; fin_cases a <;> fin_cases b <;>
      simp [threePauliKraus] <;> ring_nf <;> simp [sqrt_three_sq])
  have hY0 : (!![0, -Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      wordSpan threePauliKraus 2 :=
    hscaled (-3 * Complex.I) 2 0 _ (by ext a b; fin_cases a <;> fin_cases b <;>
      simp [threePauliKraus] <;> ring_nf <;> simp [sqrt_three_sq])
  have hZ0 : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ∈ wordSpan threePauliKraus 2 :=
    hscaled (-3 * Complex.I) 0 1 _ (by ext a b; fin_cases a <;> fin_cases b <;>
      simp [threePauliKraus] <;> ring_nf <;> simp [sqrt_three_sq])
  have hdecomp : X =
      ((X 0 0 + X 1 1) / 2) • !![1, 0; 0, 1] + ((X 0 1 + X 1 0) / 2) • !![0, 1; 1, 0] +
      (Complex.I * (X 0 1 - X 1 0) / 2) • !![0, -Complex.I; Complex.I, 0] +
      ((X 0 0 - X 1 1) / 2) • !![1, 0; 0, -1] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring_nf <;> simp <;> ring
  rw [hdecomp]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ hI) (Submodule.smul_mem _ _ hX0))
    (Submodule.smul_mem _ _ hY0)) (Submodule.smul_mem _ _ hZ0)

/-- **Strict separation \(q(E) = 1 < 2 = i(K)\)** for the three-Pauli qubit channel.
Source: arXiv:0909.5347, remark after Proposition 2, lines 496--499. -/
theorem threePauliKraus_strict_index_separation :
    IsTP threePauliKraus ∧ mapLM threePauliKraus 1 = 1 ∧
      IsIrreducibleMap (mapLM threePauliKraus) ∧ IsPrimitive (mapLM threePauliKraus) ∧
      positivityImprovingIndex (mapLM threePauliKraus) = 1 ∧
      wielandtIndex threePauliKraus = 2 := by
  have hPI1 : IsPositivityImproving ((mapLM threePauliKraus) ^ 1) := by
    simpa only [pow_one] using threePauliKraus_isPositivityImproving
  have hspread := (isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan threePauliKraus 1).mp hPI1
  have hIrr := isIrreducibleMap_mapLM_of_vectorSpreadSpan_eq_top threePauliKraus hspread
  have hPrim := isPrimitive_mapLM_of_isTP_of_vectorSpreadSpan_eq_top
    threePauliKraus threePauliKraus_isTP hspread
  have hq_le := positivityImprovingIndex_le (mapLM threePauliKraus) hPI1
  have hq_ne0 : positivityImprovingIndex (mapLM threePauliKraus) ≠ 0 := fun h0 ↦
    not_isPositivityImproving_one <| by
      simpa [h0] using isPositivityImproving_pow_positivityImprovingIndex ⟨1, hPI1⟩
  have hFull :=
    isNormal_of_isIrreducibleMap_of_isPrimitive threePauliKraus threePauliKraus_isTP hIrr hPrim
  have hi_le := wielandtIndex_le_of_wordSpan_eq_top_of_isTP threePauliKraus threePauliKraus_isTP
    threePauliKraus_wordSpan_two_eq_top
  have hi_ge : 2 ≤ wielandtIndex threePauliKraus := by
    by_contra hlt
    exact threePauliKraus_wordSpan_one_ne_top
      (hasFullWordSpanFrom_wielandtIndex threePauliKraus hFull 1 (by omega))
  exact ⟨threePauliKraus_isTP, threePauliKraus_mapLM_one, hIrr, hPrim, by omega,
    le_antisymm hi_le hi_ge⟩

/-! ## Source-faithful one-shot zero-error dichotomy at \(q(E)\) -/

open Classical in
/-- **One-shot zero-error dichotomy at the exact positivity-improving index \(q(E)\).**
For a trace-preserving Kraus family of Kraus rank \(r = \dim_{\mathbb{C}} S_1(K)\) whose channel
\(E\) has a full-rank fixed point, either every power \(E^n\) transmits one bit with zero error in
a single use, or \(E^q\) is positivity-improving at \(q = q(E) \le i(K) \le (D^2 - r + 1) D^2\)
and no power \(E^n\) with \(n \ge q(E)\) transmits a one-shot zero-error bit.
Source: arXiv:0909.5347, Theorem 2 and its one-shot footnote, lines 736--771. -/
theorem zeroError_dichotomy_positivityImprovingIndex [NeZero D] {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hTP : IsTP K)
    {ρ : Mat} (hρ : IsUnit ρ) (hρfix : mapLM K ρ = ρ) :
    (∀ n : ℕ, HasOneShotZeroErrorBit ((mapLM K) ^ n)) ∨
      (IsIrreducibleMap (mapLM K) ∧
        IsPrimitive (mapLM K) ∧
        IsPositivityImproving ((mapLM K) ^ positivityImprovingIndex (mapLM K)) ∧
        positivityImprovingIndex (mapLM K) ≤ wielandtIndex K ∧
        wielandtIndex K ≤ (D ^ 2 - krausRank K + 1) * D ^ 2 ∧
        ∀ n ≥ positivityImprovingIndex (mapLM K),
          ¬ HasOneShotZeroErrorBit ((mapLM K) ^ n)) := by
  rcases forall_hasOneShotZeroErrorBit_or_isNormal K hTP hρ hρfix with hbit | ⟨hIrr, hPrim, hFull⟩
  · exact Or.inl hbit
  · right
    have hCh : IsChannel (mapLM K) := isChannel_mapLM K hTP
    have hTop := hasFullWordSpanFrom_wielandtIndex K hFull _ le_rfl
    have hEx : ∃ q : ℕ, IsPositivityImproving ((mapLM K) ^ q) :=
      ⟨wielandtIndex K, (isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan K _).mpr
        fun φ hφ ↦ vectorSpreadSpan_eq_top_of_wordSpan_eq_top K hTop φ hφ⟩
    refine ⟨hIrr, hPrim, isPositivityImproving_pow_positivityImprovingIndex hEx,
      positivityImprovingIndex_le_wielandtIndex K hTP,
      wielandtIndex_le_general K hTP hIrr hPrim, fun n hn ↦ ?_⟩
    exact not_hasOneShotZeroErrorBit_of_posDef_outputs _
      ((isPositivityImproving_iff_densityMatrices _).mp
        (isPositivityImproving_pow_of_ge_positivityImprovingIndex hCh.pos hCh.tp hEx hn))

end Kraus

/-! ## Tensor powers and regularized zero-error capacity -/

section TensorPower

variable {D k : ℕ}

/-- The \(k\)-fold Kronecker tensor product of a family of \(D \times D\) matrices. -/
def tensorPowMatrix (M : Fin k → Matrix (Fin D) (Fin D) ℂ) :
    Matrix (Fin k → Fin D) (Fin k → Fin D) ℂ :=
  Matrix.of fun x y ↦ ∏ j : Fin k, M j (x j) (y j)

@[simp] theorem tensorPowMatrix_apply (M : Fin k → Matrix (Fin D) (Fin D) ℂ)
    (x y : Fin k → Fin D) :
    tensorPowMatrix M x y = ∏ j : Fin k, M j (x j) (y j) := rfl

private theorem tensorPowMatrix_single (x y : Fin k → Fin D) :
    tensorPowMatrix (fun j : Fin k ↦ Matrix.single (x j) (y j) (1 : ℂ)) =
      Matrix.single x y (1 : ℂ) := by
  ext a b; simp only [tensorPowMatrix_apply, Matrix.single_apply]
  by_cases h : x = a ∧ y = b
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [ite_eq_right_iff.mpr (fun hc ↦ (h hc).elim)]
    have hex : ∃ j : Fin k, ¬ (x j = a j ∧ y j = b j) := by
      by_contra hall; push Not at hall
      exact h ⟨funext fun j ↦ (hall j).1, funext fun j ↦ (hall j).2⟩
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun hc ↦ (hj hc).elim)

private theorem tensorPowMatrix_update_zero (M : Fin k → Matrix (Fin D) (Fin D) ℂ) (j : Fin k) :
    tensorPowMatrix (Function.update M j 0) = 0 := by
  ext x y; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

private theorem tensorPowMatrix_update_add (M : Fin k → Matrix (Fin D) (Fin D) ℂ)
    (j : Fin k) (A B : Matrix (Fin D) (Fin D) ℂ) :
    tensorPowMatrix (Function.update M j (A + B)) =
      tensorPowMatrix (Function.update M j A) + tensorPowMatrix (Function.update M j B) := by
  ext x y; simp only [tensorPowMatrix_apply, Matrix.add_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hrest : ∀ C, ∏ i ∈ Finset.univ.erase j, Function.update M j C i (x i) (y i) =
      ∏ i ∈ Finset.univ.erase j, M i (x i) (y i) := fun C ↦
    Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [Function.update_self, Matrix.add_apply, hrest, add_mul]

private theorem tensorPowMatrix_update_smul (M : Fin k → Matrix (Fin D) (Fin D) ℂ)
    (j : Fin k) (c : ℂ) (A : Matrix (Fin D) (Fin D) ℂ) :
    tensorPowMatrix (Function.update M j (c • A)) =
      c • tensorPowMatrix (Function.update M j A) := by
  ext x y; simp only [tensorPowMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hrest : ∀ C, ∏ i ∈ Finset.univ.erase j, Function.update M j C i (x i) (y i) =
      ∏ i ∈ Finset.univ.erase j, M i (x i) (y i) := fun C ↦
    Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [Function.update_self, Matrix.smul_apply, smul_eq_mul, hrest, mul_assoc]

/-- The \(k\)-fold tensor power of a linear map \(E\) on \(M_D(\mathbb{C})\), defined
independently of any Kraus representation by its action on tensor products of matrix units. -/
def tensorPowLinearMap
    (E : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) (k : ℕ) :
    Matrix (Fin k → Fin D) (Fin k → Fin D) ℂ →ₗ[ℂ]
      Matrix (Fin k → Fin D) (Fin k → Fin D) ℂ where
  toFun X := Matrix.of fun x y ↦
    ∑ a : Fin k → Fin D, ∑ b : Fin k → Fin D,
      X a b * ∏ j : Fin k, E (Matrix.single (a j) (b j) 1) (x j) (y j)
  map_add' X Y := by ext x y; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c X := by ext x y; simp [Finset.mul_sum, mul_assoc]

/-- The \(k\)-fold tensor power of a finite Kraus family \(K\). -/
def Kraus.tensorPowKraus {ι : Type*} (K : ι → Matrix (Fin D) (Fin D) ℂ) (k : ℕ) :
    (Fin k → ι) → Matrix (Fin k → Fin D) (Fin k → Fin D) ℂ :=
  fun f ↦ tensorPowMatrix (fun j ↦ K (f j))

private lemma mul_single_one_mul_conjTranspose_apply (A : Matrix (Fin D) (Fin D) ℂ)
    (a b x y : Fin D) :
    (A * Matrix.single a b (1 : ℂ) * Aᴴ) x y = A x a * star (A y b) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, mul_ite, mul_one,
    mul_zero, ite_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hcb; simp [hcb.symm]
  · intro hb; exact (hb (Finset.mem_univ b)).elim

/-- The \(k\)-fold tensor power of a Kraus map equals the Kraus map of the \(k\)-fold
tensor-power Kraus family. -/
theorem Kraus.tensorPowLinearMap_mapLM {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (k : ℕ) :
    tensorPowLinearMap (mapLM K) k = mapLM (tensorPowKraus K k) := by
  ext X x y
  change (∑ a : Fin k → Fin D, ∑ b : Fin k → Fin D,
      X a b * ∏ j : Fin k, mapLM K (Matrix.single (a j) (b j) 1) (x j) (y j)) =
    (∑ f : Fin k → ι, tensorPowKraus K k f * X * (tensorPowKraus K k f)ᴴ) x y
  have hfactor : ∀ (a b : Fin k → Fin D),
      ∏ j : Fin k, mapLM K (Matrix.single (a j) (b j) 1) (x j) (y j) =
        ∑ f : Fin k → ι,
          (∏ j : Fin k, K (f j) (x j) (a j)) * (∏ j : Fin k, star (K (f j) (y j) (b j))) := by
    intro a b
    have hterm : ∀ j : Fin k,
        mapLM K (Matrix.single (a j) (b j) 1) (x j) (y j) =
          ∑ i : ι, K i (x j) (a j) * star (K i (y j) (b j)) := fun j ↦ by
      rw [mapLM_apply, map_apply, Matrix.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_single_one_mul_conjTranspose_apply (K i) _ _ _ _
    simp_rw [hterm]; rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun f _ ↦ Finset.prod_mul_distrib
  simp_rw [hfactor, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tensorPowKraus, tensorPowMatrix_apply,
    star_prod, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- A map **transmits one bit with zero error across \(k\) tensor copies** if two density
matrices on \((\mathbb{C}^D)^{\otimes k}\) have orthogonal outputs under \(E^{\otimes k}\). -/
def HasKShotZeroErrorBit (k : ℕ)
    (E : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) : Prop :=
  ∃ ρ₀ ρ₁ : Matrix (Fin k → Fin D) (Fin k → Fin D) ℂ,
    ρ₀.PosSemidef ∧ ρ₀.trace = 1 ∧ ρ₁.PosSemidef ∧ ρ₁.trace = 1 ∧
    (tensorPowLinearMap E k ρ₀ * tensorPowLinearMap E k ρ₁).trace = 0

/-- A map has **nonzero regularized zero-error classical capacity** (\(C_0(E) > 0\)) if
some positive tensor power \(E^{\otimes k}\) transmits at least one bit with zero error.
Its negation is \(C_0(E) = 0\). Source: arXiv:0909.5347, Section IV, lines 711--741. -/
def HasRegularizedZeroErrorCapacity
    (E : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ HasKShotZeroErrorBit k E

/-- Single-use zero-error transmission is equivalent to one-copy tensor-power transmission. -/
theorem hasOneShotZeroErrorBit_iff_hasKShotZeroErrorBit_one
    (E : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) :
    HasOneShotZeroErrorBit E ↔ HasKShotZeroErrorBit 1 E := by
  let e : (Fin 1 → Fin D) ≃ Fin D := Equiv.funUnique (Fin 1) (Fin D)
  have hsub : ∀ X : Matrix (Fin D) (Fin D) ℂ,
      tensorPowLinearMap E 1 (X.submatrix e e) = (E X).submatrix e e := by
    intro X; ext x y
    change (∑ a : Fin 1 → Fin D, ∑ b : Fin 1 → Fin D,
      X (e a) (e b) * ∏ j : Fin 1, E (Matrix.single (a j) (b j) 1) (x j) (y j)) = E X (e x) (e y)
    simp only [Fin.prod_univ_one]
    have hsum : ∑ a : Fin 1 → Fin D, ∑ b : Fin 1 → Fin D,
        X (e a) (e b) * E (Matrix.single (a 0) (b 0) 1) (x 0) (y 0) =
        ∑ i : Fin D, ∑ j : Fin D, X i j * E (Matrix.single i j 1) (x 0) (y 0) := by
      rw [← e.sum_comp]; exact Finset.sum_congr rfl fun a _ ↦ by rw [← e.sum_comp]; rfl
    rw [hsum]
    have hX : X = ∑ i : Fin D, ∑ j : Fin D, X i j • Matrix.single i j (1 : ℂ) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single X]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
    conv_rhs => rw [hX]
    simp_rw [map_sum, LinearMap.map_smul]
    simp [Matrix.sum_apply, e]
  constructor
  · rintro ⟨ρ₀, hρ₀, ρ₁, hρ₁, horth⟩
    refine ⟨ρ₀.submatrix e e, ρ₁.submatrix e e, hρ₀.1.submatrix e,
      by simpa [Matrix.trace_submatrix_equiv] using hρ₀.2, hρ₁.1.submatrix e,
      by simpa [Matrix.trace_submatrix_equiv] using hρ₁.2, ?_⟩
    rw [hsub, hsub, Matrix.submatrix_mul_equiv (E ρ₀) (E ρ₁) e e e, Matrix.trace_submatrix_equiv]
    exact horth
  · rintro ⟨ρ₀, ρ₁, h0p, h0t, h1p, h1t, horth⟩
    refine ⟨ρ₀.submatrix e.symm e.symm, ⟨h0p.submatrix e.symm,
      by simpa [Matrix.trace_submatrix_equiv] using h0t⟩,
      ρ₁.submatrix e.symm e.symm, ⟨h1p.submatrix e.symm,
      by simpa [Matrix.trace_submatrix_equiv] using h1t⟩, ?_⟩
    have h0eq : (ρ₀.submatrix e.symm e.symm).submatrix e e = ρ₀ := by ext a b; simp
    have h1eq : (ρ₁.submatrix e.symm e.symm).submatrix e e = ρ₁ := by ext a b; simp
    rw [← Matrix.trace_submatrix_equiv e, ← Matrix.submatrix_mul_equiv _ _ e e e, ← hsub, ← hsub,
      h0eq, h1eq]
    exact horth

/-- One-shot zero-error transmission implies nonzero regularized zero-error capacity. -/
theorem hasRegularizedZeroErrorCapacity_of_hasOneShotZeroErrorBit
    {E : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ}
    (h : HasOneShotZeroErrorBit E) : HasRegularizedZeroErrorCapacity E :=
  ⟨1, le_rfl, (hasOneShotZeroErrorBit_iff_hasKShotZeroErrorBit_one E).mp h⟩

/-- If \(E^{\otimes k}\) is positivity-improving, then \(E\) has no \(k\)-shot
zero-error bit. -/
theorem not_hasKShotZeroErrorBit_of_isPositivityImproving [NeZero D]
    {E : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ}
    (hPI : IsPositivityImproving (tensorPowLinearMap E k)) :
    ¬ HasKShotZeroErrorBit k E := by
  rintro ⟨ρ₀, ρ₁, h0p, h0t, h1p, h1t, horth⟩
  have hpd0 := hPI ρ₀ h0p fun h ↦ by rw [h, trace_zero] at h0t; exact zero_ne_one h0t
  have hpd1 := hPI ρ₁ h1p fun h ↦ by rw [h, trace_zero] at h1t; exact zero_ne_one h1t
  have hne1' : tensorPowLinearMap E k ρ₁ ≠ 0 := fun h ↦ by
    have ht := hpd1.trace_pos; rw [h, trace_zero] at ht; exact lt_irrefl _ ht
  exact lt_irrefl _ (horth ▸ hpd0.trace_mul_pos_of_posSemidef_of_ne_zero hpd1.posSemidef hne1')

/-- If each factor \(M_j\) of a \(k\)-tuple lies in \(\operatorname{span}_{\mathbb{C}}\{K_i\}\),
then the Kronecker tensor product \(M_0 \otimes \cdots \otimes M_{k-1}\) lies in
\(\operatorname{span}_{\mathbb{C}}\{K^{\otimes k}_f\}\). -/
theorem Kraus.tensorPowMatrix_mem_span {ι : Type*}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (k : ℕ)
    (M : Fin k → Matrix (Fin D) (Fin D) ℂ)
    (hM : ∀ j : Fin k, M j ∈ Submodule.span ℂ (Set.range K)) :
    tensorPowMatrix M ∈ Submodule.span ℂ (Set.range (Kraus.tensorPowKraus K k)) := by
  have haux : ∀ m : ℕ, m ≤ k → ∀ N : Fin k → Matrix (Fin D) (Fin D) ℂ,
      (∀ j : Fin k, (j : ℕ) < m → N j ∈ Submodule.span ℂ (Set.range K)) →
      (∀ j : Fin k, m ≤ (j : ℕ) → ∃ i : ι, N j = K i) →
      tensorPowMatrix N ∈ Submodule.span ℂ (Set.range (Kraus.tensorPowKraus K k)) := by
    intro m
    induction m with
    | zero =>
        intro _ N _ hK
        choose f hf using fun j : Fin k ↦ hK j (Nat.zero_le _)
        have hN : tensorPowMatrix N = Kraus.tensorPowKraus K k f := by
          ext x y; simp [Kraus.tensorPowKraus, hf]
        exact hN ▸ Submodule.subset_span ⟨f, rfl⟩
    | succ m ih =>
        intro hmk N hlt hge
        let j₀ : Fin k := ⟨m, by omega⟩
        have hupd : ∀ A ∈ Submodule.span ℂ (Set.range K),
            tensorPowMatrix (Function.update N j₀ A) ∈
              Submodule.span ℂ (Set.range (Kraus.tensorPowKraus K k)) := by
          intro A hA
          induction hA using Submodule.span_induction with
          | mem _ hx =>
              obtain ⟨i, rfl⟩ := hx
              refine ih (Nat.le_of_succ_le hmk) (Function.update N j₀ (K i)) ?_ ?_
              · intro j hj
                have hne : j ≠ j₀ := fun h ↦ by subst h; exact Nat.lt_irrefl m hj
                rw [Function.update_of_ne hne]; exact hlt j (Nat.lt_succ_of_lt hj)
              · intro j hj
                by_cases hjeq : j = j₀
                · subst hjeq; exact ⟨i, by simp⟩
                · rw [Function.update_of_ne hjeq]
                  exact hge j (by have : (j : ℕ) ≠ m := fun h ↦ hjeq (Fin.ext h); omega)
          | zero => rw [tensorPowMatrix_update_zero]; exact Submodule.zero_mem _
          | add _ _ _ _ hx hy => rw [tensorPowMatrix_update_add]; exact Submodule.add_mem _ hx hy
          | smul c _ _ hx => rw [tensorPowMatrix_update_smul]; exact Submodule.smul_mem _ _ hx
        simpa [Function.update_eq_self] using hupd (N j₀) (hlt j₀ (Nat.lt_succ_self m))
  exact haux k le_rfl M (fun j _ ↦ hM j) (fun j hj ↦ absurd j.isLt (Nat.not_lt.mpr hj))

/-- If a matrix family spans \(M_D(\mathbb{C})\), its \(k\)-fold tensor power spans
\(M_{D^k}(\mathbb{C})\). -/
theorem Kraus.tensorPowKraus_span_eq_top {ι : Type*}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (hspan : Submodule.span ℂ (Set.range K) = ⊤) (k : ℕ) :
    Submodule.span ℂ (Set.range (tensorPowKraus K k)) = ⊤ :=
  Submodule.eq_top_of_forall_single_mem _ fun x y ↦
    tensorPowMatrix_single x y ▸
      tensorPowMatrix_mem_span K k _ fun j ↦ by rw [hspan]; exact Submodule.mem_top

/-- A Kraus family spanning all of \(M_n(\mathbb{C})\) defines a positivity-improving
Kraus map. -/
theorem Kraus.isPositivityImproving_mapLM_of_span_eq_top {ι n : Type*}
    [Fintype ι] [Fintype n]
    (A : ι → Matrix n n ℂ) (hspan : Submodule.span ℂ (Set.range A) = ⊤) :
    IsPositivityImproving (mapLM A) := by
  classical
  have hvec : ∀ φ : n → ℂ, φ ≠ 0 → Submodule.span ℂ (Set.range fun i ↦ A i *ᵥ φ) = ⊤ := by
    intro φ hφ
    have hmul : ∀ M ∈ Submodule.span ℂ (Set.range A),
        M *ᵥ φ ∈ Submodule.span ℂ (Set.range fun i ↦ A i *ᵥ φ) := by
      intro M hM
      induction hM using Submodule.span_induction with
      | mem _ hx => obtain ⟨i, rfl⟩ := hx; exact Submodule.subset_span ⟨i, rfl⟩
      | zero => simp
      | add _ _ _ _ hx hy => rw [Matrix.add_mulVec]; exact Submodule.add_mem _ hx hy
      | smul c _ _ hx => rw [Matrix.smul_mulVec]; exact Submodule.smul_mem _ _ hx
    rw [eq_top_iff]; intro v _
    obtain ⟨j, hj⟩ : ∃ j : n, φ j ≠ 0 := by
      by_contra hall; push Not at hall; exact hφ (funext hall)
    let M : Matrix n n ℂ := vecMulVec v (Pi.single j (φ j)⁻¹)
    have hMv : M *ᵥ φ = v := by
      ext i; simp [M, Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.single_apply, hj]
    exact hMv ▸ hmul M (by rw [hspan]; exact Submodule.mem_top)
  have hrank1 : ∀ φ : n → ℂ, mapLM A (vecMulVec φ (star φ)) =
      ∑ i : ι, vecMulVec (A i *ᵥ φ) (star (A i *ᵥ φ)) := fun φ ↦ by
    rw [mapLM_apply, map_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.mul_assoc, vecMulVec_mul, ← star_mulVec (A i) φ, mul_vecMulVec]
  intro X hX hXne
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
  obtain ⟨r₀, hr₀⟩ : ∃ r : Fin m, v r ≠ 0 := by
    by_contra hall; push Not at hall; exact hXne (Finset.sum_eq_zero fun r _ ↦ by simp [hall r])
  rw [map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)]
  have hpd₀ : (mapLM A (vecMulVec (v r₀) (star (v r₀)))).PosDef :=
    hrank1 (v r₀) ▸ (Matrix.posDef_sum_vecMulVec_iff_span_eq_top _).mpr (hvec (v r₀) hr₀)
  refine hpd₀.add_posSemidef (Matrix.posSemidef_sum _ fun r _ ↦ ?_)
  rw [hrank1]; exact Matrix.posSemidef_sum _ fun i _ ↦ posSemidef_vecMulVec_self_star _

/-- If a Kraus family has full word span at length \(n\), then every tensor power of
\(E_K^n\) is positivity-improving. -/
theorem Kraus.isPositivityImproving_tensorPow_of_wordSpan_eq_top {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin D) (Fin D) ℂ) {n : ℕ} (hn : wordSpan K n = ⊤) (k : ℕ) :
    IsPositivityImproving (tensorPowLinearMap ((mapLM K) ^ n) k) := by
  rw [← transferMap_block K n, tensorPowLinearMap_mapLM]
  apply isPositivityImproving_mapLM_of_span_eq_top
  exact tensorPowKraus_span_eq_top _
    (by simpa only [wordSpan_one] using (wordSpan_block_one K n).trans hn) k

/-- Full word span at length \(n\) forces the regularized zero-error classical capacity of
\(E_K^n\) to vanish. -/
theorem Kraus.not_hasRegularizedZeroErrorCapacity_of_wordSpan_eq_top [NeZero D]
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin D) (Fin D) ℂ) {n : ℕ}
    (hn : wordSpan K n = ⊤) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rintro ⟨k, _, hbit⟩
  exact not_hasKShotZeroErrorBit_of_isPositivityImproving
    (isPositivityImproving_tensorPow_of_wordSpan_eq_top K hn k) hbit

/-- **Regularized zero-error dichotomy at the full-word-span index \(i(K)\).** For a
trace-preserving Kraus family whose channel \(E\) has a full-rank fixed point, either every
power \(E^n\) has nonzero regularized zero-error capacity, or every power \(E^n\) with
\(n \ge i(K)\) has zero regularized zero-error capacity across all tensor powers. -/
theorem Kraus.regularizedZeroError_dichotomy_eventually [NeZero D] {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (hTP : IsTP K)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : IsUnit ρ) (hρfix : mapLM K ρ = ρ) :
    (∀ n : ℕ, HasRegularizedZeroErrorCapacity ((mapLM K) ^ n)) ∨
      ∀ n ≥ wielandtIndex K, ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rcases forall_hasOneShotZeroErrorBit_or_isNormal K hTP hρ hρfix with hbit | ⟨_, _, hFull⟩
  · exact Or.inl fun n ↦ hasRegularizedZeroErrorCapacity_of_hasOneShotZeroErrorBit (hbit n)
  · exact Or.inr fun n hn ↦
      not_hasRegularizedZeroErrorCapacity_of_wordSpan_eq_top K
        (hasFullWordSpanFrom_wielandtIndex K hFull n hn)

end TensorPower

end
