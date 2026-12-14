/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityTwoCopySupport

/-!
# Block-diagonal and reducible confusability-span vanishing without trace preservation

For a finite Kraus family \(K = (K_i)_{i \in \iota}\) on \(M_D(\mathbb{C})\) whose map \(E_K\) is
positivity-improving (without assuming trace preservation), this file proves:

1. **Block-diagonal and twin-block regularized vanishing (all dimensions):** if a unitary \(U\)
   puts \(U^\dagger S(K)^\perp U\) into block-diagonal form across coordinate blocks \(B_r\) such
   that every block either admits a distinct twin copy \(B_{r'}\) (\(r' \neq r\)) on which every
   \(Z \in U^\dagger S(K)^\perp U\) agrees via a bijection \(\sigma : B_r \simeq B_{r'}\), or has
   size \(|B_r| \le 4\), or satisfies
   \(\dim_{\mathbb{C}}(U^\dagger S(K)^\perp U \cap \mathcal{B}(V_r)) \le 8\), then \(E_K\)
   transmits no \(k\)-shot zero-error bit for any \(k \in \mathbb{N}\) and hence
   \(C_0(E_K) = 0\).
2. **Complete reducible and nontrivial-commutant closure at \(D = 6\):** combining the
   block-diagonal criterion with the five-block ceiling
   (`Kraus.finrank_projSupportedSubmodule_le_eight_of_rank_eq_five`) shows that any proper
   nontrivial \(S(K)^\perp\)-invariant subspace \(0 \subsetneq E \subsetneq \mathbb{C}^6\)—in
   particular, any non-scalar matrix commuting with \(S(K)^\perp\)—forces \(C_0(E_K) = 0\).
3. **Trace-preservation-free simultaneously diagonalizable and commuting \(S(K)^\perp\)
   vanishing (all dimensions):** taking singleton blocks of size \(1 \le 4\) closes simultaneously
   unitarily diagonalizable and commuting \(S(K)^\perp\) in every dimension without assuming trace
   preservation.

**Scope restriction (general dimension \(D \ge 6\)):** this module closes all reducible and
nontrivial-commutant cases at \(D = 6\), all block-diagonal cases meeting the twin/size/slice
conditions, and all commuting \(S(K^{[n]})^\perp\) without trace preservation. Irreducible
non-commuting \(S(K^{[n]})^\perp\) of dimension at least \(9\) in dimensions \(D \ge 6\) remains
open; see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.not_hasKShotZeroErrorBit_of_blockDiag_orth_confusabilitySpan`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_of_blockDiag_orth_confusabilitySpan`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_pow_of_blockDiag_orth_confusabilitySpan`.
* `Kraus.not_hasRegularizedZeroErrorCapacity_of_invariant_subspace_eq_six`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_of_nontrivial_commutant_eq_six`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_pow_of_invariant_subspace_eq_six`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_pow_of_nontrivial_commutant_eq_six`.
* `Kraus.not_hasRegularizedZeroErrorCapacity_of_unitary_diag_orth_of_isPositivityImproving`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_of_commute_orth_of_isPositivityImproving`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_pow_of_commute_orth_of_isPositivityImproving`.

## References

* R. Duan, *Super-Activation of Zero-Error Capacity of Noisy Quantum Channels*,
  arXiv:0906.2527, Lemma 1.
* T. S. Cubitt, J. Chen, A. W. Harrow, *Superactivation of the asymptotic zero-error classical
  capacity of a quantum channel*, arXiv:0906.2547.
* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder BigOperators InnerProductSpace
open Matrix

namespace Kraus

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-! ### Local helpers -/

private lemma blockProj_conjTranspose {β : Type*} [DecidableEq β] (blk : Fin D → β) (r : β) :
    (blockProj blk r)ᴴ = blockProj blk r := by
  ext a b
  by_cases hab : a = b
  · subst hab; by_cases h : blk a = r <;> simp [blockProj, h]
  · simp [blockProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hab,
      Matrix.diagonal_apply_ne _ (Ne.symm hab)]

private lemma blockProj_rank {β : Type*} [DecidableEq β] (blk : Fin D → β) (r : β) :
    (blockProj blk r).rank = (Finset.univ.filter fun a : Fin D ↦ blk a = r).card := by
  classical
  rw [blockProj, Matrix.rank_diagonal, Fintype.card_subtype]
  congr 1; ext a; by_cases h : blk a = r <;> simp [h]

private lemma traceBilinForm_isRefl' : (Matrix.traceBilinForm (Fin D)).IsRefl := fun _ _ h ↦ by
  rw [Matrix.traceBilinForm_apply, Matrix.trace_mul_comm]; exact h

private lemma one_le_rank_of_ne_zero_rect {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℂ}
    (hM : M ≠ 0) : 1 ≤ M.rank := by
  by_contra h0
  have hbot : LinearMap.range M.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by rw [Matrix.finrank_range_mulVecLin]; omega)
  apply hM; ext a j
  have hz : M *ᵥ Pi.single j (1 : ℂ) = 0 :=
    (Submodule.mem_bot ℂ).mp (hbot ▸ LinearMap.mem_range_self M.mulVecLin (Pi.single j 1))
  simpa [Matrix.mulVec_single_one] using congrFun hz a

private lemma conjTranspose_mem_orth_confSpan {ι : Type*} (K : ι → Mat)
    {Z : Mat} (hZ : Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) :
    Zᴴ ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hZ ⊢
  intro X hX
  have hXh := hZ Xᴴ (conjTranspose_mem_confusabilitySpan K hX)
  rw [Matrix.traceBilinForm_apply] at hXh ⊢
  have hstar : (X * Zᴴ).trace = star ((Xᴴ * Z).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  rw [hstar, hXh, star_zero]

private lemma isPositivityImproving_rightMul_unitary {ι : Type*} [Fintype ι]
    (K : ι → Mat) (U : Matrix.unitaryGroup (Fin D) ℂ)
    (hPI : IsPositivityImproving (mapLM K)) :
    IsPositivityImproving (mapLM fun i ↦ K i * (U : Mat)) := by
  intro X hX hXne
  have hUXU_psd : ((U : Mat) * X * (U : Mat)ᴴ).PosSemidef := by
    simpa [Matrix.conjTranspose_conjTranspose] using hX.conjTranspose_mul_mul_same (U : Mat)ᴴ
  have hUXU_ne : (U : Mat) * X * (U : Mat)ᴴ ≠ 0 := fun h0 ↦ hXne <| by
    have hUhU : (U : Mat)ᴴ * (U : Mat) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
    have h1 := congrArg (fun M ↦ (U : Mat)ᴴ * M * (U : Mat)) h0
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc (U : Mat)ᴴ (U : Mat), hUhU,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] using h1
  have heq : mapLM (fun i ↦ K i * (U : Mat)) X = mapLM K ((U : Mat) * X * (U : Mat)ᴴ) := by
    simp only [mapLM_apply, map_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [heq]; exact hPI _ hUXU_psd hUXU_ne

private lemma mem_orth_confusabilitySpan_rightMul_unitary {ι : Type*}
    (K : ι → Mat) (U : Matrix.unitaryGroup (Fin D) ℂ) {Z : Mat}
    (hZ : Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal
      (confusabilitySpan fun i ↦ K i * (U : Mat))) :
    ∀ X ∈ confusabilitySpan K, (X * ((U : Mat) * Z * (U : Mat)ᴴ)).trace = 0 := by
  intro X hX
  have hmemU : (U : Mat)ᴴ * X * (U : Mat) ∈ confusabilitySpan fun i ↦ K i * (U : Mat) := by
    induction hX using Submodule.span_induction with
    | mem _ hx =>
        obtain ⟨⟨i, j⟩, rfl⟩ := hx
        have heq : (U : Mat)ᴴ * confusabilityKraus K (i, j) * (U : Mat) =
            confusabilityKraus (fun t ↦ K t * (U : Mat)) (i, j) := by
          simp [confusabilityKraus, Matrix.mul_assoc]
        exact heq ▸ Submodule.subset_span ⟨(i, j), rfl⟩
    | zero => simp
    | add _ _ _ _ hx hy =>
        simp only [Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ hx hy
    | smul _ _ _ hx =>
        simp only [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx
  have h0 : (((U : Mat)ᴴ * X * (U : Mat)) * Z).trace = 0 :=
    (LinearMap.BilinForm.mem_orthogonal_iff).mp hZ _ hmemU
  calc (X * ((U : Mat) * Z * (U : Mat)ᴴ)).trace
      = (X * (U : Mat) * Z * (U : Mat)ᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = ((U : Mat)ᴴ * (X * (U : Mat) * Z)).trace := Matrix.trace_mul_comm _ _
    _ = (((U : Mat)ᴴ * X * (U : Mat)) * Z).trace := by simp only [Matrix.mul_assoc]
    _ = 0 := h0

private lemma not_hasKShotZeroErrorBit_zero' (E : Mat →ₗ[ℂ] Mat) :
    ¬ HasKShotZeroErrorBit 0 E := by
  rintro ⟨ρ₀, ρ₁, _, h0t, _, h1t, horth⟩
  have hmap : ∀ X : Matrix (Fin 0 → Fin D) (Fin 0 → Fin D) ℂ,
      tensorPowLinearMap E 0 X = X := fun X ↦ by
    ext x y
    have hx : x = default := Subsingleton.elim _ _
    have hy : y = default := Subsingleton.elim _ _
    subst hx hy
    change (∑ a : Fin 0 → Fin D, ∑ b : Fin 0 → Fin D, X a b * 1) = X default default; simp
  rw [hmap, hmap] at horth
  have hmul : (ρ₀ * ρ₁).trace = ρ₀.trace * ρ₁.trace := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [hmul, h0t, h1t, mul_one] at horth; exact one_ne_zero horth

private lemma succShot_trace_eq' {k : ℕ} (e : (Fin k → Fin D) ≃ Fin (D ^ k))
    (φ ψ : (Fin (k + 1) → Fin D) → ℂ) (A : Mat) (M : Fin k → Mat) :
    let Y : Matrix (Fin D) (Fin (D ^ k)) ℂ := Matrix.of fun a t ↦ φ (Fin.cons a (e.symm t))
    let X : Matrix (Fin D) (Fin (D ^ k)) ℂ := Matrix.of fun c s ↦ ψ (Fin.cons c (e.symm s))
    let B : Matrix (Fin (D ^ k)) (Fin (D ^ k)) ℂ :=
      Matrix.of fun t s ↦ tensorPowMatrix M (e.symm t) (e.symm s)
    (Yᴴ * A * X * Bᵀ).trace =
      dotProduct (star φ) (tensorPowMatrix (Fin.cons A M) *ᵥ ψ) := by
  intro Y X B
  let eProd : Fin D × Fin (D ^ k) ≃ (Fin (k + 1) → Fin D) :=
    { toFun := fun p ↦ Fin.cons p.1 (e.symm p.2)
      invFun := fun x ↦ (x 0, e (Fin.tail x))
      left_inv := fun ⟨a, t⟩ ↦ by simp [Fin.tail_cons]
      right_inv := fun x ↦ by simp [Fin.cons_self_tail] }
  rw [dotProduct, ← eProd.sum_comp, Fintype.sum_prod_type]
  simp_rw [Matrix.mulVec, dotProduct, ← eProd.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, Matrix.of_apply, eProd, Equiv.coe_fn_mk, tensorPowMatrix_apply,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.star_apply, Finset.sum_mul,
    Finset.mul_sum, Y, X, B]
  conv_rhs =>
    rw [Finset.sum_comm]; arg 2; ext t; rw [Finset.sum_comm]; arg 2; ext c; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

private lemma vecMulVec_trace_transpose_eq' {k : ℕ} (e : (Fin k → Fin D) ≃ Fin (D ^ k))
    (u w : Fin (D ^ k) → ℂ) (M : Fin k → Mat) :
    let B : Matrix (Fin (D ^ k)) (Fin (D ^ k)) ℂ :=
      Matrix.of fun t s ↦ tensorPowMatrix M (e.symm t) (e.symm s)
    (vecMulVec u w * Bᵀ).trace =
      dotProduct (star fun b ↦ star (u (e b))) (tensorPowMatrix M *ᵥ fun d ↦ w (e d)) := by
  intro B
  rw [dotProduct, ← e.symm.sum_comp]
  simp_rw [Matrix.mulVec, dotProduct, ← e.symm.sum_comp]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, vecMulVec_apply, Pi.star_apply, star_star, Equiv.apply_symm_apply,
    Finset.mul_sum, B]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

private lemma succShot_rank_arith {x y w : ℕ} (hxpos : 1 ≤ x) (hypos : 1 ≤ y)
    (hineq : x * y ≤ (x - 1) * (y - 1) + (x - 2) * (y - 2))
    (hcod : x * y ≤ (x - 1) * (y - 1) + w) :
    5 ≤ max x y ∧ 9 ≤ w := by
  have hx3 : 3 ≤ x := by
    by_contra hlt
    rw [show x - 2 = 0 by omega, zero_mul, add_zero] at hineq
    zify [hxpos, hypos] at hineq; nlinarith
  have hy3 : 3 ≤ y := by
    by_contra hlt
    rw [show y - 2 = 0 by omega, mul_zero, add_zero] at hineq
    zify [hxpos, hypos] at hineq; nlinarith
  set a : ℕ := x - 3; set b : ℕ := y - 3
  have hquad : 4 ≤ a * b := by
    zify [show 1 ≤ x by omega, show 1 ≤ y by omega, show 2 ≤ x by omega,
      show 2 ≤ y by omega] at hineq
    have ha' : (a : ℤ) = (x : ℤ) - 3 := by omega
    have hb' : (b : ℤ) = (y : ℤ) - 3 := by omega
    zify; rw [ha', hb']; nlinarith
  have hmax : 5 ≤ max x y := by
    by_contra hlt
    have hm4 : max x y ≤ 4 := by omega
    have : a * b ≤ 1 * 1 := Nat.mul_le_mul (by have := (le_max_left x y).trans hm4; omega)
      (by have := (le_max_right x y).trans hm4; omega)
    omega
  have hsum : 10 ≤ x + y := by
    by_contra hlt
    have hsq : (a + b) ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have ham : 4 * (a * b) ≤ (a + b) ^ 2 := by zify; nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
    omega
  have hw9 : 9 ≤ w := by
    zify [hxpos, hypos] at hcod
    have hsumz : (10 : ℤ) ≤ (x : ℤ) + (y : ℤ) := by exact_mod_cast hsum
    exact_mod_cast (show (9 : ℤ) ≤ (w : ℤ) by nlinarith)
  exact ⟨hmax, hw9⟩

/-! ### Block-diagonal and twin-block regularized vanishing -/

private lemma not_hasKShotZeroErrorBit_of_blockDiag_id {ι β : Type*} [Fintype ι] [DecidableEq β]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) (blk : Fin D → β)
    (hdiag : ∀ Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K),
      ∀ a b : Fin D, blk a ≠ blk b → Z a b = 0)
    (hblk : ∀ r : β,
      (∃ r' : β, r' ≠ r ∧
        ∃ σ : {a : Fin D // blk a = r} ≃ {a : Fin D // blk a = r'},
          ∀ Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K),
            ∀ a b : {a : Fin D // blk a = r}, Z (σ a).val (σ b).val = Z a.val b.val) ∨
      (Finset.univ.filter fun a : Fin D ↦ blk a = r).card ≤ 4 ∨
      Module.finrank ℂ (projSupportedSubmodule
        ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K))
        (blockProj blk r)) ≤ 8)
    (k : ℕ) :
    ¬ HasKShotZeroErrorBit k (mapLM K) := by
  induction k with
  | zero => exact not_hasKShotZeroErrorBit_zero' (mapLM K)
  | succ k ih =>
      intro hbit
      obtain ⟨φ, ψ, hφ, hψ, horth⟩ :=
        (hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow K (k + 1)).mp hbit
      let e : (Fin k → Fin D) ≃ Fin (D ^ k) := Fintype.equivFinOfCardEq (by simp)
      let Y : Matrix (Fin D) (Fin (D ^ k)) ℂ := Matrix.of fun a t ↦ φ (Fin.cons a (e.symm t))
      let X : Matrix (Fin D) (Fin (D ^ k)) ℂ := Matrix.of fun c s ↦ ψ (Fin.cons c (e.symm s))
      have hne_of : ∀ f : (Fin (k + 1) → Fin D) → ℂ,
          f ≠ 0 → (Matrix.of fun a t ↦ f (Fin.cons a (e.symm t))) ≠ 0 :=
        fun f hf h0 ↦ hf <| funext fun x ↦ by
          simpa [Fin.cons_self_tail] using congrFun (congrFun h0 (x 0)) (e (Fin.tail x))
      have hYne : Y ≠ 0 := hne_of φ hφ
      have hXne : X ≠ 0 := hne_of ψ hψ
      set S := confusabilitySpan K
      let W : Submodule ℂ Mat := (Matrix.traceBilinForm (Fin D)).orthogonal S
      let Φ := rectTwoSidedMul Yᴴ X
      let Ψ := rectTwoSidedMul X Yᴴ
      let W₁ : Submodule ℂ (Matrix (Fin (D ^ k)) (Fin (D ^ k)) ℂ) := S.map Φ
      let W₂ : Submodule ℂ Mat := W ⊓ LinearMap.range Ψ
      have hW₁_rank : ∀ Q ∈ W₁, Q ≠ 0 → 1 < Q.rank := by
        rintro _ ⟨A, hA, rfl⟩ hne; by_contra hle
        have hpos : 1 ≤ (Φ A).rank := one_le_rank_of_ne_zero_rect hne
        obtain ⟨u, w, hu, hw, hQeq⟩ :=
          Matrix.exists_eq_vecMulVec_of_rank_eq_one (Φ A) (by omega)
        apply ih; rw [hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow]
        refine ⟨fun b ↦ star (u (e b)), fun d ↦ w (e d),
          fun h0 ↦ hu <| funext fun t ↦ by simpa using congrFun h0 (e.symm t),
          fun h0 ↦ hw <| funext fun s ↦ by simpa using congrFun h0 (e.symm s),
          fun M hM ↦ ?_⟩
        rw [← vecMulVec_trace_transpose_eq' e u w M, ← hQeq]
        change (Yᴴ * A * X *
          (Matrix.of fun t s ↦ tensorPowMatrix M (e.symm t) (e.symm s))ᵀ).trace = 0
        rw [succShot_trace_eq' e φ ψ A M]; exact horth (Fin.cons A M) (Fin.cases hA hM)
      have hΦ_single : ∀ a b : Fin D,
          Φ (Matrix.single a b (1 : ℂ)) =
            vecMulVec (fun t ↦ star (Y a t)) (fun s ↦ X b s) := fun a b ↦ by
        ext t s
        simp only [Φ, rectTwoSidedMul, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
          Matrix.conjTranspose_apply, vecMulVec_apply]
        have hinner : ∀ x : Fin D,
            (∑ y : Fin D, star (Y y t) * Matrix.single a b (1 : ℂ) y x) =
              if b = x then star (Y a t) else 0 := fun x ↦ by
          rw [Finset.sum_eq_single a]
          · by_cases hbx : b = x <;> simp [hbx]
          · intro y _ hy; simp [hy.symm]
          · intro h; exact (h (Finset.mem_univ a)).elim
        simp_rw [hinner]
        rw [Finset.sum_eq_single b]
        · simp
        · intro x _ hx; simp [hx.symm]
        · intro h; exact (h (Finset.mem_univ b)).elim
      have hsingle_mem : ∀ a b : Fin D, blk a ≠ blk b →
          Matrix.single a b (1 : ℂ) ∈ S := by
        intro a b hab
        rw [← LinearMap.BilinForm.orthogonal_orthogonal Matrix.traceBilinForm_nondegenerate
          traceBilinForm_isRefl' S, LinearMap.BilinForm.mem_orthogonal_iff]
        intro Z hZ
        rw [Matrix.traceBilinForm_apply, Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
        exact hdiag Z hZ b a hab.symm
      have hcross_zero : ∀ a b : Fin D, blk a ≠ blk b →
          ∀ t s : Fin (D ^ k), star (Y a t) * X b s = 0 := by
        intro a b hab t s
        have hmem : Φ (Matrix.single a b (1 : ℂ)) ∈ W₁ := ⟨_, hsingle_mem a b hab, rfl⟩
        have h0 : Φ (Matrix.single a b (1 : ℂ)) = 0 := by
          by_contra hne
          have hgt := hW₁_rank _ hmem hne
          have hle : (Φ (Matrix.single a b (1 : ℂ))).rank ≤ 1 := by
            rw [hΦ_single]; exact Matrix.rank_vecMulVec_le _ _
          omega
        simpa [hΦ_single, vecMulVec_apply] using congrFun (congrFun h0 t) s
      obtain ⟨a₀, t₀, ha₀t₀⟩ : ∃ a t, Y a t ≠ 0 := by
        by_contra h; push Not at h; exact hYne (Matrix.ext h)
      obtain ⟨b₀, s₀, hb₀s₀⟩ : ∃ b s, X b s ≠ 0 := by
        by_contra h; push Not at h; exact hXne (Matrix.ext h)
      let r₀ : β := blk a₀
      have hb₀r₀ : blk b₀ = r₀ := by
        by_contra hne
        exact mul_ne_zero (star_ne_zero.mpr ha₀t₀) hb₀s₀
          (hcross_zero a₀ b₀ (Ne.symm hne) t₀ s₀)
      have hX_zero : ∀ b s, blk b ≠ r₀ → X b s = 0 := fun b s hne ↦
        (mul_eq_zero.mp (hcross_zero a₀ b (Ne.symm hne) t₀ s)).resolve_left
          (star_ne_zero.mpr ha₀t₀)
      have hY_zero : ∀ a t, blk a ≠ r₀ → Y a t = 0 := fun a t hne ↦
        star_eq_zero.mp ((mul_eq_zero.mp
          (hcross_zero a b₀ (by rwa [hb₀r₀]) t s₀)).resolve_right hb₀s₀)
      rcases hblk r₀ with ⟨r', hr'ne, σ, hσ⟩ | hsmall_or_dim
      · let a₀' : {a : Fin D // blk a = r₀} := ⟨a₀, rfl⟩
        let b₀' : {a : Fin D // blk a = r₀} := ⟨b₀, hb₀r₀⟩
        let A : Mat :=
          Matrix.single a₀ b₀ (1 : ℂ) - Matrix.single (σ a₀').val (σ b₀').val (1 : ℂ)
        have hAS : A ∈ S := by
          rw [← LinearMap.BilinForm.orthogonal_orthogonal Matrix.traceBilinForm_nondegenerate
            traceBilinForm_isRefl' S, LinearMap.BilinForm.mem_orthogonal_iff]
          intro Z hZ
          rw [Matrix.traceBilinForm_apply, Matrix.mul_sub, trace_sub,
            Matrix.trace_mul_single, Matrix.trace_mul_single]
          simp only [MulOpposite.op_one, one_smul]
          exact sub_eq_zero.mpr (hσ Z hZ b₀' a₀').symm
        have hΦA : Φ A = vecMulVec (fun t ↦ star (Y a₀ t)) (fun s ↦ X b₀ s) := by
          have h2 : Φ (Matrix.single (σ a₀').val (σ b₀').val (1 : ℂ)) = 0 := by
            rw [hΦ_single]; ext t s
            have hblk_ne : blk (σ a₀').val ≠ r₀ := by rw [(σ a₀').property]; exact hr'ne
            simp [vecMulVec_apply, hY_zero (σ a₀').val t hblk_ne]
          have hAdef : A = Matrix.single a₀ b₀ (1 : ℂ) -
              Matrix.single (σ a₀').val (σ b₀').val (1 : ℂ) := rfl
          rw [hAdef, map_sub, h2, sub_zero, hΦ_single]
        have hΦAne : Φ A ≠ 0 := fun h0 ↦ by
          have hent := congrFun (congrFun h0 t₀) s₀
          rw [hΦA] at hent
          exact mul_ne_zero (star_ne_zero.mpr ha₀t₀) hb₀s₀ hent
        have hgt := hW₁_rank (Φ A) ⟨A, hAS, rfl⟩ hΦAne
        have hle : (Φ A).rank ≤ 1 := by rw [hΦA]; exact Matrix.rank_vecMulVec_le _ _
        omega
      · let P₀ : Mat := blockProj blk r₀
        have hP₀X : P₀ * X = X := by
          ext a s; simp only [P₀, blockProj, Matrix.diagonal_mul]
          by_cases h : blk a = r₀
          · simp [h]
          · simp [h, hX_zero a s h]
        have hP₀Y : P₀ * Y = Y := by
          ext a t; simp only [P₀, blockProj, Matrix.diagonal_mul]
          by_cases h : blk a = r₀
          · simp [h]
          · simp [h, hY_zero a t h]
        have hdim_sum : Module.finrank ℂ W₁ + Module.finrank ℂ W₂ = X.rank * Y.rank :=
          finrank_map_add_finrank_inf_range_rect_eq S X Y
        have hW₁_le : Module.finrank ℂ W₁ ≤ (X.rank - 1) * (Y.rank - 1) := by
          have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := Yᴴ) (B := X) (t := 1)
            (by rintro _ ⟨A, _, rfl⟩; exact ⟨A, rfl⟩) hW₁_rank
          rwa [Matrix.rank_conjTranspose, mul_comm] at h
        have hW₂_le : Module.finrank ℂ W₂ ≤ (X.rank - 2) * (Y.rank - 2) := by
          have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := X) (B := Yᴴ) (t := 2)
            inf_le_right fun Z hZ hne ↦ by
              have hZW : Z ∈ W := hZ.1
              have h3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
                ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZW)
              omega
          rwa [Matrix.rank_conjTranspose] at h
        obtain ⟨hmax5, hw9⟩ := succShot_rank_arith (one_le_rank_of_ne_zero_rect hXne)
          (one_le_rank_of_ne_zero_rect hYne) (by omega) (w := Module.finrank ℂ W₂) (by omega)
        rcases hsmall_or_dim with hcard4 | hdim8
        · have hXle : X.rank ≤ 4 := by
            rw [← hP₀X]
            exact (Matrix.rank_mul_le_left P₀ X).trans (by rw [blockProj_rank]; exact hcard4)
          have hYle : Y.rank ≤ 4 := by
            rw [← hP₀Y]
            exact (Matrix.rank_mul_le_left P₀ Y).trans (by rw [blockProj_rank]; exact hcard4)
          have hmax_le : max X.rank Y.rank ≤ 4 := max_le hXle hYle; omega
        · have hW₂_sub : W₂ ≤ projSupportedSubmodule W P₀ := by
            rintro Z ⟨hZW, C, rfl⟩
            refine ⟨hZW, ?_, ?_⟩
            · change P₀ * (X * C * Yᴴ) = X * C * Yᴴ
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP₀X]
            · change X * C * Yᴴ * P₀ = X * C * Yᴴ
              have hYhP : Yᴴ * P₀ = Yᴴ := by
                have h := congrArg Matrix.conjTranspose hP₀Y
                simpa only [Matrix.conjTranspose_mul, P₀, blockProj_conjTranspose] using h
              rw [Matrix.mul_assoc (X * C), hYhP]
          have hle8 : Module.finrank ℂ W₂ ≤ 8 :=
            (Submodule.finrank_mono hW₂_sub).trans hdim8
          omega

/-- **Block-diagonal and twin-block all-shot zero-error vanishing (all dimensions, without trace
preservation).** If \(E_K\) is positivity-improving and a unitary \(U\) puts
\(U^\dagger S(K)^\perp U\) into block-diagonal form across coordinate blocks \(B_r\) such that
every block either admits a distinct twin block \(B_{r'}\) (\(r' \neq r\)) agreeing via a
bijection \(\sigma : B_r \simeq B_{r'}\), or has size \(|B_r| \le 4\), or has supported slice
dimension at most \(8\), then \(E_K\) transmits no \(k\)-shot zero-error bit for any
\(k \in \mathbb{N}\). -/
theorem not_hasKShotZeroErrorBit_of_blockDiag_orth_confusabilitySpan
    {ι β : Type*} [Fintype ι] [DecidableEq β]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (U : Matrix.unitaryGroup (Fin D) ℂ) (blk : Fin D → β)
    (hdiag : ∀ Z : Mat, (∀ X ∈ confusabilitySpan K, (X * Z).trace = 0) →
      ∀ a b : Fin D, blk a ≠ blk b → ((U : Mat)ᴴ * Z * (U : Mat)) a b = 0)
    (hblk : ∀ r : β,
      (∃ r' : β, r' ≠ r ∧
        ∃ σ : {a : Fin D // blk a = r} ≃ {a : Fin D // blk a = r'},
          ∀ Z : Mat, (∀ X ∈ confusabilitySpan K, (X * Z).trace = 0) →
            ∀ a b : {a : Fin D // blk a = r},
              ((U : Mat)ᴴ * Z * (U : Mat)) (σ a).val (σ b).val =
                ((U : Mat)ᴴ * Z * (U : Mat)) a.val b.val) ∨
      (Finset.univ.filter fun a : Fin D ↦ blk a = r).card ≤ 4 ∨
      Module.finrank ℂ (projSupportedSubmodule
        ((Matrix.traceBilinForm (Fin D)).orthogonal
          (confusabilitySpan fun i ↦ K i * (U : Mat)))
        (blockProj blk r)) ≤ 8)
    (k : ℕ) :
    ¬ HasKShotZeroErrorBit k (mapLM K) := by
  intro hbit
  let KU : ι → Mat := fun i ↦ K i * (U : Mat)
  have hUhU : (U : Mat)ᴴ * (U : Mat) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hconj : ∀ Z : Mat,
      (U : Mat)ᴴ * ((U : Mat) * Z * (U : Mat)ᴴ) * (U : Mat) = Z := fun Z ↦ by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (U : Mat)ᴴ (U : Mat), hUhU,
      Matrix.one_mul, Matrix.mul_one]
  refine not_hasKShotZeroErrorBit_of_blockDiag_id KU
    (isPositivityImproving_rightMul_unitary K U hPI) blk
    (fun Z hZ a b hab ↦ ?_) (fun r ↦ ?_) k (hasKShotZeroErrorBit_rightMul_unitary K U k hbit)
  · rw [← hconj Z]
    exact hdiag _ (mem_orth_confusabilitySpan_rightMul_unitary K U hZ) a b hab
  · rcases hblk r with ⟨r', hr', σ, hσ⟩ | hcard | hdim
    · refine Or.inl ⟨r', hr', σ, fun Z hZ a b ↦ ?_⟩
      simpa only [hconj Z] using
        hσ _ (mem_orth_confusabilitySpan_rightMul_unitary K U hZ) a b
    · exact Or.inr (Or.inl hcard)
    · exact Or.inr (Or.inr hdim)

/-- **Block-diagonal and twin-block regularized zero-error vanishing (all dimensions, without trace
preservation).** Under the hypotheses of
`not_hasKShotZeroErrorBit_of_blockDiag_orth_confusabilitySpan`, \(C_0(E_K) = 0\). -/
theorem not_hasRegularizedZeroErrorCapacity_of_blockDiag_orth_confusabilitySpan
    {ι β : Type*} [Fintype ι] [DecidableEq β]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (U : Matrix.unitaryGroup (Fin D) ℂ) (blk : Fin D → β)
    (hdiag : ∀ Z : Mat, (∀ X ∈ confusabilitySpan K, (X * Z).trace = 0) →
      ∀ a b : Fin D, blk a ≠ blk b → ((U : Mat)ᴴ * Z * (U : Mat)) a b = 0)
    (hblk : ∀ r : β,
      (∃ r' : β, r' ≠ r ∧
        ∃ σ : {a : Fin D // blk a = r} ≃ {a : Fin D // blk a = r'},
          ∀ Z : Mat, (∀ X ∈ confusabilitySpan K, (X * Z).trace = 0) →
            ∀ a b : {a : Fin D // blk a = r},
              ((U : Mat)ᴴ * Z * (U : Mat)) (σ a).val (σ b).val =
                ((U : Mat)ᴴ * Z * (U : Mat)) a.val b.val) ∨
      (Finset.univ.filter fun a : Fin D ↦ blk a = r).card ≤ 4 ∨
      Module.finrank ℂ (projSupportedSubmodule
        ((Matrix.traceBilinForm (Fin D)).orthogonal
          (confusabilitySpan fun i ↦ K i * (U : Mat)))
        (blockProj blk r)) ≤ 8) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  rintro ⟨k, _, hbit⟩
  exact not_hasKShotZeroErrorBit_of_blockDiag_orth_confusabilitySpan K hPI U blk hdiag hblk k hbit

/-- Blocked-power form of
`not_hasRegularizedZeroErrorCapacity_of_blockDiag_orth_confusabilitySpan`. -/
theorem not_hasRegularizedZeroErrorCapacity_pow_of_blockDiag_orth_confusabilitySpan
    {ι β : Type*} [Fintype ι] [DecidableEq β]
    (K : ι → Mat) {n : ℕ} (hPI : IsPositivityImproving ((mapLM K) ^ n))
    (U : Matrix.unitaryGroup (Fin D) ℂ) (blk : Fin D → β)
    (hdiag : ∀ Z : Mat, (∀ X ∈ confusabilitySpan (block K n), (X * Z).trace = 0) →
      ∀ a b : Fin D, blk a ≠ blk b → ((U : Mat)ᴴ * Z * (U : Mat)) a b = 0)
    (hblk : ∀ r : β,
      (∃ r' : β, r' ≠ r ∧
        ∃ σ : {a : Fin D // blk a = r} ≃ {a : Fin D // blk a = r'},
          ∀ Z : Mat, (∀ X ∈ confusabilitySpan (block K n), (X * Z).trace = 0) →
            ∀ a b : {a : Fin D // blk a = r},
              ((U : Mat)ᴴ * Z * (U : Mat)) (σ a).val (σ b).val =
                ((U : Mat)ᴴ * Z * (U : Mat)) a.val b.val) ∨
      (Finset.univ.filter fun a : Fin D ↦ blk a = r).card ≤ 4 ∨
      Module.finrank ℂ (projSupportedSubmodule
        ((Matrix.traceBilinForm (Fin D)).orthogonal
          (confusabilitySpan fun i ↦ block K n i * (U : Mat)))
        (blockProj blk r)) ≤ 8) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasRegularizedZeroErrorCapacity_of_blockDiag_orth_confusabilitySpan
    (block K n) hPI U blk hdiag hblk

/-! ### Complete reducible / nontrivial-commutant closure at \(D = 6\) -/

/-- **Complete invariant-subspace closure at \(D = 6\) (without trace preservation).**
If \(E_K\) is positivity-improving on \(M_6(\mathbb{C})\) and \(S(K)^\perp\) leaves invariant a
proper nontrivial subspace \(0 \subsetneq E \subsetneq \mathbb{C}^6\), then \(C_0(E_K) = 0\). -/
theorem not_hasRegularizedZeroErrorCapacity_of_invariant_subspace_eq_six
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K))
    (E : Submodule ℂ (Fin 6 → ℂ)) (hEbot : E ≠ ⊥) (hEtop : E ≠ ⊤)
    (hinv : ∀ Z : Matrix (Fin 6) (Fin 6) ℂ,
      (∀ X ∈ confusabilitySpan K, (X * Z).trace = 0) →
      ∀ v ∈ E, Z *ᵥ v ∈ E) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  classical
  let eLp : EuclideanSpace ℂ (Fin 6) ≃ₗ[ℂ] (Fin 6 → ℂ) :=
    WithLp.linearEquiv 2 ℂ (Fin 6 → ℂ)
  let E' : Submodule ℂ (EuclideanSpace ℂ (Fin 6)) := E.map eLp.symm.toLinearMap
  have hE'_dim : Module.finrank ℂ E' = Module.finrank ℂ E :=
    LinearEquiv.finrank_map_eq eLp.symm E
  let d₁ : ℕ := Module.finrank ℂ E'
  have hd₁_pos : 1 ≤ d₁ := by
    by_contra h0; exact hEbot (Submodule.finrank_eq_zero.mp (by omega))
  have hd₁_lt : d₁ < 6 := by
    by_contra hge
    have hle : Module.finrank ℂ E ≤ 6 := by
      simpa [Module.finrank_pi, Fintype.card_fin] using Submodule.finrank_le E
    have hE6 : Module.finrank ℂ E = 6 := by omega
    exact hEtop (Submodule.eq_top_of_finrank_eq
      (by simpa [Module.finrank_pi, Fintype.card_fin] using hE6))
  have hsum_dim : d₁ + Module.finrank ℂ E'ᗮ = 6 := by
    simpa [d₁] using Submodule.finrank_add_finrank_orthogonal E'
  let b₁ := stdOrthonormalBasis ℂ E'
  let b₂ := stdOrthonormalBasis ℂ E'ᗮ
  let v : Fin 6 → EuclideanSpace ℂ (Fin 6) := fun j ↦
    if h : j.val < d₁ then (b₁ ⟨j.val, h⟩ : EuclideanSpace ℂ (Fin 6))
    else (b₂ ⟨j.val - d₁, by omega⟩ : EuclideanSpace ℂ (Fin 6))
  have hv_orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hi : i.val < d₁ <;> by_cases hj : j.val < d₁
    · simp only [v, hi, hj, ↓reduceDIte]
      simpa [Fin.ext_iff] using orthonormal_iff_ite.mp b₁.orthonormal ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · simp only [v, hi, hj, ↓reduceDIte, show i ≠ j from fun h ↦ hj (h ▸ hi), ↓reduceIte]
      exact Submodule.inner_right_of_mem_orthogonal
        (b₁ ⟨i.val, hi⟩).property (b₂ ⟨j.val - d₁, by omega⟩).property
    · simp only [v, hi, hj, ↓reduceDIte, show i ≠ j from fun h ↦ hi (h ▸ hj), ↓reduceIte]
      exact Submodule.inner_left_of_mem_orthogonal
        (b₁ ⟨j.val, hj⟩).property (b₂ ⟨i.val - d₁, by omega⟩).property
    · simp only [v, hi, hj, ↓reduceDIte]
      have h := orthonormal_iff_ite.mp b₂.orthonormal
        ⟨i.val - d₁, by omega⟩ ⟨j.val - d₁, by omega⟩
      have hiff : (⟨i.val - d₁, by omega⟩ : Fin (Module.finrank ℂ E'ᗮ)) =
          ⟨j.val - d₁, by omega⟩ ↔ i = j := by simp only [Fin.ext_iff]; omega
      simpa [hiff] using h
  let b₀ := basisOfOrthonormalOfCardEqFinrank hv_orth (by simp)
  let b : OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)) :=
    b₀.toOrthonormalBasis (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
  let Um : Matrix (Fin 6) (Fin 6) ℂ :=
    (EuclideanSpace.basisFun (Fin 6) ℂ).toBasis.toMatrix b.toBasis
  have hUm_unit : Um ∈ Matrix.unitaryGroup (Fin 6) ℂ :=
    (EuclideanSpace.basisFun (Fin 6) ℂ).toMatrix_orthonormalBasis_mem_unitary b
  let U : Matrix.unitaryGroup (Fin 6) ℂ := ⟨Um, hUm_unit⟩
  have hU_entry : ∀ i j : Fin 6, Um i j = (v j).ofLp i := fun i j ↦ by
    have hbj : b j = v j := by
      have h1 := congrFun (Module.Basis.coe_toOrthonormalBasis b₀
        (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])) j
      have h2 := congrFun (coe_basisOfOrthonormalOfCardEqFinrank hv_orth (by simp)) j
      exact h1.trans h2
    simp [Um, Module.Basis.toMatrix_apply, hbj]
  have hblock_zero : ∀ (Z : Matrix (Fin 6) (Fin 6) ℂ),
      (∀ X ∈ confusabilitySpan K, (X * Z).trace = 0) →
      ∀ a b : Fin 6, ¬ (a.val < d₁) → b.val < d₁ → (Umᴴ * Z * Um) a b = 0 := by
    intro Z hZ a b ha hb
    have hvbE : (v b).ofLp ∈ E := by
      have hmem : v b ∈ E' := by simp only [v, hb, ↓reduceDIte]; exact (b₁ ⟨b.val, hb⟩).property
      obtain ⟨w, hwE, hweq⟩ := Submodule.mem_map.mp hmem
      have : (v b).ofLp = w := by rw [← hweq]; rfl
      rwa [this]
    have hZvbE' : eLp.symm (Z *ᵥ (v b).ofLp) ∈ E' :=
      Submodule.mem_map.mpr ⟨Z *ᵥ (v b).ofLp, hinv Z hZ _ hvbE, rfl⟩
    have hvaOrth : v a ∈ E'ᗮ := by
      simp only [v, ha, ↓reduceDIte]; exact (b₂ ⟨a.val - d₁, by omega⟩).property
    have hinner0 :
        @inner ℂ (EuclideanSpace ℂ (Fin 6)) _ (v a) (eLp.symm (Z *ᵥ (v b).ofLp)) = 0 :=
      Submodule.inner_left_of_mem_orthogonal hZvbE' hvaOrth
    have hent : (Umᴴ * Z * Um) a b =
        @inner ℂ (EuclideanSpace ℂ (Fin 6)) _ (v a) (eLp.symm (Z *ᵥ (v b).ofLp)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply,
        Finset.sum_mul, hU_entry]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ∑ x, star ((v a).ofLp i) * Z i x * (v b).ofLp x =
        (∑ x, Z i x * (v b).ofLp x) * star ((v a).ofLp i)
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hent, hinner0]
  let blk : Fin 6 → Bool := fun j ↦ decide (j.val < d₁)
  refine not_hasRegularizedZeroErrorCapacity_of_blockDiag_orth_confusabilitySpan K hPI U blk
    (fun Z hZ a b hab ↦ ?_) (fun r ↦ ?_)
  · by_cases ha : a.val < d₁ <;> by_cases hb : b.val < d₁
    · exfalso; exact hab (by simp [blk, ha, hb])
    · have hZmem : Z ∈ (Matrix.traceBilinForm (Fin 6)).orthogonal (confusabilitySpan K) :=
        (LinearMap.BilinForm.mem_orthogonal_iff).mpr hZ
      have hZh : ∀ X ∈ confusabilitySpan K, (X * Zᴴ).trace = 0 :=
        (LinearMap.BilinForm.mem_orthogonal_iff).mp (conjTranspose_mem_orth_confSpan K hZmem)
      have h0 := hblock_zero Zᴴ hZh b a hb ha
      have hconj_ent : (Umᴴ * Z * Um) a b = star ((Umᴴ * Zᴴ * Um) b a) := by
        have h1 : (Umᴴ * Z * Um) = (Umᴴ * Zᴴ * Um)ᴴ := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        conv_lhs => rw [h1]
        rfl
      rw [hconj_ent, h0, star_zero]
    · exact hblock_zero Z hZ a b ha hb
    · exfalso; exact hab (by simp [blk, ha, hb])
  · let card_r : ℕ := (Finset.univ.filter fun j : Fin 6 ↦ blk j = r).card
    have hcard_le5 : card_r ≤ 5 := by
      cases r
      · have hmem0 :
            (⟨0, by omega⟩ : Fin 6) ∉ Finset.univ.filter fun j : Fin 6 ↦ blk j = false := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, blk, decide_eq_false_iff_not]
          omega
        have hsub : (Finset.univ.filter fun j : Fin 6 ↦ blk j = false) ⊆
            Finset.univ.erase ⟨0, by omega⟩ := fun x hx ↦
          Finset.mem_erase.mpr ⟨fun h ↦ hmem0 (h ▸ hx), Finset.mem_univ x⟩
        exact (Finset.card_le_card hsub).trans (by simp)
      · have hmem5 :
            (⟨5, by omega⟩ : Fin 6) ∉ Finset.univ.filter fun j : Fin 6 ↦ blk j = true := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, blk, decide_eq_true_eq]
          omega
        have hsub : (Finset.univ.filter fun j : Fin 6 ↦ blk j = true) ⊆
            Finset.univ.erase ⟨5, by omega⟩ := fun x hx ↦
          Finset.mem_erase.mpr ⟨fun h ↦ hmem5 (h ▸ hx), Finset.mem_univ x⟩
        exact (Finset.card_le_card hsub).trans (by simp)
    by_cases hle4 : card_r ≤ 4
    · exact Or.inr (Or.inl hle4)
    · have h5 : (blockProj blk r).rank = 5 := by rw [blockProj_rank]; change card_r = 5; omega
      exact Or.inr (Or.inr (finrank_projSupportedSubmodule_le_eight_of_rank_eq_five (by omega)
        (fun i ↦ K i * (U : Matrix (Fin 6) (Fin 6) ℂ))
        (isPositivityImproving_rightMul_unitary K U hPI) h5))

/-- **Complete nontrivial-commutant closure at \(D = 6\) (without trace preservation).**
If \(E_K\) is positivity-improving on \(M_6(\mathbb{C})\) and some non-scalar matrix
\(C \in M_6(\mathbb{C})\) commutes with every \(Z \in S(K)^\perp\), then \(C_0(E_K) = 0\). -/
theorem not_hasRegularizedZeroErrorCapacity_of_nontrivial_commutant_eq_six
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ)
    (hPI : IsPositivityImproving (mapLM K))
    {C : Matrix (Fin 6) (Fin 6) ℂ}
    (hCnonscalar : ∀ c : ℂ, C ≠ c • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hcomm : ∀ Z : Matrix (Fin 6) (Fin 6) ℂ,
      (∀ X ∈ confusabilitySpan K, (X * Z).trace = 0) → C * Z = Z * C) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue C.mulVecLin
  let E : Submodule ℂ (Fin 6 → ℂ) := LinearMap.ker (C.mulVecLin - μ • LinearMap.id)
  have hEbot : E ≠ ⊥ := by
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector; intro hbot
    have hvmem : v ∈ E := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        hv.apply_eq_smul, sub_self]
    rw [hbot, Submodule.mem_bot] at hvmem; exact hv.2 hvmem
  have hEtop : E ≠ ⊤ := by
    intro htop; apply hCnonscalar μ; ext a b
    have hb : Pi.single b (1 : ℂ) ∈ E := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero, Matrix.mulVecLin_apply] at hb
    have ha := congrFun hb a
    by_cases hab : a = b
    · subst hab; simpa [Matrix.mulVec_single_one] using ha
    · simpa [Matrix.mulVec_single_one, Pi.single_eq_of_ne hab, Matrix.one_apply_ne hab] using ha
  refine not_hasRegularizedZeroErrorCapacity_of_invariant_subspace_eq_six K hPI E hEbot hEtop ?_
  intro Z hZ v hv
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero, Matrix.mulVecLin_apply] at hv ⊢
  calc C *ᵥ (Z *ᵥ v) = (C * Z) *ᵥ v := by rw [Matrix.mulVec_mulVec]
    _ = (Z * C) *ᵥ v := by rw [hcomm Z hZ]
    _ = Z *ᵥ (C *ᵥ v) := by rw [← Matrix.mulVec_mulVec]
    _ = μ • (Z *ᵥ v) := by rw [hv, Matrix.mulVec_smul]

/-- Blocked-power form of
`not_hasRegularizedZeroErrorCapacity_of_invariant_subspace_eq_six`. -/
theorem not_hasRegularizedZeroErrorCapacity_pow_of_invariant_subspace_eq_six
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    (E : Submodule ℂ (Fin 6 → ℂ)) (hEbot : E ≠ ⊥) (hEtop : E ≠ ⊤)
    (hinv : ∀ Z : Matrix (Fin 6) (Fin 6) ℂ,
      (∀ X ∈ confusabilitySpan (block K n), (X * Z).trace = 0) →
      ∀ v ∈ E, Z *ᵥ v ∈ E) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasRegularizedZeroErrorCapacity_of_invariant_subspace_eq_six
    (block K n) hPI E hEbot hEtop hinv

/-- Blocked-power form of
`not_hasRegularizedZeroErrorCapacity_of_nontrivial_commutant_eq_six`. -/
theorem not_hasRegularizedZeroErrorCapacity_pow_of_nontrivial_commutant_eq_six
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 6) (Fin 6) ℂ) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    {C : Matrix (Fin 6) (Fin 6) ℂ}
    (hCnonscalar : ∀ c : ℂ, C ≠ c • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hcomm : ∀ Z : Matrix (Fin 6) (Fin 6) ℂ,
      (∀ X ∈ confusabilitySpan (block K n), (X * Z).trace = 0) → C * Z = Z * C) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasRegularizedZeroErrorCapacity_of_nontrivial_commutant_eq_six
    (block K n) hPI hCnonscalar hcomm

/-! ### Trace-preservation-free simultaneously diagonalizable and commuting vanishing -/

/-- **Simultaneously unitarily diagonalizable \(S(K)^\perp\) vanishing without trace preservation
(all dimensions).** If \(E_K\) is positivity-improving and a single unitary \(U\) diagonalizes
every matrix in \(S(K)^\perp\), then \(C_0(E_K) = 0\). -/
theorem not_hasRegularizedZeroErrorCapacity_of_unitary_diag_orth_of_isPositivityImproving
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {U : Matrix.unitaryGroup (Fin D) ℂ}
    (hdiag : ∀ Z : Mat, (∀ X ∈ confusabilitySpan K, (X * Z).trace = 0) →
      ∀ a b : Fin D, a ≠ b → ((U : Mat)ᴴ * Z * (U : Mat)) a b = 0) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) :=
  not_hasRegularizedZeroErrorCapacity_of_blockDiag_orth_confusabilitySpan K hPI U id hdiag
    fun r ↦ Or.inr (Or.inl (by
      rw [show (Finset.univ.filter fun a : Fin D ↦ id a = r) = {r} by ext a; simp]
      simp))

private lemma exists_unitary_diag_of_commute_hermitian'
    (F : Set Mat) (hH : ∀ A ∈ F, A.IsHermitian)
    (hcomm : ∀ A ∈ F, ∀ B ∈ F, A * B = B * A) :
    ∃ U : Matrix.unitaryGroup (Fin D) ℂ,
      ∀ A ∈ F, ∀ a b : Fin D, a ≠ b → ((U : Mat)ᴴ * A * (U : Mat)) a b = 0 := by
  classical
  let τ : F → EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin D) :=
    fun A ↦ (Matrix.toEuclideanLin A.val).toContinuousLinearMap
  have hT : ∀ A : F, IsSelfAdjoint (τ A) := fun A ↦
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hH A.val A.property))
  have hτcomm : ∀ A B : F, Commute (τ A) (τ B) := fun A B ↦ by
    ext x i
    simp [τ, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hcomm A.val A.property B.val B.property]
  obtain ⟨b₀, hb₀⟩ :=
    LowEnergyBasis.exists_orthonormalBasis_joint_eigenvectors τ hT hτcomm
  let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := D))
  let b : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D)) := b₀.reindex e
  let Um : Mat := (EuclideanSpace.basisFun (Fin D) ℂ).toBasis.toMatrix b.toBasis
  have hUm_unit : Um ∈ Matrix.unitaryGroup (Fin D) ℂ :=
    (EuclideanSpace.basisFun (Fin D) ℂ).toMatrix_orthonormalBasis_mem_unitary b
  have hUhU : Umᴴ * Um = 1 := Matrix.mem_unitaryGroup_iff'.mp hUm_unit
  have hU_entry : ∀ i j, Um i j = b j i := fun i j ↦ by simp [Um, Module.Basis.toMatrix_apply]
  refine ⟨⟨Um, hUm_unit⟩, fun A hAF a c hac ↦ ?_⟩
  choose μ hμ using fun j : Fin D ↦ hb₀ ⟨A, hAF⟩ (e.symm j)
  have hAU : A * Um = Um * Matrix.diagonal μ := by
    ext i j
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin D) ↦ v.ofLp i) (hμ j)
    simp only [τ, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct] at h
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [hU_entry, b, OrthonormalBasis.reindex_apply]; rw [h, mul_comm]
  have hdiag : Umᴴ * A * Um = Matrix.diagonal μ := by
    rw [Matrix.mul_assoc, hAU, ← Matrix.mul_assoc, hUhU, Matrix.one_mul]
  rw [hdiag, Matrix.diagonal_apply_ne _ hac]

/-- **Commuting \(S(K)^\perp\) vanishing without trace preservation (all dimensions).**
If \(E_K\) is positivity-improving and the Hermitian matrices in \(S(K)^\perp\) pairwise commute,
then \(C_0(E_K) = 0\). -/
theorem not_hasRegularizedZeroErrorCapacity_of_commute_orth_of_isPositivityImproving
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hcomm : ∀ Z₁ Z₂ : Mat, Z₁.IsHermitian → Z₂.IsHermitian →
      (∀ X ∈ confusabilitySpan K, (X * Z₁).trace = 0) →
      (∀ X ∈ confusabilitySpan K, (X * Z₂).trace = 0) →
      Z₁ * Z₂ = Z₂ * Z₁) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  let F : Set Mat :=
    {H : Mat | H.IsHermitian ∧ ∀ X ∈ confusabilitySpan K, (X * H).trace = 0}
  obtain ⟨U, hU⟩ := exists_unitary_diag_of_commute_hermitian' F (fun _ h ↦ h.1)
    (fun _ h1 _ h2 ↦ hcomm _ _ h1.1 h2.1 h1.2 h2.2)
  refine not_hasRegularizedZeroErrorCapacity_of_unitary_diag_orth_of_isPositivityImproving
    K hPI (U := U) fun Z hZ a b hab ↦ ?_
  have hZmem : Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) :=
    (LinearMap.BilinForm.mem_orthogonal_iff).mpr hZ
  have hZh : ∀ X ∈ confusabilitySpan K, (X * Zᴴ).trace = 0 :=
    (LinearMap.BilinForm.mem_orthogonal_iff).mp (conjTranspose_mem_orth_confSpan K hZmem)
  let H₁ : Mat := Z + Zᴴ
  let H₂ : Mat := Complex.I • (Z - Zᴴ)
  have hH₁F : H₁ ∈ F := ⟨by simp [Matrix.IsHermitian, H₁, add_comm], fun X hX ↦ by
    simp [H₁, Matrix.mul_add, hZ X hX, hZh X hX]⟩
  have hH₂F : H₂ ∈ F := ⟨by
    simp [Matrix.IsHermitian, H₂, Complex.conj_I, neg_smul, ← smul_neg], fun X hX ↦ by
      simp [H₂, Matrix.mul_sub, hZ X hX, hZh X hX]⟩
  have hdecomp : Z = (1 / 2 : ℂ) • H₁ + (-(Complex.I / 2)) • H₂ := by
    ext i j
    simp only [H₁, H₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf; simp [Complex.I_sq]; ring
  rw [hdecomp]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, hU H₁ hH₁F a b hab, hU H₂ hH₂F a b hab, mul_zero,
    add_zero]

/-- Blocked-power form of
`not_hasRegularizedZeroErrorCapacity_of_commute_orth_of_isPositivityImproving`. -/
theorem not_hasRegularizedZeroErrorCapacity_pow_of_commute_orth_of_isPositivityImproving
    {ι : Type*} [Fintype ι] (K : ι → Mat) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    (hcomm : ∀ Z₁ Z₂ : Mat, Z₁.IsHermitian → Z₂.IsHermitian →
      (∀ X ∈ confusabilitySpan (block K n), (X * Z₁).trace = 0) →
      (∀ X ∈ confusabilitySpan (block K n), (X * Z₂).trace = 0) →
      Z₁ * Z₂ = Z₂ * Z₁) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasRegularizedZeroErrorCapacity_of_commute_orth_of_isPositivityImproving
    (block K n) hPI hcomm

end Kraus

end
