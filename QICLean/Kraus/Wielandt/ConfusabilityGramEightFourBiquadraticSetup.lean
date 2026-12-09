/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourReduction
import QICLean.Kraus.Wielandt.ConfusabilityGramReflection

/-!
# Normal-form reduction and degree-1 elimination for the 4B-0a branch at \((8, 4)\)

Supplies the reduction and low-degree support-graph obstruction for the \(4\text{B-}0\text{a}\)
branch of the \((8, 4), \dim_{\mathbb{C}} T = 4\) Gram-span problem:

1. **Quadratic matrix-pencil root (`Kraus.exists_nonzero_root_quadMat`):** for any
   \(t \in \mathbb{R}_{>0}^4\), \(\lambda \neq 0\), \(a \in \mathbb{C}\), and
   \(N \in M_4(\mathbb{C})\), the degree-\(8\) determinant
   \(\det\bigl((w^2 + a w) I_4 + w \lambda N + \lambda \operatorname{diag}(t)\bigr)\) has a
   nonzero complex root \(w\) with a corresponding nontrivial kernel vector.
2. **Normal-form reduction (`Kraus.exists_biquadratic_normalForm_of_oneDim_quotient`):** when
   both upper and lower quotient spaces \(S_U, S_V\) have dimension at most \(1\) modulo
   \(\operatorname{span}\{I_4, P^2\}\), constant rank \(4\) normalizes the complementary basis
   elements to \([P^2; P^{-1} L]\) and \([N; P^{-1}]\) with \(\{I_4, P^2, L, N\}\) linearly
   independent.
3. **Degree-\(1\) vertex elimination (`Kraus.not_deg1_of_biquadratic_normalForm`):** rules out
   every connected \(4\)-vertex support graph containing a degree-\(1\) vertex (\(P_4\), star
   \(K_{1,3}\), and paw) via coordinate rank drops and the non-edge entries of \(G_{22}, G_{33}\).

**Scope restriction (general dimension \(D \ge 6\)):** supplies the normal-form reduction and
degree-\(1\) support elimination for the \(4\text{B-}0\text{a}\) \((8, 4)\) Gram-span branch;
see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.exists_nonzero_root_quadMat`
* `Kraus.exists_biquadratic_normalForm_of_oneDim_quotient`
* `Kraus.not_deg1_of_biquadratic_normalForm`

## References

* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

noncomputable section

open scoped Matrix
open Matrix

namespace Kraus

local notation "Mat4" => Matrix (Fin 4) (Fin 4) ℂ
local notation "Mat84" => Matrix (Fin 8) (Fin 4) ℂ

private lemma kill_rank_four {Ksub : Submodule ℂ Mat84}
    (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 4) {U V : Mat4}
    (hmem : stackMat4 U V ∈ Ksub) (hne : stackMat4 U V ≠ 0)
    {v : Fin 4 → ℂ} (hv : v ≠ 0) (hU : U *ᵥ v = 0) (hV : V *ᵥ v = 0) : False := by
  have hAv : stackMat4 U V *ᵥ v = 0 := (stackMat4_mulVec_eq_zero_iff U V v).mpr ⟨hU, hV⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (stackMat4 U V).mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  simp only [Matrix.finrank_range_mulVecLin] at hrn; change (stackMat4 U V).rank + _ = 4 at hrn
  rw [hrank _ hmem hne] at hrn
  exact hv ((Submodule.mem_bot ℂ).mp
    ((Submodule.finrank_eq_zero.mp (by omega) : LinearMap.ker (stackMat4 U V).mulVecLin = ⊥) ▸ hAv))

/-- **Nonzero root of a monic-quadratic \(4 \times 4\) matrix pencil.** For strictly positive
\(t \in \mathbb{R}^4\), \(\lambda \neq 0\), \(a \in \mathbb{C}\), and \(N \in M_4(\mathbb{C})\),
there exist \(w \in \mathbb{C} \setminus \{0\}\) and \(v \in \mathbb{C}^4 \setminus \{0\}\)
satisfying
\(\bigl((w^2 + w a) I_4 + (w \lambda) N + \lambda \operatorname{diag}(t)\bigr) v = 0\). -/
theorem exists_nonzero_root_quadMat {t : Fin 4 → ℝ} (ht_pos : ∀ j, 0 < t j)
    {lam a : ℂ} (hlam : lam ≠ 0) (N : Mat4) :
    ∃ w : ℂ, w ≠ 0 ∧ ∃ v : Fin 4 → ℂ, v ≠ 0 ∧
      ((w ^ 2 + w * a) • (1 : Mat4) + (w * lam) • N +
        lam • diagonal (fun j ↦ (t j : ℂ))) *ᵥ v = 0 := by
  let M : Matrix (Fin 4) (Fin 4) (Polynomial ℂ) := fun i j ↦
    if i = j then
      Polynomial.X ^ 2 + Polynomial.C (a + lam * N i i) * Polynomial.X +
        Polynomial.C (lam * (t i : ℂ))
    else Polynomial.C (lam * N i j) * Polynomial.X
  let f : Polynomial ℂ := M.det
  have hdiag_monic : ∀ i : Fin 4, (M i i).Monic ∧ (M i i).natDegree = 2 := fun i ↦ by
    have hq : M i i = Polynomial.X ^ 2 +
        (Polynomial.C (a + lam * N i i) * Polynomial.X + Polynomial.C (lam * (t i : ℂ))) := by
      simp only [M, ↓reduceIte]; ring
    have hlt : (Polynomial.C (a + lam * N i i) * Polynomial.X +
        Polynomial.C (lam * (t i : ℂ))).degree < (Polynomial.X ^ 2 : Polynomial ℂ).degree := by
      have h1 : (Polynomial.C (a + lam * N i i) * Polynomial.X).degree ≤ 1 :=
        (Polynomial.degree_mul_le _ _).trans (by
          have hC : (Polynomial.C (a + lam * N i i)).degree ≤ 0 := Polynomial.degree_C_le
          simpa using add_le_add hC (le_refl (Polynomial.X : Polynomial ℂ).degree))
      have h2 : (Polynomial.C (lam * (t i : ℂ))).degree ≤ 0 := Polynomial.degree_C_le
      have h3 : (Polynomial.C (a + lam * N i i) * Polynomial.X +
          Polynomial.C (lam * (t i : ℂ))).degree ≤ 1 :=
        (Polynomial.degree_add_le _ _).trans (max_le h1 (h2.trans (by norm_num)))
      rw [Polynomial.degree_X_pow]; exact lt_of_le_of_lt h3 (by norm_num)
    rw [hq]
    exact ⟨(Polynomial.monic_X_pow 2).add_of_left hlt,
      by rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]⟩
  have hoff_deg : ∀ i j : Fin 4, i ≠ j → (M i j).natDegree ≤ 1 := fun i j hij ↦ by
    simp only [M, hij, ↓reduceIte]
    exact (Polynomial.natDegree_mul_le).trans
      (by simp only [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add, le_refl])
  have hf8 : f.coeff 8 = 1 := by
    rw [← Polynomial.lcoeff_apply, show f = M.det from rfl, Matrix.det_apply, map_sum]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 4))]
    · simp only [map_one, Units.smul_def, Units.val_one, one_zsmul, Equiv.Perm.coe_one, id_eq,
        Polynomial.lcoeff_apply]
      have hmon : (∏ i : Fin 4, M i i).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun i _ ↦ (hdiag_monic i).1
      have hdeg : (∏ i : Fin 4, M i i).natDegree = 8 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ (hdiag_monic i).1]
        simp [fun i ↦ (hdiag_monic i).2]
      rw [← hdeg]; exact hmon.leadingCoeff
    · intro σ _ hσ
      have hex : ∃ i₀ : Fin 4, σ i₀ ≠ i₀ := by
        by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have hlt : (∏ i : Fin 4, M (σ i) i).natDegree < 8 := by
        have hle := Polynomial.natDegree_prod_le (Finset.univ : Finset (Fin 4)) (fun i ↦ M (σ i) i)
        have hsum : ∑ i : Fin 4, (M (σ i) i).natDegree ≤ 7 := by
          have hbound : ∀ i : Fin 4, (M (σ i) i).natDegree ≤ if i = i₀ then 1 else 2 := fun i ↦ by
            by_cases hi : i = i₀
            · subst hi; simp only [↓reduceIte]; exact hoff_deg _ _ hi₀
            · simp only [hi, ↓reduceIte]
              by_cases hsi : σ i = i
              · rw [hsi, (hdiag_monic i).2]
              · exact (hoff_deg _ _ hsi).trans (by omega)
          calc ∑ i : Fin 4, (M (σ i) i).natDegree
              ≤ ∑ i : Fin 4, (if i = i₀ then 1 else 2) := Finset.sum_le_sum fun i _ ↦ hbound i
            _ = 7 := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
                  Finset.sum_congr rfl fun x hx ↦
                    show (if x = i₀ then 1 else 2) = 2 by simp [Finset.ne_of_mem_erase hx]]
                simp
        omega
      rw [Units.smul_def, map_zsmul, Polynomial.lcoeff_apply,
        Polynomial.coeff_eq_zero_of_natDegree_lt hlt, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hf_pos : 0 < f.degree := by
    have hfne : f ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hf8, h0, Polynomial.coeff_zero])
    have hle : 8 ≤ f.natDegree :=
      Polynomial.le_natDegree_of_ne_zero (by rw [hf8]; exact one_ne_zero)
    rw [Polynomial.degree_eq_natDegree hfne]; exact_mod_cast (by omega : 0 < f.natDegree)
  obtain ⟨w, hw⟩ := Complex.exists_root hf_pos
  have heval : ∀ z : ℂ, f.eval z =
      ((z ^ 2 + z * a) • (1 : Mat4) + (z * lam) • N +
        lam • diagonal (fun j ↦ (t j : ℂ))).det := fun z ↦ by
    rw [← Polynomial.coe_evalRingHom, show f = M.det from rfl, RingHom.map_det]
    congr 1; ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom]
    by_cases hij : i = j
    · subst hij
      simp only [M, ↓reduceIte, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C, Matrix.add_apply, Matrix.smul_apply, one_apply_eq,
        diagonal_apply_eq, smul_eq_mul, mul_one]; ring
    · simp only [M, hij, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Matrix.add_apply, Matrix.smul_apply, one_apply_ne hij, diagonal_apply_ne _ hij, smul_eq_mul,
        mul_zero, zero_add, add_zero]; ring
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have h1 := hw; rw [Polynomial.IsRoot, h0, heval 0] at h1
    have hdiag_eq : ((0 ^ 2 + 0 * a) • (1 : Mat4) + (0 * lam) • N +
        lam • diagonal (fun j ↦ (t j : ℂ))) = diagonal (fun j ↦ lam * (t j : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag_eq, Matrix.det_diagonal] at h1
    exact (Finset.prod_ne_zero_iff.mpr fun j _ ↦
      mul_ne_zero hlam (Complex.ofReal_ne_zero.mpr (ht_pos j).ne')) h1
  let A : Mat4 := (w ^ 2 + w * a) • (1 : Mat4) + (w * lam) • N +
    lam • diagonal (fun j ↦ (t j : ℂ))
  have hdet0 : A.det = 0 := by rw [← heval w]; exact hw
  obtain ⟨v, hvne, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  exact ⟨w, hw_ne, v, hvne, hAv⟩

/-! ### Normal-form reduction for one-dimensional quotients (4B-0a) -/

/-- Linear independence of \(\{I_4, P^2, L, N\}\) in the normal form, from the constant-rank
property. -/
private lemma linearIndependent_normalForm_bq {Ksub : Submodule ℂ Mat84}
    (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 4)
    {p : Fin 4 → ℝ} (hp_pos : ∀ j, 0 < p j) (hp_inj : Function.Injective p) {L N : Mat4}
    (hA₀ : stackMat4 1 0 ∈ Ksub) (hA₁ : stackMat4 0 (diagonal fun j ↦ (p j : ℂ)) ∈ Ksub) :
    let P : Mat4 := diagonal fun j ↦ (p j : ℂ)
    let Pinv : Mat4 := diagonal fun j ↦ (((p j)⁻¹ : ℝ) : ℂ)
    let Dt : Mat4 := diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)
    stackMat4 Dt (Pinv * L) ∈ Ksub → stackMat4 N Pinv ∈ Ksub →
    (∀ r₀ r₁ c₂ c₃ : ℂ, (c₂ ≠ 0 ∨ c₃ ≠ 0) →
      r₀ • stackMat4 1 0 + r₁ • stackMat4 0 P +
        c₂ • stackMat4 Dt (Pinv * L) + c₃ • stackMat4 N Pinv ≠ 0) →
    LinearIndependent ℂ ![(1 : Mat4), Dt, L, N] := by
  intro P Pinv Dt hB₂_mem hB₃_mem hB23_ne
  have hPinvP : Pinv * P = 1 := diagonal_inv_mul_ofReal fun j ↦ (hp_pos j).ne'
  have hDt_eq : Dt = P * P := by simp only [Dt, P, diagonal_mul_diagonal, sq, Complex.ofReal_mul]
  have hPinvDt : Pinv * Dt = P := by rw [hDt_eq, ← mul_assoc, hPinvP, one_mul]
  have ht_pos : ∀ j : Fin 4, 0 < p j ^ 2 := fun j ↦ sq_pos_of_pos (hp_pos j)
  have ht_inj : Function.Injective (fun j ↦ p j ^ 2) := fun i j h ↦ by
    have h1 : (p i - p j) * (p i + p j) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hp_inj (sub_eq_zero.mp h2)
    · linarith [hp_pos i, hp_pos j]
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum : c 0 • (1 : Mat4) + c 1 • Dt + c 2 • L + c 3 • N = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hc
  have hB23_stack : ∀ r₀ r₁ c₂ c₃ : ℂ,
      r₀ • stackMat4 1 0 + r₁ • stackMat4 0 P +
        c₂ • stackMat4 Dt (Pinv * L) + c₃ • stackMat4 N Pinv =
      stackMat4 (r₀ • 1 + c₂ • Dt + c₃ • N) (r₁ • P + c₂ • (Pinv * L) + c₃ • Pinv) :=
    fun r₀ r₁ c₂ c₃ ↦ by ext i j; by_cases hi : i.val < 4 <;> simp [stackMat4, hi]
  have hc23_zero : c 2 = 0 ∧ c 3 = 0 := by
    by_cases hc2 : c 2 = 0
    · refine ⟨hc2, ?_⟩
      by_contra hc3
      have hN : N = (-(c 0 / c 3)) • (1 : Mat4) + (-(c 1 / c 3)) • Dt := by
        rw [hc2, zero_smul, add_zero] at hsum
        have h1 : c 3 • N = -(c 0 • 1 + c 1 • Dt) := eq_neg_of_add_eq_zero_right hsum
        have h2 := congrArg ((c 3)⁻¹ • ·) h1
        simp only [smul_smul, inv_mul_cancel₀ hc3, one_smul, smul_neg, smul_add] at h2
        rw [h2]; simp only [div_eq_inv_mul, neg_smul]; abel
      let e₀ : Fin 4 → ℂ := Pi.single 0 1
      have he₀ : e₀ ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [e₀] using congrFun h0 0)
      let r₀ : ℂ := c 0 / c 3 + (c 1 / c 3) * ((p 0 ^ 2 : ℝ) : ℂ)
      let r₁ : ℂ := -(((p 0 ^ 2)⁻¹ : ℝ) : ℂ)
      have hmem := Ksub.add_mem (Ksub.add_mem (Ksub.add_mem (Ksub.smul_mem r₀ hA₀)
        (Ksub.smul_mem r₁ hA₁)) (Ksub.smul_mem 0 hB₂_mem)) (Ksub.smul_mem 1 hB₃_mem)
      have hne := hB23_ne r₀ r₁ 0 1 (Or.inr one_ne_zero)
      rw [hB23_stack] at hmem hne
      refine kill_rank_four hrank hmem hne he₀ ?_ ?_
      · rw [zero_smul, add_zero, one_smul, hN]
        ext i; by_cases hi : i = 0
        · subst hi; simp [e₀, r₀, Dt]; ring
        · simp [e₀, hi, Dt, one_apply_ne hi]
      · rw [zero_smul, add_zero, one_smul]
        ext i; by_cases hi : i = 0
        · subst hi
          have hp0 : (p 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp_pos 0).ne'
          simp only [e₀, r₁, P, Pinv, add_mulVec, smul_mulVec, mulVec_diagonal, Pi.add_apply,
            Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Pi.zero_apply]
          push_cast; field_simp [hp0]; ring
        · simp [e₀, hi, P, Pinv]
    · by_cases hc3 : c 3 = 0
      · exfalso
        have hL : L = (-(c 0 / c 2)) • (1 : Mat4) + (-(c 1 / c 2)) • Dt := by
          rw [hc3, zero_smul, add_zero] at hsum
          have h1 : c 2 • L = -(c 0 • 1 + c 1 • Dt) := eq_neg_of_add_eq_zero_right hsum
          have h2 := congrArg ((c 2)⁻¹ • ·) h1
          simp only [smul_smul, inv_mul_cancel₀ hc2, one_smul, smul_neg, smul_add] at h2
          rw [h2]; simp only [div_eq_inv_mul, neg_smul]; abel
        let e₀ : Fin 4 → ℂ := Pi.single 0 1
        have he₀ : e₀ ≠ 0 := fun h0 ↦
          (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [e₀] using congrFun h0 0)
        let r₀ : ℂ := -((p 0 ^ 2 : ℝ) : ℂ)
        let r₁ : ℂ := (c 0 / c 2) * (((p 0 ^ 2)⁻¹ : ℝ) : ℂ) + c 1 / c 2
        have hmem := Ksub.add_mem (Ksub.add_mem (Ksub.add_mem (Ksub.smul_mem r₀ hA₀)
          (Ksub.smul_mem r₁ hA₁)) (Ksub.smul_mem 1 hB₂_mem)) (Ksub.smul_mem 0 hB₃_mem)
        have hne := hB23_ne r₀ r₁ 1 0 (Or.inl one_ne_zero)
        rw [hB23_stack] at hmem hne
        refine kill_rank_four hrank hmem hne he₀ ?_ ?_
        · rw [zero_smul, add_zero, one_smul]
          ext i; by_cases hi : i = 0
          · subst hi; simp [e₀, r₀, Dt]
          · simp [e₀, hi, Dt, one_apply_ne hi]
        · rw [zero_smul, add_zero, one_smul, hL, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
            Matrix.mul_one, hPinvDt]
          ext i; by_cases hi : i = 0
          · subst hi
            have hp0 : (p 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp_pos 0).ne'
            simp only [e₀, r₁, P, Pinv, add_mulVec, smul_mulVec, mulVec_diagonal, Pi.add_apply,
              Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Pi.zero_apply]
            push_cast; field_simp [hp0]; ring
          · simp [e₀, hi, P, Pinv]
      · exfalso
        let lam : ℂ := -(c 3 / c 2); let a : ℂ := -(c 0 / c 2); let b : ℂ := -(c 1 / c 2)
        have hlam : lam ≠ 0 := neg_ne_zero.mpr (div_ne_zero hc3 hc2)
        have hL : L = lam • N + a • (1 : Mat4) + b • Dt := by
          have h1 : c 2 • L = -(c 0 • 1 + c 1 • Dt + c 3 • N) :=
            eq_neg_of_add_eq_zero_right (by rw [← hsum]; abel)
          have h2 := congrArg ((c 2)⁻¹ • ·) h1
          simp only [smul_smul, inv_mul_cancel₀ hc2, one_smul, smul_neg, smul_add] at h2
          rw [h2]; simp only [lam, a, b, div_eq_inv_mul, neg_smul]; abel
        obtain ⟨w, hw_ne, v, hv_ne, hMv⟩ := exists_nonzero_root_quadMat ht_pos hlam N
        let M : Mat4 := (w ^ 2 + w * a) • (1 : Mat4) + (w * lam) • N + lam • Dt
        have hMv' : M *ᵥ v = 0 := hMv
        let r₀ : ℂ := w ^ 2 + w * a
        let r₁ : ℂ := lam ^ 2 / w - lam * b
        have hmem := Ksub.add_mem (Ksub.add_mem (Ksub.add_mem (Ksub.smul_mem r₀ hA₀)
          (Ksub.smul_mem r₁ hA₁)) (Ksub.smul_mem lam hB₂_mem)) (Ksub.smul_mem (w * lam) hB₃_mem)
        have hne := hB23_ne r₀ r₁ lam (w * lam) (Or.inl hlam)
        rw [hB23_stack] at hmem hne
        refine kill_rank_four hrank hmem hne hv_ne ?_ ?_
        · rw [show r₀ • (1 : Mat4) + lam • Dt + (w * lam) • N = M by simp only [M, r₀]; abel]
          exact hMv'
        · have hbot : r₁ • P + lam • (Pinv * L) + (w * lam) • Pinv = (lam / w) • (Pinv * M) := by
            rw [hL]
            simp only [M, r₁, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hPinvDt]
            rw [show (lam ^ 2 / w - lam * b) • P +
                lam • (lam • (Pinv * N) + a • Pinv + b • P) + (w * lam) • Pinv =
                ((lam ^ 2 / w) • P + (lam * a + w * lam) • Pinv + (lam * lam) • (Pinv * N)) by
                module]
            rw [show (lam / w) • ((w ^ 2 + w * a) • Pinv + (w * lam) • (Pinv * N) + lam • P) =
                ((lam / w * lam) • P + (lam / w * (w ^ 2 + w * a)) • Pinv +
                  (lam / w * (w * lam)) • (Pinv * N)) by module]
            have e1 : lam / w * lam = lam ^ 2 / w := by field_simp
            have e2 : lam / w * (w ^ 2 + w * a) = lam * a + w * lam := by field_simp; ring
            have e3 : lam / w * (w * lam) = lam * lam := by field_simp
            rw [e1, e2, e3]
          rw [hbot, smul_mulVec, ← mulVec_mulVec, hMv', mulVec_zero, smul_zero]
  rw [hc23_zero.1, hc23_zero.2, zero_smul, zero_smul, add_zero, add_zero] at hsum
  have h00 : c 0 + c 1 * ((p 0 ^ 2 : ℝ) : ℂ) = 0 := by
    simpa [Dt] using congrFun (congrFun hsum 0) 0
  have h11 : c 0 + c 1 * ((p 1 ^ 2 : ℝ) : ℂ) = 0 := by
    simpa [Dt] using congrFun (congrFun hsum 1) 1
  have hc1 : c 1 = 0 := (mul_eq_zero.mp (by linear_combination h11 - h00 :
    c 1 * (((p 1 ^ 2 : ℝ) : ℂ) - ((p 0 ^ 2 : ℝ) : ℂ)) = 0)).resolve_right
    (sub_ne_zero.mpr fun h ↦ (by decide : (1 : Fin 4) ≠ 0) (ht_inj (Complex.ofReal_injective h)))
  have hc0 : c 0 = 0 := by rw [hc1, zero_mul, add_zero] at h00; exact h00
  intro j; fin_cases j; exacts [hc0, hc1, hc23_zero.1, hc23_zero.2]

/-- **Normal-form reduction for the \(4\text{B-}0\text{a}\) branch.** Given a constant-rank-\(4\)
subspace \(K \subseteq M_{8 \times 4}(\mathbb{C})\) containing linearly independent
\([I_4; 0], [0; P], [U_2; V_2], [U_3; V_3]\) with strictly positive pairwise distinct diagonal
entries of \(P\), if both \(S_U\) and \(S_V\) have dimension at most \(1\) modulo
\(\operatorname{span}\{I_4, P^2\}\), then \(K\) contains \([P^2; P^{-1} L]\) and \([N; P^{-1}]\)
for matrices \(L, N \in M_4(\mathbb{C})\) such that \(\{I_4, P^2, L, N\}\) is linearly
independent. -/
theorem exists_biquadratic_normalForm_of_oneDim_quotient {Ksub : Submodule ℂ Mat84}
    (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 4)
    {p : Fin 4 → ℝ} (hp_pos : ∀ j, 0 < p j) (hp_inj : Function.Injective p)
    {U₂ V₂ U₃ V₃ : Mat4}
    (hA₀ : stackMat4 1 0 ∈ Ksub)
    (hA₁ : stackMat4 0 (diagonal fun j ↦ (p j : ℂ)) ∈ Ksub)
    (hA₂ : stackMat4 U₂ V₂ ∈ Ksub) (hA₃ : stackMat4 U₃ V₃ ∈ Ksub)
    (hli : LinearIndependent ℂ
      ![stackMat4 1 0, stackMat4 0 (diagonal fun j ↦ (p j : ℂ)),
        stackMat4 U₂ V₂, stackMat4 U₃ V₃])
    (hU_dep : ∃ a₂ a₃ : ℂ, (a₂ ≠ 0 ∨ a₃ ≠ 0) ∧ a₂ • U₂ + a₃ • U₃ ∈
      Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)} : Set Mat4))
    (hV_dep : ∃ b₂ b₃ : ℂ, (b₂ ≠ 0 ∨ b₃ ≠ 0) ∧
      b₂ • (diagonal (fun j ↦ (p j : ℂ)) * V₂) + b₃ • (diagonal (fun j ↦ (p j : ℂ)) * V₃) ∈
      Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)} : Set Mat4)) :
    let Pinv : Mat4 := diagonal fun j ↦ (((p j)⁻¹ : ℝ) : ℂ)
    let Dt : Mat4 := diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)
    ∃ L N : Mat4,
      stackMat4 Dt (Pinv * L) ∈ Ksub ∧ stackMat4 N Pinv ∈ Ksub ∧
      LinearIndependent ℂ ![(1 : Mat4), Dt, L, N] := by
  intro Pinv Dt
  let P : Mat4 := diagonal fun j ↦ (p j : ℂ)
  have hPinvP : Pinv * P = 1 := diagonal_inv_mul_ofReal fun j ↦ (hp_pos j).ne'
  have hPPinv : P * Pinv = 1 := by
    rw [show P * Pinv = Pinv * P by ext i j; by_cases h : i = j <;> simp [P, Pinv, h, mul_comm]]
    exact hPinvP
  have hDt_eq : Dt = P * P := by simp only [Dt, P, diagonal_mul_diagonal, sq, Complex.ofReal_mul]
  have hPinvDt : Pinv * Dt = P := by rw [hDt_eq, ← mul_assoc, hPinvP, one_mul]
  have hcomb_ne : ∀ r₀ r₁ c₂ c₃ : ℂ, (c₂ ≠ 0 ∨ c₃ ≠ 0) →
      r₀ • stackMat4 1 0 + r₁ • stackMat4 0 P + c₂ • stackMat4 U₂ V₂ + c₃ • stackMat4 U₃ V₃ ≠ 0 :=
    fun r₀ r₁ c₂ c₃ hne h0 ↦ by
      have hlin := Fintype.linearIndependent_iff.mp hli ![r₀, r₁, c₂, c₃]
        (by simpa [Fin.sum_univ_four, P, add_assoc] using h0)
      rcases hne with h | h; exacts [h (hlin 2), h (hlin 3)]
  have hstack_lin : ∀ r₀ r₁ c₂ c₃ : ℂ,
      r₀ • stackMat4 1 0 + r₁ • stackMat4 0 P + c₂ • stackMat4 U₂ V₂ + c₃ • stackMat4 U₃ V₃ =
      stackMat4 (r₀ • 1 + c₂ • U₂ + c₃ • U₃) (r₁ • P + c₂ • V₂ + c₃ • V₃) := fun r₀ r₁ c₂ c₃ ↦ by
    ext i j; by_cases hi : i.val < 4 <;> simp [stackMat4, hi]
  obtain ⟨a₂, a₃, ha_ne, ha_mem⟩ := hU_dep
  obtain ⟨α₀, α₁, hα_eq⟩ := Submodule.mem_span_pair.mp ha_mem
  obtain ⟨b₂, b₃, hb_ne, hb_mem⟩ := hV_dep
  obtain ⟨β₀, β₁, hβ_eq⟩ := Submodule.mem_span_pair.mp hb_mem
  change α₀ • (1 : Mat4) + α₁ • Dt = a₂ • U₂ + a₃ • U₃ at hα_eq
  change β₀ • (1 : Mat4) + β₁ • Dt = b₂ • (P * V₂) + b₃ • (P * V₃) at hβ_eq
  have hα₁_ne : α₁ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul, add_zero] at hα_eq
    let V' : Mat4 := a₂ • V₂ + a₃ • V₃
    obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue (Pinv * V').mulVecLin
    obtain ⟨v, hveig⟩ := hlam.exists_hasEigenvector
    have hVv : (V' - lam • P) *ᵥ v = 0 := by
      have h1 : (Pinv * V') *ᵥ v = lam • v := hveig.apply_eq_smul
      have h2 := congrArg (P *ᵥ ·) h1
      rw [mulVec_mulVec, ← Matrix.mul_assoc, hPPinv, Matrix.one_mul, mulVec_smul] at h2
      rw [sub_mulVec, smul_mulVec, h2, sub_self]
    have heq : stackMat4 0 (V' - lam • P) =
        (-α₀) • stackMat4 1 0 + (-lam) • stackMat4 0 P +
          a₂ • stackMat4 U₂ V₂ + a₃ • stackMat4 U₃ V₃ := by
      rw [hstack_lin]; congr 1
      · rw [show (-α₀) • (1 : Mat4) + a₂ • U₂ + a₃ • U₃ = (-α₀) • 1 + (a₂ • U₂ + a₃ • U₃) by abel,
          ← hα_eq]; module
      · simp only [V']; module
    exact kill_rank_four hrank
      (heq ▸ Ksub.add_mem (Ksub.add_mem (Ksub.add_mem (Ksub.smul_mem _ hA₀) (Ksub.smul_mem _ hA₁))
        (Ksub.smul_mem _ hA₂)) (Ksub.smul_mem _ hA₃))
      (heq ▸ hcomb_ne _ _ _ _ ha_ne) hveig.2 (zero_mulVec v) hVv
  have hβ₀_ne : β₀ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul, zero_add] at hβ_eq
    have hV' : b₂ • V₂ + b₃ • V₃ = β₁ • P := by
      calc b₂ • V₂ + b₃ • V₃ = Pinv * (P * (b₂ • V₂ + b₃ • V₃)) := by
            rw [← Matrix.mul_assoc, hPinvP, Matrix.one_mul]
        _ = Pinv * (β₁ • Dt) := by
            rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, ← hβ_eq]
        _ = β₁ • P := by rw [Matrix.mul_smul, hPinvDt]
    let U' : Mat4 := b₂ • U₂ + b₃ • U₃
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue U'.mulVecLin
    obtain ⟨v, hveig⟩ := hμ.exists_hasEigenvector
    have hUv : (U' - μ • (1 : Mat4)) *ᵥ v = 0 := by
      have hv : U' *ᵥ v = μ • v := hveig.apply_eq_smul
      rw [sub_mulVec, hv, smul_mulVec, one_mulVec, sub_self]
    have heq : stackMat4 (U' - μ • 1) 0 =
        (-μ) • stackMat4 1 0 + (-β₁) • stackMat4 0 P +
          b₂ • stackMat4 U₂ V₂ + b₃ • stackMat4 U₃ V₃ := by
      rw [hstack_lin]; congr 1
      · simp only [U']; module
      · rw [show (-β₁) • P + b₂ • V₂ + b₃ • V₃ = (-β₁) • P + (b₂ • V₂ + b₃ • V₃) by abel, hV']
        module
    exact kill_rank_four hrank
      (heq ▸ Ksub.add_mem (Ksub.add_mem (Ksub.add_mem (Ksub.smul_mem _ hA₀) (Ksub.smul_mem _ hA₁))
        (Ksub.smul_mem _ hA₂)) (Ksub.smul_mem _ hA₃))
      (heq ▸ hcomb_ne _ _ _ _ hb_ne) hveig.2 hUv (zero_mulVec v)
  let L : Mat4 := P * (α₁⁻¹ • (a₂ • V₂ + a₃ • V₃))
  let N : Mat4 := β₀⁻¹ • (b₂ • U₂ + b₃ • U₃)
  have hB₂_eq : stackMat4 Dt (Pinv * L) =
      (-(α₁⁻¹ * α₀)) • stackMat4 1 0 + (0 : ℂ) • stackMat4 0 P +
        (α₁⁻¹ * a₂) • stackMat4 U₂ V₂ + (α₁⁻¹ * a₃) • stackMat4 U₃ V₃ := by
    rw [hstack_lin]; congr 1
    · rw [show (-(α₁⁻¹ * α₀)) • (1 : Mat4) + (α₁⁻¹ * a₂) • U₂ + (α₁⁻¹ * a₃) • U₃ =
        α₁⁻¹ • (a₂ • U₂ + a₃ • U₃ - α₀ • 1) by module, ← hα_eq]
      rw [show α₀ • (1 : Mat4) + α₁ • Dt - α₀ • 1 = α₁ • Dt by abel,
        smul_smul, inv_mul_cancel₀ hα₁_ne, one_smul]
    · simp only [L, ← Matrix.mul_assoc, hPinvP, Matrix.one_mul, zero_smul, zero_add]; module
  have hB₃_eq : stackMat4 N Pinv =
      (0 : ℂ) • stackMat4 1 0 + (-(β₀⁻¹ * β₁)) • stackMat4 0 P +
        (β₀⁻¹ * b₂) • stackMat4 U₂ V₂ + (β₀⁻¹ * b₃) • stackMat4 U₃ V₃ := by
    rw [hstack_lin]; congr 1
    · simp only [N, zero_smul, zero_add]; module
    · have hPV : P * ((-(β₀⁻¹ * β₁)) • P + (β₀⁻¹ * b₂) • V₂ + (β₀⁻¹ * b₃) • V₃) = 1 := by
        rw [show (-(β₀⁻¹ * β₁)) • P + (β₀⁻¹ * b₂) • V₂ + (β₀⁻¹ * b₃) • V₃ =
          β₀⁻¹ • (b₂ • V₂ + b₃ • V₃ - β₁ • P) by module,
          Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.mul_smul, ← hDt_eq, ← hβ_eq,
          show β₀ • (1 : Mat4) + β₁ • Dt - β₁ • Dt = β₀ • 1 by abel,
          smul_smul, inv_mul_cancel₀ hβ₀_ne, one_smul]
      calc Pinv = Pinv * (P * ((-(β₀⁻¹ * β₁)) • P + (β₀⁻¹ * b₂) • V₂ + (β₀⁻¹ * b₃) • V₃)) := by
            rw [hPV, Matrix.mul_one]
        _ = (-(β₀⁻¹ * β₁)) • P + (β₀⁻¹ * b₂) • V₂ + (β₀⁻¹ * b₃) • V₃ := by
            rw [← Matrix.mul_assoc, hPinvP, Matrix.one_mul]
  have hB₂_mem : stackMat4 Dt (Pinv * L) ∈ Ksub :=
    hB₂_eq ▸ Ksub.add_mem (Ksub.add_mem (Ksub.add_mem (Ksub.smul_mem _ hA₀) (Ksub.smul_mem _ hA₁))
      (Ksub.smul_mem _ hA₂)) (Ksub.smul_mem _ hA₃)
  have hB₃_mem : stackMat4 N Pinv ∈ Ksub :=
    hB₃_eq ▸ Ksub.add_mem (Ksub.add_mem (Ksub.add_mem (Ksub.smul_mem _ hA₀) (Ksub.smul_mem _ hA₁))
      (Ksub.smul_mem _ hA₂)) (Ksub.smul_mem _ hA₃)
  have hdet_ab : a₂ * b₃ - a₃ * b₂ ≠ 0 := by
    intro hdet0
    have hprop : ∃ k : ℂ, k ≠ 0 ∧ b₂ = k * a₂ ∧ b₃ = k * a₃ := by
      rcases ha_ne with h2 | h3
      · refine ⟨b₂ / a₂, fun hk ↦ ?_, by field_simp [h2], ?_⟩
        · have hb20 : b₂ = 0 := (div_eq_zero_iff.mp hk).resolve_right h2
          rw [hb20, mul_zero, sub_zero] at hdet0
          exact hb_ne.resolve_left (not_not.mpr hb20) ((mul_eq_zero.mp hdet0).resolve_left h2)
        · field_simp [h2]; linear_combination hdet0
      · refine ⟨b₃ / a₃, fun hk ↦ ?_, ?_, by field_simp [h3]⟩
        · have hb30 : b₃ = 0 := (div_eq_zero_iff.mp hk).resolve_right h3
          rw [hb30, mul_zero, zero_sub, neg_eq_zero] at hdet0
          exact hb_ne.resolve_right (not_not.mpr hb30) ((mul_eq_zero.mp hdet0).resolve_left h3)
        · field_simp [h3]; linear_combination -hdet0
    obtain ⟨k, hk_ne, hb2k, hb3k⟩ := hprop
    have hPVa : P * (a₂ • V₂ + a₃ • V₃) = (k⁻¹ * β₀) • (1 : Mat4) + (k⁻¹ * β₁) • Dt := by
      have h1 : k • (P * (a₂ • V₂ + a₃ • V₃)) = β₀ • 1 + β₁ • Dt := by
        rw [hb2k, hb3k] at hβ_eq
        rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
          show k • (a₂ • (P * V₂) + a₃ • (P * V₃)) =
            (k * a₂) • (P * V₂) + (k * a₃) • (P * V₃) by module, ← hβ_eq]
      have h2 := congrArg (k⁻¹ • ·) h1
      simpa [smul_smul, inv_mul_cancel₀ hk_ne] using h2
    let e₀ : Fin 4 → ℂ := Pi.single 0 1
    have he₀ : e₀ ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [e₀] using congrFun h0 0)
    let r₀ : ℂ := -(α₀ + α₁ * ((p 0 ^ 2 : ℝ) : ℂ))
    let r₁ : ℂ := -(k⁻¹ * β₀ * (((p 0 ^ 2)⁻¹ : ℝ) : ℂ) + k⁻¹ * β₁)
    have hmem := Ksub.add_mem (Ksub.add_mem (Ksub.add_mem (Ksub.smul_mem r₀ hA₀)
      (Ksub.smul_mem r₁ hA₁)) (Ksub.smul_mem a₂ hA₂)) (Ksub.smul_mem a₃ hA₃)
    have hne := hcomb_ne r₀ r₁ a₂ a₃ ha_ne
    rw [hstack_lin] at hmem hne
    refine kill_rank_four hrank hmem hne he₀ ?_ ?_
    · rw [show r₀ • (1 : Mat4) + a₂ • U₂ + a₃ • U₃ = r₀ • 1 + (a₂ • U₂ + a₃ • U₃) by abel,
        ← hα_eq]
      ext i; by_cases hi : i = 0
      · subst hi; simp [e₀, r₀, Dt]
      · simp [e₀, hi, Dt, one_apply_ne hi]
    · have hVa : a₂ • V₂ + a₃ • V₃ = (k⁻¹ * β₀) • Pinv + (k⁻¹ * β₁) • P := by
        calc a₂ • V₂ + a₃ • V₃ = Pinv * (P * (a₂ • V₂ + a₃ • V₃)) := by
              rw [← Matrix.mul_assoc, hPinvP, Matrix.one_mul]
          _ = (k⁻¹ * β₀) • Pinv + (k⁻¹ * β₁) • P := by
              rw [hPVa, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hPinvDt]
      rw [show r₁ • P + a₂ • V₂ + a₃ • V₃ = r₁ • P + (a₂ • V₂ + a₃ • V₃) by abel, hVa]
      ext i; by_cases hi : i = 0
      · subst hi
        have hp0 : (p 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp_pos 0).ne'
        simp only [e₀, r₁, P, Pinv, add_mulVec, smul_mulVec, mulVec_diagonal, Pi.add_apply,
          Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Pi.zero_apply]
        push_cast; field_simp [hp0]; ring
      · simp [e₀, hi, P, Pinv]
  have hB23_ne : ∀ r₀ r₁ c₂ c₃ : ℂ, (c₂ ≠ 0 ∨ c₃ ≠ 0) →
      r₀ • stackMat4 1 0 + r₁ • stackMat4 0 P +
        c₂ • stackMat4 Dt (Pinv * L) + c₃ • stackMat4 N Pinv ≠ 0 := fun r₀ r₁ c₂ c₃ hne ↦ by
    rw [hB₂_eq, hB₃_eq]
    have heq : r₀ • stackMat4 1 0 + r₁ • stackMat4 0 P +
        c₂ • ((-(α₁⁻¹ * α₀)) • stackMat4 1 0 + (0 : ℂ) • stackMat4 0 P +
          (α₁⁻¹ * a₂) • stackMat4 U₂ V₂ + (α₁⁻¹ * a₃) • stackMat4 U₃ V₃) +
        c₃ • ((0 : ℂ) • stackMat4 1 0 + (-(β₀⁻¹ * β₁)) • stackMat4 0 P +
          (β₀⁻¹ * b₂) • stackMat4 U₂ V₂ + (β₀⁻¹ * b₃) • stackMat4 U₃ V₃) =
      (r₀ - c₂ * (α₁⁻¹ * α₀)) • stackMat4 1 0 + (r₁ - c₃ * (β₀⁻¹ * β₁)) • stackMat4 0 P +
        (c₂ * (α₁⁻¹ * a₂) + c₃ * (β₀⁻¹ * b₂)) • stackMat4 U₂ V₂ +
        (c₂ * (α₁⁻¹ * a₃) + c₃ * (β₀⁻¹ * b₃)) • stackMat4 U₃ V₃ := by module
    rw [heq]; refine hcomb_ne _ _ _ _ ?_
    by_contra hboth; push Not at hboth
    have h2 : (c₂ * α₁⁻¹) * (a₂ * b₃ - a₃ * b₂) = 0 := by
      linear_combination b₃ * hboth.1 - b₂ * hboth.2
    have h3 : (c₃ * β₀⁻¹) * (a₂ * b₃ - a₃ * b₂) = 0 := by
      linear_combination a₂ * hboth.2 - a₃ * hboth.1
    rcases hne with h | h
    · exact mul_ne_zero h (inv_ne_zero hα₁_ne) ((mul_eq_zero.mp h2).resolve_right hdet_ab)
    · exact mul_ne_zero h (inv_ne_zero hβ₀_ne) ((mul_eq_zero.mp h3).resolve_right hdet_ab)
  exact ⟨L, N, hB₂_mem, hB₃_mem,
    linearIndependent_normalForm_bq hrank hp_pos hp_inj hA₀ hA₁ hB₂_mem hB₃_mem hB23_ne⟩

/-! ### Degree-1 vertex elimination -/

/-- **Degree-\(1\) vertex elimination in \(4\text{B-}0\text{a}\) normal form.** Any connected
support graph of \((L, N)\) with a degree-\(1\) vertex \(v_0\) (covering \(P_4\), the star
\(K_{1,3}\), and the paw) contradicts constant rank \(4\) together with
\(G_{22}, G_{33} \in \operatorname{span}\{I_4, P^2, L, N\}\). -/
theorem not_deg1_of_biquadratic_normalForm {Ksub : Submodule ℂ Mat84}
    (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 4)
    {p : Fin 4 → ℝ} (hp_pos : ∀ j, 0 < p j) (hp_inj : Function.Injective p)
    {L N : Mat4}
    (hA₀ : stackMat4 1 0 ∈ Ksub)
    (hA₁ : stackMat4 0 (diagonal fun j ↦ (p j : ℂ)) ∈ Ksub)
    (hB₂ : stackMat4 (diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ))
      (diagonal (fun j ↦ (((p j)⁻¹ : ℝ) : ℂ)) * L) ∈ Ksub)
    (hB₃ : stackMat4 N (diagonal fun j ↦ (((p j)⁻¹ : ℝ) : ℂ)) ∈ Ksub)
    (hG22_mem : diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)) * diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)) +
      Lᴴ * (diagonal (fun j ↦ (((p j ^ 2)⁻¹ : ℝ) : ℂ)) * L) ∈
      Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ), L, N} : Set Mat4))
    (hG33_mem : Nᴴ * N + diagonal (fun j ↦ (((p j ^ 2)⁻¹ : ℝ) : ℂ)) ∈
      Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ), L, N} : Set Mat4))
    (hsym : ∀ i j : Fin 4, i ≠ j → (L i j ≠ 0 ∨ N i j ≠ 0) → (L j i ≠ 0 ∨ N j i ≠ 0))
    {v₀ v₁ v₂ : Fin 4} (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂)
    (huniq : ∀ w : Fin 4, v₀ ≠ w → (L v₀ w ≠ 0 ∨ N v₀ w ≠ 0) → w = v₁)
    (he12 : L v₁ v₂ ≠ 0 ∨ N v₁ v₂ ≠ 0) : False := by
  let P : Mat4 := diagonal fun j ↦ (p j : ℂ)
  let Pinv : Mat4 := diagonal fun j ↦ (((p j)⁻¹ : ℝ) : ℂ)
  let Dt : Mat4 := diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)
  have ht_inj : Function.Injective (fun j ↦ p j ^ 2) := fun i j h ↦ by
    have h1 : (p i - p j) * (p i + p j) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hp_inj (sub_eq_zero.mp h2)
    · linarith [hp_pos i, hp_pos j]
  have hzero_col : ∀ k : Fin 4, k ≠ v₀ → k ≠ v₁ → L k v₀ = 0 ∧ N k v₀ = 0 := fun k hk0 hk1 ↦ by
    by_contra h; push Not at h
    have hne : L k v₀ ≠ 0 ∨ N k v₀ ≠ 0 := by tauto
    exact hk1 (huniq k hk0.symm (hsym k v₀ hk0 hne))
  have hzero_row02 : L v₀ v₂ = 0 ∧ N v₀ v₂ = 0 := by
    by_contra h; push Not at h
    exact h12.symm (huniq v₂ h02 (by tauto))
  let e₀ : Fin 4 → ℂ := Pi.single v₀ (1 : ℂ)
  have he₀ : e₀ ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [e₀] using congrFun h0 v₀)
  have hL10_ne : L v₁ v₀ ≠ 0 := by
    intro h0
    let c₀ : ℂ := -((p v₀ ^ 2 : ℝ) : ℂ)
    let c₁ : ℂ := -(L v₀ v₀ * (((p v₀ ^ 2)⁻¹ : ℝ) : ℂ))
    have hmem := Ksub.add_mem (Ksub.add_mem hB₂ (Ksub.smul_mem c₀ hA₀)) (Ksub.smul_mem c₁ hA₁)
    have hstk : stackMat4 Dt (Pinv * L) + c₀ • stackMat4 1 0 + c₁ • stackMat4 0 P =
        stackMat4 (Dt + c₀ • 1) (Pinv * L + c₁ • P) := by
      ext i j; by_cases hi : i.val < 4 <;> simp [stackMat4, hi]
    rw [hstk] at hmem
    have hne : stackMat4 (Dt + c₀ • 1) (Pinv * L + c₁ • P) ≠ 0 := fun hzero ↦ by
      have htop : Dt + c₀ • 1 = 0 := by
        ext i j; simpa [stackMat4] using congrFun (congrFun hzero ⟨i.val, by omega⟩) j
      have hv1 := congrFun (congrFun htop v₁) v₁
      simp only [Dt, c₀, Matrix.add_apply, diagonal_apply_eq, Matrix.smul_apply, one_apply_eq,
        smul_eq_mul, mul_one, Matrix.zero_apply] at hv1
      exact h01.symm (ht_inj (Complex.ofReal_injective (by linear_combination hv1)))
    refine kill_rank_four hrank hmem hne he₀ ?_ ?_
    · ext i; by_cases hi : i = v₀
      · rw [hi]; simp [e₀, Dt, c₀]
      · simp [e₀, hi, Dt, one_apply_ne hi]
    · ext i; by_cases hi : i = v₀
      · rw [hi]
        have hp0 : (p v₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp_pos v₀).ne'
        simp only [e₀, mulVec_single_one, col_apply, P, Pinv, c₁, Matrix.add_apply,
          Matrix.smul_apply, diagonal_mul, diagonal_apply_eq, smul_eq_mul, Pi.zero_apply]
        push_cast; field_simp [hp0]; ring
      · by_cases hi1 : i = v₁
        · rw [hi1]; simp [e₀, P, Pinv, h0, h01.symm, diagonal_mul]
        · simp [e₀, P, Pinv, hi, (hzero_col i hi hi1).1, diagonal_mul]
  have hN10_ne : N v₁ v₀ ≠ 0 := by
    intro h0
    let c₀ : ℂ := -N v₀ v₀
    let c₁ : ℂ := -(((p v₀ ^ 2)⁻¹ : ℝ) : ℂ)
    have hmem := Ksub.add_mem (Ksub.add_mem hB₃ (Ksub.smul_mem c₀ hA₀)) (Ksub.smul_mem c₁ hA₁)
    have hstk : stackMat4 N Pinv + c₀ • stackMat4 1 0 + c₁ • stackMat4 0 P =
        stackMat4 (N + c₀ • 1) (Pinv + c₁ • P) := by
      ext i j; by_cases hi : i.val < 4 <;> simp [stackMat4, hi]
    rw [hstk] at hmem
    have hne : stackMat4 (N + c₀ • 1) (Pinv + c₁ • P) ≠ 0 := fun hzero ↦ by
      have hbot : Pinv + c₁ • P = 0 := by
        ext i j
        have h := congrFun (congrFun hzero ⟨i.val + 4, by omega⟩) j
        simpa [stackMat4, show ¬ (i.val + 4 < 4) by omega] using h
      have hv1 := congrFun (congrFun hbot v₁) v₁
      simp only [Pinv, P, c₁, Matrix.add_apply, diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply] at hv1
      have hp0 : (p v₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp_pos v₀).ne'
      have hp1 : (p v₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp_pos v₁).ne'
      have hsq : ((p v₀ ^ 2 : ℝ) : ℂ) = ((p v₁ ^ 2 : ℝ) : ℂ) := by
        push_cast at hv1 ⊢; field_simp [hp0, hp1] at hv1; linear_combination hv1
      exact h01 (ht_inj (Complex.ofReal_injective hsq))
    refine kill_rank_four hrank hmem hne he₀ ?_ ?_
    · ext i; by_cases hi : i = v₀
      · rw [hi]; simp [e₀, c₀]
      · by_cases hi1 : i = v₁
        · rw [hi1]; simp [e₀, h0, one_apply_ne (hi1 ▸ hi)]
        · simp [e₀, (hzero_col i hi hi1).2, one_apply_ne hi]
    · ext i; by_cases hi : i = v₀
      · rw [hi]
        have hp0 : (p v₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp_pos v₀).ne'
        simp only [e₀, P, Pinv, c₁, add_mulVec, smul_mulVec, mulVec_diagonal, Pi.add_apply,
          Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Pi.zero_apply]
        push_cast; field_simp [hp0]; ring
      · simp [e₀, hi, P, Pinv]
  have hvanish02 : ∀ X ∈ Submodule.span ℂ ({(1 : Mat4), Dt, L, N} : Set Mat4), X v₀ v₂ = 0 := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem _ hx =>
        rcases hx with rfl | rfl | rfl | rfl
        · exact one_apply_ne h02
        · exact diagonal_apply_ne _ h02
        · exact hzero_row02.1
        · exact hzero_row02.2
    | zero => simp
    | add _ _ _ _ h1 h2 => simp [h1, h2]
    | smul _ _ _ h1 => simp [h1]
  have hL12 : L v₁ v₂ = 0 := by
    have h0 := hvanish02 _ hG22_mem
    rw [Matrix.add_apply, diagonal_mul_diagonal, diagonal_apply_ne _ h02, zero_add,
      Matrix.mul_apply] at h0
    simp only [Matrix.conjTranspose_apply, diagonal_mul] at h0
    rw [Finset.sum_eq_single v₁] at h0
    · exact Or.resolve_left (mul_eq_zero.mp (Or.resolve_left (mul_eq_zero.mp h0)
          (star_ne_zero.mpr hL10_ne)))
        (Complex.ofReal_ne_zero.mpr (inv_ne_zero (sq_pos_of_pos (hp_pos v₁)).ne'))
    · intro k _ hk1
      by_cases hk0 : k = v₀
      · rw [hk0, hzero_row02.1, mul_zero, mul_zero]
      · rw [(hzero_col k hk0 hk1).1, star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hN12 : N v₁ v₂ = 0 := by
    have h0 := hvanish02 _ hG33_mem
    simp only [Matrix.add_apply, diagonal_apply_ne _ h02, add_zero, Matrix.mul_apply,
      Matrix.conjTranspose_apply] at h0
    rw [Finset.sum_eq_single v₁] at h0
    · exact (mul_eq_zero.mp h0).resolve_left (star_ne_zero.mpr hN10_ne)
    · intro k _ hk1
      by_cases hk0 : k = v₀
      · subst hk0; simp [hzero_row02.2]
      · simp [(hzero_col k hk0 hk1).2]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact he12.elim (fun h ↦ h hL12) (fun h ↦ h hN12)

end Kraus

end
