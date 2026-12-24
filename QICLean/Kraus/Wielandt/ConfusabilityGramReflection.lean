/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import QICLean.Init.EmptyIndex
import Mathlib.Analysis.Matrix.PosDef

/-!
# Diagonal weighted Gram reflection rigidity in \(M_3(\mathbb{C})\)

This file proves the four structural lemmas for a Hermitian matrix \(H \in M_3(\mathbb{C})\),
positive weights \(d_0, d_1, d_2 > 0\) (\(D_0 = \operatorname{diag}(d)\)), and diagonal shifts
\(z, \lambda \in \mathbb{C}^3\) satisfying the weighted Gram identity
\((H + \operatorname{diag}(z))^\dagger D_0 (H + \operatorname{diag}(z)) =
\operatorname{diag}(\lambda)\):

1. **Zero off-diagonal entry:** if \(H_{ij} = 0\) for \(i \neq j\), then a standard basis vector
   \(e_i\) or \(e_j\) is an eigenvector of \(H\).
2. **Repeated parameters:** if \(d_i = d_j\), \(z_i = z_j\), and \(\lambda_i = \lambda_j\) for
   \(i \neq j\), then \(H\) has an eigenvector supported on \(\{i, j\}\).
3. **Cyclic imaginary-part constancy:** if all off-diagonal entries of \(H\) are nonzero, then
   \(d_0 \operatorname{Im}(z_0) = d_1 \operatorname{Im}(z_1) = d_2 \operatorname{Im}(z_2)\).
4. **Hermitian reflection form:** if all off-diagonal entries of \(H\) are nonzero and
   \(z \in \mathbb{R}^3\), then there exist \(\rho > 0\), \(\varepsilon \in \{\pm 1\}\), and
   \(w \in \mathbb{C}^3\) with \(w^\dagger D_0 w = 1\) such that \(d_j \lambda_j = \rho^2\) for
   all \(j\) and \(H + \operatorname{diag}(z) = -\varepsilon \rho D_0^{-1} +
   2 \varepsilon \rho w w^\dagger\).

**Scope restriction (general dimension \(D \ge 6\)):** supplies the \(M_3(\mathbb{C})\) weighted
Gram reflection lemmas consumed by `ConfusabilityGramDiagonalRigidity.lean` and
`ConfusabilityGramCompression.lean` for the \(D = 6, r \ge 12\) collapse; see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.exists_std_eigenvector_of_entry_zero_of_conj_diag_mul_eq_diag`
* `Kraus.exists_eigenvector_of_repeated_param_of_conj_diag_mul_eq_diag`
* `Kraus.mul_im_eq_of_conj_diag_mul_eq_diag`
* `Kraus.exists_eq_diag_add_rankOne_of_conj_diag_mul_eq_diag`
* `Kraus.exists_simulDiag_of_orthogonal_fullRank_pair`

## References

* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators ComplexOrder
open Matrix

namespace Kraus

local notation "Mat3" => Matrix (Fin 3) (Fin 3) ℂ

private lemma exists_third_fin3_gr {i j : Fin 3} (hij : i ≠ j) : ∃ k : Fin 3, k ≠ i ∧ k ≠ j :=
  ⟨⟨3 - i.val - j.val, by omega⟩,
   fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega,
   fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega⟩

private lemma fin3_cases_triple_gr {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (x : Fin 3) : x = i ∨ x = j ∨ x = k := by
  have := x.isLt; have := i.isLt; have := j.isLt; have := k.isLt
  have h1 : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  have h2 : k.val ≠ i.val := fun h ↦ hki (Fin.ext h)
  have h3 : k.val ≠ j.val := fun h ↦ hkj (Fin.ext h)
  by_cases hxi : x.val = i.val
  · exact Or.inl (Fin.ext hxi)
  · by_cases hxj : x.val = j.val
    · exact Or.inr (Or.inl (Fin.ext hxj))
    · exact Or.inr (Or.inr (Fin.ext (by omega)))

private lemma sum_fin3_triple_gr {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (f : Fin 3 → ℂ) : ∑ r : Fin 3, f r = f i + f j + f k := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact fin3_cases_triple_gr hij hki hkj x
  rw [huniv, Finset.sum_insert (by simp [hij, hki.symm]),
    Finset.sum_insert (by simp [hkj.symm]), Finset.sum_singleton, add_assoc]

/-- A real diagonal matrix in \(M_D(\mathbb{C})\) is self-adjoint. -/
lemma diagonal_conjTranspose_ofReal {D : ℕ} (f : Fin D → ℝ) :
    (diagonal fun j ↦ (f j : ℂ))ᴴ = diagonal fun j ↦ (f j : ℂ) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Product of two real diagonal matrices in \(M_D(\mathbb{C})\). -/
lemma diagonal_mul_diagonal_ofReal {D : ℕ} (f g : Fin D → ℝ) :
    (diagonal fun j ↦ (f j : ℂ)) * (diagonal fun j ↦ (g j : ℂ)) =
      diagonal fun j ↦ ((f j * g j : ℝ) : ℂ) := by
  rw [diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Left inverse of a real diagonal matrix in \(M_D(\mathbb{C})\) with nonzero entries. -/
lemma diagonal_inv_mul_ofReal {D : ℕ} {f : Fin D → ℝ} (hf : ∀ j, f j ≠ 0) :
    (diagonal fun j ↦ (((f j)⁻¹ : ℝ) : ℂ)) * (diagonal fun j ↦ (f j : ℂ)) =
      (1 : Matrix (Fin D) (Fin D) ℂ) := by
  rw [diagonal_mul_diagonal_ofReal]; ext i j; by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq, one_apply_eq, inv_mul_cancel₀ (hf i), Complex.ofReal_one]
  · simp [hij]

private lemma diag_mul_inv_real_gr {f : Fin 3 → ℝ} (hf : ∀ j, f j ≠ 0) :
    (diagonal fun j ↦ (f j : ℂ)) * (diagonal fun j ↦ (((f j)⁻¹ : ℝ) : ℂ)) = (1 : Mat3) := by
  rw [diagonal_mul_diagonal_ofReal]; ext i j; by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq, one_apply_eq, mul_inv_cancel₀ (hf i), Complex.ofReal_one]
  · simp [hij]

private lemma conj_diag_mul_offdiag_apply_gr {H : Mat3} (hHh : Hᴴ = H)
    (d : Fin 3 → ℝ) (z : Fin 3 → ℂ) {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    ((H + diagonal z)ᴴ * diagonal (fun r ↦ (d r : ℂ)) * (H + diagonal z)) i j =
      ((d i : ℂ) * star (H i i + z i) + (d j : ℂ) * (H j j + z j)) * H i j +
        (d k : ℂ) * H i k * H k j := by
  rw [mul_assoc, Matrix.mul_apply, sum_fin3_triple_gr hij hki hkj]
  have hHji : star (H j i) = H i j := by
    simpa [conjTranspose_apply] using congrFun (congrFun hHh i) j
  have hHki : star (H k i) = H i k := by
    simpa [conjTranspose_apply] using congrFun (congrFun hHh i) k
  simp only [diagonal_mul, conjTranspose_apply, Matrix.add_apply, diagonal_apply_eq,
    diagonal_apply_ne _ hij, diagonal_apply_ne _ hij.symm, diagonal_apply_ne _ hki,
    diagonal_apply_ne _ hkj, add_zero, hHji, hHki]
  ring

/-- If a Hermitian matrix \(H \in M_3(\mathbb{C})\) satisfies
\((H + \operatorname{diag}(z))^\dagger \operatorname{diag}(d) (H + \operatorname{diag}(z)) =
\operatorname{diag}(\lambda)\) with \(d_r > 0\) and has a zero off-diagonal entry \(H_{ij} = 0\)
(\(i \neq j\)), then either the \(i\)-th or the \(j\)-th standard basis vector is an eigenvector
of \(H\). -/
theorem exists_std_eigenvector_of_entry_zero_of_conj_diag_mul_eq_diag {H : Mat3} (hHh : Hᴴ = H)
    {d : Fin 3 → ℝ} (hd : ∀ j, 0 < d j) {z lam : Fin 3 → ℂ}
    (hKeq : (H + diagonal z)ᴴ * diagonal (fun j ↦ (d j : ℂ)) * (H + diagonal z) = diagonal lam)
    {i j : Fin 3} (hij : i ≠ j) (hHij : H i j = 0) :
    ∃ a : Fin 3, (a = i ∨ a = j) ∧ ∀ b : Fin 3, b ≠ a → H b a = 0 := by
  obtain ⟨k, hki, hkj⟩ := exists_third_fin3_gr hij
  have hent := congrFun (congrFun hKeq i) j
  rw [diagonal_apply_ne _ hij, conj_diag_mul_offdiag_apply_gr hHh d z hij hki hkj, hHij,
    mul_zero, zero_add] at hent
  have hprod : H i k * H k j = 0 :=
    (mul_eq_zero.mp (by rwa [mul_assoc] at hent)).resolve_left (by exact_mod_cast (hd k).ne')
  have hHji : H j i = 0 := by
    simpa [conjTranspose_apply, hHij] using congrFun (congrFun hHh.symm j) i
  rcases mul_eq_zero.mp hprod with h0 | h0
  · refine ⟨i, Or.inl rfl, fun b hb ↦ ?_⟩
    have hHki : H k i = 0 := by
      simpa [conjTranspose_apply, h0] using congrFun (congrFun hHh.symm k) i
    rcases fin3_cases_triple_gr hij hki hkj b with rfl | rfl | rfl
    exacts [absurd rfl hb, hHji, hHki]
  · refine ⟨j, Or.inr rfl, fun b hb ↦ ?_⟩
    rcases fin3_cases_triple_gr hij hki hkj b with rfl | rfl | rfl
    exacts [hHij, absurd rfl hb, h0]

/-- If a Hermitian matrix \(H \in M_3(\mathbb{C})\) satisfies
\((H + \operatorname{diag}(z))^\dagger \operatorname{diag}(d) (H + \operatorname{diag}(z)) =
\operatorname{diag}(\lambda)\) with \(d_r > 0\) and two distinct indices \(i \neq j\) share
\(d_i = d_j\), \(z_i = z_j\), and \(\lambda_i = \lambda_j\), then \(H\) admits a nonzero
eigenvector supported on \(\{i, j\}\). -/
theorem exists_eigenvector_of_repeated_param_of_conj_diag_mul_eq_diag {H : Mat3} (hHh : Hᴴ = H)
    {d : Fin 3 → ℝ} (hd : ∀ j, 0 < d j) {z lam : Fin 3 → ℂ}
    (hKeq : (H + diagonal z)ᴴ * diagonal (fun j ↦ (d j : ℂ)) * (H + diagonal z) = diagonal lam)
    {i j : Fin 3} (hij : i ≠ j) (hdij : d i = d j) (hzij : z i = z j) (hlij : lam i = lam j) :
    ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ (∀ a : Fin 3, a ≠ i → a ≠ j → v a = 0) ∧
      ∃ μ : ℂ, H *ᵥ v = μ • v := by
  obtain ⟨k, hki, hkj⟩ := exists_third_fin3_gr hij
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective ![i, j, k]
    ⟨fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;>
        first | rfl | exact absurd hab hij | exact absurd hab.symm hij |
          exact absurd hab hki.symm | exact absurd hab hki |
          exact absurd hab hkj.symm | exact absurd hab hkj,
     fun x ↦ by
      rcases fin3_cases_triple_gr hij hki hkj x with rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩
  let H' : Mat3 := H.submatrix σ σ
  have hH'h : H'ᴴ = H' := by rw [show H' = H.submatrix σ σ from rfl, conjTranspose_submatrix, hHh]
  let H₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b ↦ H' ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
  have hH₂h : H₂.IsHermitian := by
    ext a b; simpa [H₂, conjTranspose_apply] using
      congrFun (congrFun hH'h ⟨a.val, by omega⟩) ⟨b.val, by omega⟩
  let U₂ : Matrix (Fin 2) (Fin 2) ℂ := hH₂h.eigenvectorUnitary
  have hU₂hU₂ : U₂ᴴ * U₂ = 1 := Matrix.mem_unitaryGroup_iff'.mp hH₂h.eigenvectorUnitary.property
  have hU₂diag : U₂ᴴ * H₂ * U₂ = diagonal (RCLike.ofReal ∘ hH₂h.eigenvalues) := by
    have hs : H₂ = U₂ * diagonal (RCLike.ofReal ∘ hH₂h.eigenvalues) * U₂ᴴ := by
      simpa only [U₂, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
        hH₂h.spectral_theorem
    conv_lhs => rw [hs]
    simp only [mul_assoc, ← mul_assoc U₂ᴴ U₂, hU₂hU₂, one_mul, mul_one]
  let W : Mat3 := Matrix.of fun a b ↦
    if ha : a.val < 2 then if hb : b.val < 2 then U₂ ⟨a.val, ha⟩ ⟨b.val, hb⟩ else 0
    else if b = 2 then 1 else 0
  have hWhW : Wᴴ * W = 1 := by
    ext a b; fin_cases a <;> fin_cases b
    · simpa [W, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, conjTranspose_apply] using
        congrFun (congrFun hU₂hU₂ 0) 0
    · simpa [W, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, conjTranspose_apply] using
        congrFun (congrFun hU₂hU₂ 0) 1
    · simp [W, Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply]
    · simpa [W, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, conjTranspose_apply] using
        congrFun (congrFun hU₂hU₂ 1) 0
    · simpa [W, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, conjTranspose_apply] using
        congrFun (congrFun hU₂hU₂ 1) 1
    · simp [W, Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply]
    · simp [W, Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply]
    · simp [W, Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply]
    · simp [W, Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply]
  have hWWh : W * Wᴴ = 1 := mul_eq_one_comm.mp hWhW
  have hW_diag : ∀ f : Fin 3 → ℂ, f 0 = f 1 → Wᴴ * diagonal f * W = diagonal f := fun f hf01 ↦ by
    have hcomm : diagonal f * W = W * diagonal f := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [W, hf01, mul_comm]
    rw [mul_assoc, hcomm, ← mul_assoc, hWhW, one_mul]
  let H'' : Mat3 := Wᴴ * H' * W
  have hH''h : H''ᴴ = H'' := by simp [H'', conjTranspose_mul, hH'h, mul_assoc]
  have hH''01 : H'' 0 1 = 0 := by
    have h := congrFun (congrFun hU₂diag 0) 1
    simp only [diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)] at h
    simpa [H'', W, H₂, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two,
      conjTranspose_apply] using h
  have hK'eq : (H' + diagonal (z ∘ σ))ᴴ * diagonal (fun a ↦ (d (σ a) : ℂ)) *
      (H' + diagonal (z ∘ σ)) = diagonal (lam ∘ σ) := by
    have h1 := congrArg (fun M : Mat3 ↦ M.submatrix σ σ) hKeq
    have hsub_add : (H + diagonal z).submatrix σ σ = H' + diagonal (z ∘ σ) := by
      ext a b; by_cases hab : a = b <;> simp [H', hab]
    have hsub_adj : (H + diagonal z)ᴴ.submatrix σ σ = (H' + diagonal (z ∘ σ))ᴴ := by
      rw [← hsub_add, conjTranspose_submatrix]
    rw [← submatrix_mul_equiv _ _ _ σ σ, ← submatrix_mul_equiv _ _ _ σ σ,
      submatrix_diagonal_equiv, submatrix_diagonal_equiv, hsub_adj, hsub_add] at h1
    exact h1
  have hK''eq : (H'' + diagonal (z ∘ σ))ᴴ * diagonal (fun a ↦ (d (σ a) : ℂ)) *
      (H'' + diagonal (z ∘ σ)) = diagonal (lam ∘ σ) := by
    have hW1 : H'' + diagonal (z ∘ σ) = Wᴴ * (H' + diagonal (z ∘ σ)) * W := by
      rw [mul_add, add_mul, hW_diag (z ∘ σ) hzij]
    have hW2 : (H'' + diagonal (z ∘ σ))ᴴ = Wᴴ * (H' + diagonal (z ∘ σ))ᴴ * W := by
      rw [hW1]; simp [conjTranspose_mul, mul_assoc]
    have hWd : W * diagonal (fun a ↦ (d (σ a) : ℂ)) * Wᴴ = diagonal (fun a ↦ (d (σ a) : ℂ)) := by
      have := congrArg (fun M ↦ W * M * Wᴴ) (hW_diag (fun a ↦ (d (σ a) : ℂ)) (by
        change (d i : ℂ) = (d j : ℂ); exact_mod_cast hdij))
      simpa only [mul_assoc, ← mul_assoc W Wᴴ, hWWh, one_mul, mul_one] using this.symm
    rw [hW2, hW1]
    calc Wᴴ * (H' + diagonal (z ∘ σ))ᴴ * W * diagonal (fun a ↦ (d (σ a) : ℂ)) *
          (Wᴴ * (H' + diagonal (z ∘ σ)) * W)
        = Wᴴ * ((H' + diagonal (z ∘ σ))ᴴ * (W * diagonal (fun a ↦ (d (σ a) : ℂ)) * Wᴴ) *
            (H' + diagonal (z ∘ σ))) * W := by simp only [mul_assoc]
      _ = diagonal (lam ∘ σ) := by rw [hWd, hK'eq, hW_diag (lam ∘ σ) hlij]
  obtain ⟨a, ha01, hHa⟩ := exists_std_eigenvector_of_entry_zero_of_conj_diag_mul_eq_diag
    hH''h (fun r ↦ hd (σ r)) hK''eq (by decide : (0 : Fin 3) ≠ 1) hH''01
  let v : Fin 3 → ℂ := fun x ↦ W (σ.symm x) a
  have hvne : v ≠ 0 := fun h0 ↦ one_ne_zero <| by
    have := congrFun (congrFun hWhW a) a
    simp only [Matrix.mul_apply, conjTranspose_apply, one_apply_eq] at this
    rw [← this]; refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp [show W r a = 0 by simpa [v] using congrFun h0 (σ r)]
  have hsupp : ∀ x : Fin 3, x ≠ i → x ≠ j → v x = 0 := fun x hxi hxj ↦ by
    have hxk : x = k := by
      rcases fin3_cases_triple_gr hij hki hkj x with rfl | rfl | rfl
      exacts [absurd rfl hxi, absurd rfl hxj, rfl]
    change W (σ.symm x) a = 0
    rw [show σ.symm x = 2 by rw [hxk]; exact σ.symm_apply_eq.mpr rfl]
    rcases ha01 with rfl | rfl <;> simp [W]
  have hH'w : H' *ᵥ W.col a = H'' a a • W.col a := by
    have hH''e : H'' *ᵥ Pi.single a (1 : ℂ) = H'' a a • Pi.single a (1 : ℂ) := by
      ext b; rw [mulVec_single_one, Pi.smul_apply, smul_eq_mul]
      by_cases hba : b = a
      · subst hba; simp
      · simp [hba, hHa b hba]
    have h1 := congrArg (W *ᵥ ·) hH''e
    rwa [mulVec_mulVec, show W * H'' = H' * W by simp only [H'', ← mul_assoc, hWWh, one_mul],
      ← mulVec_mulVec, mulVec_smul, mulVec_single_one] at h1
  refine ⟨v, hvne, hsupp, H'' a a, ?_⟩
  ext x; have hx := congrFun hH'w (σ.symm x)
  simp only [mulVec, dotProduct, H', submatrix_apply, σ.apply_symm_apply, Pi.smul_apply,
    smul_eq_mul] at hx ⊢
  rw [← (Equiv.sum_comp σ fun r ↦ H x r * v r)]; simpa [v] using hx

/-- **Cyclic imaginary-part constancy for diagonal weighted Gram equations on \(M_3(\mathbb{C})\).**
If \(H \in M_3(\mathbb{C})\) is Hermitian with all off-diagonal entries nonzero,
\(d_0, d_1, d_2 > 0\), and \((H + \operatorname{diag}(z))^\dagger \operatorname{diag}(d)
(H + \operatorname{diag}(z)) = \operatorname{diag}(\lambda)\), then
\(d_0 \operatorname{Im}(z_0) = d_1 \operatorname{Im}(z_1) =
d_2 \operatorname{Im}(z_2)\). -/
theorem mul_im_eq_of_conj_diag_mul_eq_diag {H : Mat3} (hHh : Hᴴ = H)
    {d : Fin 3 → ℝ} (hd : ∀ j, 0 < d j) {z lam : Fin 3 → ℂ}
    (hKeq : (H + diagonal z)ᴴ * diagonal (fun j ↦ (d j : ℂ)) * (H + diagonal z) = diagonal lam)
    (hoff : ∀ i j : Fin 3, i ≠ j → H i j ≠ 0) :
    d 0 * (z 0).im = d 1 * (z 1).im ∧ d 1 * (z 1).im = d 2 * (z 2).im := by
  let Pbar : ℂ := star (H 0 1 * H 1 2 * H 2 0)
  have hHdiag_im : ∀ a : Fin 3, (H a a).im = 0 := fun a ↦
    Complex.conj_eq_iff_im.mp (by simpa [conjTranspose_apply] using congrFun (congrFun hHh a) a)
  have hcyc : ∀ (i j k : Fin 3), i ≠ j → k ≠ i → k ≠ j →
      H i k * H k j * star (H i j) = Pbar →
      d j * (z j).im - d i * (z i).im + (d k / ‖H i j‖ ^ 2) * Pbar.im = 0 :=
    fun i j k hij hki hkj hprod ↦ by
      have hent := congrFun (congrFun hKeq i) j
      rw [diagonal_apply_ne _ hij, conj_diag_mul_offdiag_apply_gr hHh d z hij hki hkj] at hent
      have hmul := congrArg (· * star (H i j)) hent; rw [zero_mul] at hmul
      have hnorm : H i j * star (H i j) = ((‖H i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h1 : ((d i : ℂ) * star (H i i + z i) + (d j : ℂ) * (H j j + z j)) *
          ((‖H i j‖ ^ 2 : ℝ) : ℂ) + (d k : ℂ) * Pbar = 0 := by
        rw [← hnorm, ← hprod]; linear_combination hmul
      have him := congrArg Complex.im h1
      simp only [Complex.zero_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.star_def, Complex.conj_im, hHdiag_im,
        zero_add, mul_zero, zero_mul, add_zero] at him
      have hneR : ‖H i j‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr (hoff i j hij))).ne'
      have hdiv := congrArg (· / ‖H i j‖ ^ 2)
        (by linarith : (d j * (z j).im - d i * (z i).im) * ‖H i j‖ ^ 2 + d k * Pbar.im = 0)
      rw [zero_div, add_div, mul_div_cancel_right₀ _ hneR, mul_div_right_comm] at hdiv
      exact hdiv
  have hsym : ∀ a b : Fin 3, H a b = star (H b a) := fun a b ↦ by
    simpa [conjTranspose_apply] using congrFun (congrFun hHh.symm a) b
  have h01 := hcyc 0 1 2 (by decide) (by decide) (by decide)
    (by simp only [Pbar, hsym 0 2, hsym 2 1, star_mul']; ring)
  have h12 := hcyc 1 2 0 (by decide) (by decide) (by decide)
    (by simp only [Pbar, hsym 1 0, hsym 0 2, star_mul']; ring)
  have h20 := hcyc 2 0 1 (by decide) (by decide) (by decide)
    (by simp only [Pbar, hsym 2 1, hsym 1 0, star_mul']; ring)
  have hpos : 0 < d 2 / ‖H 0 1‖ ^ 2 + d 0 / ‖H 1 2‖ ^ 2 + d 1 / ‖H 2 0‖ ^ 2 := by
    linarith [div_pos (hd 2) (sq_pos_of_pos (norm_pos_iff.mpr (hoff 0 1 (by decide)))),
      div_pos (hd 0) (sq_pos_of_pos (norm_pos_iff.mpr (hoff 1 2 (by decide)))),
      div_pos (hd 1) (sq_pos_of_pos (norm_pos_iff.mpr (hoff 2 0 (by decide))))]
  have hP0 : Pbar.im = 0 := by nlinarith
  rw [hP0, mul_zero, add_zero] at h01 h12
  exact ⟨by linarith, by linarith⟩

/-- **Hermitian reflection form for diagonal weighted Gram equations on \(M_3(\mathbb{C})\).**
If \(H \in M_3(\mathbb{C})\) is Hermitian with all off-diagonal entries nonzero,
\(d_0, d_1, d_2 > 0\), \(z \in \mathbb{R}^3\), and
\((H + \operatorname{diag}(z))^\dagger \operatorname{diag}(d) (H + \operatorname{diag}(z)) =
\operatorname{diag}(\lambda)\), then there exist \(\rho > 0\), \(\varepsilon \in \{\pm 1\}\), and
\(w \in \mathbb{C}^3\) with \(w^\dagger \operatorname{diag}(d) w = 1\) such that
\(d_j \lambda_j = \rho^2\) for all \(j\) and
\(H + \operatorname{diag}(z) = -\varepsilon \rho \operatorname{diag}(d)^{-1} +
2 \varepsilon \rho w w^\dagger\). -/
theorem exists_eq_diag_add_rankOne_of_conj_diag_mul_eq_diag {H : Mat3} (hHh : Hᴴ = H)
    {d : Fin 3 → ℝ} (hd : ∀ j, 0 < d j) {z lam : Fin 3 → ℂ}
    (hKeq : (H + diagonal z)ᴴ * diagonal (fun j ↦ (d j : ℂ)) * (H + diagonal z) = diagonal lam)
    (hoff : ∀ i j : Fin 3, i ≠ j → H i j ≠ 0) (hzim : ∀ j, (z j).im = 0) :
    ∃ (ρ ε : ℝ) (w : Fin 3 → ℂ),
      0 < ρ ∧ (ε = 1 ∨ ε = -1) ∧
      (∀ j : Fin 3, (d j : ℂ) * lam j = ((ρ ^ 2 : ℝ) : ℂ)) ∧
      dotProduct (star w) (diagonal (fun j ↦ (d j : ℂ)) *ᵥ w) = 1 ∧
      H + diagonal z =
        ((-(ε * ρ) : ℝ) : ℂ) • diagonal (fun j ↦ (((d j)⁻¹ : ℝ) : ℂ)) +
          ((2 * ε * ρ : ℝ) : ℂ) • vecMulVec w (star w) := by
  let K : Mat3 := H + diagonal z
  have hKh : Kᴴ = K := by
    have hzh : (diagonal z)ᴴ = diagonal z := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Complex.conj_eq_iff_im.mpr (hzim i)]
      · simp [hij, Ne.symm hij]
    simp [K, conjTranspose_add, hHh, hzh]
  let Dh : Mat3 := diagonal fun j ↦ (Real.sqrt (d j) : ℂ)
  let Dinv : Mat3 := diagonal fun j ↦ (((Real.sqrt (d j))⁻¹ : ℝ) : ℂ)
  have hDh_h : Dhᴴ = Dh := diagonal_conjTranspose_ofReal (fun j ↦ Real.sqrt (d j))
  have hDinv_h : Dinvᴴ = Dinv := diagonal_conjTranspose_ofReal (fun j ↦ (Real.sqrt (d j))⁻¹)
  have hDh_sq : Dh * Dh = diagonal (fun j ↦ (d j : ℂ)) := by
    rw [diagonal_mul_diagonal_ofReal]; congr 1; funext j
    exact_mod_cast Real.mul_self_sqrt (hd j).le
  have hDinv_Dh : Dinv * Dh = (1 : Mat3) :=
    diagonal_inv_mul_ofReal (fun j ↦ (Real.sqrt_pos.mpr (hd j)).ne')
  have hDh_Dinv : Dh * Dinv = (1 : Mat3) :=
    diag_mul_inv_real_gr (fun j ↦ (Real.sqrt_pos.mpr (hd j)).ne')
  let S : Mat3 := Dh * K * Dh
  have hSh : S.IsHermitian := by simp [IsHermitian, S, conjTranspose_mul, hDh_h, hKh, mul_assoc]
  have hS_sq : S * S = diagonal (fun j ↦ (d j : ℂ) * lam j) := by
    calc S * S = Dh * (Kᴴ * (Dh * Dh) * K) * Dh := by simp only [S, hKh, mul_assoc]
      _ = Dh * diagonal lam * Dh := by rw [hDh_sq, hKeq]
      _ = diagonal (fun j ↦ (d j : ℂ) * lam j) := by
            rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
            · subst hij; simp only [diagonal_apply_eq]
              have hsq : (Real.sqrt (d i) : ℂ) * (Real.sqrt (d i) : ℂ) = (d i : ℂ) := by
                exact_mod_cast Real.mul_self_sqrt (hd i).le
              linear_combination lam i * hsq
            · simp [hij]
  have hS_off : ∀ i j : Fin 3, i ≠ j → S i j ≠ 0 := fun i j hij ↦ by
    rw [show S i j = (Real.sqrt (d i) : ℂ) * H i j * (Real.sqrt (d j) : ℂ) by
      simp [S, K, Dh, diagonal_mul, mul_diagonal, diagonal_apply_ne _ hij]]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (hd i)).ne')
      (hoff i j hij)) (by exact_mod_cast (Real.sqrt_pos.mpr (hd j)).ne')
  have hconst_dlam : ∀ i j : Fin 3, (d i : ℂ) * lam i = (d j : ℂ) * lam j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rfl
    · have hent := congrFun (congrFun (mul_assoc S S S) i) j
      rw [hS_sq, diagonal_mul, mul_diagonal] at hent
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hent :
        ((d i : ℂ) * lam i - (d j : ℂ) * lam j) * S i j = 0)).resolve_right (hS_off i j hij))
  let μR : ℝ := ∑ k : Fin 3, ‖S 0 k‖ ^ 2
  have hmu_eq : (d 0 : ℂ) * lam 0 = (μR : ℂ) := by
    have h := congrFun (congrFun hS_sq 0) 0; simp only [diagonal_apply_eq, Matrix.mul_apply] at h
    rw [← h, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : S k 0 = star (S 0 k) := by
      simpa [conjTranspose_apply] using congrFun (congrFun hSh.eq.symm k) 0
    rw [hk, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hμR_pos : 0 < μR := Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨1, Finset.mem_univ 1, sq_pos_of_pos (norm_pos_iff.mpr (hS_off 0 1 (by decide)))⟩
  let ρ : ℝ := Real.sqrt μR
  have hdlam : ∀ j : Fin 3, (d j : ℂ) * lam j = ((ρ ^ 2 : ℝ) : ℂ) := fun j ↦ by
    rw [hconst_dlam j 0, hmu_eq, Real.sq_sqrt hμR_pos.le]
  have hS_sq_smul : S * S = ((ρ ^ 2 : ℝ) : ℂ) • (1 : Mat3) := by
    rw [hS_sq]; ext i j; by_cases hij : i = j
    · subst hij; simp [hdlam i]
    · simp [hij]
  let U : Mat3 := hSh.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hSh.eigenvectorUnitary.property
  have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hSh.eigenvectorUnitary.property
  have hSspec : S = U * diagonal (RCLike.ofReal ∘ hSh.eigenvalues) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hSh.spectral_theorem
  have heig_pm : ∀ j : Fin 3, hSh.eigenvalues j = ρ ∨ hSh.eigenvalues j = -ρ := fun j ↦ by
    have hdiag : diagonal (RCLike.ofReal ∘ hSh.eigenvalues) *
        diagonal (RCLike.ofReal ∘ hSh.eigenvalues) = ((ρ ^ 2 : ℝ) : ℂ) • (1 : Mat3) := by
      calc _ = Uᴴ * (S * S) * U := by
              conv_rhs => rw [hSspec]
              simp only [mul_assoc, ← mul_assoc Uᴴ U, hUhU, one_mul, mul_one]
        _ = ((ρ ^ 2 : ℝ) : ℂ) • (1 : Mat3) := by
              rw [hS_sq_smul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hUhU]
    have hent := congrFun (congrFun hdiag j) j
    simp only [diagonal_mul_diagonal, diagonal_apply_eq, Matrix.smul_apply, one_apply_eq,
      smul_eq_mul, mul_one, Function.comp_apply, Complex.coe_algebraMap] at hent
    have hR : hSh.eigenvalues j * hSh.eigenvalues j = ρ ^ 2 := by exact_mod_cast hent
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith [sq (hSh.eigenvalues j)])
  have hnot_const : ¬ (∀ j : Fin 3, hSh.eigenvalues j = hSh.eigenvalues 0) := fun hc ↦ by
    have hSsmul : S = (hSh.eigenvalues 0 : ℂ) • (1 : Mat3) := by
      have hd0 : diagonal (RCLike.ofReal ∘ hSh.eigenvalues) =
          (hSh.eigenvalues 0 : ℂ) • (1 : Mat3) := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [hc i]
        · simp [hij]
      conv_lhs => rw [hSspec]
      rw [hd0, Matrix.mul_smul, Matrix.smul_mul, mul_one, hUUh]
    exact hS_off 0 1 (by decide) (by rw [hSsmul]; simp)
  obtain ⟨ε, a₀, hε, hμ_form⟩ : ∃ (ε : ℝ) (a₀ : Fin 3), (ε = 1 ∨ ε = -1) ∧
      ∀ j : Fin 3, hSh.eigenvalues j = if j = a₀ then ε * ρ else -(ε * ρ) := by
    rcases heig_pm 0 with h0 | h0 <;> rcases heig_pm 1 with h1 | h1 <;>
      rcases heig_pm 2 with h2 | h2
    · exact absurd (fun j ↦ by fin_cases j <;> simp_all) hnot_const
    · exact ⟨-1, 2, Or.inr rfl, fun j ↦ by fin_cases j <;> simp [h0, h1, h2]⟩
    · exact ⟨-1, 1, Or.inr rfl, fun j ↦ by fin_cases j <;> simp [h0, h1, h2]⟩
    · exact ⟨1, 0, Or.inl rfl, fun j ↦ by fin_cases j <;> simp [h0, h1, h2]⟩
    · exact ⟨-1, 0, Or.inr rfl, fun j ↦ by fin_cases j <;> simp [h0, h1, h2]⟩
    · exact ⟨1, 1, Or.inl rfl, fun j ↦ by fin_cases j <;> simp [h0, h1, h2]⟩
    · exact ⟨1, 2, Or.inl rfl, fun j ↦ by fin_cases j <;> simp [h0, h1, h2]⟩
    · exact absurd (fun j ↦ by fin_cases j <;> simp_all) hnot_const
  let u : Fin 3 → ℂ := U.col a₀
  have hS_form : S = ((-(ε * ρ) : ℝ) : ℂ) • (1 : Mat3) +
      ((2 * ε * ρ : ℝ) : ℂ) • vecMulVec u (star u) := by
    have hd0 : diagonal (RCLike.ofReal ∘ hSh.eigenvalues) =
        ((-(ε * ρ) : ℝ) : ℂ) • (1 : Mat3) +
          ((2 * ε * ρ : ℝ) : ℂ) • vecMulVec (Pi.single a₀ (1 : ℂ)) (Pi.single a₀ (1 : ℂ)) := by
      ext i j; by_cases hij : i = j
      · subst hij; by_cases hi : i = a₀
        · rw [hi]; simp [hμ_form a₀, vecMulVec_apply]; ring
        · simp [hμ_form i, hi, vecMulVec_apply]
      · by_cases hi : i = a₀ <;> by_cases hj : j = a₀ <;> simp_all [vecMulVec_apply]
    have hUvec : U * vecMulVec (Pi.single a₀ (1 : ℂ)) (Pi.single a₀ (1 : ℂ)) * Uᴴ =
        vecMulVec u (star u) := by
      ext i j
      simp only [Matrix.mul_apply, vecMulVec_apply, conjTranspose_apply, u, col_apply,
        Pi.star_apply]
      rw [Finset.sum_eq_single a₀ (fun _ _ hr ↦ by simp [hr])
            (fun h ↦ absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single a₀ (fun _ _ hr ↦ by simp [hr])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    conv_lhs => rw [hSspec]
    rw [hd0, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, hUUh, hUvec]
  let w : Fin 3 → ℂ := Dinv *ᵥ u
  have hw_norm : dotProduct (star w) (diagonal (fun j ↦ (d j : ℂ)) *ᵥ w) = 1 := by
    calc _ = dotProduct (star u) ((Dinvᴴ * (Dh * Dh) * Dinv) *ᵥ u) := by
            simp only [w, hDh_sq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mul_assoc]
      _ = dotProduct (star u) u := by
            rw [hDinv_h, show Dinv * (Dh * Dh) * Dinv = (Dinv * Dh) * (Dh * Dinv) by
              simp only [mul_assoc], hDinv_Dh, hDh_Dinv, one_mul, one_mulVec]
      _ = 1 := by
            simpa [Matrix.mul_apply, conjTranspose_apply, dotProduct, u, col_apply] using
              congrFun (congrFun hUhU a₀) a₀
  refine ⟨ρ, ε, w, Real.sqrt_pos.mpr hμR_pos, hε, hdlam, hw_norm, ?_⟩
  have hKrec : K = Dinv * S * Dinv := by
    simp only [S, mul_assoc, ← mul_assoc Dinv Dh, hDinv_Dh, one_mul, hDh_Dinv, mul_one]
  have hDinv_sq : Dinv * Dinv = diagonal (fun j ↦ (((d j)⁻¹ : ℝ) : ℂ)) := by
    rw [diagonal_mul_diagonal_ofReal]; congr 1; funext j
    exact_mod_cast (show (Real.sqrt (d j))⁻¹ * (Real.sqrt (d j))⁻¹ = (d j)⁻¹ by
      rw [← mul_inv, Real.mul_self_sqrt (hd j).le])
  have hDinv_vec : Dinv * vecMulVec u (star u) * Dinv = vecMulVec w (star w) := by
    rw [mul_vecMulVec, vecMulVec_mul, show star u ᵥ* Dinv = star w by
      rw [show w = Dinvᴴ *ᵥ u by rw [hDinv_h], star_mulVec, conjTranspose_conjTranspose]]
  change K = _
  rw [hKrec, hS_form, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, mul_one, hDinv_sq, hDinv_vec]

/-! ### Simultaneous Gram diagonalization for an orthogonal full-rank pair -/

private theorem gram_of_joined_columns {n : ℕ}
    (C₀ B : Matrix (Fin (2 * n)) (Fin n) ℂ) :
    let Ublk : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ := Matrix.of fun i j ↦
      if hj : j.val < n then C₀ i ⟨j.val, hj⟩ else B i ⟨j.val - n, by omega⟩
    Ublk * Ublkᴴ = C₀ * C₀ᴴ + B * Bᴴ := by
  intro Ublk
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.add_apply, Ublk, of_apply]
  have hsplit : (Finset.univ : Finset (Fin (2 * n))) =
      (Finset.univ.image fun k : Fin n ↦ (⟨k.val, by omega⟩ : Fin (2 * n))) ∪
      (Finset.univ.image fun k : Fin n ↦ (⟨k.val + n, by omega⟩ : Fin (2 * n))) := by
    ext a; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
    by_cases ha : a.val < n
    · exact Or.inl ⟨⟨a.val, ha⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨a.val - n, by omega⟩, Fin.ext (by dsimp; omega)⟩
  have hdisj : Disjoint
      (Finset.univ.image fun k : Fin n ↦ (⟨k.val, by omega⟩ : Fin (2 * n)))
      (Finset.univ.image fun k : Fin n ↦ (⟨k.val + n, by omega⟩ : Fin (2 * n))) := by
    rw [Finset.disjoint_left]; rintro _ h1 h2
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨k₂, _, hEq⟩ := Finset.mem_image.mp h2
    have := congrArg Fin.val hEq; dsimp at this; omega
  rw [hsplit, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)),
    Finset.sum_image (fun _ _ _ _ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [k.isLt, ↓reduceDIte]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hnot : ¬ (k.val + n < n) := by omega
    simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel]

/-- **Simultaneous Gram diagonalization of an orthogonal full-rank pair in
\(M_{2n \times n}(\mathbb{C})\).** Given two injective matrices
\(A_0, A_1 \in M_{2n \times n}(\mathbb{C})\) with \(A_0^\dagger A_1 = 0\), there exist an
invertible matrix \(M \in M_n(\mathbb{C})\), a strictly positive vector \(p \in \mathbb{R}_{>0}^n\),
and a unitary matrix \(U \in M_{2n}(\mathbb{C})\) whose columns are
\([A_0 M \;\mid\; A_1 M \operatorname{diag}(p)^{-1}]\), such that
\((A_0 M)^\dagger (A_0 M) = I_n\), \((A_0 M)^\dagger (A_1 M) = 0\), and
\((A_1 M)^\dagger (A_1 M) = \operatorname{diag}(p^2)\). -/
theorem exists_simulDiag_of_orthogonal_fullRank_pair {n : ℕ}
    {A₀ A₁ : Matrix (Fin (2 * n)) (Fin n) ℂ}
    (hA₀_inj : Function.Injective A₀.mulVecLin)
    (hA₁_inj : Function.Injective A₁.mulVecLin)
    (hA₀₁ : A₀ᴴ * A₁ = 0) :
    ∃ (M Minv : Matrix (Fin n) (Fin n) ℂ) (p : Fin n → ℝ)
      (Ublk : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ),
      Minv * M = 1 ∧ M * Minv = 1 ∧
      (∀ j, 0 < p j) ∧
      (A₀ * M)ᴴ * (A₀ * M) = 1 ∧
      (A₀ * M)ᴴ * (A₁ * M) = 0 ∧
      (A₁ * M)ᴴ * (A₁ * M) = diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)) ∧
      Ublkᴴ * Ublk = 1 ∧ Ublk * Ublkᴴ = 1 ∧
      Ublk * Ublkᴴ = (A₀ * M) * (A₀ * M)ᴴ +
        (A₁ * M * diagonal (fun k ↦ ((p k)⁻¹ : ℂ))) *
          (A₁ * M * diagonal (fun k ↦ ((p k)⁻¹ : ℂ)))ᴴ ∧
      (∀ i j : Fin (2 * n), Ublk i j =
        if hj : j.val < n then (A₀ * M) i ⟨j.val, hj⟩
        else (A₁ * M * diagonal (fun k ↦ ((p k)⁻¹ : ℂ))) i ⟨j.val - n, by omega⟩) := by
  have hGram_posDef : ∀ A : Matrix (Fin (2 * n)) (Fin n) ℂ,
      Function.Injective A.mulVecLin → (Aᴴ * A).PosDef := fun A hinj ↦ by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨by simp [IsHermitian, conjTranspose_mul], fun v hv ↦ ?_⟩
    have hAv : A *ᵥ v ≠ 0 := fun h0 ↦ hv (hinj (by simpa using h0))
    obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hAv
    have hdot : dotProduct (star v) ((Aᴴ * A) *ᵥ v) =
        ((∑ a : Fin (2 * n), ‖(A *ᵥ v) a‖ ^ 2 : ℝ) : ℂ) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hdot]
    exact_mod_cast Finset.sum_pos' (fun (a : Fin (2 * n)) _ ↦ sq_nonneg ‖(A *ᵥ v) a‖)
      ⟨a₀, Finset.mem_univ a₀, sq_pos_of_pos (norm_pos_iff.mpr ha₀)⟩
  let G₀ : Matrix (Fin n) (Fin n) ℂ := A₀ᴴ * A₀
  have hG₀pd : G₀.PosDef := hGram_posDef A₀ hA₀_inj
  have hG₀h : G₀.IsHermitian := hG₀pd.1
  let U₀ : Matrix (Fin n) (Fin n) ℂ := hG₀h.eigenvectorUnitary
  have hU₀hU₀ : U₀ᴴ * U₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp hG₀h.eigenvectorUnitary.property
  have hU₀U₀h : U₀ * U₀ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hG₀h.eigenvectorUnitary.property
  have hG₀spec : G₀ = U₀ * diagonal (RCLike.ofReal ∘ hG₀h.eigenvalues) * U₀ᴴ := by
    simpa only [U₀, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
      using hG₀h.spectral_theorem
  let Dinv₀ : Matrix (Fin n) (Fin n) ℂ :=
    diagonal fun j ↦ (((Real.sqrt (hG₀h.eigenvalues j))⁻¹ : ℝ) : ℂ)
  let Dsq₀ : Matrix (Fin n) (Fin n) ℂ :=
    diagonal fun j ↦ (Real.sqrt (hG₀h.eigenvalues j) : ℂ)
  let R₀ : Matrix (Fin n) (Fin n) ℂ := U₀ * Dinv₀ * U₀ᴴ
  let S₀ : Matrix (Fin n) (Fin n) ℂ := U₀ * Dsq₀ * U₀ᴴ
  have hR₀h : R₀ᴴ = R₀ := by
    simp only [R₀, conjTranspose_mul, conjTranspose_conjTranspose, Dinv₀,
      diagonal_conjTranspose_ofReal, mul_assoc]
  have hDinv₀_Dsq₀ : Dinv₀ * Dsq₀ = 1 :=
    diagonal_inv_mul_ofReal fun j ↦ (Real.sqrt_pos.mpr (hG₀pd.eigenvalues_pos j)).ne'
  have hR₀S₀ : R₀ * S₀ = 1 := by
    calc R₀ * S₀ = U₀ * (Dinv₀ * ((U₀ᴴ * U₀) * Dsq₀)) * U₀ᴴ := by
          simp only [R₀, S₀, mul_assoc]
      _ = U₀ * 1 * U₀ᴴ := by rw [hU₀hU₀, one_mul, hDinv₀_Dsq₀]
      _ = 1 := by rw [mul_one, hU₀U₀h]
  have hS₀R₀ : S₀ * R₀ = 1 := mul_eq_one_comm.mp hR₀S₀
  have hR₀G₀R₀ : R₀ᴴ * G₀ * R₀ = 1 := by
    have hd : Dinv₀ * diagonal (RCLike.ofReal ∘ hG₀h.eigenvalues) * Dinv₀ = 1 := by
      dsimp only [Dinv₀]
      rw [show diagonal (RCLike.ofReal ∘ hG₀h.eigenvalues) =
            diagonal (fun j ↦ (hG₀h.eigenvalues j : ℂ)) from rfl,
        diagonal_mul_diagonal_ofReal, diagonal_mul_diagonal_ofReal]
      ext i j; by_cases hij : i = j
      · subst hij
        have hpos := hG₀pd.eigenvalues_pos i
        have hne : Real.sqrt (hG₀h.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        have hval : (Real.sqrt (hG₀h.eigenvalues i))⁻¹ * hG₀h.eigenvalues i *
            (Real.sqrt (hG₀h.eigenvalues i))⁻¹ = 1 := by
          have hsq : Real.sqrt (hG₀h.eigenvalues i) ^ 2 = hG₀h.eigenvalues i :=
            Real.sq_sqrt hpos.le
          field_simp [hne]; linarith
        simp only [diagonal_apply_eq, one_apply_eq, hval, Complex.ofReal_one]
      · simp [hij]
    calc R₀ᴴ * G₀ * R₀
        = U₀ * (Dinv₀ * ((U₀ᴴ * U₀) * diagonal (RCLike.ofReal ∘ hG₀h.eigenvalues) *
            (U₀ᴴ * U₀)) * Dinv₀) * U₀ᴴ := by
          rw [hR₀h]; conv_lhs => rw [hG₀spec]
          simp only [R₀, mul_assoc]
      _ = U₀ * 1 * U₀ᴴ := by rw [hU₀hU₀, one_mul, mul_one, hd]
      _ = 1 := by rw [mul_one, hU₀U₀h]
  let B₁ := A₁ * R₀; let G₁ : Matrix (Fin n) (Fin n) ℂ := B₁ᴴ * B₁
  have hG₁pd : G₁.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨by simp [IsHermitian, G₁, conjTranspose_mul], fun v hv ↦ ?_⟩
    have hRv : R₀ *ᵥ v ≠ 0 := fun h0 ↦
      hv (by simpa [mulVec_mulVec, hS₀R₀] using congrArg (S₀ *ᵥ ·) h0)
    have h1 := (posDef_iff_dotProduct_mulVec.mp (hGram_posDef A₁ hA₁_inj)).2 hRv
    simpa [G₁, B₁, conjTranspose_mul, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
      Matrix.mul_assoc] using h1
  have hG₁h : G₁.IsHermitian := hG₁pd.1
  let W₀ : Matrix (Fin n) (Fin n) ℂ := hG₁h.eigenvectorUnitary
  have hW₀hW₀ : W₀ᴴ * W₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp hG₁h.eigenvectorUnitary.property
  have hW₀W₀h : W₀ * W₀ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hG₁h.eigenvectorUnitary.property
  let p : Fin n → ℝ := fun j ↦ Real.sqrt (hG₁h.eigenvalues j)
  have hp_pos : ∀ j, 0 < p j := fun j ↦ Real.sqrt_pos.mpr (hG₁pd.eigenvalues_pos j)
  let P : Matrix (Fin n) (Fin n) ℂ := diagonal fun j ↦ (p j : ℂ)
  let Pinv : Matrix (Fin n) (Fin n) ℂ := diagonal fun j ↦ ((p j)⁻¹ : ℂ)
  let P2 : Matrix (Fin n) (Fin n) ℂ := diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)
  have hPinv_eq : Pinv = diagonal fun j ↦ (((p j)⁻¹ : ℝ) : ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [Pinv, hij]
  have hPinvP : Pinv * P = 1 := by
    rw [hPinv_eq]; exact diagonal_inv_mul_ofReal fun j ↦ (hp_pos j).ne'
  have hPPinv : P * Pinv = 1 := mul_eq_one_comm.mp hPinvP
  have hP2_eq : P * P = P2 := by
    rw [diagonal_mul_diagonal_ofReal]; congr 1; funext j; simp [sq]
  have hPinv_h : Pinvᴴ = Pinv := by
    rw [hPinv_eq]; exact diagonal_conjTranspose_ofReal fun j ↦ (p j)⁻¹
  let M : Matrix (Fin n) (Fin n) ℂ := R₀ * W₀
  let Minv : Matrix (Fin n) (Fin n) ℂ := W₀ᴴ * S₀
  have hMinvM : Minv * M = 1 := by
    simp only [Minv, M, mul_assoc, ← mul_assoc S₀ R₀, hS₀R₀, one_mul, hW₀hW₀]
  have hMMinv : M * Minv = 1 := by
    simp only [Minv, M, mul_assoc, ← mul_assoc W₀ W₀ᴴ, hW₀W₀h, one_mul, hR₀S₀]
  let C₀ := A₀ * M; let C₁ := A₁ * M
  have hC₀₀ : C₀ᴴ * C₀ = 1 := by
    calc C₀ᴴ * C₀ = W₀ᴴ * (R₀ᴴ * G₀ * R₀) * W₀ := by
          simp only [C₀, M, G₀, conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hR₀G₀R₀, mul_one, hW₀hW₀]
  have hC₀₁ : C₀ᴴ * C₁ = 0 := by
    calc C₀ᴴ * C₁ = Mᴴ * (A₀ᴴ * A₁) * M := by
          simp only [C₀, C₁, conjTranspose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hA₀₁, Matrix.mul_zero, Matrix.zero_mul]
  have hC₁₁ : C₁ᴴ * C₁ = P2 := by
    have hs : G₁ = W₀ * diagonal (RCLike.ofReal ∘ hG₁h.eigenvalues) * W₀ᴴ := by
      simpa only [W₀, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
        hG₁h.spectral_theorem
    calc C₁ᴴ * C₁ = W₀ᴴ * G₁ * W₀ := by
          simp only [C₁, M, G₁, B₁, conjTranspose_mul, Matrix.mul_assoc]
      _ = diagonal (RCLike.ofReal ∘ hG₁h.eigenvalues) := by
            conv_lhs => rw [hs]
            simp only [mul_assoc, ← mul_assoc W₀ᴴ W₀, hW₀hW₀, one_mul, mul_one]
      _ = P2 := by
            ext i j; by_cases hij : i = j
            · subst hij
              simp only [diagonal_apply_eq, Function.comp_apply, Complex.coe_algebraMap, P2, p]
              exact_mod_cast (Real.sq_sqrt (hG₁pd.eigenvalues_pos i).le).symm
            · simp [hij, P2]
  let Ublk : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ := Matrix.of fun i j ↦
    if hj : j.val < n then C₀ i ⟨j.val, hj⟩ else (C₁ * Pinv) i ⟨j.val - n, by omega⟩
  have hUblk_hUblk : Ublkᴴ * Ublk = 1 := by
    have hC10 : C₁ᴴ * C₀ = 0 := by
      simpa [conjTranspose_mul] using congrArg conjTranspose hC₀₁
    have hC1P_sq : (C₁ * Pinv)ᴴ * (C₁ * Pinv) = 1 := by
      calc (C₁ * Pinv)ᴴ * (C₁ * Pinv) = Pinvᴴ * (C₁ᴴ * C₁) * Pinv := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = (Pinv * P) * (P * Pinv) := by rw [hPinv_h, hC₁₁, ← hP2_eq]; simp only [mul_assoc]
        _ = 1 := by rw [hPinvP, hPPinv, mul_one]
    ext a b
    by_cases ha : a.val < n <;> by_cases hb : b.val < n
    · have h1 := congrFun (congrFun hC₀₀ ⟨a.val, ha⟩) ⟨b.val, hb⟩
      have hab_iff : (a = b) ↔ (⟨a.val, ha⟩ : Fin n) = ⟨b.val, hb⟩ :=
        ⟨fun h ↦ Fin.ext (by simp [h]), fun h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      simpa [Matrix.mul_apply, conjTranspose_apply, Ublk, ha, hb, Matrix.one_apply, hab_iff]
        using h1
    · have h1 := congrFun (congrFun (show C₀ᴴ * (C₁ * Pinv) = 0 by
        rw [← Matrix.mul_assoc, hC₀₁, Matrix.zero_mul]) ⟨a.val, ha⟩) ⟨b.val - n, by omega⟩
      have hne : a ≠ b := fun h ↦ hb (h ▸ ha)
      simpa [Matrix.mul_apply, conjTranspose_apply, Ublk, ha, hb, one_apply_ne hne] using h1
    · have h1 := congrFun (congrFun (show (C₁ * Pinv)ᴴ * C₀ = 0 by
        rw [conjTranspose_mul, Matrix.mul_assoc, hC10, Matrix.mul_zero])
        ⟨a.val - n, by omega⟩) ⟨b.val, hb⟩
      have hne : a ≠ b := fun h ↦ ha (h.symm ▸ hb)
      have h1' : ∑ x : Fin (2 * n),
          star ((C₁ * Pinv) x ⟨a.val - n, by omega⟩) * C₀ x ⟨b.val, hb⟩ = 0 := by
        rw [Matrix.mul_apply] at h1; exact h1
      rw [Matrix.mul_apply, one_apply_ne hne]
      simpa only [conjTranspose_apply, Ublk, of_apply, ha, hb, ↓reduceDIte] using h1'
    · have h1 := congrFun (congrFun hC1P_sq ⟨a.val - n, by omega⟩) ⟨b.val - n, by omega⟩
      have hab_iff : (a = b) ↔ (⟨a.val - n, by omega⟩ : Fin n) = ⟨b.val - n, by omega⟩ :=
        ⟨fun h ↦ Fin.ext (by simp [h]),
          fun h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      have h1' : ∑ x : Fin (2 * n), star ((C₁ * Pinv) x ⟨a.val - n, by omega⟩) *
          (C₁ * Pinv) x ⟨b.val - n, by omega⟩ =
          if (⟨a.val - n, by omega⟩ : Fin n) = ⟨b.val - n, by omega⟩ then 1 else 0 := by
        rw [Matrix.mul_apply, Matrix.one_apply] at h1; exact h1
      rw [Matrix.mul_apply, Matrix.one_apply]
      simpa only [conjTranspose_apply, Ublk, of_apply, ha, hb, ↓reduceDIte, hab_iff] using h1'
  have hUblk_part : Ublk * Ublkᴴ = C₀ * C₀ᴴ + (C₁ * Pinv) * (C₁ * Pinv)ᴴ :=
    gram_of_joined_columns C₀ (C₁ * Pinv)
  exact ⟨M, Minv, p, Ublk, hMinvM, hMMinv, hp_pos, hC₀₀, hC₀₁, hC₁₁, hUblk_hUblk,
    mul_eq_one_comm.mp hUblk_hUblk, hUblk_part, fun _ _ ↦ rfl⟩

end Kraus

end
