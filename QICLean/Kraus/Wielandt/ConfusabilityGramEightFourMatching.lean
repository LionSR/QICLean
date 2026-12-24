/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import QICLean.Init.EmptyIndex
import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourReduction
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Kraus.Wielandt.ConfusabilityGramReflection

/-!
# Quotient common eigenvectors and matching-graph rigidity in \(M_4(\mathbb{C})\)

Develops the algebraic engines closing the \(\dim_{\mathbb{C}} T \le 3\) regime of the
\((8, 4)\) Gram-span obstruction:

1. **Quotient generalized-eigenvalue common-eigenvector theorem:** whenever
   \(U_2, U_3, W_2, W_3\) lie in a subspace \(T \subseteq M_4(\mathbb{C})\) of dimension at most
   \(3\) containing \(I_4\), some nontrivial linear combination \(\alpha U_2 + \beta U_3\) and
   \(\alpha W_2 + \beta W_3\) shares a common eigenvector.
2. **Matching-graph rank-\(\le 2\) forcing:** if a Hermitian matrix \(H \in M_4(\mathbb{C})\)
   has off-diagonal support equal to a perfect matching \(\{a, b\} \sqcup \{c, d\}\) with
   distinct positive weights \(t_a t_b = t_c t_d\), then
   \(\operatorname{span}_{\mathbb{C}}\{I_4, \operatorname{diag}(t), H\}\) contains a nonzero
   matrix of rank at most \(2\).
3. **Non-scalar \(\dim T \le 3\) obstruction in \(M_4(\mathbb{C})\):** for a normalized
   \((8, 4)\) system with non-scalar positive diagonal \(P = \operatorname{diag}(p_0, \dots,
   p_3)\) and rank-\(\ge 3\) Gram span \(T'\) of dimension at most \(3\), some nontrivial pair
   \((\alpha U_2 + \beta U_3, \alpha P^{-1} V_2 + \beta P^{-1} V_3)\) admits a common
   eigenvector.

**Scope restriction (general dimension \(D \ge 6\)):** supplies the quotient and matching-graph
rigidity theorems for the \((8, 4)\) Gram-span obstruction; see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.exists_common_eigenvector_of_quotient_le_two`
* `Kraus.exists_rank_le_two_of_matching_hermitian`
* `Kraus.not_nonscalar_gramSpan_le_three_of_eq_eight_four`

## References

* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

@[expose] public section

noncomputable section

open scoped Matrix
open Matrix

namespace Kraus

local notation "Mat4" => Matrix (Fin 4) (Fin 4) ℂ

/-! ### Quotient generalized-eigenvalue common-eigenvector theorem -/

/-- **Quotient generalized-eigenvalue common-eigenvector lemma in \(M_4(\mathbb{C})\).** If
\(T \subseteq M_4(\mathbb{C})\) contains \(I_4\) and has \(\dim_{\mathbb{C}} T \le 3\), then for
any \(U_2, U_3, W_2, W_3 \in T\) there exist \((\alpha, \beta) \neq (0, 0)\) and a nonzero
vector \(v \in \mathbb{C}^4\) that is a common eigenvector of \(\alpha U_2 + \beta U_3\) and
\(\alpha W_2 + \beta W_3\). -/
theorem exists_common_eigenvector_of_quotient_le_two
    {T : Submodule ℂ Mat4} (hI : (1 : Mat4) ∈ T) (hT3 : Module.finrank ℂ T ≤ 3)
    {U₂ U₃ W₂ W₃ : Mat4} (hU₂ : U₂ ∈ T) (hU₃ : U₃ ∈ T)
    (hW₂ : W₂ ∈ T) (hW₃ : W₃ ∈ T) :
    ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧
      ∃ v : Fin 4 → ℂ, v ≠ 0 ∧
        (∃ μ : ℂ, (α • U₂ + β • U₃) *ᵥ v = μ • v) ∧
        (∃ ν : ℂ, (α • W₂ + β • W₃) *ᵥ v = ν • v) := by
  let L₁ : Submodule ℂ T := Submodule.span ℂ {(⟨1, hI⟩ : T)}
  have hL₁_dim : Module.finrank ℂ L₁ = 1 := by
    have hne : (⟨1, hI⟩ : T) ≠ 0 := fun h0 ↦
      (one_ne_zero : (1 : ℂ) ≠ 0)
        (by simpa using congrFun (congrFun (congrArg Subtype.val h0) 0) 0)
    exact finrank_span_singleton hne
  set Q := T ⧸ L₁
  have hQ_le2 : Module.finrank ℂ Q ≤ 2 := by
    have h := Submodule.finrank_quotient_add_finrank L₁
    change Module.finrank ℂ Q + Module.finrank ℂ L₁ = Module.finrank ℂ T at h; omega
  let uMap : (Fin 2 → ℂ) →ₗ[ℂ] Q :=
    { toFun := fun c ↦ L₁.mkQ ⟨c 0 • U₂ + c 1 • U₃,
        T.add_mem (T.smul_mem _ hU₂) (T.smul_mem _ hU₃)⟩
      map_add' := fun a b ↦ by
        rw [← map_add]; congr 1; apply Subtype.ext; simp [add_smul]; abel
      map_smul' := fun r a ↦ by
        dsimp only [RingHom.id_apply]; rw [← LinearMap.map_smul]; congr 1
        apply Subtype.ext; simp [smul_add, smul_smul] }
  let wMap : (Fin 2 → ℂ) →ₗ[ℂ] Q :=
    { toFun := fun c ↦ L₁.mkQ ⟨c 0 • W₂ + c 1 • W₃,
        T.add_mem (T.smul_mem _ hW₂) (T.smul_mem _ hW₃)⟩
      map_add' := fun a b ↦ by
        rw [← map_add]; congr 1; apply Subtype.ext; simp [add_smul]; abel
      map_smul' := fun r a ↦ by
        dsimp only [RingHom.id_apply]; rw [← LinearMap.map_smul]; congr 1
        apply Subtype.ext; simp [smul_add, smul_smul] }
  by_cases hker : LinearMap.ker uMap = ⊥
  · have hinj := LinearMap.ker_eq_bot.mp hker
    have hsurj : Function.Surjective uMap := LinearMap.range_eq_top.mp
      (Submodule.eq_top_of_finrank_eq (by
        have h1 := Submodule.finrank_le (LinearMap.range uMap)
        rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin] at h1 ⊢
        omega))
    let eU : (Fin 2 → ℂ) ≃ₗ[ℂ] Q := LinearEquiv.ofBijective uMap ⟨hinj, hsurj⟩
    obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue (eU.symm.toLinearMap.comp wMap)
    obtain ⟨c, hceig⟩ := hlam.exists_hasEigenvector
    have hcne : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hceig.2 (funext fun j ↦ by fin_cases j <;> simp [h0])
    have hw_eq : wMap c = lam • uMap c := by
      have h1 := congrArg eU hceig.apply_eq_smul
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eU.apply_symm_apply,
        eU.map_smul] at h1
      exact h1
    have hmemL : (⟨(c 0 • W₂ + c 1 • W₃) - lam • (c 0 • U₂ + c 1 • U₃),
        T.sub_mem (T.add_mem (T.smul_mem _ hW₂) (T.smul_mem _ hW₃))
          (T.smul_mem _
            (T.add_mem (T.smul_mem _ hU₂) (T.smul_mem _ hU₃)))⟩ : T) ∈ L₁ := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change L₁.mkQ
        (⟨c 0 • W₂ + c 1 • W₃, T.add_mem (T.smul_mem _ hW₂) (T.smul_mem _ hW₃)⟩ -
          lam • ⟨c 0 • U₂ + c 1 • U₃,
            T.add_mem (T.smul_mem _ hU₂) (T.smul_mem _ hU₃)⟩) = 0
      rw [map_sub, LinearMap.map_smul]; exact sub_eq_zero.mpr hw_eq
    obtain ⟨δ, hδ⟩ := Submodule.mem_span_singleton.mp hmemL
    have hWcomb : c 0 • W₂ + c 1 • W₃ =
        lam • (c 0 • U₂ + c 1 • U₃) + δ • (1 : Mat4) := by
      have hval := congrArg Subtype.val hδ
      change δ • (1 : Mat4) =
        (c 0 • W₂ + c 1 • W₃) - lam • (c 0 • U₂ + c 1 • U₃) at hval
      rw [hval, add_sub_cancel]
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (c 0 • U₂ + c 1 • U₃).mulVecLin
    obtain ⟨v, hveig⟩ := hμ.exists_hasEigenvector
    refine ⟨c 0, c 1, hcne, v, hveig.2, ⟨μ, hveig.apply_eq_smul⟩, ⟨lam * μ + δ, ?_⟩⟩
    rw [hWcomb, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
      show (c 0 • U₂ + c 1 • U₃) *ᵥ v = μ • v from hveig.apply_eq_smul,
      smul_smul, add_smul]
  · obtain ⟨c, hcKer, hcne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hcne : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hcne0 (funext fun j ↦ by fin_cases j <;> simp [h0])
    have hmemL : (⟨c 0 • U₂ + c 1 • U₃,
        T.add_mem (T.smul_mem _ hU₂) (T.smul_mem _ hU₃)⟩ : T) ∈ L₁ :=
      (Submodule.Quotient.mk_eq_zero L₁).mp hcKer
    obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp hmemL
    have hUeq : c 0 • U₂ + c 1 • U₃ = μ • (1 : Mat4) := (congrArg Subtype.val hμ).symm
    obtain ⟨ν, hν⟩ := Module.End.exists_eigenvalue (c 0 • W₂ + c 1 • W₃).mulVecLin
    obtain ⟨v, hveig⟩ := hν.exists_hasEigenvector
    exact ⟨c 0, c 1, hcne, v, hveig.2, ⟨μ, by rw [hUeq, smul_mulVec, one_mulVec]⟩,
      ⟨ν, hveig.apply_eq_smul⟩⟩

/-! ### Matching-graph rank-\(\le 2\) forcing in \(M_4(\mathbb{C})\) -/

private theorem rank_le_two_of_vanishing_matching_blocks {t : Fin 4 → ℝ}
    {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {H : Mat4} (hHh : Hᴴ = H) (hHab : H a b ≠ 0) (hHcd : H c d ≠ 0)
    (hzero : ∀ i j : Fin 4, i ≠ j →
      ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a) ∨ (i = c ∧ j = d) ∨ (i = d ∧ j = c)) →
        H i j = 0)
    {x y : ℂ}
    (hD1 : (x + y * (t a : ℂ) + H a a) * (x + y * (t b : ℂ) + H b b) - H a b * H b a = 0)
    (hD2 : (x + y * (t c : ℂ) + H c c) * (x + y * (t d : ℂ) + H d d) - H c d * H d c = 0) :
    (x • (1 : Mat4) + y • diagonal (fun j ↦ (t j : ℂ)) + H).rank ≤ 2 := by
  let M : Mat4 := x • (1 : Mat4) + y • diagonal (fun j ↦ (t j : ℂ)) + H
  have hM_diag : ∀ i : Fin 4, M i i = x + y * (t i : ℂ) + H i i := fun i ↦ by simp [M]
  have hM_off : ∀ i j : Fin 4, i ≠ j → M i j = H i j := fun i j hij ↦ by
    simp [M, one_apply_ne hij, diagonal_apply_ne _ hij]
  have hHba : H b a ≠ 0 := by
    have : H b a = star (H a b) := by
      simpa [conjTranspose_apply] using congrFun (congrFun hHh.symm b) a
    rw [this]; exact star_ne_zero.mpr hHab
  have hHdc : H d c ≠ 0 := by
    have : H d c = star (H c d) := by
      simpa [conjTranspose_apply] using congrFun (congrFun hHh.symm d) c
    rw [this]; exact star_ne_zero.mpr hHcd
  let v₁ : Fin 4 → ℂ := M b b • Pi.single a (1 : ℂ) - M b a • Pi.single b (1 : ℂ)
  let v₂ : Fin 4 → ℂ := M d d • Pi.single c (1 : ℂ) - M d c • Pi.single d (1 : ℂ)
  have hMv₁ : M *ᵥ v₁ = 0 := by
    ext i
    simp only [v₁, mulVec_sub, mulVec_smul, mulVec_single_one, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, col_apply, Pi.zero_apply]
    by_cases hia : i = a
    · rw [hia, hM_diag a, hM_diag b, hM_off a b hab, hM_off b a hab.symm]
      linear_combination hD1
    · by_cases hib : i = b
      · subst hib; ring
      · have hi1 : M i a = 0 := by
          rw [hM_off i a hia]; refine hzero i a hia ?_
          rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩)
          · exact hia h1
          · exact hib h1
          · exact had h2
          · exact hac h2
        have hi2 : M i b = 0 := by
          rw [hM_off i b hib]; refine hzero i b hib ?_
          rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩)
          · exact hia h1
          · exact hib h1
          · exact hbd h2
          · exact hbc h2
        rw [hi1, hi2]; ring
  have hMv₂ : M *ᵥ v₂ = 0 := by
    ext i
    simp only [v₂, mulVec_sub, mulVec_smul, mulVec_single_one, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, col_apply, Pi.zero_apply]
    by_cases hic : i = c
    · rw [hic, hM_diag c, hM_diag d, hM_off c d hcd, hM_off d c hcd.symm]
      linear_combination hD2
    · by_cases hid : i = d
      · subst hid; ring
      · have hi1 : M i c = 0 := by
          rw [hM_off i c hic]; refine hzero i c hic ?_
          rintro (⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
          · exact hbc h2.symm
          · exact hac h2.symm
          · exact hic h1
          · exact hid h1
        have hi2 : M i d = 0 := by
          rw [hM_off i d hid]; refine hzero i d hid ?_
          rintro (⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
          · exact hbd h2.symm
          · exact had h2.symm
          · exact hic h1
          · exact hid h1
        rw [hi1, hi2]; ring
  have hli : LinearIndependent ℂ ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]; intro coef hcoef k
    have hb := congrFun hcoef b
    have hd := congrFun hcoef d
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply, v₁, v₂, Pi.single_eq_same,
      Pi.single_eq_of_ne hab.symm, Pi.single_eq_of_ne hbc, Pi.single_eq_of_ne hbd,
      Pi.single_eq_of_ne hbd.symm, Pi.single_eq_of_ne had.symm, Pi.single_eq_of_ne hcd.symm,
      mul_zero, mul_one, zero_sub] at hb hd
    have hc0 : coef 0 = 0 := by
      have h0 : coef 0 * M b a = 0 := by linear_combination -hb
      exact (mul_eq_zero.mp h0).resolve_right (by rwa [hM_off b a hab.symm])
    have hc1 : coef 1 = 0 := by
      have h1 : coef 1 * M d c = 0 := by linear_combination -hd
      exact (mul_eq_zero.mp h1).resolve_right (by rwa [hM_off d c hcd.symm])
    fin_cases k; exacts [hc0, hc1]
  let K2 : Submodule ℂ (Fin 4 → ℂ) := Submodule.span ℂ {v₁, v₂}
  have hK2_le : K2 ≤ LinearMap.ker M.mulVecLin := by
    rw [Submodule.span_le]; rintro v (rfl | rfl); exacts [hMv₁, hMv₂]
  have hK2_dim : Module.finrank ℂ K2 = 2 := by
    change Module.finrank ℂ (Submodule.span ℂ ({v₁, v₂} : Set (Fin 4 → ℂ))) = 2
    rw [show ({v₁, v₂} : Set (Fin 4 → ℂ)) = Set.range ![v₁, v₂] by
        ext v; simp [or_comm],
      finrank_span_eq_card hli, Fintype.card_fin]
  have hker2 : 2 ≤ Module.finrank ℂ (LinearMap.ker M.mulVecLin) :=
    hK2_dim ▸ Submodule.finrank_mono hK2_le
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  rw [Matrix.finrank_range_mulVecLin] at hrn
  change M.rank ≤ 2
  omega
/-- **Matching-graph rank-\(\le 2\) forcing in \(M_4(\mathbb{C})\).** If \(t : \operatorname{Fin} 4
\to \mathbb{R}_{>0}\) is injective, \(\{a, b\} \sqcup \{c, d\}\) is a partition of
\(\operatorname{Fin} 4\) with \(t_a t_b = t_c t_d\), and a Hermitian matrix
\(H \in M_4(\mathbb{C})\) has nonzero off-diagonal entries \(H_{ab}, H_{cd}\) and all other
off-diagonal entries zero, then there exist \(x, y \in \mathbb{C}\) such that
\(x I_4 + y \operatorname{diag}(t) + H\) is nonzero and has rank at most \(2\). -/
theorem exists_rank_le_two_of_matching_hermitian {t : Fin 4 → ℝ}
    (ht_pos : ∀ j, 0 < t j) (ht_inj : Function.Injective t)
    {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hprod : t a * t b = t c * t d) (H : Mat4) (hHh : Hᴴ = H)
    (hHab : H a b ≠ 0) (hHcd : H c d ≠ 0)
    (hzero : ∀ i j : Fin 4, i ≠ j →
      ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a) ∨ (i = c ∧ j = d) ∨ (i = d ∧ j = c)) →
        H i j = 0) :
    ∃ x y : ℂ,
      let M : Mat4 := x • (1 : Mat4) + y • diagonal (fun j ↦ (t j : ℂ)) + H
      M ≠ 0 ∧ M.rank ≤ 2 := by
  have hsum_ne : t a + t b ≠ t c + t d := fun hsum ↦ by
    have hfac : (t a - t c) * (t a - t d) = 0 := by linear_combination (t a) * hsum - hprod
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hac (ht_inj (sub_eq_zero.mp h1))
    · exact had (ht_inj (sub_eq_zero.mp h2))
  let δ : ℂ := ((t a + t b - (t c + t d) : ℝ) : ℂ)
  have hδ : δ ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hsum_ne)
  let h1 : ℂ := H a a + H b b
  let h2 : ℂ := H c c + H d d
  let k1 : ℂ := (t a : ℂ) * H b b + (t b : ℂ) * H a a
  let k2 : ℂ := (t c : ℂ) * H d d + (t d : ℂ) * H c c
  let m1 : ℂ := H a a * H b b - H a b * H b a
  let m2 : ℂ := H c c * H d d - H c d * H d c
  let tp : ℂ := ((t a * t b : ℝ) : ℂ)
  have htp : tp ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos (ht_pos a) (ht_pos b)).ne'
  let L : Polynomial ℂ := Polynomial.C δ * Polynomial.X + Polynomial.C (h1 - h2)
  let Q : Polynomial ℂ := Polynomial.C (k1 - k2) * Polynomial.X + Polynomial.C (m1 - m2)
  let S1 : Polynomial ℂ := Polynomial.C ((t a + t b : ℝ) : ℂ) * Polynomial.X + Polynomial.C h1
  let q1 : Polynomial ℂ := Polynomial.C tp * Polynomial.X ^ 2 + Polynomial.C k1 * Polynomial.X +
    Polynomial.C m1
  have hD_eval : ∀ x y : ℂ,
      ((x + y * (t a : ℂ) + H a a) * (x + y * (t b : ℂ) + H b b) - H a b * H b a =
        x ^ 2 + S1.eval y * x + q1.eval y) ∧
      (((x + y * (t a : ℂ) + H a a) * (x + y * (t b : ℂ) + H b b) - H a b * H b a) -
        ((x + y * (t c : ℂ) + H c c) * (x + y * (t d : ℂ) + H d d) - H c d * H d c) =
        L.eval y * x + Q.eval y) := fun x y ↦ by
    have hprodC : (t c : ℂ) * (t d : ℂ) = (t a : ℂ) * (t b : ℂ) := by
      exact_mod_cast hprod.symm
    constructor
    · simp only [S1, q1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, h1, k1, m1, tp, Complex.ofReal_add,
        Complex.ofReal_mul]; ring
    · simp only [L, Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, δ, h1, h2, k1, k2, m1, m2, Complex.ofReal_sub, Complex.ofReal_add]
      linear_combination -(y ^ 2) * hprodC
  obtain ⟨x, y, hD1, hD2⟩ : ∃ x y : ℂ,
      (x + y * (t a : ℂ) + H a a) * (x + y * (t b : ℂ) + H b b) - H a b * H b a = 0 ∧
      (x + y * (t c : ℂ) + H c c) * (x + y * (t d : ℂ) + H d d) - H c d * H d c = 0 := by
    let y₀ : ℂ := -(h1 - h2) / δ
    have hLy₀ : L.eval y₀ = 0 := by
      simp only [L, y₀, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]; field_simp [hδ]; ring
    by_cases hQy₀ : Q.eval y₀ = 0
    · let Pquad : Polynomial ℂ := Polynomial.X ^ 2 + Polynomial.C (S1.eval y₀) * Polynomial.X +
        Polynomial.C (q1.eval y₀)
      have hdeg2 : 0 < Pquad.degree := Polynomial.natDegree_pos_iff_degree_pos.mp
        (lt_of_lt_of_le (by decide : 0 < 2) (Polynomial.le_natDegree_of_ne_zero (by simp [Pquad])))
      obtain ⟨x, hx⟩ := Complex.exists_root hdeg2
      have hD1x : (x + y₀ * (t a : ℂ) + H a a) * (x + y₀ * (t b : ℂ) + H b b) -
          H a b * H b a = 0 := by
        rw [(hD_eval x y₀).1]
        simpa [Pquad, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] using hx
      have hdiff := (hD_eval x y₀).2
      rw [hD1x, hLy₀, hQy₀, zero_mul, add_zero, zero_sub, neg_eq_zero] at hdiff
      exact ⟨x, y₀, hD1x, hdiff⟩
    · let F : Polynomial ℂ := Q ^ 2 - S1 * L * Q + q1 * L ^ 2
      have hF4 : F.coeff 4 = tp * δ ^ 2 := by
        have hlin : ∀ (α β : ℂ) (k : ℕ), 2 ≤ k →
            (Polynomial.C α * Polynomial.X + Polynomial.C β).coeff k = 0 := fun α β k hk ↦ by
          simp [Polynomial.coeff_X, Polynomial.coeff_C, show (1 : ℕ) ≠ k by omega,
            show k ≠ 0 by omega]
        have hmul0 : ∀ (P₁ P₂ : Polynomial ℂ) (a b : ℕ),
            (∀ k, a ≤ k → P₁.coeff k = 0) → (∀ k, b ≤ k → P₂.coeff k = 0) →
            ∀ k, a + b - 1 ≤ k → (P₁ * P₂).coeff k = 0 := by
          intro P₁ P₂ a b h₁ h₂ k hk
          rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          by_cases ha : a ≤ j
          · rw [h₁ j ha, zero_mul]
          · rw [h₂ (k - j) (by omega), mul_zero]
        have hQ2 : ∀ k, 2 ≤ k → Q.coeff k = 0 := hlin (k1 - k2) (m1 - m2)
        have hS1_2 : ∀ k, 2 ≤ k → S1.coeff k = 0 := hlin ((t a + t b : ℝ) : ℂ) h1
        have hL_2 : ∀ k, 2 ≤ k → L.coeff k = 0 := hlin δ (h1 - h2)
        have hQ2_4 : (Q ^ 2).coeff 4 = 0 := by
          rw [sq]; exact hmul0 Q Q 2 2 hQ2 hQ2 4 (by omega)
        have hS1L : ∀ k, 3 ≤ k → (S1 * L).coeff k = 0 := hmul0 S1 L 2 2 hS1_2 hL_2
        have hSLQ4 : (S1 * L * Q).coeff 4 = 0 := hmul0 (S1 * L) Q 3 2 hS1L hQ2 4 (by omega)
        have hL2_3 : ∀ k, 3 ≤ k → (L ^ 2).coeff k = 0 := by
          rw [sq]; exact hmul0 L L 2 2 hL_2 hL_2
        have hL2_2 : (L ^ 2).coeff 2 = δ ^ 2 := by
          rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          simp [Finset.sum_range_succ, L, sq, Polynomial.coeff_X]
        have hq1_2 : q1.coeff 2 = tp := by simp [q1]
        have hq1_3 : ∀ k, 3 ≤ k → q1.coeff k = 0 := fun k hk ↦ by
          simp [q1, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
            show k ≠ 2 by omega, show (1 : ℕ) ≠ k by omega, show k ≠ 0 by omega]
        have hqL4 : (q1 * L ^ 2).coeff 4 = tp * δ ^ 2 := by
          rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          simp [Finset.sum_range_succ, hq1_2, hL2_2, hq1_3 3 (by omega), hq1_3 4 (by omega),
            hL2_3 3 (by omega), hL2_3 4 (by omega)]
        simp [F, hQ2_4, hSLQ4, hqL4]
      have hFdeg : 0 < F.degree := Polynomial.natDegree_pos_iff_degree_pos.mp
        (lt_of_lt_of_le (by decide : 0 < 4) (Polynomial.le_natDegree_of_ne_zero
          (by rw [hF4]; exact mul_ne_zero htp (pow_ne_zero 2 hδ))))
      obtain ⟨y, hy⟩ := Complex.exists_root hFdeg
      have hFeval : Q.eval y ^ 2 - S1.eval y * L.eval y * Q.eval y + q1.eval y * L.eval y ^ 2 = 0 :=
        by simpa [F, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_mul, Polynomial.eval_pow] using hy
      have hLy_ne : L.eval y ≠ 0 := fun hL0 ↦ by
        rw [hL0] at hFeval; simp only [mul_zero, zero_mul, sub_zero, add_zero, zero_pow
          (by norm_num : 2 ≠ 0)] at hFeval
        have hyeq : y = y₀ := by
          simp only [L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X] at hL0
          have : δ * y = -(h1 - h2) := eq_neg_of_add_eq_zero_left hL0
          simp only [y₀]; rw [← this, mul_div_cancel_left₀ _ hδ]
        exact hQy₀ (hyeq ▸ sq_eq_zero_iff.mp hFeval)
      let x : ℂ := -Q.eval y / L.eval y
      have hdiff0 : L.eval y * x + Q.eval y = 0 := by
        simp only [x]; field_simp [hLy_ne]; ring
      have hD1x : (x + y * (t a : ℂ) + H a a) * (x + y * (t b : ℂ) + H b b) -
          H a b * H b a = 0 := by
        rw [(hD_eval x y).1]
        have hmul : L.eval y ^ 2 * (x ^ 2 + S1.eval y * x + q1.eval y) = 0 := by
          have : L.eval y ^ 2 * (x ^ 2 + S1.eval y * x + q1.eval y) =
              Q.eval y ^ 2 - S1.eval y * L.eval y * Q.eval y + q1.eval y * L.eval y ^ 2 := by
            simp only [x]; field_simp [hLy_ne]; ring
          rw [this, hFeval]
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hLy_ne)
      have hdiff := (hD_eval x y).2
      rw [hD1x, hdiff0, zero_sub, neg_eq_zero] at hdiff
      exact ⟨x, y, hD1x, hdiff⟩
  refine ⟨x, y, ?_, ?_⟩
  · intro h0
    exact hHab (by simpa [hab, one_apply_ne hab] using congrFun (congrFun h0 a) b)
  · exact rank_le_two_of_vanishing_matching_blocks hab hac had hbc hbd hcd
      hHh hHab hHcd hzero hD1 hD2

/-! ### Non-scalar \(\dim T \le 3\) obstruction in \(M_4(\mathbb{C})\) -/

private theorem exists_hermitian_spanning_with_diagonal {T' : Submodule ℂ Mat4}
    (hT'_dim : Module.finrank ℂ T' ≤ 3) (hT'_adj : ∀ X ∈ T', Xᴴ ∈ T')
    {t : Fin 4 → ℝ} (ht_inj : Function.Injective t)
    (hI_T' : (1 : Mat4) ∈ T') (hP2_T' : diagonal (fun j ↦ (t j : ℂ)) ∈ T') :
    let P2 : Mat4 := diagonal fun j ↦ (t j : ℂ)
    ∃ H ∈ T', Hᴴ = H ∧ ∀ X ∈ T', ∃ c₀ c₁ c₂ : ℂ,
      X = c₀ • (1 : Mat4) + c₁ • P2 + c₂ • H := by
  intro P2
  have hli_IP2 : LinearIndependent ℂ ![(1 : Mat4), P2] := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    have h0 : c 0 • (1 : Mat4) + c 1 • P2 = 0 := by simpa [Fin.sum_univ_two] using hc
    let i : Fin 4 := 0
    let j : Fin 4 := 1
    have hij : i ≠ j := by decide
    have hdiag : ∀ a : Fin 4, c 0 + c 1 * (t a : ℂ) = 0 := fun a ↦ by
      simpa [P2] using congrFun (congrFun h0 a) a
    have hc1 : c 1 = 0 := (mul_eq_zero.mp (by linear_combination hdiag i - hdiag j :
      c 1 * ((t i : ℂ) - (t j : ℂ)) = 0)).resolve_right
        (sub_ne_zero.mpr (by exact_mod_cast fun h ↦ hij (ht_inj h)))
    have hc0 : c 0 = 0 := by have hi := hdiag i; rw [hc1, zero_mul, add_zero] at hi; exact hi
    fin_cases k; exacts [hc0, hc1]
  let S2 : Submodule ℂ Mat4 := Submodule.span ℂ {(1 : Mat4), P2}
  have hS2_le : S2 ≤ T' :=
    Submodule.span_le.mpr (by rintro X (rfl | rfl); exacts [hI_T', hP2_T'])
  have hS2_dim : Module.finrank ℂ S2 = 2 := by
    change Module.finrank ℂ (Submodule.span ℂ ({(1 : Mat4), P2} : Set Mat4)) = 2
    rw [show ({(1 : Mat4), P2} : Set Mat4) = Set.range ![(1 : Mat4), P2] by ext x; simp [or_comm],
      finrank_span_eq_card hli_IP2, Fintype.card_fin]
  by_cases hEq : S2 = T'
  · refine ⟨0, T'.zero_mem, conjTranspose_zero, fun X hXT' ↦ ?_⟩
    obtain ⟨c₀, c₁, hc⟩ := Submodule.mem_span_pair.mp (hEq.symm ▸ hXT')
    exact ⟨c₀, c₁, 0, by simp [hc.symm]⟩
  · obtain ⟨X₀, hX₀T', hX₀not⟩ : ∃ X₀ ∈ T', X₀ ∉ S2 := by
      by_contra hall; push Not at hall; exact hEq (le_antisymm hS2_le hall)
    let H₁ := X₀ + X₀ᴴ; let H₂ := Complex.I • (X₀ - X₀ᴴ)
    have hH₁h : H₁ᴴ = H₁ := by simp [H₁, conjTranspose_add, add_comm]
    have hH₂h : H₂ᴴ = H₂ := by
      simp [H₂, conjTranspose_smul, conjTranspose_sub, Complex.conj_I, ← smul_neg]
    obtain ⟨H, hHT', hHh, hHnot⟩ : ∃ H ∈ T', Hᴴ = H ∧ H ∉ S2 := by
      by_cases h1 : H₁ ∈ S2
      · refine ⟨H₂, T'.smul_mem _ (T'.sub_mem hX₀T' (hT'_adj X₀ hX₀T')), hH₂h,
          fun h2 ↦ hX₀not ?_⟩
        have hXeq : X₀ = (2⁻¹ : ℂ) • (H₁ - Complex.I • H₂) := by
          ext i j; simp only [H₁, H₂, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
            smul_eq_mul, ← mul_assoc, Complex.I_mul_I]
          ring
        rw [hXeq]; exact S2.smul_mem _ (S2.sub_mem h1 (S2.smul_mem _ h2))
      · exact ⟨H₁, T'.add_mem hX₀T' (hT'_adj X₀ hX₀T'), hH₁h, h1⟩
    have hS3_eq : S2 ⊔ Submodule.span ℂ {H} = T' := by
      have hle : S2 ⊔ Submodule.span ℂ {H} ≤ T' :=
        sup_le hS2_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hHT'))
      have hlt : S2 < S2 ⊔ Submodule.span ℂ {H} := lt_of_le_of_ne le_sup_left
        (fun h ↦ hHnot (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self H)))
      have hdim_lt := Submodule.finrank_lt_finrank_of_lt hlt
      exact Submodule.eq_of_le_of_finrank_eq hle (by have := Submodule.finrank_mono hle; omega)
    refine ⟨H, hHT', hHh, fun X hXT' ↦ ?_⟩
    obtain ⟨Y, hY, Z, hZ, rfl⟩ := Submodule.mem_sup.mp (hS3_eq.symm ▸ hXT')
    obtain ⟨c₀, c₁, rfl⟩ := Submodule.mem_span_pair.mp hY
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hZ
    exact ⟨c₀, c₁, c₂, rfl⟩

private theorem not_rank_ge_three_of_hermitian_matching {T' : Submodule ℂ Mat4}
    (hT'_no2 : ∀ X ∈ T', X ≠ 0 → 3 ≤ X.rank)
    {t : Fin 4 → ℝ} (ht_pos : ∀ j, 0 < t j) (ht_inj : Function.Injective t)
    (hI_T' : (1 : Mat4) ∈ T') (hP2_T' : diagonal (fun j ↦ (t j : ℂ)) ∈ T')
    {H : Mat4} (hHT' : H ∈ T') (hHh : Hᴴ = H)
    {product : ℂ}
    (hedge : ∀ i j : Fin 4, i ≠ j → H i j ≠ 0 → ((t i * t j : ℝ) : ℂ) = product)
    (hdeg_pos : ∀ i : Fin 4, ∃ j : Fin 4, i ≠ j ∧ H i j ≠ 0) : False := by
  have huniq : ∀ i j k : Fin 4, i ≠ j → i ≠ k → H i j ≠ 0 → H i k ≠ 0 → j = k :=
    fun i j k hij hik h1 h2 ↦ by
      have heq : ((t i * t j : ℝ) : ℂ) = ((t i * t k : ℝ) : ℂ) :=
        (hedge i j hij h1).trans (hedge i k hik h2).symm
      have hR : t i * t j = t i * t k := by exact_mod_cast heq
      exact ht_inj (mul_left_cancel₀ (ht_pos i).ne' hR)
  obtain ⟨b, h0b, hH0b⟩ := hdeg_pos 0
  obtain ⟨c, h0c, hbc⟩ : ∃ c : Fin 4, (0 : Fin 4) ≠ c ∧ b ≠ c := by
    fin_cases b
    · exact absurd rfl h0b
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  obtain ⟨d, hcd, hHcd⟩ := hdeg_pos c
  have h0d : (0 : Fin 4) ≠ d := fun h ↦ by
    subst h
    have hH0c : H 0 c ≠ 0 := by
      have : H 0 c = star (H c 0) := by
        simpa [conjTranspose_apply] using congrFun (congrFun hHh.symm 0) c
      rw [this]; exact star_ne_zero.mpr hHcd
    exact hbc (huniq 0 b c h0b h0c hH0b hH0c)
  have hbd : b ≠ d := fun h ↦ by
    subst h
    have hHb0 : H b 0 ≠ 0 := by
      have : H b 0 = star (H 0 b) := by
        simpa [conjTranspose_apply] using congrFun (congrFun hHh.symm b) 0
      rw [this]; exact star_ne_zero.mpr hH0b
    have hHbc : H b c ≠ 0 := by
      have : H b c = star (H c b) := by
        simpa [conjTranspose_apply] using congrFun (congrFun hHh.symm b) c
      rw [this]; exact star_ne_zero.mpr hHcd
    exact h0c (huniq b 0 c h0b.symm hbc hHb0 hHbc)
  have hprod : t 0 * t b = t c * t d := by
    have hC : ((t 0 * t b : ℝ) : ℂ) = ((t c * t d : ℝ) : ℂ) :=
      (hedge 0 b h0b hH0b).trans (hedge c d hcd hHcd).symm
    exact_mod_cast hC
  have hzero : ∀ i j : Fin 4, i ≠ j →
      ¬ ((i = 0 ∧ j = b) ∨ (i = b ∧ j = 0) ∨ (i = c ∧ j = d) ∨ (i = d ∧ j = c)) →
        H i j = 0 := by
    intro i j hij hnot; by_contra hHij
    have hHb0 : H b 0 ≠ 0 := by
      have : H b 0 = star (H 0 b) := by
        simpa [conjTranspose_apply] using congrFun (congrFun hHh.symm b) 0
      rw [this]; exact star_ne_zero.mpr hH0b
    have hHdc : H d c ≠ 0 := by
      have : H d c = star (H c d) := by
        simpa [conjTranspose_apply] using congrFun (congrFun hHh.symm d) c
      rw [this]; exact star_ne_zero.mpr hHcd
    have hi_mem : i = 0 ∨ i = b ∨ i = c ∨ i = d := by
      have h0b' : (0 : ℕ) ≠ b.val := fun h ↦ h0b (Fin.ext h)
      have h0c' : (0 : ℕ) ≠ c.val := fun h ↦ h0c (Fin.ext h)
      have h0d' : (0 : ℕ) ≠ d.val := fun h ↦ h0d (Fin.ext h)
      have hbc' : b.val ≠ c.val := fun h ↦ hbc (Fin.ext h)
      have hbd' : b.val ≠ d.val := fun h ↦ hbd (Fin.ext h)
      have hcd' : c.val ≠ d.val := fun h ↦ hcd (Fin.ext h)
      rcases show i.val = 0 ∨ i.val = b.val ∨ i.val = c.val ∨ i.val = d.val by omega with
        h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
    rcases hi_mem with hi | hi | hi | hi
    · rw [hi] at hij hHij hnot
      exact hnot (Or.inl ⟨rfl, huniq 0 j b hij h0b hHij hH0b⟩)
    · rw [hi] at hij hHij hnot
      exact hnot (Or.inr (Or.inl ⟨rfl, huniq b j 0 hij h0b.symm hHij hHb0⟩))
    · rw [hi] at hij hHij hnot
      exact hnot (Or.inr (Or.inr (Or.inl ⟨rfl, huniq c j d hij hcd hHij hHcd⟩)))
    · rw [hi] at hij hHij hnot
      exact hnot (Or.inr (Or.inr (Or.inr ⟨rfl, huniq d j c hij hcd.symm hHij hHdc⟩)))
  obtain ⟨x, y, hMne, hMrk2⟩ := exists_rank_le_two_of_matching_hermitian
    ht_pos ht_inj h0b h0c h0d hbc hbd hcd hprod H hHh hH0b hHcd hzero
  have hMT' : x • (1 : Mat4) + y • diagonal (fun j ↦ (t j : ℂ)) + H ∈ T' :=
    T'.add_mem (T'.add_mem (T'.smul_mem x hI_T') (T'.smul_mem y hP2_T')) hHT'
  have hge3 := hT'_no2 _ hMT' hMne; omega

private theorem matching_edge_product {t : Fin 4 → ℝ}
    (ht_pos : ∀ i, 0 < t i) (ht_inj : Function.Injective t)
    {i j : Fin 4} (hij : i ≠ j) {c₁ c₂ g₂ : ℂ} (hc₁ : c₁ ≠ 0)
    (h1 : c₁ * (t i : ℂ) + c₂ * (t j : ℂ)⁻¹ = g₂)
    (h2 : c₁ * (t j : ℂ) + c₂ * (t i : ℂ)⁻¹ = g₂) :
    ((t i * t j : ℝ) : ℂ) = -(c₂ / c₁) := by
  have hti : (t i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht_pos i).ne'
  have htj : (t j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht_pos j).ne'
  have hsub : ((t i : ℂ) - (t j : ℂ)) * (c₁ * ((t i : ℂ) * (t j : ℂ)) + c₂) = 0 := by
    have h0 : c₁ * (t i : ℂ) + c₂ * (t j : ℂ)⁻¹ -
        (c₁ * (t j : ℂ) + c₂ * (t i : ℂ)⁻¹) = 0 := by
      rw [h1, h2, sub_self]
    have hm := congrArg (· * ((t i : ℂ) * (t j : ℂ))) h0
    field_simp [hti, htj] at hm; linear_combination hm
  have hne_t : (t i : ℂ) - (t j : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast fun h ↦ hij (ht_inj h))
  have hzero_fac := (mul_eq_zero.mp hsub).resolve_left hne_t
  simp only [Complex.ofReal_mul]; field_simp [hc₁]; linear_combination hzero_fac

private theorem matching_neighbors_of_no_common_eigenvector {t : Fin 4 → ℝ}
    {H : Mat4} (hHh : Hᴴ = H) (u₁ v₀ v₂ : ℂ)
    (hno : ∀ v : Fin 4 → ℂ, v ≠ 0 →
      ¬ ((∃ μ : ℂ, (u₁ • diagonal (fun j ↦ (t j : ℂ))) *ᵥ v = μ • v) ∧
         (∃ ν : ℂ, (diagonal (fun j ↦ (((t j)⁻¹ : ℝ) : ℂ)) *
            (v₀ • (1 : Mat4) + v₂ • H)) *ᵥ v = ν • v))) :
    ∀ i : Fin 4, ∃ j : Fin 4, i ≠ j ∧ H i j ≠ 0 := by
  intro i
  by_contra hall; push Not at hall
  let ei : Fin 4 → ℂ := Pi.single i (1 : ℂ)
  have hei : ei ≠ 0 := fun h ↦
    (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [ei] using congrFun h i)
  refine hno ei hei
    ⟨⟨u₁ * (t i : ℂ), ?_⟩,
     ⟨(((t i)⁻¹ : ℝ) : ℂ) * (v₀ + v₂ * H i i), ?_⟩⟩
  · ext k; by_cases hki : k = i <;> simp [ei, hki]
  · rw [← mulVec_mulVec]
    ext k
    simp only [mulVec_diagonal, mulVec_single_one, Pi.smul_apply, smul_eq_mul,
      col_apply, ei]
    by_cases hki : k = i
    · subst hki; simp [mul_add]
    · have hHki : H k i = 0 := by
        have : H k i = star (H i k) := by
          simpa [conjTranspose_apply] using congrFun (congrFun hHh.symm k) i
        rw [this, hall k (Ne.symm hki), star_zero]
      simp [hki, hHki]

/-- **Non-scalar \(\dim T \le 3\) obstruction in \(M_4(\mathbb{C})\).** If a self-adjoint subspace
\(T' \subseteq M_4(\mathbb{C})\) of dimension at most \(3\) avoids ranks \(1\) and \(2\),
contains \(I_4, P^2, U_2, U_3, P V_2, P V_3\) (for a non-scalar positive diagonal \(P\)), and
contains all Gram products of linear combinations of \([I_4; 0], [0; P], [U_2; V_2], [U_3; V_3]\),
then some nontrivial combination \(\alpha U_2 + \beta U_3\) and
\(\alpha P^{-1} V_2 + \beta P^{-1} V_3\) admits a common eigenvector. -/
theorem not_nonscalar_gramSpan_le_three_of_eq_eight_four {T' : Submodule ℂ Mat4}
    (hT'_dim : Module.finrank ℂ T' ≤ 3) (hT'_adj : ∀ X ∈ T', Xᴴ ∈ T')
    (hT'_no2 : ∀ X ∈ T', X ≠ 0 → 3 ≤ X.rank)
    {p : Fin 4 → ℝ} (hp_pos : ∀ j, 0 < p j) (hnon : ∃ i j : Fin 4, p i ≠ p j)
    {U₂ V₂ U₃ V₃ : Mat4}
    (hI_T' : (1 : Mat4) ∈ T')
    (hP2_T' : diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)) ∈ T')
    (hU₂_T' : U₂ ∈ T') (hU₃_T' : U₃ ∈ T')
    (hPV₂_T' : diagonal (fun j ↦ (p j : ℂ)) * V₂ ∈ T')
    (hPV₃_T' : diagonal (fun j ↦ (p j : ℂ)) * V₃ ∈ T')
    (hGram : ∀ α β a b γ δ c d : ℂ,
      let U₁ := α • U₂ + β • U₃ - a • (1 : Mat4)
      let V₁ := α • V₂ + β • V₃ - b • diagonal (fun j ↦ (p j : ℂ))
      let U₄ := γ • U₂ + δ • U₃ - c • (1 : Mat4)
      let V₄ := γ • V₂ + δ • V₃ - d • diagonal (fun j ↦ (p j : ℂ))
      U₁ᴴ * U₄ + V₁ᴴ * V₄ ∈ T')
    (hno_common : ∀ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) → ∀ v : Fin 4 → ℂ, v ≠ 0 →
      ¬ ((∃ μ : ℂ, (α • U₂ + β • U₃) *ᵥ v = μ • v) ∧
         (∃ ν : ℂ, (α • (diagonal (fun j ↦ ((p j)⁻¹ : ℂ)) * V₂) +
           β • (diagonal (fun j ↦ ((p j)⁻¹ : ℂ)) * V₃)) *ᵥ v = ν • v))) :
    False := by
  let P : Mat4 := diagonal fun j ↦ (p j : ℂ)
  let Pinv : Mat4 := diagonal fun j ↦ ((p j)⁻¹ : ℂ)
  let P2 : Mat4 := diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)
  let Pinv2 : Mat4 := diagonal fun j ↦ (((p j ^ 2)⁻¹ : ℝ) : ℂ)
  have hPinv_eq : Pinv = diagonal fun j ↦ (((p j)⁻¹ : ℝ) : ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [Pinv, hij]
  have hPinvP : Pinv * P = 1 := by
    rw [hPinv_eq]; exact diagonal_inv_mul_ofReal fun j ↦ (hp_pos j).ne'
  have hPPinv : P * Pinv = 1 := mul_eq_one_comm.mp hPinvP
  have hP2_eq : P * P = P2 := by
    rw [diagonal_mul_diagonal_ofReal]; congr 1; funext j; simp [sq]
  have hPinv2_eq : Pinv * Pinv = Pinv2 := by
    rw [hPinv_eq, diagonal_mul_diagonal_ofReal]; congr 1; funext j; simp [sq]
  have hPinv_h : Pinvᴴ = Pinv := by
    rw [hPinv_eq]; exact diagonal_conjTranspose_ofReal fun j ↦ (p j)⁻¹
  have hP2_h : P2ᴴ = P2 := diagonal_conjTranspose_ofReal fun j ↦ p j ^ 2
  have hp_inj : Function.Injective p :=
    distinct_diag_of_nonscalar_gramSpan_rank_ge_three hT'_no2 hp_pos hnon hI_T' hP2_T'
  let t : Fin 4 → ℝ := fun j ↦ p j ^ 2
  have ht_pos : ∀ j, 0 < t j := fun j ↦ sq_pos_of_pos (hp_pos j)
  have ht_inj : Function.Injective t := fun i j hij ↦
    hp_inj (by nlinarith only [hij, hp_pos i, hp_pos j])
  obtain ⟨H, hHT', hHh, hT'_span⟩ :=
    exists_hermitian_spanning_with_diagonal hT'_dim hT'_adj ht_inj hI_T' hP2_T'
  obtain ⟨a₂, b₂, c₂, hU₂_eq⟩ := hT'_span U₂ hU₂_T'
  obtain ⟨a₃, b₃, c₃, hU₃_eq⟩ := hT'_span U₃ hU₃_T'
  obtain ⟨d₂, e₂, f₂, hPV₂_eq⟩ := hT'_span (P * V₂) hPV₂_T'
  obtain ⟨d₃, e₃, f₃, hPV₃_eq⟩ := hT'_span (P * V₃) hPV₃_T'
  obtain ⟨α, β, hab, hαβ0⟩ :
      ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ α * c₂ + β * c₃ = 0 := by
    by_cases hc : c₂ = 0 ∧ c₃ = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hc.1, hc.2]⟩
    · refine ⟨c₃, -c₂, ?_, by ring⟩
      by_contra h0; push Not at h0; exact hc ⟨neg_eq_zero.mp h0.2, h0.1⟩
  let u₁ : ℂ := α * b₂ + β * b₃
  let v₀ : ℂ := α * d₂ + β * d₃; let v₂ : ℂ := α * f₂ + β * f₃
  let U' : Mat4 := u₁ • P2; let V' : Mat4 := Pinv * (v₀ • (1 : Mat4) + v₂ • H)
  have hU'_rel : α • U₂ + β • U₃ - (α * a₂ + β * a₃) • (1 : Mat4) = U' := by
    rw [hU₂_eq, hU₃_eq]; ext i j
    simp only [U', u₁, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (H i j) * hαβ0
  have hV'_rel : α • V₂ + β • V₃ - (α * e₂ + β * e₃) • P = V' := by
    have hPV : P * (α • V₂ + β • V₃ - (α * e₂ + β * e₃) • P) = P * V' := by
      rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
        hPV₂_eq, hPV₃_eq, hP2_eq,
        show P * V' = v₀ • (1 : Mat4) + v₂ • H by simp [V', ← mul_assoc, hPPinv]]
      ext i j; simp only [v₀, v₂, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]; ring
    simpa [← mul_assoc, hPinvP] using congrArg (Pinv * ·) hPV
  have hno_UV' : ∀ v : Fin 4 → ℂ, v ≠ 0 →
      ¬ ((∃ μ : ℂ, U' *ᵥ v = μ • v) ∧
         (∃ ν : ℂ, (Pinv * V') *ᵥ v = ν • v)) := by
    rintro v hvne ⟨⟨μ, hμ⟩, ⟨ν, hν⟩⟩
    refine hno_common α β hab v hvne
      ⟨⟨α * a₂ + β * a₃ + μ, ?_⟩, ⟨α * e₂ + β * e₃ + ν, ?_⟩⟩
    · rw [show α • U₂ + β • U₃ = (α * a₂ + β * a₃) • (1 : Mat4) + U' by
        rw [← hU'_rel, add_sub_cancel], add_mulVec, smul_mulVec, one_mulVec, hμ]
      module
    · have h1 : α • (Pinv * V₂) + β • (Pinv * V₃) =
          (α * e₂ + β * e₃) • (1 : Mat4) + Pinv * V' := by
        rw [← Matrix.mul_smul, ← Matrix.mul_smul, ← Matrix.mul_add,
          show α • V₂ + β • V₃ = (α * e₂ + β * e₃) • P + V' by
            rw [← hV'_rel, add_sub_cancel],
          Matrix.mul_add, Matrix.mul_smul, hPinvP]
      rw [h1, add_mulVec, smul_mulVec, one_mulVec, hν]; module
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ by
    obtain ⟨ν, hν⟩ := Module.End.exists_eigenvalue (Pinv * V').mulVecLin
    obtain ⟨v, hveig⟩ := hν.exists_hasEigenvector
    exact hno_UV' v hveig.2 ⟨⟨0, by simp [U', h0]⟩, ⟨ν, hveig.apply_eq_smul⟩⟩
  have hv₂_ne : v₂ ≠ 0 := fun h0 ↦ by
    let e0 : Fin 4 → ℂ := Pi.single 0 (1 : ℂ)
    have he0 : e0 ≠ 0 := fun h ↦
      (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [e0] using congrFun h 0)
    refine hno_UV' e0 he0
      ⟨⟨u₁ * (t 0 : ℂ), ?_⟩, ⟨v₀ * (((t 0)⁻¹ : ℝ) : ℂ), ?_⟩⟩
    · ext k; by_cases hk : k = 0 <;> simp [U', P2, e0, t, hk]
    · rw [show Pinv * V' = v₀ • Pinv2 by simp [V', h0, hPinv2_eq]]
      ext k; by_cases hk : k = 0 <;> simp [Pinv2, e0, t, hk]
  obtain ⟨γ, δ, hgd, hγδ0⟩ :
      ∃ γ δ : ℂ, (γ ≠ 0 ∨ δ ≠ 0) ∧ γ * f₂ + δ * f₃ = 0 := by
    by_cases hf : f₂ = 0 ∧ f₃ = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hf.1, hf.2]⟩
    · refine ⟨f₃, -f₂, ?_, by ring⟩
      by_contra h0; push Not at h0; exact hf ⟨neg_eq_zero.mp h0.2, h0.1⟩
  let z₁ : ℂ := γ * b₂ + δ * b₃; let z₂ : ℂ := γ * c₂ + δ * c₃
  let w₀ : ℂ := γ * d₂ + δ * d₃
  let U'' : Mat4 := z₁ • P2 + z₂ • H; let V'' : Mat4 := w₀ • Pinv
  have hU''_rel : γ • U₂ + δ • U₃ - (γ * a₂ + δ * a₃) • (1 : Mat4) = U'' := by
    rw [hU₂_eq, hU₃_eq]; ext i j
    simp only [U'', z₁, z₂, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hV''_rel : γ • V₂ + δ • V₃ - (γ * e₂ + δ * e₃) • P = V'' := by
    have hPV : P * (γ • V₂ + δ • V₃ - (γ * e₂ + δ * e₃) • P) = P * V'' := by
      rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
        hPV₂_eq, hPV₃_eq, hP2_eq,
        show P * V'' = w₀ • (1 : Mat4) by simp [V'', hPPinv]]
      ext i j; simp only [w₀, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination (H i j) * hγδ0
    simpa [← mul_assoc, hPinvP] using congrArg (Pinv * ·) hPV
  have hno_UV'' : ∀ v : Fin 4 → ℂ, v ≠ 0 →
      ¬ ((∃ μ : ℂ, U'' *ᵥ v = μ • v) ∧
         (∃ ν : ℂ, (Pinv * V'') *ᵥ v = ν • v)) := by
    rintro v hvne ⟨⟨μ, hμ⟩, ⟨ν, hν⟩⟩
    refine hno_common γ δ hgd v hvne
      ⟨⟨γ * a₂ + δ * a₃ + μ, ?_⟩, ⟨γ * e₂ + δ * e₃ + ν, ?_⟩⟩
    · rw [show γ • U₂ + δ • U₃ = (γ * a₂ + δ * a₃) • (1 : Mat4) + U'' by
        rw [← hU''_rel, add_sub_cancel], add_mulVec, smul_mulVec, one_mulVec, hμ]
      module
    · have h1 : γ • (Pinv * V₂) + δ • (Pinv * V₃) =
          (γ * e₂ + δ * e₃) • (1 : Mat4) + Pinv * V'' := by
        rw [← Matrix.mul_smul, ← Matrix.mul_smul, ← Matrix.mul_add,
          show γ • V₂ + δ • V₃ = (γ * e₂ + δ * e₃) • P + V'' by
            rw [← hV''_rel, add_sub_cancel],
          Matrix.mul_add, Matrix.mul_smul, hPinvP]
      rw [h1, add_mulVec, smul_mulVec, one_mulVec, hν]; module
  have hz₂_ne : z₂ ≠ 0 := fun h0 ↦ by
    let e0 : Fin 4 → ℂ := Pi.single 0 (1 : ℂ)
    have he0 : e0 ≠ 0 := fun h ↦
      (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [e0] using congrFun h 0)
    refine hno_UV'' e0 he0
      ⟨⟨z₁ * (t 0 : ℂ), ?_⟩, ⟨w₀ * (((t 0)⁻¹ : ℝ) : ℂ), ?_⟩⟩
    · ext k; by_cases hk : k = 0 <;> simp [U'', h0, P2, e0, t, hk]
    · rw [show Pinv * V'' = w₀ • Pinv2 by simp [V'', hPinv2_eq]]
      ext k; by_cases hk : k = 0 <;> simp [Pinv2, e0, t, hk]
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue U''.mulVecLin
    obtain ⟨v, hveig⟩ := hμ.exists_hasEigenvector
    exact hno_UV'' v hveig.2 ⟨⟨μ, hveig.apply_eq_smul⟩, ⟨0, by simp [V'', h0]⟩⟩
  have hGram_CD : U'ᴴ * U'' + V'ᴴ * V'' ∈ T' := by
    have h := hGram α β (α * a₂ + β * a₃) (α * e₂ + β * e₃)
      γ δ (γ * a₂ + δ * a₃) (γ * e₂ + δ * e₃)
    dsimp only at h; rwa [hU'_rel, hV'_rel, hU''_rel, hV''_rel] at h
  obtain ⟨g₀, g₁, g₂, hGeq⟩ := hT'_span (U'ᴴ * U'' + V'ᴴ * V'') hGram_CD
  let c₁ : ℂ := star u₁ * z₂; let c₂ : ℂ := star v₂ * w₀
  have hc₁ : c₁ ≠ 0 := mul_ne_zero (star_ne_zero.mpr hu₁_ne) hz₂_ne
  have hedge : ∀ i j : Fin 4, i ≠ j → H i j ≠ 0 →
      ((t i * t j : ℝ) : ℂ) = -(c₂ / c₁) := fun i j hij hHij ↦ by
    have hHji : H j i ≠ 0 := by
      have : H j i = star (H i j) := by
        simpa [conjTranspose_apply] using congrFun (congrFun hHh.symm j) i
      rw [this]; exact star_ne_zero.mpr hHij
    have hent : ∀ a b : Fin 4, a ≠ b → H a b ≠ 0 →
        c₁ * (t a : ℂ) + c₂ * ((t b : ℂ))⁻¹ = g₂ := fun a b hab hHab ↦ by
      have h := congrFun (congrFun hGeq a) b
      have hLH : (U'ᴴ * U'' + V'ᴴ * V'') a b =
          (c₁ * (t a : ℂ) + c₂ * ((t b : ℂ))⁻¹) * H a b := by
        have h1 : U'ᴴ * U'' = (star u₁ * z₁) • (P2 * P2) + c₁ • (P2 * H) := by
          simp only [U', U'', c₁, conjTranspose_smul, hP2_h, Matrix.mul_add, Matrix.smul_mul,
            Matrix.mul_smul, smul_smul]; module
        have h2 : V'ᴴ * V'' = (star v₀ * w₀) • Pinv2 + c₂ • (H * Pinv2) := by
          simp only [V', V'', c₂, conjTranspose_mul, conjTranspose_add, conjTranspose_smul,
            conjTranspose_one, hPinv_h, hHh, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
            Matrix.mul_smul, one_mul, mul_assoc, hPinv2_eq]; module
        rw [h1, h2]
        simp only [Matrix.add_apply, Matrix.smul_apply, P2, Pinv2, diagonal_mul_diagonal,
          diagonal_mul, mul_diagonal, diagonal_apply_ne _ hab, smul_eq_mul, mul_zero,
          zero_add, t, Complex.ofReal_inv]
        ring
      rw [hLH] at h
      simp only [Matrix.add_apply, Matrix.smul_apply, one_apply_ne hab,
        diagonal_apply_ne _ hab, smul_eq_mul, mul_zero, zero_add] at h
      exact mul_right_cancel₀ hHab h
    exact matching_edge_product ht_pos ht_inj hij hc₁ (hent i j hij hHij)
      (hent j i hij.symm hHji)
  have hdeg_pos := matching_neighbors_of_no_common_eigenvector hHh u₁ v₀ v₂
    (by simpa only [U', P2, V', ← mul_assoc, hPinv2_eq, Pinv2] using hno_UV')
  exact not_rank_ge_three_of_hermitian_matching hT'_no2 ht_pos ht_inj
    hI_T' hP2_T' hHT' hHh hedge hdeg_pos

end Kraus

end
