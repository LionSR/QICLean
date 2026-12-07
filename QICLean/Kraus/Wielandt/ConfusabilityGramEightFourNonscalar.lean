/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourScalar

/-!
# Unconditional non-scalar decoupled-reflection and scalar-pencil closures at \((8, 4)\)

Closes two further structural branches of the \((8, 4), \dim_{\mathbb{C}} T \le 4\)
constant-rank-\(4\) Gram-span obstruction and locks the remaining non-scalar frontier:

1. **General \(2 \times 2 \oplus 2 \times 2\) block-diagonal rank drop:** for any four pairwise
   distinct complex scalars \(t_0, t_1, t_2, t_3\) and any complex matrix
   \(H \in M_4(\mathbb{C}) \setminus \operatorname{span}\{I_4, \operatorname{diag}(t)\}\) that is
   block-diagonal with respect to a \(2 + 2\) partition \(\{a, b\} \sqcup \{c, d\}\) (with no
   Hermiticity and no product condition \(t_a t_b = t_c t_d\)), the \(3\)-dimensional subspace
   \(\operatorname{span}\{I_4, \operatorname{diag}(t), H\}\) contains a nonzero matrix of rank at
   most \(2\), proved via a degree-\(4\) Sylvester resultant in \(y\) with leading coefficient
   \((t_a - t_c)(t_a - t_d)(t_b - t_c)(t_b - t_d) \neq 0\).
2. **Unconditional non-scalar decoupled-reflection closure:** removes the length-\(2\)-path
   hypothesis from `not_decoupled_reflection_of_nonscalar_gramSpan_eq_four`; if the off-diagonal
   support graph of \(M\) has no path of length \(2\), then every connected component has size at
   most \(2\) and the \(2 \times 2 \oplus 2 \times 2\) resultant produces a nonzero rank-\(\le 2\)
   element in \(T\).
3. **Scalar-pencil closure (\(F = \lambda I_2\)):** eliminates the case where the complementary
   pair \([U_2; V_2], [U_3; V_3]\) satisfies \(P V_k \equiv \lambda U_k \pmod{I_4, P^2}\) for
   \(k = 2, 3\).
4. **Surviving \((8, 4)\) Gram-span frontier:** any surviving \(4\)-dimensional constant-rank-\(4\)
   subspace \(K \subseteq M_{8 \times 4}(\mathbb{C})\) with \(\dim_{\mathbb{C}} T \le 4\)
   avoiding ranks \(1\) and \(2\) must have \(\dim_{\mathbb{C}} T = 4\), transform to
   \([I_4; 0], [0; P], [U_2; V_2], [U_3; V_3]\) with strictly positive pairwise distinct
   eigenvalues of \(P\), and have a non-scalar quotient pencil.

**Scope restriction (general dimension \(D \ge 6\)):** establishes the unconditional non-scalar
decoupled-reflection closure, scalar-pencil closure, and surviving-frontier characterization for
the \((8, 4), \dim_{\mathbb{C}} T \le 4\) Gram-span obstruction; see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.exists_rank_le_two_of_blockDiag_two_two`
* `Kraus.not_decoupled_reflection_of_nonscalar_gramSpan_eq_four_unconditional`
* `Kraus.not_scalar_pencil_of_nonscalar_gramSpan_eq_four`
* `Kraus.exists_nonscalar_distinct_nonscalarPencil_of_gramSpan_le_four_of_eq_eight_four`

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

/-! ### General \(2 \times 2 \oplus 2 \times 2\) block-diagonal rank drop -/

private lemma exists_block_ker_vec {M : Mat4} {u w : Fin 4} (huw : u ≠ w)
    (hcol : ∀ k : Fin 4, k ≠ u → k ≠ w → M k u = 0 ∧ M k w = 0)
    (hdet : M u u * M w w - M u w * M w u = 0) :
    ∃ v : Fin 4 → ℂ, v ≠ 0 ∧ M *ᵥ v = 0 ∧ ∀ k : Fin 4, k ≠ u → k ≠ w → v k = 0 := by
  have hmk : ∀ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) →
      M u u * α + M u w * β = 0 → M w u * α + M w w * β = 0 →
      ∃ v : Fin 4 → ℂ, v ≠ 0 ∧ M *ᵥ v = 0 ∧ ∀ k : Fin 4, k ≠ u → k ≠ w → v k = 0 := by
    intro α β hab hu0 hw0
    let v : Fin 4 → ℂ := α • Pi.single u (1 : ℂ) + β • Pi.single w (1 : ℂ)
    refine ⟨v, fun h0 ↦ ?_, ?_, fun k hku hkw ↦ by
      simp [v, Pi.single_eq_of_ne hku, Pi.single_eq_of_ne hkw]⟩
    · rcases hab with hα | hβ
      · exact hα (by simpa [v, huw] using congrFun h0 u)
      · exact hβ (by simpa [v, huw.symm] using congrFun h0 w)
    · ext k
      have hk : (M *ᵥ v) k = α * M k u + β * M k w := by
        simp [v, mulVec_add, mulVec_smul]
      rw [hk, Pi.zero_apply]
      by_cases hku : k = u
      · subst hku; linear_combination hu0
      · by_cases hkw : k = w
        · subst hkw; linear_combination hw0
        · rw [(hcol k hku hkw).1, (hcol k hku hkw).2]; ring
  by_cases h1 : M u w ≠ 0 ∨ M u u ≠ 0
  · exact hmk (M u w) (-M u u)
      (by rcases h1 with h | h; exacts [Or.inl h, Or.inr (neg_ne_zero.mpr h)])
      (by ring) (by linear_combination -hdet)
  · push Not at h1
    by_cases h2 : M w w ≠ 0 ∨ M w u ≠ 0
    · exact hmk (M w w) (-M w u)
        (by rcases h2 with h | h; exacts [Or.inl h, Or.inr (neg_ne_zero.mpr h)])
        (by rw [h1.1, h1.2]; ring) (by ring)
    · push Not at h2
      exact hmk 1 0 (Or.inl one_ne_zero) (by rw [h1.2]; ring) (by rw [h2.2]; ring)

/-- **General \(2 \times 2 \oplus 2 \times 2\) block-diagonal rank drop.** For pairwise distinct
complex numbers \(t_0, t_1, t_2, t_3\) and any complex matrix
\(H \in M_4(\mathbb{C}) \setminus \operatorname{span}\{I_4, \operatorname{diag}(t)\}\) that is
block-diagonal on a \(2 + 2\) partition \(\{a, b\} \sqcup \{c, d\}\) (without Hermiticity or any
product relation on \(t\)), the span \(\operatorname{span}\{I_4, \operatorname{diag}(t), H\}\)
contains a nonzero matrix of rank at most \(2\). -/
theorem exists_rank_le_two_of_blockDiag_two_two {t : Fin 4 → ℂ} (ht_inj : Function.Injective t)
    {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {H : Mat4} (hHnot : H ∉ Submodule.span ℂ ({(1 : Mat4), diagonal t} : Set Mat4))
    (hzero : ∀ i j : Fin 4,
      ((i = a ∨ i = b) ∧ (j = c ∨ j = d)) ∨ ((i = c ∨ i = d) ∧ (j = a ∨ j = b)) → H i j = 0) :
    ∃ x y : ℂ, x • (1 : Mat4) + y • diagonal t + H ≠ 0 ∧
      (x • (1 : Mat4) + y • diagonal t + H).rank ≤ 2 := by
  let p1_1 : ℂ := t a + t b; let p1_0 : ℂ := H a a + H b b
  let q1_2 : ℂ := t a * t b; let q1_1 : ℂ := t a * H b b + t b * H a a
  let q1_0 : ℂ := H a a * H b b - H a b * H b a
  let p2_1 : ℂ := t c + t d; let p2_0 : ℂ := H c c + H d d
  let q2_2 : ℂ := t c * t d; let q2_1 : ℂ := t c * H d d + t d * H c c
  let q2_0 : ℂ := H c c * H d d - H c d * H d c
  let P1 : Polynomial ℂ := Polynomial.C p1_1 * Polynomial.X + Polynomial.C p1_0
  let P2 : Polynomial ℂ := Polynomial.C p2_1 * Polynomial.X + Polynomial.C p2_0
  let Q1 : Polynomial ℂ :=
    Polynomial.C q1_2 * Polynomial.X ^ 2 + Polynomial.C q1_1 * Polynomial.X + Polynomial.C q1_0
  let Q2 : Polynomial ℂ :=
    Polynomial.C q2_2 * Polynomial.X ^ 2 + Polynomial.C q2_1 * Polynomial.X + Polynomial.C q2_0
  let R : Polynomial ℂ := (Q1 - Q2) ^ 2 + (P1 - P2) * (P1 * Q2 - P2 * Q1)
  have hR_coeff4 : R.coeff 4 = (t a - t c) * (t a - t d) * (t b - t c) * (t b - t d) := by
    let c4 : ℂ := (t a - t c) * (t a - t d) * (t b - t c) * (t b - t d)
    let c3 : ℂ := 2 * (q1_2 - q2_2) * (q1_1 - q2_1) +
      (p1_1 - p2_1) * (p1_1 * q2_1 + p1_0 * q2_2 - p2_1 * q1_1 - p2_0 * q1_2) +
      (p1_0 - p2_0) * (p1_1 * q2_2 - p2_1 * q1_2)
    let c2 : ℂ := (q1_1 - q2_1) ^ 2 + 2 * (q1_2 - q2_2) * (q1_0 - q2_0) +
      (p1_1 - p2_1) * (p1_1 * q2_0 + p1_0 * q2_1 - p2_1 * q1_0 - p2_0 * q1_1) +
      (p1_0 - p2_0) * (p1_1 * q2_1 + p1_0 * q2_2 - p2_1 * q1_1 - p2_0 * q1_2)
    let c1 : ℂ := 2 * (q1_1 - q2_1) * (q1_0 - q2_0) +
      (p1_1 - p2_1) * (p1_0 * q2_0 - p2_0 * q1_0) +
      (p1_0 - p2_0) * (p1_1 * q2_0 + p1_0 * q2_1 - p2_1 * q1_0 - p2_0 * q1_1)
    let c0 : ℂ := (q1_0 - q2_0) ^ 2 + (p1_0 - p2_0) * (p1_0 * q2_0 - p2_0 * q1_0)
    have hReq : R = Polynomial.C c4 * Polynomial.X ^ 4 + Polynomial.C c3 * Polynomial.X ^ 3 +
        Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0 := by
      simp only [R, P1, P2, Q1, Q2, c4, c3, c2, c1, c0, p1_1, p2_1, q1_2, q2_2,
        map_add, map_sub, map_mul, map_pow, map_ofNat]
      ring
    rw [hReq]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]; rfl
  have hc4_ne : (t a - t c) * (t a - t d) * (t b - t c) * (t b - t d) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero
      (sub_ne_zero.mpr fun h ↦ hac (ht_inj h)) (sub_ne_zero.mpr fun h ↦ had (ht_inj h)))
      (sub_ne_zero.mpr fun h ↦ hbc (ht_inj h))) (sub_ne_zero.mpr fun h ↦ hbd (ht_inj h))
  have hR_pos : 0 < R.degree := by
    have hRne : R ≠ 0 := fun h0 ↦ hc4_ne (by rw [← hR_coeff4, h0, Polynomial.coeff_zero])
    have hle : 4 ≤ R.natDegree := Polynomial.le_natDegree_of_ne_zero (hR_coeff4 ▸ hc4_ne)
    rw [Polynomial.degree_eq_natDegree hRne]; exact_mod_cast (by omega : 0 < R.natDegree)
  obtain ⟨y₀, hy₀⟩ := Complex.exists_root hR_pos
  let p1 : ℂ := P1.eval y₀; let p2 : ℂ := P2.eval y₀
  let q1 : ℂ := Q1.eval y₀; let q2 : ℂ := Q2.eval y₀
  have hReval : (q1 - q2) ^ 2 + (p1 - p2) * (p1 * q2 - p2 * q1) = 0 := by
    have h := hy₀
    simp only [Polynomial.IsRoot, R, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_mul] at h
    exact h
  have hex_x₀ : ∃ x₀ : ℂ, x₀ ^ 2 + p1 * x₀ + q1 = 0 ∧ x₀ ^ 2 + p2 * x₀ + q2 = 0 := by
    by_cases hp : p1 = p2
    · have hq : q1 = q2 := sub_eq_zero.mp <| sq_eq_zero_iff.mp (by
        rw [hp, sub_self, zero_mul, add_zero] at hReval; exact hReval)
      let D : Polynomial ℂ := Polynomial.X ^ 2 + Polynomial.C p1 * Polynomial.X + Polynomial.C q1
      have hD_pos : 0 < D.degree := by
        have hcoeff2 : D.coeff 2 = 1 := by simp [D, Polynomial.coeff_X_pow]
        have hDne : D ≠ 0 := fun h0 ↦
          (one_ne_zero : (1 : ℂ) ≠ 0) (by rw [← hcoeff2, h0, Polynomial.coeff_zero])
        have hle : 2 ≤ D.natDegree :=
          Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff2]; exact one_ne_zero)
        rw [Polynomial.degree_eq_natDegree hDne]; exact_mod_cast (by omega : 0 < D.natDegree)
      obtain ⟨x₀, hx₀⟩ := Complex.exists_root hD_pos
      have h1 : x₀ ^ 2 + p1 * x₀ + q1 = 0 := by
        simpa [Polynomial.IsRoot, D] using hx₀
      exact ⟨x₀, h1, by rwa [← hp, ← hq]⟩
    · have hsub_ne : p1 - p2 ≠ 0 := sub_ne_zero.mpr hp
      let x₀ : ℂ := -(q1 - q2) / (p1 - p2)
      refine ⟨x₀, ?_, ?_⟩
      · simp only [x₀]; field_simp [hsub_ne]; linear_combination hReval
      · simp only [x₀]; field_simp [hsub_ne]; linear_combination hReval
  obtain ⟨x₀, hD1, hD2⟩ := hex_x₀
  let M : Mat4 := x₀ • (1 : Mat4) + y₀ • diagonal t + H
  have hMne : M ≠ 0 := fun h0 ↦ hHnot <| by
    have hHeq : H = (-x₀) • (1 : Mat4) + (-y₀) • diagonal t := by
      ext i j; have hij := congrFun (congrFun h0 i) j
      simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij ⊢
      linear_combination hij
    rw [hHeq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
  have hfin4 : ∀ k : Fin 4, k = a ∨ k = b ∨ k = c ∨ k = d := fun k ↦ by
    have h1 : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
    have h2 : a.1 ≠ c.1 := fun h ↦ hac (Fin.ext h)
    have h3 : a.1 ≠ d.1 := fun h ↦ had (Fin.ext h)
    have h4 : b.1 ≠ c.1 := fun h ↦ hbc (Fin.ext h)
    have h5 : b.1 ≠ d.1 := fun h ↦ hbd (Fin.ext h)
    have h6 : c.1 ≠ d.1 := fun h ↦ hcd (Fin.ext h)
    rcases show k.1 = a.1 ∨ k.1 = b.1 ∨ k.1 = c.1 ∨ k.1 = d.1 by omega with h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  have hMdet1 : M a a * M b b - M a b * M b a = 0 := by
    have h1 : M a a * M b b - M a b * M b a = x₀ ^ 2 + p1 * x₀ + q1 := by
      simp only [M, p1, q1, P1, Q1, p1_1, p1_0, q1_2, q1_1, q1_0, Matrix.add_apply,
        Matrix.smul_apply, one_apply_eq, one_apply_ne hab, one_apply_ne hab.symm, diagonal_apply_eq,
        diagonal_apply_ne _ hab, diagonal_apply_ne _ hab.symm, smul_eq_mul,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow]
      ring
    rw [h1, hD1]
  have hMdet2 : M c c * M d d - M c d * M d c = 0 := by
    have h2 : M c c * M d d - M c d * M d c = x₀ ^ 2 + p2 * x₀ + q2 := by
      simp only [M, p2, q2, P2, Q2, p2_1, p2_0, q2_2, q2_1, q2_0, Matrix.add_apply,
        Matrix.smul_apply, one_apply_eq, one_apply_ne hcd, one_apply_ne hcd.symm, diagonal_apply_eq,
        diagonal_apply_ne _ hcd, diagonal_apply_ne _ hcd.symm, smul_eq_mul,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow]
      ring
    rw [h2, hD2]
  obtain ⟨v₁, hv₁ne, hv₁ker, hv₁supp⟩ := exists_block_ker_vec hab (fun k hka hkb ↦ by
    have hkcd : k = c ∨ k = d := by rcases hfin4 k with rfl | rfl | h | h <;> tauto
    exact ⟨by simp [M, one_apply_ne hka, diagonal_apply_ne _ hka,
        hzero k a (Or.inr ⟨hkcd, Or.inl rfl⟩)],
      by simp [M, one_apply_ne hkb, diagonal_apply_ne _ hkb,
        hzero k b (Or.inr ⟨hkcd, Or.inr rfl⟩)]⟩)
    hMdet1
  obtain ⟨v₂, hv₂ne, hv₂ker, hv₂supp⟩ := exists_block_ker_vec hcd (fun k hkc hkd ↦ by
    have hkab : k = a ∨ k = b := by rcases hfin4 k with h | h | rfl | rfl <;> tauto
    exact ⟨by simp [M, one_apply_ne hkc, diagonal_apply_ne _ hkc,
        hzero k c (Or.inl ⟨hkab, Or.inl rfl⟩)],
      by simp [M, one_apply_ne hkd, diagonal_apply_ne _ hkd,
        hzero k d (Or.inl ⟨hkab, Or.inr rfl⟩)]⟩)
    hMdet2
  have hli_v : LinearIndependent ℂ ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]; intro α hα j
    have hsum : α 0 • v₁ + α 1 • v₂ = 0 := by simpa [Fin.sum_univ_two] using hα
    fin_cases j
    · by_contra h0
      apply hv₁ne; ext k
      rcases hfin4 k with hka | hkb | hkc | hkd
      · rw [hka]; have hk := congrFun hsum a
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          hv₂supp a hac had, mul_zero, add_zero] at hk
        exact (mul_eq_zero.mp hk).resolve_left h0
      · rw [hkb]; have hk := congrFun hsum b
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          hv₂supp b hbc hbd, mul_zero, add_zero] at hk
        exact (mul_eq_zero.mp hk).resolve_left h0
      · rw [hkc]; exact hv₁supp c hac.symm hbc.symm
      · rw [hkd]; exact hv₁supp d had.symm hbd.symm
    · by_contra h1
      apply hv₂ne; ext k
      rcases hfin4 k with hka | hkb | hkc | hkd
      · rw [hka]; exact hv₂supp a hac had
      · rw [hkb]; exact hv₂supp b hbc hbd
      · rw [hkc]; have hk := congrFun hsum c
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          hv₁supp c hac.symm hbc.symm, mul_zero, zero_add] at hk
        exact (mul_eq_zero.mp hk).resolve_left h1
      · rw [hkd]; have hk := congrFun hsum d
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          hv₁supp d had.symm hbd.symm, mul_zero, zero_add] at hk
        exact (mul_eq_zero.mp hk).resolve_left h1
  have hker2 : 2 ≤ Module.finrank ℂ (LinearMap.ker M.mulVecLin) := by
    have hle : Submodule.span ℂ (Set.range ![v₁, v₂]) ≤ LinearMap.ker M.mulVecLin := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k; exacts [hv₁ker, hv₂ker]
    have h2 : Module.finrank ℂ (Submodule.span ℂ (Set.range ![v₁, v₂])) = 2 := by
      rw [finrank_span_eq_card hli_v, Fintype.card_fin]
    exact h2.symm.trans_le (Submodule.finrank_mono hle)
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  exact ⟨x₀, y₀, hMne, show M.rank ≤ 2 by change M.rank + _ = 4 at hrn; omega⟩

/-! ### Unconditional non-scalar decoupled-reflection closure -/

/-- **Unconditional non-scalar decoupled-reflection closure at \((8, 4)\).** Removes the
length-\(2\)-path hypothesis from `not_decoupled_reflection_of_nonscalar_gramSpan_eq_four`: if
\(T = \operatorname{span}\{I_4, P^2, M\}\) avoids ranks \(1\) and \(2\), then no constant-rank-\(4\)
subspace \(K \subseteq M_{8 \times 4}(\mathbb{C})\) containing \([I_4; 0]\) and
\([M;\, \alpha P^{-1} M]\) can satisfy \(M (I_4 + |\alpha|^2 P^{-2}) M \in
\operatorname{span}\{I_4, P^2, M\}\). -/
theorem not_decoupled_reflection_of_nonscalar_gramSpan_eq_four_unconditional
    {Ksub : Submodule ℂ Mat84} (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 4)
    {p : Fin 4 → ℝ} (hp : ∀ j, 0 < p j) (hp_inj : Function.Injective p)
    {M : Mat4} {α : ℂ}
    (hA₀ : stackMat4 1 0 ∈ Ksub)
    (hB : stackMat4 M (α • (diagonal (fun j ↦ ((p j)⁻¹ : ℂ)) * M)) ∈ Ksub)
    (hMh : Mᴴ = M)
    (hMnot : M ∉ Submodule.span ℂ
      ({(1 : Mat4), diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ))} : Set Mat4))
    (hMsq : M * (1 + ((‖α‖ ^ 2 : ℝ) : ℂ) •
        (diagonal (fun j ↦ ((p j)⁻¹ : ℂ)) * diagonal (fun j ↦ ((p j)⁻¹ : ℂ)))) * M ∈
      Submodule.span ℂ
        ({(1 : Mat4), diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)), M} : Set Mat4))
    (hTno2 : ∀ X ∈ Submodule.span ℂ
        ({(1 : Mat4), diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)), M} : Set Mat4),
      X ≠ 0 → 3 ≤ X.rank) : False := by
  by_cases hpath : ∃ i₀ i₁ i₂ : Fin 4, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧ M i₀ i₁ ≠ 0 ∧ M i₁ i₂ ≠ 0
  · exact not_decoupled_reflection_of_nonscalar_gramSpan_eq_four
      hrank hp hp_inj hA₀ hB hMh hMnot hMsq hpath
  · push Not at hpath
    have hMsym : ∀ i j : Fin 4, M i j ≠ 0 → M j i ≠ 0 := fun i j h ↦ by
      have : M j i = star (M i j) := by
        simpa [conjTranspose_apply] using congrFun (congrFun hMh.symm j) i
      rw [this]; exact star_ne_zero.mpr h
    have hpart : ∃ a b c d : Fin 4,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        ∀ i j : Fin 4,
          ((i = a ∨ i = b) ∧ (j = c ∨ j = d)) ∨ ((i = c ∨ i = d) ∧ (j = a ∨ j = b)) →
            M i j = 0 := by
      have hfrom_edge : ∀ a b : Fin 4, a ≠ b → M a b ≠ 0 →
          ∃ c d : Fin 4, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
            ∀ i j : Fin 4,
              ((i = a ∨ i = b) ∧ (j = c ∨ j = d)) ∨ ((i = c ∨ i = d) ∧ (j = a ∨ j = b)) →
                M i j = 0 := by
        intro a b hab hMab
        have hcomp : ∀ u v : Fin 4, u ≠ v →
            ∃ c d : Fin 4, u ≠ c ∧ u ≠ d ∧ v ≠ c ∧ v ≠ d ∧ c ≠ d := by decide
        obtain ⟨c, d, hac, had, hbc, hbd, hcd⟩ := hcomp a b hab
        refine ⟨c, d, hac, had, hbc, hbd, hcd, fun i j hij ↦ by
          by_contra hne
          have hMba : M b a ≠ 0 := hMsym a b hMab
          rcases hij with ⟨hi | hi, hj | hj⟩ | ⟨hi | hi, hj | hj⟩ <;> rw [hi, hj] at hne
          · exact hne (hpath b a c hab.symm hbc hac hMba)
          · exact hne (hpath b a d hab.symm hbd had hMba)
          · exact hne (hpath a b c hab hac hbc hMab)
          · exact hne (hpath a b d hab had hbd hMab)
          · exact hMsym c a hne (hpath b a c hab.symm hbc hac hMba)
          · exact hMsym c b hne (hpath a b c hab hac hbc hMab)
          · exact hMsym d a hne (hpath b a d hab.symm hbd had hMba)
          · exact hMsym d b hne (hpath a b d hab had hbd hMab)⟩
      by_cases hedge : ∃ a b : Fin 4, a ≠ b ∧ M a b ≠ 0
      · obtain ⟨a, b, hab, hMab⟩ := hedge
        obtain ⟨c, d, hac, had, hbc, hbd, hcd, hzero⟩ := hfrom_edge a b hab hMab
        exact ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hzero⟩
      · push Not at hedge
        refine ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
          fun i j hij ↦ hedge i j ?_⟩
        rcases hij with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;> decide
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hzero⟩ := hpart
    have ht_inj : Function.Injective (fun j : Fin 4 ↦ ((p j ^ 2 : ℝ) : ℂ)) := fun i j hij ↦ by
      have hsq : p i ^ 2 = p j ^ 2 := Complex.ofReal_injective hij
      exact hp_inj (by nlinarith [hp i, hp j])
    obtain ⟨x, y, hXne, hXrk⟩ :=
      exists_rank_le_two_of_blockDiag_two_two ht_inj hab hac had hbc hbd hcd hMnot hzero
    have hXmem : x • (1 : Mat4) + y • diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)) + M ∈
        Submodule.span ℂ ({(1 : Mat4), diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)), M} : Set Mat4) :=
      Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
        (Submodule.subset_span (by simp))
    have hge3 := hTno2 _ hXmem hXne; omega

/-! ### Scalar-pencil closure (\(F = \lambda I_2\)) and surviving \((8, 4)\) frontier -/

/-- **Scalar-pencil closure in the non-scalar \((8, 4)\) branch.** No constant-rank-\(4\) subspace
\(K \subseteq M_{8 \times 4}(\mathbb{C})\) containing linearly independent
\([I_4; 0], [0; P], [U_2; V_2], [U_3; V_3]\) (with positive diagonal \(P = \operatorname{diag}(p)\))
can admit \(\lambda \in \mathbb{C}\) such that both \(P V_2 - \lambda U_2\) and
\(P V_3 - \lambda U_3\) lie in \(\operatorname{span}\{I_4, P^2\}\). -/
theorem not_scalar_pencil_of_nonscalar_gramSpan_eq_four {Ksub : Submodule ℂ Mat84}
    (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 4)
    {p : Fin 4 → ℝ} (hp : ∀ j, 0 < p j)
    {U₂ V₂ U₃ V₃ : Mat4}
    (hA₀ : stackMat4 1 0 ∈ Ksub)
    (hA₁ : stackMat4 0 (diagonal fun j ↦ (p j : ℂ)) ∈ Ksub)
    (hA₂ : stackMat4 U₂ V₂ ∈ Ksub) (hA₃ : stackMat4 U₃ V₃ ∈ Ksub)
    (hli : LinearIndependent ℂ
      ![stackMat4 1 0, stackMat4 0 (diagonal fun j ↦ (p j : ℂ)),
        stackMat4 U₂ V₂, stackMat4 U₃ V₃])
    (lam : ℂ)
    (hpen2 : diagonal (fun j ↦ (p j : ℂ)) * V₂ - lam • U₂ ∈
      Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)} : Set Mat4))
    (hpen3 : diagonal (fun j ↦ (p j : ℂ)) * V₃ - lam • U₃ ∈
      Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)} : Set Mat4)) :
    False := by
  let P : Mat4 := diagonal fun j ↦ (p j : ℂ)
  let Pinv : Mat4 := diagonal fun j ↦ (((p j)⁻¹ : ℝ) : ℂ)
  let P2 : Mat4 := diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)
  have hPinvP : Pinv * P = 1 := diagonal_inv_mul_ofReal fun j ↦ (hp j).ne'
  have hP2_eq : P2 = P * P := by
    simp only [P2, P, diagonal_mul_diagonal, sq, Complex.ofReal_mul]
  have hPinvP2 : Pinv * P2 = P := by rw [hP2_eq, ← mul_assoc, hPinvP, one_mul]
  obtain ⟨c₂, d₂, hEq2⟩ := Submodule.mem_span_pair.mp hpen2
  obtain ⟨c₃, d₃, hEq3⟩ := Submodule.mem_span_pair.mp hpen3
  have hkill : ∀ α β μ ν : ℂ, (α ≠ 0 ∨ β ≠ 0) → ∀ v : Fin 4 → ℂ, v ≠ 0 →
      (α • U₂ + β • U₃ - μ • (1 : Mat4)) *ᵥ v = 0 →
      (α • V₂ + β • V₃ - ν • P) *ᵥ v = 0 → False := by
    intro α β μ ν hab v hvne hUv hVv
    let Dcomb := α • stackMat4 U₂ V₂ + β • stackMat4 U₃ V₃ -
      μ • stackMat4 1 0 - ν • stackMat4 0 P
    have hDmem : Dcomb ∈ Ksub := Ksub.sub_mem (Ksub.sub_mem (Ksub.add_mem (Ksub.smul_mem α hA₂)
      (Ksub.smul_mem β hA₃)) (Ksub.smul_mem μ hA₀)) (Ksub.smul_mem ν hA₁)
    have hDne : Dcomb ≠ 0 := fun h0 ↦ by
      have hlin := Fintype.linearIndependent_iff.mp hli ![-μ, -ν, α, β] (by
        simpa [Fin.sum_univ_four, Dcomb, P, sub_eq_add_neg, add_assoc, add_comm,
          add_left_comm] using h0)
      rcases hab with hα | hβ; exacts [hα (hlin 2), hβ (hlin 3)]
    have hDeq : Dcomb =
        stackMat4 (α • U₂ + β • U₃ - μ • 1) (α • V₂ + β • V₃ - ν • P) := by
      ext i j; by_cases hi : i.1 < 4 <;> simp [Dcomb, stackMat4, hi]
    have hDv : Dcomb *ᵥ v = 0 := (hDeq ▸ (stackMat4_mulVec_eq_zero_iff _ _ v).mpr ⟨hUv, hVv⟩)
    have hrn := LinearMap.finrank_range_add_finrank_ker Dcomb.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    change Dcomb.rank + _ = 4 at hrn; rw [hrank Dcomb hDmem hDne] at hrn
    exact hvne ((Submodule.mem_bot ℂ).mp
      ((Submodule.finrank_eq_zero.mp (by omega) : LinearMap.ker Dcomb.mulVecLin = ⊥) ▸ hDv))
  by_cases hlam : lam = 0
  · rw [hlam, zero_smul, sub_zero] at hEq2 hEq3
    obtain ⟨α, β, hab, hαβc⟩ : ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ α * c₂ + β * c₃ = 0 := by
      by_cases hc₂ : c₂ = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hc₂]⟩
      · exact ⟨-c₃, c₂, Or.inr hc₂, by ring⟩
    let ν : ℂ := α * d₂ + β * d₃
    have hVcomb : α • V₂ + β • V₃ = ν • P := by
      have hPcomb : P * (α • V₂ + β • V₃) = ν • P2 := by
        calc P * (α • V₂ + β • V₃) = α • (P * V₂) + β • (P * V₃) := by
              rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
          _ = α • (c₂ • (1 : Mat4) + d₂ • P2) + β • (c₃ • (1 : Mat4) + d₃ • P2) := by
              rw [← hEq2, ← hEq3]
          _ = (α * c₂ + β * c₃) • (1 : Mat4) + ν • P2 := by simp only [ν]; module
          _ = ν • P2 := by rw [hαβc, zero_smul, zero_add]
      calc α • V₂ + β • V₃ = Pinv * (P * (α • V₂ + β • V₃)) := by
            rw [← Matrix.mul_assoc, hPinvP, Matrix.one_mul]
        _ = ν • P := by rw [hPcomb, Matrix.mul_smul, hPinvP2]
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (α • U₂ + β • U₃).mulVecLin
    obtain ⟨v, hveig⟩ := hμ.exists_hasEigenvector
    have hv : (α • U₂ + β • U₃) *ᵥ v = μ • v := hveig.apply_eq_smul
    exact hkill α β μ ν hab v hveig.2
      (by rw [sub_mulVec, hv, smul_mulVec, one_mulVec, sub_self])
      (by rw [hVcomb, sub_self, zero_mulVec])
  · let M₂ : Mat4 := U₂ + (c₂ / lam) • (1 : Mat4)
    let M₃ : Mat4 := U₃ + (c₃ / lam) • (1 : Mat4)
    have hPM₂ : P * (V₂ - d₂ • P) = lam • M₂ := by
      have h1 : P * V₂ - d₂ • P2 = lam • U₂ + c₂ • (1 : Mat4) := by
        have h : P * V₂ - lam • U₂ = c₂ • (1 : Mat4) + d₂ • P2 := hEq2.symm
        calc P * V₂ - d₂ • P2 = (P * V₂ - lam • U₂) + lam • U₂ - d₂ • P2 := by abel
          _ = lam • U₂ + c₂ • (1 : Mat4) := by rw [h]; abel
      calc P * (V₂ - d₂ • P) = P * V₂ - d₂ • P2 := by rw [Matrix.mul_sub, Matrix.mul_smul, hP2_eq]
        _ = lam • U₂ + c₂ • (1 : Mat4) := h1
        _ = lam • M₂ := by simp only [M₂, smul_add, smul_smul, mul_div_cancel₀ _ hlam]
    have hPM₃ : P * (V₃ - d₃ • P) = lam • M₃ := by
      have h1 : P * V₃ - d₃ • P2 = lam • U₃ + c₃ • (1 : Mat4) := by
        have h : P * V₃ - lam • U₃ = c₃ • (1 : Mat4) + d₃ • P2 := hEq3.symm
        calc P * V₃ - d₃ • P2 = (P * V₃ - lam • U₃) + lam • U₃ - d₃ • P2 := by abel
          _ = lam • U₃ + c₃ • (1 : Mat4) := by rw [h]; abel
      calc P * (V₃ - d₃ • P) = P * V₃ - d₃ • P2 := by rw [Matrix.mul_sub, Matrix.mul_smul, hP2_eq]
        _ = lam • U₃ + c₃ • (1 : Mat4) := h1
        _ = lam • M₃ := by simp only [M₃, smul_add, smul_smul, mul_div_cancel₀ _ hlam]
    obtain ⟨α, β, hab, v, hvne, hMv⟩ :
        ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ ∃ v : Fin 4 → ℂ, v ≠ 0 ∧ (α • M₂ + β • M₃) *ᵥ v = 0 := by
      by_cases hinj : Function.Injective M₃.mulVecLin
      · let e₃ : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ) := LinearEquiv.ofBijective M₃.mulVecLin
          ⟨hinj, LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
            (LinearMap.finrank_range_of_inj hinj))⟩
        obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (e₃.symm.toLinearMap.comp M₂.mulVecLin)
        obtain ⟨v, hveig⟩ := hμ.exists_hasEigenvector
        refine ⟨1, -μ, Or.inl one_ne_zero, v, hveig.2, ?_⟩
        have h1 := congrArg e₃ hveig.apply_eq_smul
        have h2 : M₂ *ᵥ v = μ • (M₃ *ᵥ v) := by
          rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e₃.apply_symm_apply, e₃.map_smul] at h1
          exact h1
        rw [add_mulVec, one_smul, neg_smul, neg_mulVec, smul_mulVec, h2, add_neg_cancel]
      · have hker_ne : LinearMap.ker M₃.mulVecLin ≠ ⊥ := fun h0 ↦
          hinj (LinearMap.ker_eq_bot.mp h0)
        obtain ⟨v, hvker, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        exact ⟨0, 1, Or.inr one_ne_zero, v, hvne, by simpa using hvker⟩
    let μ₀ : ℂ := -(α * (c₂ / lam) + β * (c₃ / lam))
    let ν₀ : ℂ := α * d₂ + β * d₃
    have hUeq : α • U₂ + β • U₃ - μ₀ • (1 : Mat4) = α • M₂ + β • M₃ := by
      simp only [M₂, M₃, μ₀]; module
    have hPVeq : P * (α • V₂ + β • V₃ - ν₀ • P) = lam • (α • M₂ + β • M₃) := by
      calc P * (α • V₂ + β • V₃ - ν₀ • P)
          = α • (P * (V₂ - d₂ • P)) + β • (P * (V₃ - d₃ • P)) := by
              rw [show α • V₂ + β • V₃ - ν₀ • P =
                α • (V₂ - d₂ • P) + β • (V₃ - d₃ • P) by simp only [ν₀]; module]
              rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
        _ = lam • (α • M₂ + β • M₃) := by rw [hPM₂, hPM₃]; module
    have hVv : (α • V₂ + β • V₃ - ν₀ • P) *ᵥ v = 0 := by
      have h1 : (P * (α • V₂ + β • V₃ - ν₀ • P)) *ᵥ v = 0 := by
        rw [hPVeq, smul_mulVec, hMv, smul_zero]
      have h2 := congrArg (Pinv *ᵥ ·) h1
      rwa [mulVec_mulVec, ← Matrix.mul_assoc, hPinvP, Matrix.one_mul, mulVec_zero] at h2
    exact hkill α β μ₀ ν₀ hab v hvne (hUeq ▸ hMv) hVv

/-- **Surviving \((8, 4), \dim T \le 4\) Gram-span frontier.** Any \(4\)-dimensional
constant-rank-\(4\) subspace \(K \subseteq M_{8 \times 4}(\mathbb{C})\) whose Gram span \(T\) has
\(\dim_{\mathbb{C}} T \le 4\) and avoids ranks \(1\) and \(2\) must satisfy
\(\dim_{\mathbb{C}} T = 4\), transform via a left-unitary and right-invertible equivalence to a
subspace \(K'\) with basis \([I_4; 0], [0; P], [U_2; V_2], [U_3; V_3]\) where
\(P = \operatorname{diag}(p)\) has four **strictly positive pairwise distinct** eigenvalues, and
have a **non-scalar quotient pencil** (for every \(\lambda \in \mathbb{C}\), not both
\(P V_2 - \lambda U_2\) and \(P V_3 - \lambda U_3\) lie in \(\operatorname{span}\{I_4, P^2\}\)). -/
theorem exists_nonscalar_distinct_nonscalarPencil_of_gramSpan_le_four_of_eq_eight_four
    {Ksub : Submodule ℂ Mat84}
    (hdim : Module.finrank ℂ Ksub = 4) (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 4)
    (hT4 : Module.finrank ℂ
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}) ≤ 4)
    (hTno2 : ∀ X ∈ Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B},
      X ≠ 0 → 3 ≤ X.rank) :
    Module.finrank ℂ
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}) = 4 ∧
    ∃ K' : Submodule ℂ Mat84, ∃ p : Fin 4 → ℝ, ∃ U₂ V₂ U₃ V₃ : Mat4,
      Module.finrank ℂ K' = 4 ∧
      (∀ A ∈ K', A ≠ 0 → A.rank = 4) ∧
      Module.finrank ℂ
        (Submodule.span ℂ {X : Mat4 | ∃ A ∈ K', ∃ B ∈ K', X = Aᴴ * B}) = 4 ∧
      (∀ X ∈ Submodule.span ℂ {X : Mat4 | ∃ A ∈ K', ∃ B ∈ K', X = Aᴴ * B},
        X ≠ 0 → 3 ≤ X.rank) ∧
      (∀ j, 0 < p j) ∧ Function.Injective p ∧
      stackMat4 1 0 ∈ K' ∧ stackMat4 0 (diagonal fun j ↦ (p j : ℂ)) ∈ K' ∧
      stackMat4 U₂ V₂ ∈ K' ∧ stackMat4 U₃ V₃ ∈ K' ∧
      LinearIndependent ℂ
        ![stackMat4 1 0, stackMat4 0 (diagonal fun j ↦ (p j : ℂ)),
          stackMat4 U₂ V₂, stackMat4 U₃ V₃] ∧
      ∀ lam : ℂ,
        ¬ (diagonal (fun j ↦ (p j : ℂ)) * V₂ - lam • U₂ ∈
            Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)} : Set Mat4) ∧
           diagonal (fun j ↦ (p j : ℂ)) * V₃ - lam • U₃ ∈
            Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)} : Set Mat4)) := by
  have hTeq4 : Module.finrank ℂ
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}) = 4 :=
    le_antisymm hT4 (four_le_finrank_gramSpan_of_eq_eight_four (by omega) hrank hTno2)
  obtain ⟨A₀, hA₀, A₁, hA₁, hA₀ne, hA₁ne, hA₀₁⟩ :=
    exists_orthogonal_pair_of_gramSpan_le_finrank (Ksub := Ksub) (by omega) (by omega)
  have hinj_A : ∀ A ∈ Ksub, A ≠ 0 → Function.Injective A.mulVecLin := fun A hA hAne ↦ by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    change A.rank + _ = 4 at hrn; rw [hrank A hA hAne] at hrn; omega
  obtain ⟨M, Minv, p, Ublk, hMinvM, hMMinv, hp_pos, hC₀₀, hC₀₁, hC₁₁, _,
    hUblk_Ublkh, _, hUblk_eq⟩ := exists_simulDiag_of_orthogonal_fullRank_pair (n := 4)
      (hinj_A A₀ hA₀ hA₀ne) (hinj_A A₁ hA₁ hA₁ne) hA₀₁
  let C₀ := A₀ * M; let C₁ := A₁ * M
  change C₀ᴴ * C₀ = 1 at hC₀₀; change C₀ᴴ * C₁ = 0 at hC₀₁
  let P : Mat4 := diagonal fun j ↦ (p j : ℂ)
  let Pinv : Mat4 := diagonal fun j ↦ ((p j)⁻¹ : ℂ)
  have hPinv_eq : Pinv = diagonal fun j ↦ (((p j)⁻¹ : ℝ) : ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [Pinv, hij]
  have hPinvP : Pinv * P = 1 := by
    rw [hPinv_eq]; exact diagonal_inv_mul_ofReal fun j ↦ (hp_pos j).ne'
  have hPinv_h : Pinvᴴ = Pinv := by
    rw [hPinv_eq]; exact diagonal_conjTranspose_ofReal fun j ↦ (p j)⁻¹
  have hUblk_C : ∀ X : Mat84, Ublkᴴ * X = stackMat4 (C₀ᴴ * X) ((C₁ * Pinv)ᴴ * X) := fun X ↦ by
    ext i j; by_cases hi : i.1 < 4
    · simp only [stackMat4, of_apply, hi, ↓reduceDIte]; rw [mul_apply, mul_apply]
      exact Finset.sum_congr rfl fun x _ ↦ by
        simp only [conjTranspose_apply, hUblk_eq, hi, ↓reduceDIte]; rfl
    · simp only [stackMat4, of_apply, hi, ↓reduceDIte]; rw [mul_apply, mul_apply]
      exact Finset.sum_congr rfl fun x _ ↦ by
        simp only [conjTranspose_apply, hUblk_eq, hi, ↓reduceDIte]; rfl
  let φ : Mat84 →ₗ[ℂ] Mat84 :=
    { toFun := fun A ↦ Ublkᴴ * (A * M)
      map_add' := fun _ _ ↦ by simp [Matrix.add_mul, Matrix.mul_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mul, Matrix.mul_smul] }
  have hφ_inj : Function.Injective φ := (injective_iff_map_eq_zero _).mpr fun A hA ↦ by
    have h1 := congrArg (fun X ↦ Ublk * X * Minv) hA
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_zero, Matrix.zero_mul] at h1
    rwa [← Matrix.mul_assoc Ublk Ublkᴴ, hUblk_Ublkh, Matrix.one_mul, Matrix.mul_assoc, hMMinv,
      Matrix.mul_one] at h1
  let K' : Submodule ℂ Mat84 := Ksub.map φ
  have hK'dim : Module.finrank ℂ K' = 4 := by
    rw [show K' = LinearMap.range (φ.domRestrict Ksub) by ext X; simp [K'],
      LinearMap.finrank_range_of_inj fun _ _ h ↦ Subtype.ext (hφ_inj h), hdim]
  have hK'rank : ∀ A ∈ K', A ≠ 0 → A.rank = 4 := by
    rintro _ ⟨A, hAK, rfl⟩ hne
    have hAne : A ≠ 0 := fun h0 ↦ hne (by simp [φ, h0])
    have hrk : (Ublkᴴ * (A * M)).rank = A.rank := le_antisymm
      ((rank_mul_le_right Ublkᴴ (A * M)).trans (rank_mul_le_left A M))
      (by conv_lhs => rw [show A = Ublk * (Ublkᴴ * (A * M)) * Minv by
            rw [← Matrix.mul_assoc Ublk Ublkᴴ, hUblk_Ublkh, Matrix.one_mul,
              Matrix.mul_assoc, hMMinv, Matrix.mul_one]]
          exact (rank_mul_le_left _ Minv).trans (rank_mul_le_right Ublk _))
    change (Ublkᴴ * (A * M)).rank = 4; rw [hrk]; exact hrank A hAK hAne
  have hT'_eq : Submodule.span ℂ {X : Mat4 | ∃ A ∈ K', ∃ B ∈ K', X = Aᴴ * B} =
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}).map
        (rectTwoSidedMul Mᴴ M) := by
    have hmul : ∀ A B : Mat84, (Ublkᴴ * (A * M))ᴴ * (Ublkᴴ * (B * M)) = Mᴴ * (Aᴴ * B) * M := by
      intro A B
      calc (Ublkᴴ * (A * M))ᴴ * (Ublkᴴ * (B * M))
          = Mᴴ * Aᴴ * (Ublk * Ublkᴴ) * B * M := by
            simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = Mᴴ * (Aᴴ * B) * M := by
            rw [hUblk_Ublkh, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [Submodule.map_span]; congr 1; ext X; constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, rfl⟩
      exact ⟨Aᴴ * B, ⟨A, hA, B, hB, rfl⟩, (hmul A B).symm⟩
    · rintro ⟨_, ⟨A, hA, B, hB, rfl⟩, rfl⟩
      exact ⟨φ A, ⟨A, hA, rfl⟩, φ B, ⟨B, hB, rfl⟩, (hmul A B).symm⟩
  have hT'no2 : ∀ X ∈ Submodule.span ℂ {X : Mat4 | ∃ A ∈ K', ∃ B ∈ K', X = Aᴴ * B},
      X ≠ 0 → 3 ≤ X.rank := by
    rw [hT'_eq]; rintro _ ⟨X, hXT, rfl⟩ hne
    have hXne : X ≠ 0 := fun h0 ↦ hne (by change Mᴴ * X * M = 0; rw [h0, mul_zero, zero_mul])
    have hMinvh' : Minvᴴ * Mᴴ = 1 :=
      mul_eq_one_comm.mp (by simpa [conjTranspose_mul] using congrArg conjTranspose hMinvM)
    have hrk : (Mᴴ * X * M).rank = X.rank := le_antisymm
      ((rank_mul_le_left (Mᴴ * X) M).trans (rank_mul_le_right Mᴴ X))
      (by conv_lhs => rw [show X = Minvᴴ * (Mᴴ * X * M) * Minv from
            calc X = (Minvᴴ * Mᴴ) * X * (M * Minv) := by rw [hMinvh', hMMinv, one_mul, mul_one]
              _ = Minvᴴ * (Mᴴ * X * M) * Minv := by simp only [mul_assoc]]
          exact (rank_mul_le_left _ Minv).trans (rank_mul_le_right Minvᴴ _))
    change 3 ≤ (Mᴴ * X * M).rank; rw [hrk]; exact hTno2 X hXT hXne
  have hT'le4 : Module.finrank ℂ
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ K', ∃ B ∈ K', X = Aᴴ * B}) ≤ 4 := by
    rw [hT'_eq]; exact (Submodule.finrank_map_le _ _).trans hT4
  have hT'eq4 : Module.finrank ℂ
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ K', ∃ B ∈ K', X = Aᴴ * B}) = 4 :=
    le_antisymm hT'le4 (four_le_finrank_gramSpan_of_eq_eight_four (by omega) hK'rank hT'no2)
  have hA₀' : stackMat4 1 0 ∈ K' := ⟨A₀, hA₀, by
    change Ublkᴴ * C₀ = stackMat4 1 0
    rw [hUblk_C, hC₀₀]; congr 1
    rw [conjTranspose_mul, Matrix.mul_assoc,
      show C₁ᴴ * C₀ = 0 by simpa [conjTranspose_mul] using congrArg conjTranspose hC₀₁,
      Matrix.mul_zero]⟩
  have hA₁' : stackMat4 0 P ∈ K' := ⟨A₁, hA₁, by
    change Ublkᴴ * C₁ = stackMat4 0 P
    rw [hUblk_C, hC₀₁]; congr 1
    rw [conjTranspose_mul, hPinv_h, Matrix.mul_assoc, hC₁₁,
      show (diagonal fun k : Fin 4 ↦ ((p k ^ 2 : ℝ) : ℂ)) = P * P by
        rw [diagonal_mul_diagonal_ofReal]; congr 1; funext j; simp [sq],
      ← Matrix.mul_assoc, hPinvP, Matrix.one_mul]⟩
  have hnon : ∃ i j : Fin 4, p i ≠ p j := by
    by_contra hall; push Not at hall
    have hprop : A₁ᴴ * A₁ = ((p 0 ^ 2 : ℝ) : ℂ) • (A₀ᴴ * A₀) := by
      have h1 : Mᴴ * (A₁ᴴ * A₁) * M = ((p 0 ^ 2 : ℝ) : ℂ) • (Mᴴ * (A₀ᴴ * A₀) * M) := by
        have hL : Mᴴ * (A₁ᴴ * A₁) * M = C₁ᴴ * C₁ := by
          simp only [C₁, conjTranspose_mul, Matrix.mul_assoc]
        have hR : Mᴴ * (A₀ᴴ * A₀) * M = C₀ᴴ * C₀ := by
          simp only [C₀, conjTranspose_mul, Matrix.mul_assoc]
        rw [hL, hR, hC₁₁, hC₀₀]; ext i j
        by_cases hij : i = j
        · subst hij; simp [hall i 0]
        · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
      have hMinvh' : Minvᴴ * Mᴴ = 1 :=
        mul_eq_one_comm.mp (by simpa [conjTranspose_mul] using congrArg conjTranspose hMinvM)
      calc A₁ᴴ * A₁ = (Minvᴴ * Mᴴ) * (A₁ᴴ * A₁) * (M * Minv) := by
            rw [hMinvh', hMMinv, one_mul, mul_one]
        _ = Minvᴴ * (Mᴴ * (A₁ᴴ * A₁) * M) * Minv := by simp only [mul_assoc]
        _ = ((p 0 ^ 2 : ℝ) : ℂ) • (Minvᴴ * (Mᴴ * (A₀ᴴ * A₀) * M) * Minv) := by
            rw [h1, Matrix.mul_smul, Matrix.smul_mul]
        _ = ((p 0 ^ 2 : ℝ) : ℂ) • ((Minvᴴ * Mᴴ) * (A₀ᴴ * A₀) * (M * Minv)) := by
            simp only [mul_assoc]
        _ = ((p 0 ^ 2 : ℝ) : ℂ) • (A₀ᴴ * A₀) := by rw [hMinvh', hMMinv, one_mul, mul_one]
    exact not_scalar_orthPair_gramSpan_le_four_of_eq_eight_four (by omega) hrank hT4 hTno2
      hA₀ hA₁ hA₀ne hA₁ne hA₀₁ hprop
  have hp_inj : Function.Injective p := distinct_diag_of_nonscalar_gramSpan_rank_ge_three
    hT'no2 hp_pos hnon
    (Submodule.subset_span ⟨stackMat4 1 0, hA₀', stackMat4 1 0, hA₀',
      by rw [stackMat4_conjTranspose_mul]; simp⟩)
    (Submodule.subset_span ⟨stackMat4 0 P, hA₁', stackMat4 0 P, hA₁', by
      rw [stackMat4_conjTranspose_mul]; simp only [conjTranspose_zero, zero_mul, zero_add]
      rw [diagonal_conjTranspose_ofReal, diagonal_mul_diagonal_ofReal]
      congr 1; funext j; simp [sq]⟩)
  -- Extend {stackMat4 1 0, stackMat4 0 P} to a basis of K'
  let S01 : Submodule ℂ Mat84 := Submodule.span ℂ ({stackMat4 1 0, stackMat4 0 P} : Set Mat84)
  have hli01 : LinearIndependent ℂ ![stackMat4 1 0, stackMat4 0 P] := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    have h0 : c 0 • stackMat4 1 0 + c 1 • stackMat4 0 P = 0 := by
      simpa [Fin.sum_univ_two] using hc
    fin_cases j
    · have htop : c 0 * (1 : Mat4) 0 0 + c 1 * (0 : Mat4) 0 0 = 0 :=
        congrFun (congrFun h0 ⟨0, by decide⟩) 0
      simpa using htop
    · have hbot : c 0 * (0 : Mat4) 0 0 + c 1 * P 0 0 = 0 :=
        congrFun (congrFun h0 ⟨4, by decide⟩) 0
      have hp0 : (p 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp_pos 0).ne'
      simp only [P, diagonal_apply_eq, Matrix.zero_apply, mul_zero, zero_add] at hbot
      exact (mul_eq_zero.mp hbot).resolve_right hp0
  have hS01_dim : Module.finrank ℂ S01 = 2 := by
    change Module.finrank ℂ (Submodule.span ℂ ({stackMat4 1 0, stackMat4 0 P} : Set Mat84)) = 2
    rw [show ({stackMat4 1 0, stackMat4 0 P} : Set Mat84) =
          Set.range ![stackMat4 1 0, stackMat4 0 P] by ext x; simp [or_comm],
      finrank_span_eq_card hli01, Fintype.card_fin]
  obtain ⟨B₂, hB₂K, hB₂not⟩ : ∃ B₂ ∈ K', B₂ ∉ S01 := by
    by_contra h; push Not at h; have := Submodule.finrank_mono (show K' ≤ S01 from h); omega
  let S012 : Submodule ℂ Mat84 := S01 ⊔ Submodule.span ℂ {B₂}
  have hS012_dim : Module.finrank ℂ S012 = 3 := by
    have hdisj : S01 ⊓ Submodule.span ℂ {B₂} = ⊥ := by
      rw [eq_bot_iff]; rintro X ⟨hX01, hX2⟩; rw [Submodule.mem_bot]
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hX2
      by_cases hc : c = 0
      · simp [hc]
      · exact absurd (by simpa [inv_smul_smul₀ hc] using S01.smul_mem c⁻¹ hX01) hB₂not
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq S01 (Submodule.span ℂ {B₂})
    have hB₂ne : B₂ ≠ 0 := fun h0 ↦ hB₂not (h0 ▸ S01.zero_mem)
    rw [hdisj, finrank_bot, add_zero, hS01_dim, finrank_span_singleton hB₂ne] at hgr; exact hgr
  obtain ⟨B₃, hB₃K, hB₃not⟩ : ∃ B₃ ∈ K', B₃ ∉ S012 := by
    by_contra h; push Not at h; have := Submodule.finrank_mono (show K' ≤ S012 from h); omega
  let U₂ : Mat4 := Matrix.of fun i j ↦ B₂ ⟨i.1, by omega⟩ j
  let V₂ : Mat4 := Matrix.of fun i j ↦ B₂ ⟨i.1 + 4, by omega⟩ j
  let U₃ : Mat4 := Matrix.of fun i j ↦ B₃ ⟨i.1, by omega⟩ j
  let V₃ : Mat4 := Matrix.of fun i j ↦ B₃ ⟨i.1 + 4, by omega⟩ j
  have hB₂_eq : stackMat4 U₂ V₂ = B₂ := by
    ext i j; by_cases hi : i.1 < 4
    · simp [stackMat4, U₂, hi]
    · have hsub : i.1 - 4 + 4 = i.1 := by omega
      simp [stackMat4, V₂, hi, hsub]
  have hB₃_eq : stackMat4 U₃ V₃ = B₃ := by
    ext i j; by_cases hi : i.1 < 4
    · simp [stackMat4, U₃, hi]
    · have hsub : i.1 - 4 + 4 = i.1 := by omega
      simp [stackMat4, V₃, hi, hsub]
  have hli_all : LinearIndependent ℂ
      ![stackMat4 1 0, stackMat4 0 P, stackMat4 U₂ V₂, stackMat4 U₃ V₃] := by
    rw [hB₂_eq, hB₃_eq, Fintype.linearIndependent_iff]; intro c hc j
    have hsum : c 0 • stackMat4 1 0 + c 1 • stackMat4 0 P + c 2 • B₂ + c 3 • B₃ = 0 := by
      simpa [Fin.sum_univ_four, add_assoc] using hc
    have hmem01 : ∀ a b : ℂ, a • stackMat4 1 0 + b • stackMat4 0 P ∈ S01 := fun a b ↦
      S01.add_mem (S01.smul_mem a (Submodule.subset_span (Or.inl rfl)))
        (S01.smul_mem b (Submodule.subset_span (Or.inr rfl)))
    have hc3 : c 3 = 0 := by
      by_contra hne
      have hB₃mem : c 3 • B₃ ∈ S012 := by
        rw [show c 3 • B₃ = -(c 0 • stackMat4 1 0 + c 1 • stackMat4 0 P + c 2 • B₂) from
          eq_neg_of_add_eq_zero_right hsum]
        exact S012.neg_mem (S012.add_mem (Submodule.mem_sup_left (hmem01 _ _))
          (Submodule.mem_sup_right
            (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self B₂))))
      exact hB₃not (by simpa [inv_smul_smul₀ hne] using S012.smul_mem (c 3)⁻¹ hB₃mem)
    rw [hc3, zero_smul, add_zero] at hsum
    have hc2 : c 2 = 0 := by
      by_contra hne
      have hB₂mem : c 2 • B₂ ∈ S01 := by
        rw [show c 2 • B₂ = -(c 0 • stackMat4 1 0 + c 1 • stackMat4 0 P) from
          eq_neg_of_add_eq_zero_right hsum]
        exact S01.neg_mem (hmem01 _ _)
      exact hB₂not (by simpa [inv_smul_smul₀ hne] using S01.smul_mem (c 2)⁻¹ hB₂mem)
    rw [hc2, zero_smul, add_zero] at hsum
    have h01 := Fintype.linearIndependent_iff.mp hli01 ![c 0, c 1]
      (by simpa [Fin.sum_univ_two] using hsum)
    fin_cases j; exacts [h01 0, h01 1, hc2, hc3]
  exact ⟨hTeq4, K', p, U₂, V₂, U₃, V₃, hK'dim, hK'rank, hT'eq4, hT'no2, hp_pos, hp_inj,
    hA₀', hA₁', hB₂_eq ▸ hB₂K, hB₃_eq ▸ hB₃K, hli_all,
    fun lam ⟨h2, h3⟩ ↦ not_scalar_pencil_of_nonscalar_gramSpan_eq_four
      hK'rank hp_pos hA₀' hA₁' (hB₂_eq ▸ hB₂K) (hB₃_eq ▸ hB₃K) hli_all lam h2 h3⟩

end Kraus

end
