/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourReduction

/-!
# Commutator trace identity, two-block resultant, and scalar \(\dim K = 3\) closure at \((8, 4)\)

Establishes the algebraic tools for strengthening the \((8, 4)\) Gram-span lower bound from
\(\dim_{\mathbb{C}} K \ge 4\) to \(\dim_{\mathbb{C}} K \ge 3\), and closes the scalar
\(P = p_0 I_4\) branch completely:

1. **Hermitian commutator trace identity (`Kraus.commute_and_sq_eq_of_add_I_comm_eq_diag`):**
   for Hermitian \(X, Y \in M_n(\mathbb{C})\) and \(\Delta \in M_n(\mathbb{C})\) commuting
   with \(Y\), the relation \(X^2 + i [X, Y] = \Delta\) forces \(X Y = Y X\) and \(X^2 = \Delta\).
2. **Simultaneous root of two monic quadratics
   (`Kraus.exists_common_root_of_two_monic_quadratics`):** any pair of homogeneous degree-\(2\)
   polynomials monic in \(x\),
   \(x^2 + (a_k y + b_k z) x + (c_k y^2 + d_k y z + e_k z^2)\) (\(k = 1, 2\)), admits a
   nontrivial complex common root \((x, y, z) \neq (0, 0, 0)\) via the degree-\(4\) Sylvester
   resultant.
3. **General two-block rank drop (`Kraus.exists_rank_le_two_of_two_blockDiag_two_two`):** any
   three linearly independent matrices \(I_4, A, B \in M_4(\mathbb{C})\) whose \(A, B\) are
   block-diagonal on a common \(2 + 2\) partition \(\{a, b\} \sqcup \{c, d\}\) span a nonzero
   matrix of rank at most \(2\).
4. **Scalar \(\dim K = 3, \dim T \le 3\) closure
   (`Kraus.not_scalar_dim_three_gramSpan_le_three_of_eq_eight_four`):** no constant-rank-\(4\)
   subspace \(K \subseteq M_{8 \times 4}(\mathbb{C})\) containing linearly independent
   \([I_4; 0], [0; I_4], [U; V]\) can have a Gram span \(T\) of dimension at most \(3\) avoiding
   ranks \(1\) and \(2\).

**Scope restriction (general dimension \(D \ge 6\)):** closes the scalar branch of the
\(\dim_{\mathbb{C}} K \ge 3, \dim_{\mathbb{C}} T \le 3\) Gram-span obstruction at \((8, 4)\);
see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.commute_and_sq_eq_of_add_I_comm_eq_diag`
* `Kraus.exists_common_root_of_two_monic_quadratics`
* `Kraus.exists_rank_le_two_of_two_blockDiag_two_two`
* `Kraus.not_scalar_dim_three_gramSpan_le_three_of_eq_eight_four`

## References

* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder
open Matrix

namespace Kraus

local notation "Mat4" => Matrix (Fin 4) (Fin 4) ℂ
local notation "Mat84" => Matrix (Fin 8) (Fin 4) ℂ

/-! ### Hermitian commutator trace identity -/

/-- **Hermitian commutator trace identity.** If \(X, Y \in M_n(\mathbb{C})\) are Hermitian and
\(\Delta \in M_n(\mathbb{C})\) commutes with \(Y\), then \(X^2 + i [X, Y] = \Delta\) implies
\(X Y = Y X\) and \(X^2 = \Delta\). -/
theorem commute_and_sq_eq_of_add_I_comm_eq_diag {n : ℕ} {X Y Δ : Matrix (Fin n) (Fin n) ℂ}
    (hXh : Xᴴ = X) (hYh : Yᴴ = Y) (hΔY : Δ * Y = Y * Δ)
    (heq : X * X + Complex.I • (X * Y - Y * X) = Δ) :
    X * Y = Y * X ∧ X * X = Δ := by
  let C : Matrix (Fin n) (Fin n) ℂ := Complex.I • (X * Y - Y * X)
  have hCh : Cᴴ = C := by
    simp only [C, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, hXh, hYh,
      Complex.star_def, Complex.conj_I, neg_smul, smul_sub]
    abel
  have hC_eq : C = Δ - X * X := eq_sub_of_add_eq' heq
  have htr1 : (Δ * (X * Y - Y * X)).trace = 0 := by
    rw [Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc, trace_mul_comm (Δ * X) Y,
      ← Matrix.mul_assoc, ← hΔY, Matrix.mul_assoc, sub_self]
  have htr2 : ((X * X) * (X * Y - Y * X)).trace = 0 := by
    rw [Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc (X * X) Y X, trace_mul_comm (X * X * Y) X]
    simp only [Matrix.mul_assoc, sub_self]
  have htrC : (Cᴴ * C).trace = 0 := by
    calc (Cᴴ * C).trace = (C * C).trace := by rw [hCh]
      _ = ((Δ - X * X) * (Complex.I • (X * Y - Y * X))).trace :=
          congrArg Matrix.trace (congrArg₂ (· * ·) hC_eq rfl)
      _ = Complex.I * ((Δ - X * X) * (X * Y - Y * X)).trace := by
          rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
      _ = 0 := by rw [Matrix.sub_mul, trace_sub, htr1, htr2, sub_self, mul_zero]
  have hC0 : C = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htrC
  have hcomm0 : X * Y - Y * X = 0 := (smul_eq_zero.mp hC0).resolve_left Complex.I_ne_zero
  exact ⟨sub_eq_zero.mp hcomm0, by simpa [C, hC0] using heq⟩

/-! ### Simultaneous root of two monic quadratics and two-block rank drop -/

private lemma exists_common_root_monic_quad_1d (p₁ q₁ p₂ q₂ : ℂ)
    (hres : (q₁ - q₂) ^ 2 + (p₁ - p₂) * (p₁ * q₂ - p₂ * q₁) = 0) :
    ∃ x : ℂ, x ^ 2 + p₁ * x + q₁ = 0 ∧ x ^ 2 + p₂ * x + q₂ = 0 := by
  by_cases hp : p₁ = p₂
  · have hq : q₁ = q₂ := sub_eq_zero.mp <| sq_eq_zero_iff.mp (by
      rw [hp, sub_self, zero_mul, add_zero] at hres; exact hres)
    let D : Polynomial ℂ := Polynomial.X ^ 2 + Polynomial.C p₁ * Polynomial.X + Polynomial.C q₁
    have hD_pos : 0 < D.degree := by
      have hcoeff2 : D.coeff 2 = 1 := by simp [D, Polynomial.coeff_X_pow]
      have hDne : D ≠ 0 := fun h0 ↦
        (one_ne_zero : (1 : ℂ) ≠ 0) (by rw [← hcoeff2, h0, Polynomial.coeff_zero])
      have hle : 2 ≤ D.natDegree :=
        Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff2]; exact one_ne_zero)
      rw [Polynomial.degree_eq_natDegree hDne]; exact_mod_cast (by omega : 0 < D.natDegree)
    obtain ⟨x₀, hx₀⟩ := Complex.exists_root hD_pos
    have h1 : x₀ ^ 2 + p₁ * x₀ + q₁ = 0 := by simpa [Polynomial.IsRoot, D] using hx₀
    exact ⟨x₀, h1, by rwa [← hp, ← hq]⟩
  · have hsub : p₁ - p₂ ≠ 0 := sub_ne_zero.mpr hp
    refine ⟨-(q₁ - q₂) / (p₁ - p₂), ?_, ?_⟩
    · field_simp [hsub]; linear_combination hres
    · field_simp [hsub]; linear_combination hres

/-- **Simultaneous nontrivial root of two homogeneous monic quadratics.** For arbitrary complex
coefficients \(a_k, b_k, c_k, d_k, e_k\) (\(k = 1, 2\)), there exists \((x, y, z) \neq (0, 0, 0)\)
such that \(x^2 + (a_k y + b_k z) x + (c_k y^2 + d_k y z + e_k z^2) = 0\) for \(k = 1, 2\). -/
theorem exists_common_root_of_two_monic_quadratics (a₁ b₁ c₁ d₁ e₁ a₂ b₂ c₂ d₂ e₂ : ℂ) :
    ∃ x y z : ℂ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      x ^ 2 + (a₁ * y + b₁ * z) * x + (c₁ * y ^ 2 + d₁ * y * z + e₁ * z ^ 2) = 0 ∧
      x ^ 2 + (a₂ * y + b₂ * z) * x + (c₂ * y ^ 2 + d₂ * y * z + e₂ * z ^ 2) = 0 := by
  let P₁ : Polynomial ℂ := Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁
  let P₂ : Polynomial ℂ := Polynomial.C a₂ * Polynomial.X + Polynomial.C b₂
  let Q₁ : Polynomial ℂ :=
    Polynomial.C c₁ * Polynomial.X ^ 2 + Polynomial.C d₁ * Polynomial.X + Polynomial.C e₁
  let Q₂ : Polynomial ℂ :=
    Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C d₂ * Polynomial.X + Polynomial.C e₂
  let R : Polynomial ℂ := (Q₁ - Q₂) ^ 2 + (P₁ - P₂) * (P₁ * Q₂ - P₂ * Q₁)
  by_cases hroot : ∃ y₀ : ℂ, R.eval y₀ = 0
  · obtain ⟨y₀, hy₀⟩ := hroot
    have hres : (Q₁.eval y₀ - Q₂.eval y₀) ^ 2 +
        (P₁.eval y₀ - P₂.eval y₀) * (P₁.eval y₀ * Q₂.eval y₀ - P₂.eval y₀ * Q₁.eval y₀) = 0 := by
      simpa [R] using hy₀
    obtain ⟨x₀, h1, h2⟩ :=
      exists_common_root_monic_quad_1d (P₁.eval y₀) (Q₁.eval y₀) (P₂.eval y₀) (Q₂.eval y₀) hres
    exact ⟨x₀, y₀, 1, Or.inr (Or.inr one_ne_zero), by simpa [P₁, Q₁] using h1,
      by simpa [P₂, Q₂] using h2⟩
  · push Not at hroot
    have hRne : R ≠ 0 := fun h0 ↦ hroot 0 (by simp [h0])
    have hdeg_le : R.degree ≤ 0 := by
      by_contra hlt; push Not at hlt
      obtain ⟨y₀, hy₀⟩ := Complex.exists_root hlt
      exact hroot y₀ hy₀
    have hnat0 : R.natDegree = 0 := by
      rw [Polynomial.degree_eq_natDegree hRne] at hdeg_le
      have : R.natDegree ≤ 0 := by exact_mod_cast hdeg_le
      omega
    have hc4_zero : R.coeff 4 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < 4)
    have hR_coeff4 : R.coeff 4 = (c₁ - c₂) ^ 2 + (a₁ - a₂) * (a₁ * c₂ - a₂ * c₁) := by
      let r4 : ℂ := (c₁ - c₂) ^ 2 + (a₁ - a₂) * (a₁ * c₂ - a₂ * c₁)
      let r3 : ℂ := 2 * (c₁ - c₂) * (d₁ - d₂) +
        (a₁ - a₂) * (a₁ * d₂ + b₁ * c₂ - a₂ * d₁ - b₂ * c₁) +
        (b₁ - b₂) * (a₁ * c₂ - a₂ * c₁)
      let r2 : ℂ := (d₁ - d₂) ^ 2 + 2 * (c₁ - c₂) * (e₁ - e₂) +
        (a₁ - a₂) * (a₁ * e₂ + b₁ * d₂ - a₂ * e₁ - b₂ * d₁) +
        (b₁ - b₂) * (a₁ * d₂ + b₁ * c₂ - a₂ * d₁ - b₂ * c₁)
      let r1 : ℂ := 2 * (d₁ - d₂) * (e₁ - e₂) + (a₁ - a₂) * (b₁ * e₂ - b₂ * e₁) +
        (b₁ - b₂) * (a₁ * e₂ + b₁ * d₂ - a₂ * e₁ - b₂ * d₁)
      let r0 : ℂ := (e₁ - e₂) ^ 2 + (b₁ - b₂) * (b₁ * e₂ - b₂ * e₁)
      have hReq : R = Polynomial.C r4 * Polynomial.X ^ 4 + Polynomial.C r3 * Polynomial.X ^ 3 +
          Polynomial.C r2 * Polynomial.X ^ 2 + Polynomial.C r1 * Polynomial.X +
          Polynomial.C r0 := by
        simp only [R, P₁, P₂, Q₁, Q₂, r4, r3, r2, r1, r0,
          map_add, map_sub, map_mul, map_pow, map_ofNat]
        ring
      rw [hReq]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]; rfl
    obtain ⟨x₀, h1, h2⟩ := exists_common_root_monic_quad_1d a₁ c₁ a₂ c₂ (hR_coeff4 ▸ hc4_zero)
    exact ⟨x₀, 1, 0, Or.inr (Or.inl one_ne_zero), by simpa using h1, by simpa using h2⟩

private lemma exists_two_block_ker_vec {M : Mat4} {u w : Fin 4} (huw : u ≠ w)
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
      have hk : (M *ᵥ v) k = α * M k u + β * M k w := by simp [v, mulVec_add, mulVec_smul]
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

/-- **Two-block rank drop for three linearly independent matrices in \(M_4(\mathbb{C})\).** If
\(I_4, A, B \in M_4(\mathbb{C})\) are linearly independent and both \(A\) and \(B\) are
block-diagonal on a common \(2 + 2\) partition \(\{a, b\} \sqcup \{c, d\}\), then
\(\operatorname{span}_{\mathbb{C}}\{I_4, A, B\}\) contains a nonzero matrix of rank at most
\(2\). -/
theorem exists_rank_le_two_of_two_blockDiag_two_two {A B : Mat4}
    {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hli : LinearIndependent ℂ ![(1 : Mat4), A, B])
    (hA : ∀ i j : Fin 4,
      ((i = a ∨ i = b) ∧ (j = c ∨ j = d)) ∨ ((i = c ∨ i = d) ∧ (j = a ∨ j = b)) → A i j = 0)
    (hB : ∀ i j : Fin 4,
      ((i = a ∨ i = b) ∧ (j = c ∨ j = d)) ∨ ((i = c ∨ i = d) ∧ (j = a ∨ j = b)) → B i j = 0) :
    ∃ x y z : ℂ, x • (1 : Mat4) + y • A + z • B ≠ 0 ∧
      (x • (1 : Mat4) + y • A + z • B).rank ≤ 2 := by
  let a₁ : ℂ := A a a + A b b; let b₁ : ℂ := B a a + B b b
  let c₁ : ℂ := A a a * A b b - A a b * A b a
  let d₁ : ℂ := A a a * B b b + A b b * B a a - A a b * B b a - A b a * B a b
  let e₁ : ℂ := B a a * B b b - B a b * B b a
  let a₂ : ℂ := A c c + A d d; let b₂ : ℂ := B c c + B d d
  let c₂ : ℂ := A c c * A d d - A c d * A d c
  let d₂ : ℂ := A c c * B d d + A d d * B c c - A c d * B d c - A d c * B c d
  let e₂ : ℂ := B c c * B d d - B c d * B d c
  obtain ⟨x, y, z, hxyz, hdet1, hdet2⟩ :=
    exists_common_root_of_two_monic_quadratics a₁ b₁ c₁ d₁ e₁ a₂ b₂ c₂ d₂ e₂
  let M : Mat4 := x • (1 : Mat4) + y • A + z • B
  have hMne : M ≠ 0 := fun h0 ↦ by
    have hcoeff := Fintype.linearIndependent_iff.mp hli ![x, y, z]
      (by simpa [Fin.sum_univ_three, M, add_assoc] using h0)
    rcases hxyz with hx | hy | hz
    · exact hx (hcoeff 0)
    · exact hy (hcoeff 1)
    · exact hz (hcoeff 2)
  have hfin4 : ∀ k : Fin 4, k = a ∨ k = b ∨ k = c ∨ k = d := fun k ↦ by
    have h1 : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
    have h2 : a.val ≠ c.val := fun h ↦ hac (Fin.ext h)
    have h3 : a.val ≠ d.val := fun h ↦ had (Fin.ext h)
    have h4 : b.val ≠ c.val := fun h ↦ hbc (Fin.ext h)
    have h5 : b.val ≠ d.val := fun h ↦ hbd (Fin.ext h)
    have h6 : c.val ≠ d.val := fun h ↦ hcd (Fin.ext h)
    have hk : k.val = a.val ∨ k.val = b.val ∨ k.val = c.val ∨ k.val = d.val := by omega
    rcases hk with h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  have hMdet1 : M a a * M b b - M a b * M b a = 0 := by
    have h1 : M a a * M b b - M a b * M b a =
        x ^ 2 + (a₁ * y + b₁ * z) * x + (c₁ * y ^ 2 + d₁ * y * z + e₁ * z ^ 2) := by
      simp only [M, a₁, b₁, c₁, d₁, e₁, Matrix.add_apply, Matrix.smul_apply, one_apply_eq,
        one_apply_ne hab, one_apply_ne hab.symm, smul_eq_mul]; ring
    rw [h1, hdet1]
  have hMdet2 : M c c * M d d - M c d * M d c = 0 := by
    have h2 : M c c * M d d - M c d * M d c =
        x ^ 2 + (a₂ * y + b₂ * z) * x + (c₂ * y ^ 2 + d₂ * y * z + e₂ * z ^ 2) := by
      simp only [M, a₂, b₂, c₂, d₂, e₂, Matrix.add_apply, Matrix.smul_apply, one_apply_eq,
        one_apply_ne hcd, one_apply_ne hcd.symm, smul_eq_mul]; ring
    rw [h2, hdet2]
  obtain ⟨v₁, hv₁ne, hv₁ker, hv₁supp⟩ := exists_two_block_ker_vec hab (fun k hka hkb ↦ by
    have hkcd : k = c ∨ k = d := by rcases hfin4 k with rfl | rfl | h | h <;> tauto
    exact ⟨by simp [M, one_apply_ne hka, hA k a (Or.inr ⟨hkcd, Or.inl rfl⟩),
        hB k a (Or.inr ⟨hkcd, Or.inl rfl⟩)],
      by simp [M, one_apply_ne hkb, hA k b (Or.inr ⟨hkcd, Or.inr rfl⟩),
        hB k b (Or.inr ⟨hkcd, Or.inr rfl⟩)]⟩) hMdet1
  obtain ⟨v₂, hv₂ne, hv₂ker, hv₂supp⟩ := exists_two_block_ker_vec hcd (fun k hkc hkd ↦ by
    have hkab : k = a ∨ k = b := by rcases hfin4 k with h | h | rfl | rfl <;> tauto
    exact ⟨by simp [M, one_apply_ne hkc, hA k c (Or.inl ⟨hkab, Or.inl rfl⟩),
        hB k c (Or.inl ⟨hkab, Or.inl rfl⟩)],
      by simp [M, one_apply_ne hkd, hA k d (Or.inl ⟨hkab, Or.inr rfl⟩),
        hB k d (Or.inl ⟨hkab, Or.inr rfl⟩)]⟩) hMdet2
  have hli_v : LinearIndependent ℂ ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]; intro α hα j
    have hsum : α 0 • v₁ + α 1 • v₂ = 0 := by simpa [Fin.sum_univ_two] using hα
    fin_cases j
    · by_contra h0; apply hv₁ne; ext k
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
    · by_contra h1; apply hv₂ne; ext k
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
  exact ⟨x, y, z, hMne, show M.rank ≤ 2 by rw [Matrix.finrank_range_mulVecLin] at hrn; omega⟩

/-! ### Closure of the scalar \(\dim K = 3, \dim T \le 3\) branch at \((8, 4)\) -/

private lemma exists_common_eigenvector_of_commute {A B : Mat4} (hAB : A * B = B * A) :
    ∃ v : Fin 4 → ℂ, v ≠ 0 ∧ (∃ μ : ℂ, A *ᵥ v = μ • v) ∧ (∃ ν : ℂ, B *ᵥ v = ν • v) := by
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue A.mulVecLin
  let E : Submodule ℂ (Fin 4 → ℂ) := LinearMap.ker (A - μ • (1 : Mat4)).mulVecLin
  have hEne : E ≠ ⊥ := by
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    intro hbot; apply hv.2
    have hmem : v ∈ E := by
      change (A - μ • (1 : Mat4)) *ᵥ v = 0
      rw [sub_mulVec, smul_mulVec, one_mulVec, show A *ᵥ v = μ • v from hv.apply_eq_smul, sub_self]
    exact (Submodule.mem_bot ℂ).mp (hbot ▸ hmem)
  have hBinv : ∀ v ∈ E, B *ᵥ v ∈ E := fun v hv ↦ by
    have hAv : A *ᵥ v = μ • v := sub_eq_zero.mp (by
      simpa [sub_mulVec, smul_mulVec, one_mulVec] using (show (A - μ • 1) *ᵥ v = 0 from hv))
    change (A - μ • (1 : Mat4)) *ᵥ (B *ᵥ v) = 0
    rw [sub_mulVec, smul_mulVec, one_mulVec, mulVec_mulVec, hAB, ← mulVec_mulVec, hAv,
      mulVec_smul, sub_self]
  let BE : Module.End ℂ E :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨B *ᵥ v, hBinv v hv⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [mulVec_add])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [mulVec_smul]) }
  have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hEne
  obtain ⟨ν, hν⟩ := Module.End.exists_eigenvalue BE
  obtain ⟨⟨v, hvE⟩, hv⟩ := hν.exists_hasEigenvector
  have hvne : v ≠ 0 := fun h0 ↦ hv.2 (Subtype.ext h0)
  have hAv : A *ᵥ v = μ • v := sub_eq_zero.mp (by
    simpa [sub_mulVec, smul_mulVec, one_mulVec] using (show (A - μ • 1) *ᵥ v = 0 from hvE))
  exact ⟨v, hvne, ⟨μ, hAv⟩, ⟨ν, congrArg Subtype.val hv.apply_eq_smul⟩⟩

private lemma not_sum_sq_add_comm_eq_scalar {K₁ K₂ : Mat4} {c R : ℝ}
    (hK₁_h : K₁ᴴ = K₁) (hK₂_h : K₂ᴴ = K₂)
    (hli_IK : LinearIndependent ℂ ![(1 : Mat4), K₁, K₂])
    (hno_common : ∀ v : Fin 4 → ℂ, v ≠ 0 → ∀ μ₁ μ₂ : ℂ,
      ¬ (K₁ *ᵥ v = μ₁ • v ∧ K₂ *ᵥ v = μ₂ • v))
    (hno2 : ∀ x y z : ℂ, x • (1 : Mat4) + y • K₁ + z • K₂ ≠ 0 →
      3 ≤ (x • (1 : Mat4) + y • K₁ + z • K₂).rank)
    (hmaster : K₁ * K₁ + K₂ * K₂ + (c : ℂ) • (Complex.I • (K₁ * K₂ - K₂ * K₁)) =
      (R : ℂ) • (1 : Mat4)) : False := by
  by_cases hc : c ≠ 0
  · have hY_h : ((c : ℂ) • K₂)ᴴ = (c : ℂ) • K₂ := by simp [conjTranspose_smul, hK₂_h]
    have hΔY : ((R : ℂ) • (1 : Mat4) - K₂ * K₂) * ((c : ℂ) • K₂) =
        ((c : ℂ) • K₂) * ((R : ℂ) • (1 : Mat4) - K₂ * K₂) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hident : K₁ * K₁ + Complex.I • (K₁ * ((c : ℂ) • K₂) - ((c : ℂ) • K₂) * K₁) =
        (R : ℂ) • (1 : Mat4) - K₂ * K₂ := by
      ext i j
      have hij := congrFun (congrFun hmaster i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_smul,
        Matrix.smul_mul, smul_eq_mul] at hij ⊢
      linear_combination hij
    have hcomm_c := (commute_and_sq_eq_of_add_I_comm_eq_diag hK₁_h hY_h hΔY hident).1
    have hcomm : K₁ * K₂ = K₂ * K₁ := by
      have hsub : (c : ℂ) • (K₁ * K₂ - K₂ * K₁) = 0 := by
        rw [smul_sub, ← Matrix.mul_smul, ← Matrix.smul_mul, hcomm_c, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (Complex.ofReal_ne_zero.mpr hc))
    obtain ⟨v, hvne, ⟨μ₁, hμ₁⟩, ⟨μ₂, hμ₂⟩⟩ := exists_common_eigenvector_of_commute hcomm
    exact hno_common v hvne μ₁ μ₂ ⟨hμ₁, hμ₂⟩
  · push Not at hc
    rw [hc, Complex.ofReal_zero, zero_smul, add_zero] at hmaster
    have hK₁sq_comm : (K₁ * K₁) * K₂ = K₂ * (K₁ * K₁) := by
      have hK₁sq : K₁ * K₁ = (R : ℂ) • (1 : Mat4) - K₂ * K₂ := eq_sub_of_add_eq hmaster
      rw [hK₁sq]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    have hK₁h' : K₁.IsHermitian := hK₁_h
    let Ue : Mat4 := hK₁h'.eigenvectorUnitary
    have hUehUe : Ueᴴ * Ue = 1 := Matrix.mem_unitaryGroup_iff'.mp hK₁h'.eigenvectorUnitary.property
    have hUeUeh : Ue * Ueᴴ = 1 := mul_eq_one_comm.mp hUehUe
    let lam : Fin 4 → ℝ := hK₁h'.eigenvalues
    let K₁' : Mat4 := Ueᴴ * K₁ * Ue
    let K₂' : Mat4 := Ueᴴ * K₂ * Ue
    have hK₁'_eq : K₁' = diagonal fun j ↦ (lam j : ℂ) := by
      have hspec : K₁ = Ue * diagonal (RCLike.ofReal ∘ lam) * Ueᴴ := by
        simpa only [Ue, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
          using hK₁h'.spectral_theorem
      calc K₁' = Ueᴴ * K₁ * Ue := rfl
        _ = Ueᴴ * (Ue * diagonal (RCLike.ofReal ∘ lam) * Ueᴴ) * Ue := by rw [hspec]
        _ = (Ueᴴ * Ue) * diagonal (RCLike.ofReal ∘ lam) * (Ueᴴ * Ue) := by simp only [mul_assoc]
        _ = diagonal fun j ↦ (lam j : ℂ) := by rw [hUehUe, one_mul, mul_one]; rfl
    have hconj_rk : ∀ X : Mat4, (Ueᴴ * X * Ue).rank = X.rank := fun X ↦ le_antisymm
      ((rank_mul_le_left (Ueᴴ * X) Ue).trans (rank_mul_le_right Ueᴴ X))
      (by conv_lhs => rw [show X = Ue * (Ueᴴ * X * Ue) * Ueᴴ from
            calc X = (Ue * Ueᴴ) * X * (Ue * Ueᴴ) := by rw [hUeUeh, one_mul, mul_one]
              _ = Ue * (Ueᴴ * X * Ue) * Ueᴴ := by simp only [mul_assoc]]
          exact (rank_mul_le_left _ Ueᴴ).trans (rank_mul_le_right Ue _))
    have hli_IK' : LinearIndependent ℂ ![(1 : Mat4), K₁', K₂'] := by
      rw [Fintype.linearIndependent_iff]; intro d hd j
      have h0 : Ueᴴ * (d 0 • (1 : Mat4) + d 1 • K₁ + d 2 • K₂) * Ue = 0 := by
        have h1 : d 0 • (1 : Mat4) + d 1 • K₁' + d 2 • K₂' = 0 := by
          simpa [Fin.sum_univ_three, add_assoc] using hd
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hUehUe, K₁', K₂'] at h1 ⊢
        exact h1
      have h2 : d 0 • (1 : Mat4) + d 1 • K₁ + d 2 • K₂ = 0 :=
        calc d 0 • (1 : Mat4) + d 1 • K₁ + d 2 • K₂
            = (Ue * Ueᴴ) * (d 0 • (1 : Mat4) + d 1 • K₁ + d 2 • K₂) * (Ue * Ueᴴ) := by
              rw [hUeUeh, one_mul, mul_one]
          _ = Ue * (Ueᴴ * (d 0 • (1 : Mat4) + d 1 • K₁ + d 2 • K₂) * Ue) * Ueᴴ := by
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [h0, mul_zero, zero_mul]
      exact Fintype.linearIndependent_iff.mp hli_IK d
        (by simpa [Fin.sum_univ_three, add_assoc] using h2) j
    have hspan_no2 : ∀ x y z : ℂ, x • (1 : Mat4) + y • K₁' + z • K₂' ≠ 0 →
        3 ≤ (x • (1 : Mat4) + y • K₁' + z • K₂').rank := fun x y z hne ↦ by
      let X : Mat4 := x • (1 : Mat4) + y • K₁ + z • K₂
      have hEq : x • (1 : Mat4) + y • K₁' + z • K₂' = Ueᴴ * X * Ue := by
        simp only [X, K₁', K₂', Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hUehUe]
      rw [hEq, hconj_rk]
      exact hno2 x y z fun h0 ↦ hne (by rw [hEq, show X = 0 from h0, mul_zero, zero_mul])
    have hlam_inj : Function.Injective lam := fun i j hij ↦ by
      by_contra hne
      let X' : Mat4 := (-(lam i : ℂ)) • (1 : Mat4) + (1 : ℂ) • K₁' + (0 : ℂ) • K₂'
      have hX'ne : X' ≠ 0 := fun h0 ↦ one_ne_zero <| Fintype.linearIndependent_iff.mp hli_IK'
        ![-(lam i : ℂ), 1, 0] (by simpa [Fin.sum_univ_three, X', add_assoc] using h0) 1
      have hker : ∀ k : Fin 4, lam k = lam i →
          (Pi.single k (1 : ℂ) : Fin 4 → ℂ) ∈ LinearMap.ker X'.mulVecLin := fun k hk ↦ by
        change X' *ᵥ Pi.single k (1 : ℂ) = 0; ext r
        simp only [X', hK₁'_eq, add_mulVec, smul_mulVec, one_mulVec, zero_smul, add_zero,
          mulVec_diagonal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        by_cases hrk : r = k
        · subst hrk; simp [hk]
        · simp [hrk]
      have hli_ij : LinearIndependent ℂ
          ![(Pi.single i (1 : ℂ) : Fin 4 → ℂ), (Pi.single j (1 : ℂ) : Fin 4 → ℂ)] := by
        rw [Fintype.linearIndependent_iff]; intro d hd t; fin_cases t
        · simpa [Fin.sum_univ_two, hne] using congrFun hd i
        · simpa [Fin.sum_univ_two, Ne.symm hne] using congrFun hd j
      have hker2 : 2 ≤ Module.finrank ℂ (LinearMap.ker X'.mulVecLin) := by
        have hle : Submodule.span ℂ (Set.range
            ![(Pi.single i (1 : ℂ) : Fin 4 → ℂ), (Pi.single j (1 : ℂ) : Fin 4 → ℂ)]) ≤
            LinearMap.ker X'.mulVecLin := by
          rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k
          exacts [hker i rfl, hker j hij.symm]
        have h2 : Module.finrank ℂ (Submodule.span ℂ (Set.range
            ![(Pi.single i (1 : ℂ) : Fin 4 → ℂ), (Pi.single j (1 : ℂ) : Fin 4 → ℂ)])) = 2 := by
          rw [finrank_span_eq_card hli_ij, Fintype.card_fin]
        exact h2.symm.trans_le (Submodule.finrank_mono hle)
      have hrn := LinearMap.finrank_range_add_finrank_ker X'.mulVecLin
      rw [Module.finrank_pi, Fintype.card_fin] at hrn
      have hge3 := hspan_no2 _ _ _ hX'ne
      change 3 ≤ X'.rank at hge3
      rw [Matrix.finrank_range_mulVecLin] at hrn; omega
    have hK₂'_zero : ∀ i j : Fin 4, lam i ^ 2 ≠ lam j ^ 2 → K₂' i j = 0 := fun i j hne ↦ by
      have hsq_comm : (K₁' * K₁') * K₂' = K₂' * (K₁' * K₁') := by
        calc (K₁' * K₁') * K₂'
            = Ueᴴ * ((K₁ * K₁) * K₂) * Ue := by
              simp only [K₁', K₂', Matrix.mul_assoc]
              rw [← Matrix.mul_assoc Ue Ueᴴ, hUeUeh, Matrix.one_mul,
                ← Matrix.mul_assoc Ue Ueᴴ, hUeUeh, Matrix.one_mul]
          _ = Ueᴴ * (K₂ * (K₁ * K₁)) * Ue := by rw [hK₁sq_comm]
          _ = K₂' * (K₁' * K₁') := by
              simp only [K₁', K₂', Matrix.mul_assoc]
              rw [← Matrix.mul_assoc Ue Ueᴴ, hUeUeh, Matrix.one_mul,
                ← Matrix.mul_assoc Ue Ueᴴ, hUeUeh, Matrix.one_mul]
      have hK₁'sq : K₁' * K₁' = diagonal fun k ↦ ((lam k ^ 2 : ℝ) : ℂ) := by
        rw [hK₁'_eq, diagonal_mul_diagonal]; congr 1; funext k; push_cast; ring
      rw [hK₁'sq] at hsq_comm
      have hij := congrFun (congrFun hsq_comm i) j
      simp only [diagonal_mul, mul_diagonal] at hij
      have hsub : (((lam i ^ 2 - lam j ^ 2 : ℝ) : ℂ)) * K₂' i j = 0 := by
        rw [Complex.ofReal_sub]; linear_combination hij
      exact (mul_eq_zero.mp hsub).resolve_left (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne))
    have hpartner : ∀ i : Fin 4, ∃ j : Fin 4, j ≠ i ∧ lam j ^ 2 = lam i ^ 2 := fun i ↦ by
      by_contra hnone; push Not at hnone
      let e : Fin 4 → ℂ := Pi.single i (1 : ℂ)
      have hene : Ue *ᵥ e ≠ 0 := fun h0 ↦ by
        have h1 : e = 0 := by
          have := congrArg (Ueᴴ *ᵥ ·) h0
          rwa [mulVec_mulVec, hUehUe, one_mulVec, mulVec_zero] at this
        exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [e] using congrFun h1 i)
      have h1 : K₁ *ᵥ (Ue *ᵥ e) = (lam i : ℂ) • (Ue *ᵥ e) := by
        have hK₁'e : K₁' *ᵥ e = (lam i : ℂ) • e := by
          ext r; rw [hK₁'_eq, mulVec_diagonal]; by_cases hri : r = i <;> simp [e, hri]
        have := congrArg (Ue *ᵥ ·) hK₁'e
        simpa [K₁', mulVec_mulVec, ← Matrix.mul_assoc, hUeUeh, mulVec_smul] using this
      have h2 : K₂ *ᵥ (Ue *ᵥ e) = (K₂' i i) • (Ue *ᵥ e) := by
        have hK₂'e : K₂' *ᵥ e = (K₂' i i) • e := by
          ext r; simp only [e, mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hri : r = i
          · subst hri; simp
          · simp [hri, hK₂'_zero r i (hnone r hri)]
        have := congrArg (Ue *ᵥ ·) hK₂'e
        simpa [K₂', mulVec_mulVec, ← Matrix.mul_assoc, hUeUeh, mulVec_smul] using this
      exact hno_common (Ue *ᵥ e) hene (lam i : ℂ) (K₂' i i) ⟨h1, h2⟩
    have hsq_at_most_two : ∀ x y z : Fin 4, x ≠ y → x ≠ z → y ≠ z →
        lam x ^ 2 = lam y ^ 2 → lam x ^ 2 ≠ lam z ^ 2 := fun x y z hxy hxz hyz h1 h2 ↦ by
      have hly : lam y = -lam x := (sq_eq_sq_iff_eq_or_eq_neg.mp h1.symm).resolve_left
        fun h ↦ hxy (hlam_inj h.symm)
      have hlz : lam z = -lam x := (sq_eq_sq_iff_eq_or_eq_neg.mp h2.symm).resolve_left
        fun h ↦ hxz (hlam_inj h.symm)
      exact hyz (hlam_inj (hly.trans hlz.symm))
    obtain ⟨b, hb0, hlam_b0⟩ := hpartner 0
    have hex_cd : ∃ c d : Fin 4, (0 : Fin 4) ≠ c ∧ (0 : Fin 4) ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
      have : ∀ u : Fin 4, (0 : Fin 4) ≠ u →
          ∃ c d : Fin 4, (0 : Fin 4) ≠ c ∧ (0 : Fin 4) ≠ d ∧ u ≠ c ∧ u ≠ d ∧ c ≠ d := by decide
      exact this b hb0.symm
    obtain ⟨c, d, h0c, h0d, hbc, hbd, hcd⟩ := hex_cd
    have hne_0c : lam 0 ^ 2 ≠ lam c ^ 2 := hsq_at_most_two 0 b c hb0.symm h0c hbc hlam_b0.symm
    have hne_0d : lam 0 ^ 2 ≠ lam d ^ 2 := hsq_at_most_two 0 b d hb0.symm h0d hbd hlam_b0.symm
    have hne_cross : ∀ i j : Fin 4,
        ((i = 0 ∨ i = b) ∧ (j = c ∨ j = d)) ∨ ((i = c ∨ i = d) ∧ (j = 0 ∨ j = b)) →
          lam i ^ 2 ≠ lam j ^ 2 := by
      rintro i j (⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩)
      · exact hne_0c
      · exact hne_0d
      · rw [hlam_b0]; exact hne_0c
      · rw [hlam_b0]; exact hne_0d
      · exact hne_0c.symm
      · rw [hlam_b0]; exact hne_0c.symm
      · exact hne_0d.symm
      · rw [hlam_b0]; exact hne_0d.symm
    obtain ⟨x, y, z, hMne, hMrk⟩ := exists_rank_le_two_of_two_blockDiag_two_two (A := K₁')
      (B := K₂') hb0.symm h0c h0d hbc hbd hcd hli_IK'
      (fun i j hij ↦ by
        rw [hK₁'_eq]
        exact diagonal_apply_ne _ fun h ↦ by
          rcases hij with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;>
            first | exact absurd h (by assumption) | exact absurd h.symm (by assumption))
      (fun i j hij ↦ hK₂'_zero i j (hne_cross i j hij))
    have hge3 := hspan_no2 x y z hMne
    omega

private theorem exists_hermitian_basis_of_scalar_gram_span
    {T : Submodule ℂ Mat4} {U V : Mat4} (hT_adj : ∀ X ∈ T, Xᴴ ∈ T)
    (hI_T : (1 : Mat4) ∈ T) (hU_T : U ∈ T) (hV_T : V ∈ T)
    (hli_IUV : LinearIndependent ℂ ![(1 : Mat4), U, V]) (hT_eq3 : Module.finrank ℂ T = 3) :
    ∃ H₁ H₂ : Mat4, H₁ ∈ T ∧ H₂ ∈ T ∧ H₁ᴴ = H₁ ∧ H₂ᴴ = H₂ ∧
      LinearIndependent ℂ ![(1 : Mat4), H₁, H₂] ∧
      Submodule.span ℂ (Set.range ![(1 : Mat4), H₁, H₂]) = T := by
  let gens : Fin 4 → Mat4 := fun k ↦ match k with
    | 0 => U + Uᴴ | 1 => Complex.I • (U - Uᴴ) | 2 => V + Vᴴ | 3 => Complex.I • (V - Vᴴ)
  have hgens_T : ∀ k : Fin 4, gens k ∈ T := fun k ↦ by
    fin_cases k
    · exact T.add_mem hU_T (hT_adj U hU_T)
    · exact T.smul_mem _ (T.sub_mem hU_T (hT_adj U hU_T))
    · exact T.add_mem hV_T (hT_adj V hV_T)
    · exact T.smul_mem _ (T.sub_mem hV_T (hT_adj V hV_T))
  have hgens_h : ∀ k : Fin 4, (gens k)ᴴ = gens k := fun k ↦ by
    fin_cases k
    · change (U + Uᴴ)ᴴ = U + Uᴴ; simp [add_comm]
    · change (Complex.I • (U - Uᴴ))ᴴ = Complex.I • (U - Uᴴ)
      simp only [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose,
        Complex.star_def, Complex.conj_I, neg_smul, smul_sub]; abel
    · change (V + Vᴴ)ᴴ = V + Vᴴ; simp [add_comm]
    · change (Complex.I • (V - Vᴴ))ᴴ = Complex.I • (V - Vᴴ)
      simp only [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose,
        Complex.star_def, Complex.conj_I, neg_smul, smul_sub]; abel
  have hU_gens : U = (1 / 2 : ℂ) • gens 0 - (Complex.I / 2) • gens 1 := by
    ext i j
    simp only [gens, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination ((U i j - Uᴴ i j) / 2) * Complex.I_mul_I
  have hV_gens : V = (1 / 2 : ℂ) • gens 2 - (Complex.I / 2) • gens 3 := by
    ext i j
    simp only [gens, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination ((V i j - Vᴴ i j) / 2) * Complex.I_mul_I
  have hgen_dim (S : Submodule ℂ Mat4) (h1 : (1 : Mat4) ∈ S)
      (hgen : ∀ k, gens k ∈ S) : 3 ≤ Module.finrank ℂ S := by
    have hle : Submodule.span ℂ (Set.range ![(1 : Mat4), U, V]) ≤ S := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k
      · exact h1
      · rw [hU_gens]; exact S.sub_mem (S.smul_mem _ (hgen 0)) (S.smul_mem _ (hgen 1))
      · rw [hV_gens]; exact S.sub_mem (S.smul_mem _ (hgen 2)) (S.smul_mem _ (hgen 3))
    have h3 : Module.finrank ℂ (Submodule.span ℂ (Set.range ![(1 : Mat4), U, V])) = 3 := by
      rw [finrank_span_eq_card hli_IUV, Fintype.card_fin]
    exact h3.symm.trans_le (Submodule.finrank_mono hle)
  obtain ⟨k₁, hk₁⟩ : ∃ k, gens k ∉ Submodule.span ℂ ({(1 : Mat4)} : Set Mat4) := by
    by_contra hall; push Not at hall
    have hge := hgen_dim _ (Submodule.subset_span rfl) hall
    rw [finrank_span_singleton one_ne_zero] at hge
    omega
  let H₁ : Mat4 := gens k₁
  have hex_H₂ : ∃ k₂ : Fin 4, gens k₂ ∉ Submodule.span ℂ ({(1 : Mat4), H₁} : Set Mat4) := by
    by_contra hall; push Not at hall
    have hge := hgen_dim _ (Submodule.subset_span (Or.inl rfl)) hall
    have hcard := finrank_span_le_card (R := ℂ) ({(1 : Mat4), H₁} : Set Mat4)
    have hle : ({(1 : Mat4), H₁} : Set Mat4).toFinset.card ≤ 2 := by
      simpa using Finset.card_insert_le (1 : Mat4) {H₁}
    omega
  obtain ⟨k₂, hk₂⟩ := hex_H₂
  let H₂ : Mat4 := gens k₂
  have hH₁_T : H₁ ∈ T := hgens_T k₁; have hH₂_T : H₂ ∈ T := hgens_T k₂
  have hH₁_h : H₁ᴴ = H₁ := hgens_h k₁; have hH₂_h : H₂ᴴ = H₂ := hgens_h k₂
  have hli_IH : LinearIndependent ℂ ![(1 : Mat4), H₁, H₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    have h0 : c 0 • (1 : Mat4) + c 1 • H₁ + c 2 • H₂ = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hc
    have hc2 : c 2 = 0 := by
      by_contra h2
      have hH₂eq : H₂ = (-(c 0 / c 2)) • (1 : Mat4) + (-(c 1 / c 2)) • H₁ := by
        ext a b; have hab := congrFun (congrFun h0 a) b
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hab ⊢
        field_simp [h2]; linear_combination hab
      change H₂ ∉ _ at hk₂; rw [hH₂eq] at hk₂
      exact hk₂ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))))
    rw [hc2, zero_smul, add_zero] at h0
    have hc1 : c 1 = 0 := by
      by_contra h1
      have hH₁eq : H₁ = (-(c 0 / c 1)) • (1 : Mat4) := by
        ext a b; have hab := congrFun (congrFun h0 a) b
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hab ⊢
        field_simp [h1]; linear_combination hab
      change H₁ ∉ _ at hk₁; rw [hH₁eq] at hk₁
      exact hk₁ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    rw [hc1, zero_smul, add_zero] at h0
    have hc0 : c 0 = 0 := by simpa using congrFun (congrFun h0 0) 0
    fin_cases j <;> assumption
  have hT_spanH : Submodule.span ℂ (Set.range ![(1 : Mat4), H₁, H₂]) = T := by
    have hle : Submodule.span ℂ (Set.range ![(1 : Mat4), H₁, H₂]) ≤ T := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k; exacts [hI_T, hH₁_T, hH₂_T]
    have h3 : Module.finrank ℂ (Submodule.span ℂ (Set.range ![(1 : Mat4), H₁, H₂])) = 3 := by
      rw [finrank_span_eq_card hli_IH, Fintype.card_fin]
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  exact ⟨H₁, H₂, hH₁_T, hH₂_T, hH₁_h, hH₂_h, hli_IH, hT_spanH⟩

private theorem linearIndependent_one_triangular (H₁ H₂ : Mat4) (r₁ s r₂ : ℝ)
    (h₁ : r₁ ≠ 0) (h₂ : r₂ ≠ 0)
    (hli_IH : LinearIndependent ℂ ![(1 : Mat4), H₁, H₂]) :
    LinearIndependent ℂ ![(1 : Mat4), (r₁ : ℂ) • H₁ + (s : ℂ) • H₂, (r₂ : ℂ) • H₂] := by
  rw [Fintype.linearIndependent_iff]; intro d hd j
  have h0 : d 0 • (1 : Mat4) + (d 1 * (r₁ : ℂ)) • H₁ +
      (d 1 * (s : ℂ) + d 2 * (r₂ : ℂ)) • H₂ = 0 := by
    have h1 : d 0 • (1 : Mat4) + d 1 • ((r₁ : ℂ) • H₁ + (s : ℂ) • H₂) +
        d 2 • ((r₂ : ℂ) • H₂) = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hd
    rw [← h1]; module
  have hcoef := Fintype.linearIndependent_iff.mp hli_IH
    ![d 0, d 1 * (r₁ : ℂ), d 1 * (s : ℂ) + d 2 * (r₂ : ℂ)]
    (by simpa [Fin.sum_univ_three, add_assoc] using h0)
  have hd0 : d 0 = 0 := hcoef 0
  have hd1 : d 1 = 0 := (mul_eq_zero.mp (hcoef 1)).resolve_right
    (Complex.ofReal_ne_zero.mpr h₁)
  have hd2 : d 2 = 0 := by
    have h2 : d 1 * (s : ℂ) + d 2 * (r₂ : ℂ) = 0 := hcoef 2
    rw [hd1, zero_mul, zero_add] at h2
    exact (mul_eq_zero.mp h2).resolve_right (Complex.ofReal_ne_zero.mpr h₂)
  fin_cases j <;> assumption

private theorem not_hermitian_gram_pencil
    {T : Submodule ℂ Mat4} {U V H₁ H₂ : Mat4} {u₀ v₀ α₁ α₂ β₁ β₂ : ℂ}
    (hU_eq : U = u₀ • (1 : Mat4) + α₁ • H₁ + α₂ • H₂)
    (hV_eq : V = v₀ • (1 : Mat4) + β₁ • H₁ + β₂ • H₂)
    (hno_common : ∀ v : Fin 4 → ℂ, v ≠ 0 → ∀ μ ν : ℂ,
      ¬ (U *ᵥ v = μ • v ∧ V *ᵥ v = ν • v))
    (hI_T : (1 : Mat4) ∈ T) (hH₁_T : H₁ ∈ T) (hH₂_T : H₂ ∈ T)
    (hH₁_h : H₁ᴴ = H₁) (hH₂_h : H₂ᴴ = H₂)
    (hli_IH : LinearIndependent ℂ ![(1 : Mat4), H₁, H₂])
    (hT_eq3 : Module.finrank ℂ T = 3)
    (hTno2 : ∀ X ∈ T, X ≠ 0 → 3 ≤ X.rank)
    (hdet_ne : α₁ * β₂ - α₂ * β₁ ≠ 0)
    (hG22'_T : let U' := α₁ • H₁ + α₂ • H₂
      let V' := β₁ • H₁ + β₂ • H₂
      U'ᴴ * U' + V'ᴴ * V' ∈ T) : False := by
  let U' : Mat4 := α₁ • H₁ + α₂ • H₂
  let V' : Mat4 := β₁ • H₁ + β₂ • H₂
  -- 2x2 Cholesky congruence on Re(G) > 0
  let g₁₁ : ℝ := ‖α₁‖ ^ 2 + ‖β₁‖ ^ 2; let g₂₂ : ℝ := ‖α₂‖ ^ 2 + ‖β₂‖ ^ 2
  let g₁₂ : ℂ := star α₁ * α₂ + star β₁ * β₂
  let a : ℝ := g₁₂.re; let b : ℝ := g₁₂.im
  have hg₁₁_pos : 0 < g₁₁ := by
    have hne : α₁ ≠ 0 ∨ β₁ ≠ 0 := by
      by_contra h0; push Not at h0; exact hdet_ne (by simp [h0.1, h0.2])
    rcases hne with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr h)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr h))
  have hlagrange : g₁₁ * g₂₂ - (a ^ 2 + b ^ 2) = ‖α₁ * β₂ - α₂ * β₁‖ ^ 2 := by
    have hns : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have ha : a = α₁.re * α₂.re + α₁.im * α₂.im + β₁.re * β₂.re + β₁.im * β₂.im := by
      simp [a, g₁₂, Complex.mul_re]; ring
    have hb : b = α₁.re * α₂.im - α₁.im * α₂.re + β₁.re * β₂.im - β₁.im * β₂.re := by
      simp [b, g₁₂, Complex.mul_im]; ring
    simp only [g₁₁, g₂₂, hns, ha, hb, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im]; ring
  have hdetRe_pos : 0 < g₁₁ * g₂₂ - a ^ 2 := by
    have hpos : 0 < ‖α₁ * β₂ - α₂ * β₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdet_ne)
    nlinarith [hlagrange, sq_nonneg b]
  let r₁ : ℝ := Real.sqrt g₁₁
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr hg₁₁_pos
  have hr₁_sq : r₁ ^ 2 = g₁₁ := Real.sq_sqrt hg₁₁_pos.le
  let s : ℝ := a / r₁
  have hg₂₂_sub_pos : 0 < g₂₂ - s ^ 2 := by
    have hEq : g₂₂ - s ^ 2 = (g₁₁ * g₂₂ - a ^ 2) / g₁₁ := by
      simp only [s]; rw [div_pow, hr₁_sq]; field_simp [hg₁₁_pos.ne']
    rw [hEq]; exact div_pos hdetRe_pos hg₁₁_pos
  let r₂ : ℝ := Real.sqrt (g₂₂ - s ^ 2)
  have hr₂_pos : 0 < r₂ := Real.sqrt_pos.mpr hg₂₂_sub_pos
  have hr₂_sq : r₂ ^ 2 = g₂₂ - s ^ 2 := Real.sq_sqrt hg₂₂_sub_pos.le
  let Ht₁ : Mat4 := (r₁ : ℂ) • H₁ + (s : ℂ) • H₂
  let Ht₂ : Mat4 := (r₂ : ℂ) • H₂
  let c : ℝ := b / (r₁ * r₂)
  have hHt₁_h : Ht₁ᴴ = Ht₁ := by
    simp [Ht₁, conjTranspose_add, conjTranspose_smul, hH₁_h, hH₂_h]
  have hHt₂_h : Ht₂ᴴ = Ht₂ := by simp [Ht₂, conjTranspose_smul, hH₂_h]
  have hHt₁_T : Ht₁ ∈ T := T.add_mem (T.smul_mem _ hH₁_T) (T.smul_mem _ hH₂_T)
  have hHt₂_T : Ht₂ ∈ T := T.smul_mem _ hH₂_T
  have hG22_cholesky : U'ᴴ * U' + V'ᴴ * V' =
      Ht₁ * Ht₁ + Ht₂ * Ht₂ + (c : ℂ) • (Complex.I • (Ht₁ * Ht₂ - Ht₂ * Ht₁)) := by
    have hnormC : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hg12_eq : g₁₂ = (a : ℂ) + (b : ℂ) * Complex.I := by simp [a, b, Complex.re_add_im]
    have hsg12_eq : star g₁₂ = (a : ℂ) - (b : ℂ) * Complex.I := by
      rw [Complex.star_def, hg12_eq]; simp [sub_eq_add_neg]
    have hr1s : r₁ * s = a := by simp only [s]; field_simp [hr₁_pos.ne']
    have hs2r2 : s ^ 2 + r₂ ^ 2 = g₂₂ := by linarith [hr₂_sq]
    have hcr1r2 : c * (r₁ * r₂) = b := by simp only [c]; field_simp [hr₁_pos.ne', hr₂_pos.ne']
    have hL : U'ᴴ * U' + V'ᴴ * V' = (g₁₁ : ℂ) • (H₁ * H₁) + (g₂₂ : ℂ) • (H₂ * H₂) +
        g₁₂ • (H₁ * H₂) + star g₁₂ • (H₂ * H₁) := by
      simp only [U', V', conjTranspose_add, conjTranspose_smul, hH₁_h, hH₂_h, Matrix.add_mul,
        Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, g₁₁, g₂₂, g₁₂,
        Complex.ofReal_add, ← hnormC, star_add, star_mul', star_star]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hR : Ht₁ * Ht₁ + Ht₂ * Ht₂ + (c : ℂ) • (Complex.I • (Ht₁ * Ht₂ - Ht₂ * Ht₁)) =
        ((r₁ ^ 2 : ℝ) : ℂ) • (H₁ * H₁) + ((s ^ 2 + r₂ ^ 2 : ℝ) : ℂ) • (H₂ * H₂) +
        ((r₁ * s : ℝ) : ℂ) • (H₁ * H₂ + H₂ * H₁) +
        ((c * (r₁ * r₂) : ℝ) : ℂ) • (Complex.I • (H₁ * H₂ - H₂ * H₁)) := by
      simp only [Ht₁, Ht₂, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hL, hR, hr₁_sq, hs2r2, hr1s, hcr1r2, hsg12_eq, hg12_eq]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hli_IHt : LinearIndependent ℂ ![(1 : Mat4), Ht₁, Ht₂] :=
    linearIndependent_one_triangular H₁ H₂ r₁ s r₂ hr₁_pos.ne' hr₂_pos.ne' hli_IH
  have hT_spanHt : Submodule.span ℂ (Set.range ![(1 : Mat4), Ht₁, Ht₂]) = T := by
    have hle : Submodule.span ℂ (Set.range ![(1 : Mat4), Ht₁, Ht₂]) ≤ T := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k; exacts [hI_T, hHt₁_T, hHt₂_T]
    have h3 : Module.finrank ℂ (Submodule.span ℂ (Set.range ![(1 : Mat4), Ht₁, Ht₂])) = 3 := by
      rw [finrank_span_eq_card hli_IHt, Fintype.card_fin]
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hG22_h : (U'ᴴ * U' + V'ᴴ * V')ᴴ = U'ᴴ * U' + V'ᴴ * V' := by
    simp [conjTranspose_add, conjTranspose_mul]
  obtain ⟨r₀, p₁, p₂, hG22_lin⟩ : ∃ r₀ p₁ p₂ : ℝ,
      U'ᴴ * U' + V'ᴴ * V' = (r₀ : ℂ) • (1 : Mat4) + (p₁ : ℂ) • Ht₁ + (p₂ : ℂ) • Ht₂ := by
    have hmem : U'ᴴ * U' + V'ᴴ * V' ∈ Submodule.span ℂ (Set.range ![(1 : Mat4), Ht₁, Ht₂]) :=
      hT_spanHt.symm ▸ hG22'_T
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨d, hd⟩ := hmem
    have hEq : U'ᴴ * U' + V'ᴴ * V' = d 0 • (1 : Mat4) + d 1 • Ht₁ + d 2 • Ht₂ := by
      rw [← hd, Fin.sum_univ_three]; simp [add_assoc]
    have hstar : star (d 0) • (1 : Mat4) + star (d 1) • Ht₁ + star (d 2) • Ht₂ =
        d 0 • (1 : Mat4) + d 1 • Ht₁ + d 2 • Ht₂ := by
      calc star (d 0) • (1 : Mat4) + star (d 1) • Ht₁ + star (d 2) • Ht₂
          = (d 0 • (1 : Mat4) + d 1 • Ht₁ + d 2 • Ht₂)ᴴ := by
            simp [conjTranspose_add, conjTranspose_smul, hHt₁_h, hHt₂_h]
        _ = U'ᴴ * U' + V'ᴴ * V' := by rw [← hEq, hG22_h]
        _ = d 0 • (1 : Mat4) + d 1 • Ht₁ + d 2 • Ht₂ := hEq
    have hdiff : (star (d 0) - d 0) • (1 : Mat4) + (star (d 1) - d 1) • Ht₁ +
        (star (d 2) - d 2) • Ht₂ = 0 := by
      have := sub_eq_zero.mpr hstar; rw [← this]; module
    have hc := Fintype.linearIndependent_iff.mp hli_IHt
      ![star (d 0) - d 0, star (d 1) - d 1, star (d 2) - d 2]
      (by simpa [Fin.sum_univ_three, add_assoc] using hdiff)
    have hreal : ∀ z : ℂ, star z - z = 0 → ((z.re : ℝ) : ℂ) = z := fun z hz ↦ by
      have h1 : (starRingEnd ℂ) z = z := sub_eq_zero.mp hz
      exact Complex.ext (by simp) (by
        have h2 := congrArg Complex.im h1; rw [Complex.conj_im] at h2; simp; linarith)
    refine ⟨(d 0).re, (d 1).re, (d 2).re, ?_⟩
    rw [hreal _ (hc 0), hreal _ (hc 1), hreal _ (hc 2), hEq]
  let K₁ : Mat4 := Ht₁ - ((p₁ / 2 : ℝ) : ℂ) • (1 : Mat4)
  let K₂ : Mat4 := Ht₂ - ((p₂ / 2 : ℝ) : ℂ) • (1 : Mat4)
  let R : ℝ := r₀ + (p₁ / 2) ^ 2 + (p₂ / 2) ^ 2
  have hK₁_h : K₁ᴴ = K₁ := by simp [K₁, conjTranspose_sub, conjTranspose_smul, hHt₁_h]
  have hK₂_h : K₂ᴴ = K₂ := by simp [K₂, conjTranspose_sub, conjTranspose_smul, hHt₂_h]
  have hK₁_T : K₁ ∈ T := T.sub_mem hHt₁_T (T.smul_mem _ hI_T)
  have hK₂_T : K₂ ∈ T := T.sub_mem hHt₂_T (T.smul_mem _ hI_T)
  have hli_IK : LinearIndependent ℂ ![(1 : Mat4), K₁, K₂] := by
    rw [Fintype.linearIndependent_iff]; intro d hd j
    have h0 : (d 0 - d 1 * ((p₁ / 2 : ℝ) : ℂ) - d 2 * ((p₂ / 2 : ℝ) : ℂ)) • (1 : Mat4) +
        d 1 • Ht₁ + d 2 • Ht₂ = 0 := by
      have h1 : d 0 • (1 : Mat4) + d 1 • K₁ + d 2 • K₂ = 0 := by
        simpa [Fin.sum_univ_three, add_assoc] using hd
      rw [← h1]; simp only [K₁, K₂]; module
    have hcoef := Fintype.linearIndependent_iff.mp hli_IHt
      ![d 0 - d 1 * ((p₁ / 2 : ℝ) : ℂ) - d 2 * ((p₂ / 2 : ℝ) : ℂ), d 1, d 2]
      (by simpa [Fin.sum_univ_three, add_assoc] using h0)
    have hd1 : d 1 = 0 := hcoef 1; have hd2 : d 2 = 0 := hcoef 2
    have hd0 : d 0 = 0 := by have h := hcoef 0; rw [hd1, hd2] at h; simpa using h
    fin_cases j <;> assumption
  have hno_common_K : ∀ v : Fin 4 → ℂ, v ≠ 0 → ∀ μ₁ μ₂ : ℂ,
      ¬ (K₁ *ᵥ v = μ₁ • v ∧ K₂ *ᵥ v = μ₂ • v) := by
    rintro v hvne μ₁ μ₂ ⟨h1, h2⟩
    have hHt₁v : Ht₁ *ᵥ v = (μ₁ + ((p₁ / 2 : ℝ) : ℂ)) • v := by
      have : Ht₁ = K₁ + ((p₁ / 2 : ℝ) : ℂ) • (1 : Mat4) := by simp [K₁]
      rw [this, add_mulVec, h1, smul_mulVec, one_mulVec, add_smul]
    have hHt₂v : Ht₂ *ᵥ v = (μ₂ + ((p₂ / 2 : ℝ) : ℂ)) • v := by
      have : Ht₂ = K₂ + ((p₂ / 2 : ℝ) : ℂ) • (1 : Mat4) := by simp [K₂]
      rw [this, add_mulVec, h2, smul_mulVec, one_mulVec, add_smul]
    let lam₂ : ℂ := (r₂ : ℂ)⁻¹ * (μ₂ + ((p₂ / 2 : ℝ) : ℂ))
    let lam₁ : ℂ := (r₁ : ℂ)⁻¹ * ((μ₁ + ((p₁ / 2 : ℝ) : ℂ)) - (s : ℂ) * lam₂)
    have hH₂v : H₂ *ᵥ v = lam₂ • v := by
      have hH₂eq : H₂ = (r₂ : ℂ)⁻¹ • Ht₂ := by
        simp only [Ht₂, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hr₂_pos.ne')]
      rw [hH₂eq, smul_mulVec, hHt₂v, smul_smul]
    have hH₁v : H₁ *ᵥ v = lam₁ • v := by
      have hH₁eq : H₁ = (r₁ : ℂ)⁻¹ • (Ht₁ - (s : ℂ) • H₂) := by
        simp only [Ht₁, add_sub_cancel_right,
          inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hr₁_pos.ne')]
      rw [hH₁eq, smul_mulVec, sub_mulVec, hHt₁v, smul_mulVec, hH₂v, smul_smul, ← sub_smul,
        smul_smul]
    have hUv : U *ᵥ v = (u₀ + α₁ * lam₁ + α₂ * lam₂) • v := by
      rw [hU_eq]
      simp only [add_mulVec, smul_mulVec, one_mulVec, hH₁v, hH₂v, smul_smul, ← add_smul]
    have hVv : V *ᵥ v = (v₀ + β₁ * lam₁ + β₂ * lam₂) • v := by
      rw [hV_eq]
      simp only [add_mulVec, smul_mulVec, one_mulVec, hH₁v, hH₂v, smul_smul, ← add_smul]
    exact hno_common v hvne _ _ ⟨hUv, hVv⟩
  have hK_master : K₁ * K₁ + K₂ * K₂ + (c : ℂ) • (Complex.I • (K₁ * K₂ - K₂ * K₁)) =
      (R : ℂ) • (1 : Mat4) := by
    have hcomm : K₁ * K₂ - K₂ * K₁ = Ht₁ * Ht₂ - Ht₂ * Ht₁ := by
      simp only [K₁, K₂, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have shift_sq (H : Mat4) (p : ℝ) :
        (H - ((p / 2 : ℝ) : ℂ) • 1) * (H - ((p / 2 : ℝ) : ℂ) • 1) =
          H * H - (p : ℂ) • H + (((p / 2) ^ 2 : ℝ) : ℂ) • (1 : Mat4) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    have hcomb := hG22_cholesky.symm.trans hG22_lin
    rw [hcomm, shift_sq Ht₁ p₁, shift_sq Ht₂ p₂]
    ext i j
    have hij := congrFun (congrFun hcomb i) j
    simp only [R, Complex.ofReal_add, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul] at hij ⊢
    linear_combination hij
  exact not_sum_sq_add_comm_eq_scalar hK₁_h hK₂_h hli_IK hno_common_K
    (fun x y z hne ↦ hTno2 _ (T.add_mem (T.add_mem (T.smul_mem _ hI_T) (T.smul_mem _ hK₁_T))
      (T.smul_mem _ hK₂_T)) hne) hK_master

/-- **Closure of the scalar \(\dim_{\mathbb{C}} K = 3, \dim_{\mathbb{C}} T \le 3\) branch at
\((8, 4)\).** No constant-rank-\(4\) subspace \(K \subseteq M_{8 \times 4}(\mathbb{C})\) containing
linearly independent \([I_4; 0], [0; I_4], [U; V]\) can have a Gram span \(T\) of dimension at
most \(3\) avoiding ranks \(1\) and \(2\). -/
theorem not_scalar_dim_three_gramSpan_le_three_of_eq_eight_four {Ksub : Submodule ℂ Mat84}
    {U V : Mat4} (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 4)
    (hA₀ : stackMat4 1 0 ∈ Ksub) (hA₁ : stackMat4 0 1 ∈ Ksub) (hA₂ : stackMat4 U V ∈ Ksub)
    (hli : LinearIndependent ℂ ![stackMat4 1 0, stackMat4 0 1, stackMat4 U V])
    (hT3 : Module.finrank ℂ
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}) ≤ 3)
    (hTno2 : ∀ X ∈ Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B},
      X ≠ 0 → 3 ≤ X.rank) : False := by
  set T : Submodule ℂ Mat4 :=
    Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}
  have hT_adj : ∀ X ∈ T, Xᴴ ∈ T := fun X hX ↦ by
    induction hX using Submodule.span_induction with
    | mem _ hx =>
        obtain ⟨A, hA, B, hB, rfl⟩ := hx
        exact Submodule.subset_span ⟨B, hB, A, hA, by simp [conjTranspose_mul]⟩
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [conjTranspose_add]; exact T.add_mem h1 h2
    | smul _ _ _ h1 => rw [conjTranspose_smul]; exact T.smul_mem _ h1
  have hgram : ∀ U₁ V₁ U₂ V₂ : Mat4, stackMat4 U₁ V₁ ∈ Ksub →
      stackMat4 U₂ V₂ ∈ Ksub → U₁ᴴ * U₂ + V₁ᴴ * V₂ ∈ T := fun U₁ V₁ U₂ V₂ h1 h2 ↦
    Submodule.subset_span ⟨stackMat4 U₁ V₁, h1, stackMat4 U₂ V₂, h2,
      (stackMat4_conjTranspose_mul U₁ V₁ U₂ V₂).symm⟩
  have hI_T : (1 : Mat4) ∈ T := by simpa using hgram 1 0 1 0 hA₀ hA₀
  have hU_T : U ∈ T := by simpa using hgram 1 0 U V hA₀ hA₂
  have hV_T : V ∈ T := by simpa using hgram 0 1 U V hA₁ hA₂
  have hno_common : ∀ v : Fin 4 → ℂ, v ≠ 0 → ∀ μ ν : ℂ,
      ¬ (U *ᵥ v = μ • v ∧ V *ᵥ v = ν • v) := by
    rintro v hvne μ ν ⟨hUv, hVv⟩
    let C : Mat84 := stackMat4 U V - μ • stackMat4 1 0 - ν • stackMat4 0 1
    have hCK : C ∈ Ksub := Ksub.sub_mem (Ksub.sub_mem hA₂ (Ksub.smul_mem μ hA₀))
      (Ksub.smul_mem ν hA₁)
    have hCne : C ≠ 0 := fun h0 ↦ one_ne_zero <| Fintype.linearIndependent_iff.mp hli ![-μ, -ν, 1]
      (by simpa [Fin.sum_univ_three, C, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
          using h0) 2
    have hCeq : C = stackMat4 (U - μ • 1) (V - ν • 1) := by
      ext i j; by_cases hi : i.val < 4 <;> simp [C, stackMat4, hi]
    have hCv : C *ᵥ v = 0 := by
      rw [hCeq, stackMat4_mulVec_eq_zero_iff]
      exact ⟨by rw [sub_mulVec, hUv, smul_mulVec, one_mulVec, sub_self],
        by rw [sub_mulVec, hVv, smul_mulVec, one_mulVec, sub_self]⟩
    have hC4 : C.rank = 4 := hrank C hCK hCne
    have hrn := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    rw [Matrix.finrank_range_mulVecLin] at hrn
    have hker0 : LinearMap.ker C.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    exact hvne ((Submodule.mem_bot ℂ).mp (hker0 ▸ (show v ∈ LinearMap.ker C.mulVecLin from hCv)))
  have hli_IUV : LinearIndependent ℂ ![(1 : Mat4), U, V] := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    have h0 : c 0 • (1 : Mat4) + c 1 • U + c 2 • V = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hc
    by_cases h1 : c 1 ≠ 0
    · obtain ⟨ν, hν⟩ := Module.End.exists_eigenvalue V.mulVecLin
      obtain ⟨v, hv⟩ := hν.exists_hasEigenvector
      have hVv : V *ᵥ v = ν • v := hv.apply_eq_smul
      have hUeq : U = (-(c 0 / c 1)) • (1 : Mat4) + (-(c 2 / c 1)) • V := by
        ext a b; have hab := congrFun (congrFun h0 a) b
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hab ⊢
        field_simp [h1]; linear_combination hab
      have hUv : U *ᵥ v = (-(c 0 / c 1) + -(c 2 / c 1) * ν) • v := by
        rw [hUeq, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, hVv, smul_smul, add_smul]
      exact absurd ⟨hUv, hVv⟩ (hno_common v hv.2 _ _)
    · push Not at h1
      by_cases h2 : c 2 ≠ 0
      · obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue U.mulVecLin
        obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
        have hUv : U *ᵥ v = μ • v := hv.apply_eq_smul
        have hVeq : V = (-(c 0 / c 2)) • (1 : Mat4) := by
          ext a b; have hab := congrFun (congrFun h0 a) b
          simp only [h1, zero_smul, add_zero, Matrix.add_apply, Matrix.smul_apply,
            Matrix.zero_apply, smul_eq_mul] at hab ⊢
          field_simp [h2]; linear_combination hab
        have hVv : V *ᵥ v = (-(c 0 / c 2)) • v := by rw [hVeq, smul_mulVec, one_mulVec]
        exact absurd ⟨hUv, hVv⟩ (hno_common v hv.2 _ _)
      · push Not at h2
        rw [h1, h2, zero_smul, zero_smul, add_zero, add_zero] at h0
        have hc0 : c 0 = 0 := by simpa using congrFun (congrFun h0 0) 0
        fin_cases j <;> assumption
  have hT_eq3 : Module.finrank ℂ T = 3 := by
    have hle : Submodule.span ℂ (Set.range ![(1 : Mat4), U, V]) ≤ T := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k; exacts [hI_T, hU_T, hV_T]
    have h3 : Module.finrank ℂ (Submodule.span ℂ (Set.range ![(1 : Mat4), U, V])) = 3 := by
      rw [finrank_span_eq_card hli_IUV, Fintype.card_fin]
    have hge := h3.symm.trans_le (Submodule.finrank_mono hle)
    omega
  obtain ⟨H₁, H₂, hH₁_T, hH₂_T, hH₁_h, hH₂_h, hli_IH, hT_spanH⟩ :=
    exists_hermitian_basis_of_scalar_gram_span hT_adj hI_T hU_T hV_T hli_IUV hT_eq3
  have hT_expand : ∀ X ∈ T, ∃ a₀ a₁ a₂ : ℂ, X = a₀ • (1 : Mat4) + a₁ • H₁ + a₂ • H₂ := by
    intro X hX
    have hX' : X ∈ Submodule.span ℂ (Set.range ![(1 : Mat4), H₁, H₂]) := hT_spanH.symm ▸ hX
    rw [Submodule.mem_span_range_iff_exists_fun] at hX'
    obtain ⟨c, hc⟩ := hX'
    exact ⟨c 0, c 1, c 2, by rw [← hc, Fin.sum_univ_three]; simp [add_assoc]⟩
  obtain ⟨u₀, α₁, α₂, hU_eq⟩ := hT_expand U hU_T
  obtain ⟨v₀, β₁, β₂, hV_eq⟩ := hT_expand V hV_T
  let U' : Mat4 := α₁ • H₁ + α₂ • H₂
  let V' : Mat4 := β₁ • H₁ + β₂ • H₂
  have hA₂' : stackMat4 U' V' ∈ Ksub := by
    have hEq : stackMat4 U' V' = stackMat4 U V - u₀ • stackMat4 1 0 - v₀ • stackMat4 0 1 := by
      ext i j; by_cases hi : i.val < 4
      · simp only [stackMat4, of_apply, hi, ↓reduceDIte, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.zero_apply, smul_eq_mul, mul_zero, sub_zero, U', hU_eq, Matrix.add_apply]; ring
      · simp only [stackMat4, of_apply, hi, ↓reduceDIte, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.zero_apply, smul_eq_mul, mul_zero, sub_zero, V', hV_eq, Matrix.add_apply]; ring
    rw [hEq]
    exact Ksub.sub_mem (Ksub.sub_mem hA₂ (Ksub.smul_mem u₀ hA₀)) (Ksub.smul_mem v₀ hA₁)
  have hG22'_T : U'ᴴ * U' + V'ᴴ * V' ∈ T := hgram U' V' U' V' hA₂' hA₂'
  have hdet_ne : α₁ * β₂ - α₂ * β₁ ≠ 0 := by
    intro hdet0
    have hdep : ∃ c₁ c₂ : ℂ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ c₁ • U' + c₂ • V' = 0 := by
      by_cases hα : α₁ ≠ 0 ∨ α₂ ≠ 0
      · by_cases hα₁ : α₁ ≠ 0
        · refine ⟨β₁, -α₁, Or.inr (neg_ne_zero.mpr hα₁), ?_⟩
          simp only [U', V', smul_add, smul_smul]
          ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
          linear_combination H₂ i j * (-hdet0)
        · push Not at hα₁
          have hα₂ : α₂ ≠ 0 := hα.resolve_left (not_not.mpr hα₁)
          refine ⟨β₂, -α₂, Or.inr (neg_ne_zero.mpr hα₂), ?_⟩
          simp only [U', V', smul_add, smul_smul]
          ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
          linear_combination H₁ i j * hdet0
      · push Not at hα
        exact ⟨1, 0, Or.inl one_ne_zero, by simp [U', hα.1, hα.2]⟩
    obtain ⟨c₁, c₂, hc, hsum⟩ := hdep
    have h0 : (-(c₁ * u₀ + c₂ * v₀)) • (1 : Mat4) + c₁ • U + c₂ • V = 0 := by
      rw [hU_eq, hV_eq]
      have h1 : (-(c₁ * u₀ + c₂ * v₀)) • (1 : Mat4) +
          c₁ • (u₀ • (1 : Mat4) + α₁ • H₁ + α₂ • H₂) +
          c₂ • (v₀ • (1 : Mat4) + β₁ • H₁ + β₂ • H₂) = c₁ • U' + c₂ • V' := by
        simp only [U', V']; module
      rw [h1, hsum]
    have hcoef := Fintype.linearIndependent_iff.mp hli_IUV ![-(c₁ * u₀ + c₂ * v₀), c₁, c₂]
      (by simpa [Fin.sum_univ_three, add_assoc] using h0)
    rcases hc with h | h
    · exact h (hcoef 1)
    · exact h (hcoef 2)
  exact not_hermitian_gram_pencil hU_eq hV_eq hno_common hI_T hH₁_T hH₂_T hH₁_h hH₂_h hli_IH
    hT_eq3 hTno2 hdet_ne hG22'_T

end Kraus

end
