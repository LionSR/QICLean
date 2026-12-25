/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import QICLean.Init.EmptyIndex
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Off-diagonal parts in an eigenbasis

Hastings, *Solving gapped Hamiltonians locally*, arXiv:cond-mat/0508554v3, lines 476–491 and
1678–1693, chooses a basis of a ground space that diagonalizes the compression of one
approximate term. This file works on an arbitrary inner product space.

* `abs_sub_mul_norm_inner_le_norm_commutator`, `norm_inner_le_norm_commutator_div`: between
  eigenvectors of a self-adjoint `A` with eigenvalues `r ≠ s`, `|⟨v, B w⟩| ≤ ‖[A, B]‖ / |r - s|`.
* `offDiagonalPartFamily`, `norm_offDiagonalPartFamily_le`: the off-diagonal part of an operator
  in an orthonormal family, of norm at most `n - 1` times the largest matrix element.
* `norm_apply_sub_inner_smul_le_add_offDiagonalPartFamily`: eq. `low` up to the off-diagonal
  part.

Moved from TNLean (`e113e005`): `TNLean/Lattice/LowEnergyBasis.lean`,
`LowEnergyBasisSimpleSpectrum.lean`, and the off-diagonal section of
`LowEnergyCommutator.lean`. Changes: namespace `LowEnergyBasis`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace LowEnergyBasis

/-- Finite-dimensional complex inner product spaces are complete. This is a local instance where
it is needed: instance search cannot find the scalars of `FiniteDimensional.completeSpace`. -/
theorem completeSpace_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] : CompleteSpace E :=
  FiniteDimensional.completeSpace ℂ E

section Commutator

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- **Matrix elements between eigenvectors from a commutator.** If `A` is self-adjoint with
`A v = r v` and `A w = s w`, then `|r - s| ‖⟪v, B w⟫‖ ≤ ‖[A, B]‖ ‖v‖ ‖w‖` for every `B`, since
`⟪v, [A, B] w⟫ = (r - s) ⟪v, B w⟫`. Hastings, arXiv:cond-mat/0508554v3, lines 1678–1690. -/
theorem abs_sub_mul_norm_inner_le_norm_commutator {A : E →L[𝕜] E} (hA : IsSelfAdjoint A)
    (B : E →L[𝕜] E) {v w : E} {r s : ℝ} (hv : A v = (r : 𝕜) • v) (hw : A w = (s : 𝕜) • w) :
    |r - s| * ‖⟪v, B w⟫_𝕜‖ ≤ ‖A * B - B * A‖ * ‖v‖ * ‖w‖ := by
  have hkey : ⟪v, (A * B - B * A) w⟫_𝕜 = ((r - s : ℝ) : 𝕜) * ⟪v, B w⟫_𝕜 := by
    have hsymm : ⟪v, A (B w)⟫_𝕜 = ⟪A v, B w⟫_𝕜 := (hA.isSymmetric v (B w)).symm
    simp only [_root_.sub_apply, mul_apply_eq_comp, inner_sub_right,
      hsymm, hv, hw, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
    push_cast
    ring
  calc |r - s| * ‖⟪v, B w⟫_𝕜‖ = ‖⟪v, (A * B - B * A) w⟫_𝕜‖ := by
        rw [hkey, norm_mul, RCLike.norm_ofReal]
    _ ≤ ‖v‖ * ‖(A * B - B * A) w‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖A * B - B * A‖ * ‖w‖) := by gcongr; exact (A * B - B * A).le_opNorm w
    _ = _ := by ring

/-- **Off-diagonal elements in an eigenbasis.** If `A` is self-adjoint with `A v = r v`,
`A w = s w` and `r ≠ s`, then `‖⟪v, B w⟫‖ ≤ ‖[A, B]‖ ‖v‖ ‖w‖ / |r - s|` for every `B`. With
`A = P M_j P`, `B = P M_i P` and unit ground vectors `v`, `w`, this is Hastings' bound
`o(i) ≤ ‖[P M_i P, P M_j P]‖ / δλ_j` on the off-diagonal elements of `M_i` in a basis of the
ground space diagonalizing `M_j`, arXiv:cond-mat/0508554v3, lines 1678–1690. -/
theorem norm_inner_le_norm_commutator_div {A : E →L[𝕜] E} (hA : IsSelfAdjoint A)
    (B : E →L[𝕜] E) {v w : E} {r s : ℝ} (hv : A v = (r : 𝕜) • v) (hw : A w = (s : 𝕜) • w)
    (hrs : r ≠ s) :
    ‖⟪v, B w⟫_𝕜‖ ≤ ‖A * B - B * A‖ * ‖v‖ * ‖w‖ / |r - s| := by
  rw [le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hrs)), mul_comm]
  exact abs_sub_mul_norm_inner_le_norm_commutator hA B hv hw

end Commutator

section Family

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {n : ℕ} [NeZero n]

/-- The cyclic shift by `k` of the off-diagonal part of `B` in the family `v`:
`∑_a ⟨v_a, B v_{a+k}⟩ |v_a⟩⟨v_{a+k}|`. -/
noncomputable def shiftPart (v : Fin n → E) (B : E →L[𝕜] E) (k : Fin n) : E →L[𝕜] E :=
  ∑ a, ⟪v a, B (v (a + k))⟫_𝕜 • InnerProductSpace.rankOne 𝕜 (v a) (v (a + k))

omit [NeZero n] in
theorem shiftPart_apply (v : Fin n → E) (B : E →L[𝕜] E) (k : Fin n) (x : E) :
    shiftPart v B k x = ∑ a, (⟪v a, B (v (a + k))⟫_𝕜 * ⟪v (a + k), x⟫_𝕜) • v a := by
  simp [shiftPart, InnerProductSpace.rankOne_apply, smul_smul]

/-- **The norm of a cyclic shift.** For an orthonormal family `v`, if every element
`⟨v_a, B v_{a+k}⟩` has norm at most `m`, then the shift by `k` has norm at most `m`. -/
theorem norm_shiftPart_le {v : Fin n → E} (hv : Orthonormal 𝕜 v) (B : E →L[𝕜] E) (k : Fin n)
    {m : ℝ} (hm : 0 ≤ m) (hB : ∀ a, ‖⟪v a, B (v (a + k))⟫_𝕜‖ ≤ m) :
    ‖shiftPart v B k‖ ≤ m := by
  refine ContinuousLinearMap.opNorm_le_bound _ hm fun x => ?_
  set l : Fin n → 𝕜 := fun a => ⟪v a, B (v (a + k))⟫_𝕜 * ⟪v (a + k), x⟫_𝕜
  have hsq : ‖shiftPart v B k x‖ ^ 2 = ∑ a, ‖l a‖ ^ 2 := by
    rw [shiftPart_apply, ← inner_self_eq_norm_sq (𝕜 := 𝕜), hv.inner_sum l l Finset.univ]
    simp only [RCLike.conj_mul, map_sum]
    norm_cast
  have hle : ∑ a, ‖l a‖ ^ 2 ≤ m ^ 2 * ∑ a, ‖⟪v (a + k), x⟫_𝕜‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    simp only [l, norm_mul, mul_pow]
    gcongr
    exact hB a
  have hshift : ∑ a, ‖⟪v (a + k), x⟫_𝕜‖ ^ 2 = ∑ b, ‖⟪v b, x⟫_𝕜‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight k) _ _ fun _ => rfl
  have hbessel := hv.sum_inner_products_le (s := Finset.univ) (x := x)
  have h : ‖shiftPart v B k x‖ ^ 2 ≤ (m * ‖x‖) ^ 2 := by
    rw [hsq, mul_pow]
    calc ∑ a, ‖l a‖ ^ 2 ≤ m ^ 2 * ∑ b, ‖⟪v b, x⟫_𝕜‖ ^ 2 := hshift ▸ hle
      _ ≤ m ^ 2 * ‖x‖ ^ 2 := by gcongr
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

/-- The off-diagonal part of `B` in the family `v`, the sum of the cyclic shifts by `k ≠ 0`:
the operator with the same off-diagonal elements `⟨v_a, B v_b⟩`, `a ≠ b`, as `B` and zeros on the
diagonal. Hastings, arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 476–480. -/
noncomputable def offDiagonalPartFamily (v : Fin n → E) (B : E →L[𝕜] E) : E →L[𝕜] E :=
  ∑ k ∈ Finset.univ.erase 0, shiftPart v B k

/-- **The norm of the off-diagonal part.** For an orthonormal family `v : Fin n → E`, if every
off-diagonal element `⟨v_a, B v_b⟩`, `a ≠ b`, has norm at most `m`, then the off-diagonal part
of `B` has norm at most `(n - 1) m`. -/
theorem norm_offDiagonalPartFamily_le {v : Fin n → E} (hv : Orthonormal 𝕜 v) (B : E →L[𝕜] E)
    {m : ℝ} (hm : 0 ≤ m) (hB : ∀ a b, a ≠ b → ‖⟪v a, B (v b)⟫_𝕜‖ ≤ m) :
    ‖offDiagonalPartFamily v B‖ ≤ (n - 1 : ℕ) * m := by
  refine (norm_sum_le _ _).trans ?_
  have hcard : (Finset.univ.erase (0 : Fin n)).card = n - 1 := by simp
  calc ∑ k ∈ Finset.univ.erase 0, ‖shiftPart v B k‖
      ≤ ∑ _k ∈ Finset.univ.erase (0 : Fin n), m := by
        refine Finset.sum_le_sum fun k hk => norm_shiftPart_le hv B k hm fun a => hB _ _ ?_
        intro h
        exact (Finset.ne_of_mem_erase hk) (by simpa using h)
    _ = (n - 1 : ℕ) * m := by rw [Finset.sum_const, hcard, nsmul_eq_mul]

/-- The off-diagonal part applied to a basis vector: `o v_a = ∑_{b ≠ a} ⟨v_b, B v_a⟩ v_b`. -/
theorem offDiagonalPartFamily_apply_self {v : Fin n → E} (hv : Orthonormal 𝕜 v)
    (B : E →L[𝕜] E) (a : Fin n) :
    offDiagonalPartFamily v B (v a) = ∑ b ∈ Finset.univ.erase a, ⟪v b, B (v a)⟫_𝕜 • v b := by
  have hshift (k : Fin n) : shiftPart v B k (v a) = ⟪v (a - k), B (v a)⟫_𝕜 • v (a - k) := by
    rw [shiftPart_apply]
    have hterm (b : Fin n) : (⟪v b, B (v (b + k))⟫_𝕜 * ⟪v (b + k), v a⟫_𝕜) • v b =
        if b = a - k then ⟪v (a - k), B (v a)⟫_𝕜 • v (a - k) else 0 := by
      rw [orthonormal_iff_ite.mp hv]
      by_cases hb : b = a - k
      · subst hb
        simp
      · have : b + k ≠ a := fun h => hb (eq_sub_of_add_eq h)
        simp [this, hb]
    simp_rw [hterm]
    simp
  rw [offDiagonalPartFamily, sum_apply]
  simp_rw [hshift]
  refine Finset.sum_nbij' (fun k => a - k) (fun b => a - b) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
    intro h
    exact hk (by simpa using (sub_eq_self.mp h))
  · intro b hb
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb ⊢
    intro h
    exact hb (sub_eq_zero.mp h).symm
  · intro k _
    simp
  · intro b _
    simp
  · intro k _
    rfl

/-- **Eq. `low` up to `o` for every basis vector.** Let `P` be the orthogonal projection onto a
closed subspace `K` with orthonormal basis `v : Fin n → E`, so that every `u ∈ K` equals
`∑_b ⟨v_b, u⟩ v_b`. Then for every `M` and every `a`,
`‖M v_a - ⟨v_a, M v_a⟩ v_a‖ ≤ ‖(1 - P) M v_a‖ + ‖o‖`, where `o` is the off-diagonal part of
`P M P` in the basis. Hastings, arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 476–491; the
first term is the one bounded by eq. `facld`
(`norm_sub_starProjection_apply_le_of_gaussianFilteredTerm`). -/
theorem norm_apply_sub_inner_smul_le_add_offDiagonalPartFamily [CompleteSpace E]
    (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] {v : Fin n → E} (hv : Orthonormal 𝕜 v)
    (hvK : ∀ b, v b ∈ K) (hspan : ∀ u ∈ K, u = ∑ b, ⟪v b, u⟫_𝕜 • v b) (M : E →L[𝕜] E)
    (a : Fin n) :
    ‖M (v a) - ⟪v a, M (v a)⟫_𝕜 • v a‖ ≤
      ‖M (v a) - K.starProjection (M (v a))‖ +
        ‖offDiagonalPartFamily v (K.starProjection * M * K.starProjection)‖ := by
  set P := K.starProjection
  have hPv : P (v a) = v a := K.starProjection_eq_self_iff.mpr (hvK a)
  have hsym : ∀ x y, ⟪x, P y⟫_𝕜 = ⟪P x, y⟫_𝕜 := fun x y =>
    (K.starProjection_isSymmetric x y).symm
  have hsa (b : Fin n) : ⟪v b, P (M (v a))⟫_𝕜 = ⟪v b, M (v a)⟫_𝕜 := by
    have hPb : P (v b) = v b := K.starProjection_eq_self_iff.mpr (hvK b)
    rw [hsym, hPb]
  have hdecomp := hspan (P (M (v a))) (K.starProjection_apply_mem _)
  have hoff : offDiagonalPartFamily v (P * M * P) (v a) =
      P (M (v a)) - ⟪v a, M (v a)⟫_𝕜 • v a := by
    rw [offDiagonalPartFamily_apply_self hv]
    have hPMP (b : Fin n) : ⟪v b, (P * M * P) (v a)⟫_𝕜 = ⟪v b, P (M (v a))⟫_𝕜 := by
      simp [hPv]
    simp_rw [hPMP]
    conv_rhs => rw [hdecomp, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), hsa a]
    abel
  have hsplit : M (v a) - ⟪v a, M (v a)⟫_𝕜 • v a =
      (M (v a) - P (M (v a))) + offDiagonalPartFamily v (P * M * P) (v a) := by
    rw [hoff]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  simpa [hv.1 a] using (offDiagonalPartFamily v (P * M * P)).le_opNorm (v a)

end Family

end LowEnergyBasis

namespace LowEnergyBasis

open scoped InnerProductSpace

section Perturbation

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {n : ℕ} [NeZero n]

/-- Taking the off-diagonal part is linear in the operator. Hastings,
arXiv:cond-mat/0508554v3, `proj3new.tex`, definition of `o(i)` at lines 476–480. -/
theorem offDiagonalPartFamily_sub (v : Fin n → E) (A B : E →L[𝕜] E) :
    offDiagonalPartFamily v (A - B) = offDiagonalPartFamily v A - offDiagonalPartFamily v B := by
  simp only [offDiagonalPartFamily, shiftPart, sub_apply, inner_sub_right, sub_smul,
    Finset.sum_sub_distrib]

/-- The off-diagonal part has norm at most `n-1` times the original operator norm.
Hastings, arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 476–480 and 1678–1708. -/
theorem norm_offDiagonalPartFamily_le_mul_norm {v : Fin n → E} (hv : Orthonormal 𝕜 v)
    (A : E →L[𝕜] E) : ‖offDiagonalPartFamily v A‖ ≤ (n - 1 : ℕ) * ‖A‖ := by
  refine norm_offDiagonalPartFamily_le hv A (norm_nonneg _) fun a c _ => ?_
  refine (norm_inner_le_norm _ _).trans ?_
  simpa only [hv.1 a, hv.1 c, one_mul, mul_one] using A.le_opNorm (v c)

/-- Changing an operator by `ε` changes its off-diagonal norm by at most `(n-1)ε`.
This transfers the truncation error of Hastings, arXiv:cond-mat/0508554v3,
`proj3new.tex`, eq. `apb` (lines 300–320), to the quantity in eq. `oibu`. -/
theorem norm_offDiagonalPartFamily_le_add {v : Fin n → E} (hv : Orthonormal 𝕜 v)
    (A B : E →L[𝕜] E) :
    ‖offDiagonalPartFamily v A‖ ≤ ‖offDiagonalPartFamily v B‖ + (n - 1 : ℕ) * ‖A - B‖ := by
  have heq : offDiagonalPartFamily v A =
      offDiagonalPartFamily v B + offDiagonalPartFamily v (A - B) := by
    rw [offDiagonalPartFamily_sub]
    abel
  calc _ = ‖offDiagonalPartFamily v B + offDiagonalPartFamily v (A - B)‖ := congrArg norm heq
    _ ≤ ‖offDiagonalPartFamily v B‖ + ‖offDiagonalPartFamily v (A - B)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add le_rfl (norm_offDiagonalPartFamily_le_mul_norm hv (A - B))

end Perturbation

end LowEnergyBasis
