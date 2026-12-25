/-
Copyright (c) 2025 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Basic
public import QICLean.Channel.Schwarz.PositiveMapProperties
public import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp

/-!
# Schwarz inequality for normal operators

A positive map `T` with `T(1) ≤ 1` satisfies `T(Aᴴ) T(A) ≤ T(Aᴴ A)` for every normal `A` (Wolf
Proposition 5.1). In an eigenbasis of `A` this is a statement about finitely many positive
matrices whose sum is at most the identity.

## Main results

* `KadisonSchwarz.posSemidef_sum_normSq_smul_sub`: the Schwarz inequality for a finite family of
  positive matrices with sum at most `1`
* `KadisonSchwarz.schwarz_inequality_normal_operator`: Wolf Proposition 5.1

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Proposition 5.1][Wolf2012QChannels]
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder
open Matrix

namespace KadisonSchwarz

/-- **Schwarz inequality for a finite positive family.** If `Bᵢ ≥ 0` and `∑ᵢ Bᵢ ≤ 1`, then
`(∑ᵢ zᵢ Bᵢ)ᴴ (∑ᵢ zᵢ Bᵢ) ≤ ∑ᵢ |zᵢ|² Bᵢ`. With `S = ∑ᵢ zᵢ Bᵢ`, the difference is
`∑ᵢ (zᵢ - S)ᴴ Bᵢ (zᵢ - S) + Sᴴ (1 - ∑ᵢ Bᵢ) S`. -/
theorem posSemidef_sum_normSq_smul_sub {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {B : ι → Matrix n n ℂ} (hB : ∀ i, (B i).PosSemidef) (hsub : ∑ i, B i ≤ 1) (z : ι → ℂ) :
    (∑ i, (star (z i) * z i) • B i - (∑ i, z i • B i)ᴴ * ∑ i, z i • B i).PosSemidef := by
  set S := ∑ i, z i • B i with hS
  have hSstar : Sᴴ = ∑ i, star (z i) • B i := by
    simp only [hS, conjTranspose_sum, conjTranspose_smul, (hB _).isHermitian.eq]
  have h : ∑ i, (star (z i) * z i) • B i - Sᴴ * S =
      ∑ i, (z i • 1 - S)ᴴ * B i * (z i • 1 - S) + Sᴴ * (1 - ∑ i, B i) * S := by
    have h1 (i : ι) : (z i • 1 - S)ᴴ * B i * (z i • 1 - S) = (star (z i) * z i) • B i -
        (star (z i) • B i) * S - Sᴴ * (z i • B i) + Sᴴ * B i * S := by
      simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, sub_mul, mul_sub,
        smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← hSstar, ← hS]
    noncomm_ring
  rw [h]
  exact (posSemidef_sum _ fun i _ ↦ (hB i).conjTranspose_mul_mul_same _).add
    ((Matrix.le_iff.1 hsub).conjTranspose_mul_mul_same S)

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Wolf Proposition 5.1**: Schwarz inequality for normal operators under positive maps. A
normal `A` is `U diag(z) Uᴴ`, so `T (Aᴴ A)`, `T A` and `T 1` are the sums of `|zₖ|² Bₖ`, `zₖ Bₖ`
and `Bₖ` for the positive images `Bₖ` of the spectral projections. -/
theorem schwarz_inequality_normal_operator
    (T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (hPos : IsPositiveMap T)
    (hSub : T 1 ≤ (1 : Matrix n n ℂ))
    (A : Matrix m m ℂ) (hNormal : Aᴴ * A = A * Aᴴ) :
    (T (Aᴴ * A) - T Aᴴ * T A).PosSemidef := by
  obtain ⟨U, c, hU, hU', hA⟩ := exists_unitary_diagonal_of_commute_conjTranspose
    (fun _ : Unit ↦ A) (fun _ _ ↦ .refl _) fun _ _ ↦ hNormal.symm
  replace hA : A = U * diagonal (c ()) * Uᴴ := hA ()
  let P (k : m) : Matrix m m ℂ := U * diagonal (Pi.single k 1) * Uᴴ
  have hT (w : m → ℂ) : T (U * diagonal w * Uᴴ) = ∑ k, w k • T (P k) := by
    have hw : diagonal w = ∑ k, w k • diagonal (Pi.single k (1 : ℂ)) := by
      ext i j
      simp [Matrix.sum_apply, diagonal_apply, Pi.single_apply]
    simp only [hw, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, map_sum,
      map_smul, P]
  have hAA : Aᴴ * A = U * diagonal (fun k ↦ star (c () k) * c () k) * Uᴴ := by
    rw [hA, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      diagonal_conjTranspose]
    calc _ = U * diagonal (star (c ())) * (Uᴴ * U) * diagonal (c ()) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, mul_one, mul_assoc U, diagonal_mul_diagonal]; rfl
  have hsub : ∑ k, T (P k) ≤ 1 := by
    have h1 := hT fun _ ↦ 1
    rw [diagonal_one, mul_one, hU'] at h1
    simpa only [h1, one_smul] using hSub
  have hP (k : m) : (P k).PosSemidef :=
    (posSemidef_diagonal_iff.2 fun i ↦ by
      rw [Pi.single_apply]; split_ifs <;> simp).mul_mul_conjTranspose_same U
  have hTA : T A = ∑ k, c () k • T (P k) := by rw [← hT, ← hA]
  rw [hPos.map_conjTranspose, hAA, hT, hTA]
  exact posSemidef_sum_normSq_smul_sub (fun k ↦ hPos _ (hP k)) hsub _

end KadisonSchwarz
