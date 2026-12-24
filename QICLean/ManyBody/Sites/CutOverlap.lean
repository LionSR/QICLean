/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Schmidt.MaximalOverlap
public import QICLean.ManyBody.Sites.CutMatrix

/-!
# Overlap with a vector of small cut rank

A vector `w` of cut rank `R` across a region `D` overlaps a vector `φ` by at most
`|⟨φ, w⟩|² ≤ R ‖M‖² ‖w‖²`, where `M` is the cut matrix of `φ`, whose largest singular value is the
largest Schmidt coefficient of `φ`. This is the homogeneous form of Wolf, Lemma 3.1
(`Matrix.normSq_inner_le_kyFanNorm_mul`), with each of the `R` largest eigenvalues of the regional
state bounded by the largest one.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 3, Lemma 3.1][Wolf2012QChannels]
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace ManyBody

/-- The Ky-Fan norm of a positive semidefinite matrix is at most `k` times its operator norm. -/
private theorem kyFanNorm_le_mul_norm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (k : ℕ) : hA.kyFanNorm k ≤ k * ‖A‖ := by
  refine (Finset.sum_le_card_nsmul (Finset.range k) hA.descEigenvalue ‖A‖ fun i _ ↦ ?_).trans_eq
    (by rw [Finset.card_range, nsmul_eq_mul])
  unfold IsHermitian.descEigenvalue
  split_ifs with h
  · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    have : Nonempty n := ⟨e ⟨i, h⟩⟩
    have hmem := hA.eigenvalues_mem_spectrum_real (e ⟨i, h⟩)
    have hle := (le_abs_self _).trans (spectrum.norm_le_norm_of_mem hmem)
    simpa [IsHermitian.eigenvalues, e] using hle
  · exact norm_nonneg A

/-- **Overlap with a vector of cut rank `R`.** `|⟨φ, w⟩|² ≤ R ‖M‖² ‖w‖²`, where `R` is the cut rank
of `w` across `D` and `M` the cut matrix of `φ`. Source: Wolf, Chapter 3, Lemma 3.1. -/
theorem sq_norm_inner_le_cutRank_mul {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] (D : Finset V)
    (φ w : EuclideanSpace ℂ (Config X)) :
    ‖⟪φ, w⟫_ℂ‖ ^ 2 ≤ cutRank D w.ofLp * ‖cutMatrix D φ.ofLp‖ ^ 2 * ‖w‖ ^ 2 := by
  classical
  let U (v : EuclideanSpace ℂ (Config X)) :
      EuclideanSpace ℂ (RegionConfig X D × ComplConfig X D) :=
    WithLp.toLp 2 (v.ofLp ∘ (cutEquiv X D).symm)
  have hin (v v' : EuclideanSpace ℂ (Config X)) : ⟪U v, U v'⟫_ℂ = ⟪v, v'⟫_ℂ := by
    simp only [PiLp.inner_apply]
    exact (cutEquiv X D).symm.sum_comp fun σ ↦ ⟪v σ, v' σ⟫_ℂ
  have hn : ‖U w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← @inner_self_eq_norm_sq ℂ, hin, inner_self_eq_norm_sq]
  have h := normSq_inner_le_kyFanNorm_mul (U φ) (U w) (k := cutRank D w.ofLp) le_rfl
  rw [hin, hn] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  refine (kyFanNorm_le_mul_norm _ _).trans_eq ?_
  change _ * ‖cutMatrix D φ.ofLp * (cutMatrix D φ.ofLp)ᴴ‖ = _
  rw [← l2_opNorm_conjTranspose (cutMatrix D φ.ofLp), sq, ← l2_opNorm_conjTranspose_mul_self,
    conjTranspose_conjTranspose]

end ManyBody
