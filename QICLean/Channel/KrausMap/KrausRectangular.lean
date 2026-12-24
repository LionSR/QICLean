/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Choi.Rectangular
public import QICLean.Channel.KrausMap.KrausRank
import QICLean.Channel.KrausMap.KrausRepresentation
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp

/-!
# Rectangular Kraus representation theorem

This file collects the genuinely rectangular-specific parts of Wolf Chapter 2,
Theorem 2.1 (Kraus representation), `Notes/WolfNoteTexSource/ch02_representations.tex`,
lines 229–273, for a linear map `T : M_d(ℂ) → M_{d'}(ℂ)`:

* **existence**: `T` is completely positive iff it admits a Kraus
  representation `T(A) = Σⱼ Kⱼ A Kⱼ†` with `Kⱼ : d' × d` (this is the
  complete-positivity clause `ChoiRectangular.isCPMap_iff_choiMatrix_posSemidef`);
* **normalization** (`kraus_tp_iff_sum_conjTranspose_mul`,
  `kraus_unital_iff_sum_mul_conjTranspose`): `T` is trace preserving iff
  `Σⱼ Kⱼ†Kⱼ = 𝟙`, and unital iff `Σⱼ KⱼKⱼ† = 𝟙`;
* **Kraus rank** (`choiRank_isLeast_hasKrausCard_of_isCPMap`,
  `choiRank_le_mul`): the minimal number of Kraus operators is
  `r = rank(τ) ≤ d·d'`, where `τ` is the Choi matrix;
* **orthogonality** (`exists_kraus_orthogonal_of_isCPMap`, in
  `QICLean/Channel/KrausMap/KrausRank.lean`): there is a representation with `r = rank(τ)`
  Hilbert–Schmidt orthogonal Kraus operators (`tr[Kᵢ†Kⱼ] ∝ δᵢⱼ`).

## Design notes

The dimension-generic Kraus API — `Channel.HasKrausCard`,
`Channel.HasKrausRankLE`, `Channel.choiRank`, the Choi-rank bounds, and the
Kraus-freedom theorems (`kraus_dual_eq_of_map_eq`,
`kraus_conjTranspose_mul_eq_of_map_eq`,
`kraus_same_map_of_isometry_combination`, `kraus_rectangular_freedom`,
`kraus_isometry_freedom_iff`, `kraus_unitary_freedom_iff`) — lives in
`QICLean/Channel/KrausMap/KrausRank.lean`, `QICLean/Channel/KrausMap/KrausRepresentation.lean`,
`QICLean/Channel/KrausMap/KrausFreedom.lean`, and
`QICLean/Channel/KrausMap/KrausUnitaryFreedom.lean`, generalized to rectangular shape;
the present file keeps only the theorems that have no square counterpart.
The square development is the specialization `d = d'` of the generalized API.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 2,
  Theorem 2.1][Wolf2012QChannels]
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder
open Matrix Finset BigOperators

namespace ChoiRectangular

variable {d d' : ℕ}

/-! ### Kraus rank bounds specific to the rectangular Choi matrix -/

/-- The Kraus rank is at most `d · d'` (Wolf, Theorem 2.1 item 2:
`r = rank(τ) ≤ dd'`). -/
theorem choiRank_le_mul
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ) :
    Channel.choiRank T ≤ d * d' := by
  have h := Matrix.rank_le_card_width (choiMatrix T)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  exact h.trans (Nat.mul_comm d' d).le

/-- **Kraus rank** (Wolf, Theorem 2.1 item 2): the minimal number of
rectangular Kraus operators of a completely positive map is the rank of its
Choi matrix, `r = rank(τ)`. -/
theorem choiRank_isLeast_hasKrausCard_of_isCPMap
    {T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ}
    (hT : IsCPMap T) :
    IsLeast {r : ℕ | Channel.HasKrausCard T r} (Channel.choiRank T) :=
  ⟨Channel.hasKrausCard_choiRank_of_cp hT,
   fun _r hr => Channel.choiRank_le_of_hasKrausCard hr⟩

/-! ### Normalization conditions (Wolf, Theorem 2.1 item 1) -/

/-- **Trace-preserving normalization** (Wolf, Theorem 2.1 item 1): the
rectangular Kraus map `T(X) = Σⱼ Kⱼ X Kⱼ†` is trace preserving if and only
if `Σⱼ Kⱼ†Kⱼ = 𝟙`. -/
theorem kraus_tp_iff_sum_conjTranspose_mul
    {r : ℕ} (K : Fin r → Matrix (Fin d') (Fin d) ℂ)
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ)
    (hK : ∀ X, T X = ∑ i : Fin r, K i * X * (K i)ᴴ) :
    IsTracePreservingMap T ↔ ∑ i : Fin r, (K i)ᴴ * K i = 1 := by
  constructor
  · exact kraus_sum_conjTranspose_mul_of_tp K T hK
  · intro h X
    rw [hK X]
    exact kraus_tp_of_sum_conjTranspose_mul K h X

/-- **Unital normalization** (Wolf, Theorem 2.1 item 1): the rectangular
Kraus map `T(X) = Σⱼ Kⱼ X Kⱼ†` is unital if and only if `Σⱼ KⱼKⱼ† = 𝟙`. -/
theorem kraus_unital_iff_sum_mul_conjTranspose
    {r : ℕ} (K : Fin r → Matrix (Fin d') (Fin d) ℂ)
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ)
    (hK : ∀ X, T X = ∑ i : Fin r, K i * X * (K i)ᴴ) :
    T 1 = 1 ↔ ∑ i : Fin r, K i * (K i)ᴴ = 1 := by
  rw [hK 1]
  simp [Matrix.mul_one]

end ChoiRectangular
