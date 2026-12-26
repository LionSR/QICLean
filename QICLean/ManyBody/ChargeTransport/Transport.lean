/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.GraphBall
public import QICLean.Analysis.Exponential.HermitianUnitaryPath
public import QICLean.ManyBody.Sites.Support

/-!
# Charge transport through a boundary of two distant parts

Let `Q` be the charge of a region `Γ` of a finite graph whose boundary has two parts at a large
distance. This file states what it means that an almost local unitary operator `U`, which almost
preserves the range of a projection `P`, moves the charges `T₋` and `T₊` through the two parts:
`Uᴴ Q U - Q ≈ T₋ + T₊`. The index theorem and the additivity of the index are statements about such
operators.

## Main definitions

* `ManyBody.IsChargeTransport` — the assumptions on the unitary operator and on the transported
  charges.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Assumption `ass: unitary`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- **Charge transport.** Let `Q` be the charge of a region of a finite graph. The unitary operator
`U` moves charge through the two parts of the boundary of the region by `T₋` and `T₊`, with errors
measured by a function `f` and a length `ℓ`, and almost preserves the range of the projection `P`:

* `U` is almost local: an observable `A` on `S` is mapped to one within distance `n` of `S`, up to
  `f(n) ‖A‖ |S|`;
* the transported charge `Uᴴ Q U - Q` is, up to `f(ℓ)`, the sum of the Hermitian operators `T₋` and
  `T₊`, supported in the regions `S₋` and `S₊`;
* `T₋` is normalized by `e^{2πi(Q + T₋)} = 1` up to `f(ℓ)`, and `‖T₋‖ ≤ C |V|`;
* `U` commutes with `P` up to `f(ℓ)`.

Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Assumption `ass: unitary` with eqs.
`eq: splitting` and `choice of T-`. -/
structure IsChargeTransport (G : SimpleGraph V) (Q : Matrix (Config X) (Config X) ℂ)
    (Sm Sp : Finset V) (f : ℕ → ℝ) (ℓ : ℕ) (C : ℝ) (P U Tm Tp : Matrix (Config X) (Config X) ℂ) :
    Prop where
  /-- The operator `U` is unitary. -/
  mem_unitaryGroup : U ∈ unitaryGroup (Config X) ℂ
  /-- The operator `U` is almost local. -/
  exists_norm_conj_sub_le : ∀ S, ∀ A ∈ supportedOperators X S, ∀ n : ℕ,
    ∃ A' ∈ supportedOperators X (graphNeighborhood G S n), ‖Uᴴ * A * U - A'‖ ≤ f n * ‖A‖ * S.card
  /-- The charge transported through the first part of the boundary is Hermitian. -/
  isHermitian_minus : Tm.IsHermitian
  /-- The charge transported through the second part of the boundary is Hermitian. -/
  isHermitian_plus : Tp.IsHermitian
  /-- The operator `T₋` is supported near the first part of the boundary. -/
  minus_mem : Tm ∈ supportedOperators X Sm
  /-- The operator `T₊` is supported near the second part of the boundary. -/
  plus_mem : Tp ∈ supportedOperators X Sp
  /-- The transported charge splits into the contributions of the two parts of the boundary. -/
  norm_conj_sub_le : ‖Uᴴ * Q * U - Q - Tm - Tp‖ ≤ f ℓ
  /-- The additive constant in `T₋` is fixed by the integrality of the spectrum of `Q + T₋`. -/
  norm_exp_sub_one_le : ‖hermitianUnitaryPath (Q + Tm) (2 * Real.pi) - 1‖ ≤ f ℓ
  /-- The transported charge is at most proportional to the volume. -/
  norm_minus_le : ‖Tm‖ ≤ C * Fintype.card V
  /-- The operator `U` almost preserves the range of `P`. -/
  norm_commutator_le : ‖U * P - P * U‖ ≤ f ℓ

/-- Charge transport with larger regions, errors and constants. -/
theorem IsChargeTransport.mono {G : SimpleGraph V} {Q : Matrix (Config X) (Config X) ℂ}
    {Sm Sm' Sp Sp' : Finset V} {f f' : ℕ → ℝ} {ℓ ℓ' : ℕ} {C C' : ℝ}
    {P U Tm Tp : Matrix (Config X) (Config X) ℂ} (h : IsChargeTransport G Q Sm Sp f ℓ C P U Tm Tp)
    (hSm : Sm ⊆ Sm') (hSp : Sp ⊆ Sp') (hf : ∀ n, f n ≤ f' n) (hℓ : f ℓ ≤ f' ℓ') (hC : C ≤ C') :
    IsChargeTransport G Q Sm' Sp' f' ℓ' C' P U Tm Tp where
  mem_unitaryGroup := h.mem_unitaryGroup
  exists_norm_conj_sub_le S A hA n := by
    obtain ⟨A', hA', h'⟩ := h.exists_norm_conj_sub_le S A hA n
    exact ⟨A', hA', h'.trans (by gcongr; exact hf n)⟩
  isHermitian_minus := h.isHermitian_minus
  isHermitian_plus := h.isHermitian_plus
  minus_mem := supportedOperators_mono hSm h.minus_mem
  plus_mem := supportedOperators_mono hSp h.plus_mem
  norm_conj_sub_le := h.norm_conj_sub_le.trans hℓ
  norm_exp_sub_one_le := h.norm_exp_sub_one_le.trans hℓ
  norm_minus_le := h.norm_minus_le.trans (by gcongr)
  norm_commutator_le := h.norm_commutator_le.trans hℓ

end ManyBody
