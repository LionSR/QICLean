/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Choi.Jamiolkowski
public import QICLean.Channel.Schwarz.PositiveMapProperties
public import QICLean.Channel.Schwarz.TwoPositive
public import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import QICLean.Algebra.Kronecker.KroneckerFactorPositivity

/-!
# Complete positivity from positivity, commutative side (Wolf Proposition 1.6)

This file proves the finite-dimensional, matrix-algebra form of Wolf's
Proposition 1.6: a positive map is completely positive whenever its range
(the "codomain side"), or its trace-adjoint's range (the "domain side"), is
commutative.

Local source: `Notes/WolfNoteTexSource/ch01_deconstructing_quantum.tex`,
lines 600--614 (proposition, proof, and the licensing remark discussed
below).

**Scope restriction**: Wolf's Proposition 1.6 is stated for a positive map
`T : 𝒜 → ℬ` between *unital $C^*$-algebras*, with the hypothesis "`𝒜` or `ℬ`
is commutative" read as commutativity of the whole algebra. Wolf's own proof
is given only in finite dimensions and only ever uses that the *outputs of
`T` involved in the argument* commute pairwise (his remark after the proof:
"the algebra structure of `𝒜` was never used, so complete positivity also
holds for positive maps which map an operator system to any commutative
$C^*$-algebra"). `HasCommutingRange` below formalizes exactly this weaker,
range-only hypothesis, which is what the proof actually establishes; it is
implied by (not equivalent to) "the codomain is commutative" when `T`'s
domain and codomain are both taken to be the *full* matrix algebra `M_D(ℂ)`,
since `M_D(ℂ)` itself is commutative only for `D ≤ 1`. Documented in
`docs/paper-gaps/wolf_prop16_cp_positivity_commutative_side.tex`.

## Main definitions

* `PositiveOnAbelian.HasCommutingRange`: every two images of a linear map
  commute — the range-only form of "the codomain is commutative" that
  Wolf's proof of Proposition 1.6 actually uses.

## Main statements

* `PositiveOnAbelian.tensorMapId_posSemidef_of_commute`: a positive map preserves positivity of a
  block matrix whose blocks have commuting images.
* `PositiveOnAbelian.isCPMap_of_isPositiveMap_of_hasCommutingRange`: Wolf
  Proposition 1.6, commutative-codomain case.
* `PositiveOnAbelian.isCPMap_of_isPositiveMap_of_hasCommutingRange_adjoint`:
  Wolf Proposition 1.6, commutative-domain case, via the duality argument
  Wolf's proof invokes (`T` completely positive iff `T*` is).
* `PositiveOnAbelian.isCPMap_of_isPositiveMap_of_commutingRange_or`: the
  combined "either side" statement.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Proposition 1.6]
  [Wolf2012QChannels]
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Kronecker
open Matrix

namespace PositiveOnAbelian

/-- **Positivity on block matrices with commuting images** (the core of Wolf Proposition 1.6):
if `T` is positive, `X = [Xᵢⱼ] ≥ 0` is a block matrix, and the images
`T(Xᵢⱼ)` commute pairwise, then `[T(Xᵢⱼ)] ≥ 0`. In a common eigenbasis `uₖ` of the images,
`[T(Xᵢⱼ)] = ∑ₖ |uₖ⟩⟨uₖ| ⊗ Cₖ` with `Cₖ(i,j) = ⟨uₖ, T(Xᵢⱼ) uₖ⟩`, and `Cₖ ≥ 0` since
`⟨w, Cₖ w⟩ = ⟨uₖ, T(∑ᵢⱼ w̄ᵢ wⱼ Xᵢⱼ) uₖ⟩`. -/
theorem tensorMapId_posSemidef_of_commute {n m m' : Type*} [Finite n]
    [Finite m] [Fintype m'] {T : Matrix m m ℂ →ₗ[ℂ] Matrix m' m' ℂ} (hT : IsPositiveMap T)
    {X : Matrix (m × n) (m × n) ℂ} (hX : X.PosSemidef)
    (hcomm : ∀ i j k l, Commute (T (bipartiteSlice X i j)) (T (bipartiteSlice X k l))) :
    (tensorMapId T X).PosSemidef := by
  classical
  have := Fintype.ofFinite n
  have := Fintype.ofFinite m
  have hstar (i j : n) : (T (bipartiteSlice X i j))ᴴ = T (bipartiteSlice X j i) := by
    rw [← hT.map_conjTranspose, ← bipartiteSlice_conjTranspose, hX.isHermitian.eq]
  obtain ⟨U, c, hU, -, hc⟩ := exists_unitary_diagonal_of_commute_conjTranspose
    (fun p : n × n ↦ T (bipartiteSlice X p.1 p.2)) (fun p q ↦ hcomm _ _ _ _)
    fun p q ↦ by rw [hstar]; exact hcomm _ _ _ _
  let C (k : m') : Matrix n n ℂ := .of fun i j ↦ c (i, j) k
  have hC (k : m') : (C k).PosSemidef := by
    refine posSemidef_of_forall_star_dotProduct_mulVec_nonneg fun w ↦ ?_
    let W : Matrix (m × n) m ℂ := .of fun p b ↦ if p.1 = b then w p.2 else 0
    have hW : Wᴴ * X * W = ∑ i, ∑ j, (star (w i) * w j) • bipartiteSlice X i j := by
      ext a b
      simp only [Matrix.mul_apply, W, conjTranspose_apply, Fintype.sum_prod_type, of_apply,
        Matrix.sum_apply, Matrix.smul_apply, bipartiteSlice_apply, smul_eq_mul, apply_ite star,
        star_zero, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_irrel,
        Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hdiag : Uᴴ * T (Wᴴ * X * W) * U =
        diagonal fun k ↦ ∑ i, ∑ j, star (w i) * w j * c (i, j) k := by
      have h (i j : n) : Uᴴ * T (bipartiteSlice X i j) * U = diagonal (c (i, j)) := by
        rw [hc (i, j), ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul,
          Matrix.mul_assoc, hU, Matrix.mul_one]
      simp only [hW, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
        smul_mul_assoc, h]
      ext a b
      by_cases hab : a = b <;> simp [Matrix.sum_apply, hab]
    have h := hdiag ▸ (hT _ (hX.conjTranspose_mul_mul_same W)).conjTranspose_mul_mul_same U
    refine (posSemidef_diagonal_iff.1 h k).trans_eq ?_
    simp only [dotProduct, mulVec, C, of_apply, Finset.mul_sum, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h : tensorMapId T X = ∑ k, vecMulVec (U.col k) (star (U.col k)) ⊗ₖ C k := by
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [tensorMapId_apply, hc (i, j)]
    simp only [Matrix.sum_apply, Matrix.mul_apply (M := U * _), mul_diagonal, conjTranspose_apply,
      kroneckerMap_apply, vecMulVec_apply, col_apply, Pi.star_apply, C, of_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h]
  exact posSemidef_sum _ fun k _ ↦ (posSemidef_vecMulVec_self_star _).kronecker (hC k)

variable {D D' : ℕ}

/-- Every two images of `T` commute: `T`'s range spans a commutative
subalgebra. This is the range-only form of "the codomain is commutative"
that Wolf's proof of Proposition 1.6 actually uses (see the module
docstring). -/
def HasCommutingRange (T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D') (Fin D') ℂ) :
    Prop :=
  ∀ X Y, Commute (T X) (T Y)

/-- **Wolf Proposition 1.6, commutative-codomain case**: a positive linear map
`M_D(ℂ) → M_{D'}(ℂ)` whose range is commutative is completely positive.

This formalizes exactly what Wolf's finite-dimensional proof of Proposition
1.6 establishes (see the module docstring for the precise relationship to
the source statement). -/
theorem isCPMap_of_isPositiveMap_of_hasCommutingRange
    {T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D') (Fin D') ℂ}
    (hT : IsPositiveMap T) (hcomm : HasCommutingRange T) : IsCPMap T :=
  (ChoiRectangular.isCPMap_iff_choiMatrix_posSemidef T).2
    (tensorMapId_posSemidef_of_commute hT (omegaProj_posSemidef D) fun _ _ _ _ ↦ hcomm _ _)

/-- **Wolf Proposition 1.6, commutative-domain case**: a positive linear map
`M_D(ℂ) → M_{D'}(ℂ)` whose trace-pairing adjoint has commutative range is
completely positive.

This is the "domain commutative" disjunct of Wolf's Proposition 1.6, obtained
by the duality argument his own proof invokes: `T` is completely positive iff
its trace-pairing adjoint `T*` is, and `T*` has the commutative-codomain
hypothesis established above. -/
theorem isCPMap_of_isPositiveMap_of_hasCommutingRange_adjoint
    {T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D') (Fin D') ℂ}
    (hT : IsPositiveMap T) (hcomm : HasCommutingRange (Matrix.traceAdjointMap T)) :
    IsCPMap T := by
  rw [← isCPMap_traceAdjointMap_iff]
  exact isCPMap_of_isPositiveMap_of_hasCommutingRange hT.traceAdjointMap hcomm

/-- **Wolf Proposition 1.6** (Complete positivity from positivity): a positive
linear map `M_D(ℂ) → M_{D'}(ℂ)` is completely positive whenever its range, or
its trace-pairing adjoint's range, is commutative.

Local source: `Notes/WolfNoteTexSource/ch01_deconstructing_quantum.tex`,
lines 600--614. See the module docstring for the precise relationship
between `HasCommutingRange` and Wolf's "commutative" hypothesis. -/
theorem isCPMap_of_isPositiveMap_of_commutingRange_or
    {T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D') (Fin D') ℂ} (hT : IsPositiveMap T)
    (hcomm : HasCommutingRange T ∨ HasCommutingRange (Matrix.traceAdjointMap T)) :
    IsCPMap T :=
  hcomm.elim (isCPMap_of_isPositiveMap_of_hasCommutingRange hT)
    (isCPMap_of_isPositiveMap_of_hasCommutingRange_adjoint hT)

end PositiveOnAbelian
