/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Channel.ChoiTypeMap.HaNegativePairing
import QICLean.Channel.ChoiTypeMap.YamagamiPositivity
import QICLean.Channel.Positive.DecomposablePPT

/-!
# Atomicity of Choi-type positive maps

A linear map between finite matrix algebras is \(k\)-copositive when its
composition with input transposition is \(k\)-positive. A positive linear map
is **atomic** when it cannot be written as the sum of a \(2\)-positive map and
a \(2\)-copositive map (Tanahashi--Tomiyama 1988; Ha 1998).

Every completely positive map is \(k\)-positive and every completely copositive
map is \(k\)-copositive, so every atomic positive map is indecomposable. More
generally, if \(E = E_1 + E_2\) with \(E_1\) \(k\)-positive and \(E_2\)
\(k\)-copositive, and if both a bipartite matrix \(\rho\) and its first-factor
partial transpose \(\rho^{T_1}\) have Schmidt number at most \(k\), then the
ampliation \((E \otimes \mathrm{id})(\rho)\) is positive semidefinite.

Applying this criterion at \(k = 2\) to the factor-swapped root-average matrix
\(A_{1/2}^\sigma\) from `QICLean.Channel.ChoiTypeMap.HaNegativePairing` proves
Ha's Theorem 2.1 (pp. 593--595): the Choi-type map is atomic throughout the
full parameter range \(d \ge 3\), \(1 \le n \le d - 2\).

## Main definitions

* `IsNCopositiveMap` -- \(k\)-copositivity of a linear map between finite
  matrix algebras.
* `Is2CopositiveMap` -- \(2\)-copositivity (the case \(k = 2\)).
* `IsAtomicPositiveMap` -- a positive map that is not the sum of a
  \(2\)-positive map and a \(2\)-copositive map.

## Main results

* `IsKrausCP.isNPositiveMap`,
  `IsCompletelyCopositiveMap.isNCopositiveMap` -- completely positive and
  completely copositive maps are \(k\)-positive and \(k\)-copositive for
  every \(k\).
* `IsAtomicPositiveMap.isIndecomposablePositiveMap` -- every atomic positive
  map is indecomposable.
* `tensorMapId_posSemidef_of_isNPositiveMap_add_isNCopositiveMap`,
  `not_add_isNPositiveMap_isNCopositiveMap_of_hasSchmidtNumberLE_not_tensorMapId_posSemidef`,
  `IsPositiveMap.isAtomicPositiveMap_of_hasSchmidtNumberLE_two` -- the
  Schmidt-number witness criterion for sums of \(k\)-positive and
  \(k\)-copositive maps and for atomicity.
* `isNPositiveMap_reindex`, `isNCopositiveMap_reindex` -- coordinate
  reindexing preserves \(k\)-positivity and \(k\)-copositivity.
* `Matrix.choiTypeMapFin_not_add_is2PositiveMap_is2CopositiveMap`,
  `Matrix.choiTypeMapFin_isAtomicPositiveMap`,
  `Matrix.choiTypeMap_not_add_is2PositiveMap_is2CopositiveMap`,
  `Matrix.choiTypeMap_isAtomicPositiveMap` -- Ha's Theorem 2.1 in standard
  and cyclic coordinates throughout \(d \ge 3\), \(1 \le n \le d - 2\).

## References

* [K.-C. Ha, *Atomic Positive Linear Maps in Matrix Algebras*,
  Publ. RIMS 34 (1998), Theorem 2.1, pp. 591--595][Ha1998AtomicPositiveMaps]
* [K. Tanahashi and J. Tomiyama, *Indecomposable Positive Maps in Matrix
  Algebras*, Canad. Math. Bull. 31 (1988), pp. 308--317]
  [TanahashiTomiyama1988Indecomposable]
* [M. Wolf, *Quantum Channels & Operations*, Example 3.1, Equation (3.20)]
  [Wolf2012QChannels]
-/

open scoped Matrix ComplexOrder

/-! ## Definitions and hierarchy -/

/-- A linear map \(E : M_n(\mathbb{C}) \to M_m(\mathbb{C})\) is
**\(k\)-copositive** if composing it with input transposition gives a
\(k\)-positive map; see Ha (1998, p. 591) and Tanahashi--Tomiyama (1988). -/
def IsNCopositiveMap {n m : Type*} (k : ℕ)
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : Prop :=
  IsNPositiveMap k (E.comp (Matrix.transposeLinearMapComplex n))

/-- A linear map is **\(2\)-copositive** if its composition with input
transposition is \(2\)-positive; see Ha (1998, p. 591). -/
def Is2CopositiveMap {n m : Type*}
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : Prop :=
  IsNCopositiveMap 2 E

/-- A linear map is **atomic** if it is positive and cannot be written as the
sum of a \(2\)-positive map and a \(2\)-copositive map; see Ha (1998, p. 591)
and Tanahashi--Tomiyama (1988). -/
def IsAtomicPositiveMap {n m : Type*}
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : Prop :=
  IsPositiveMap E ∧
    ¬ ∃ E₁ E₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ,
      Is2PositiveMap E₁ ∧ Is2CopositiveMap E₂ ∧ E = E₁ + E₂

/-- A completely positive map in rectangular Kraus form is \(k\)-positive for
every \(k\). -/
theorem IsKrausCP.isNPositiveMap {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    {E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hE : IsKrausCP E) (k : ℕ) :
    IsNPositiveMap k E :=
  fun _ hX ↦ Matrix.tensorMapId_posSemidef_of_isKrausCP hE hX

/-- A completely copositive map is \(k\)-copositive for every \(k\). -/
theorem IsCompletelyCopositiveMap.isNCopositiveMap {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}
    (hE : IsCompletelyCopositiveMap E) (k : ℕ) :
    IsNCopositiveMap k E := by
  unfold IsNCopositiveMap
  exact IsKrausCP.isNPositiveMap hE k

/-- Every atomic positive map is indecomposable: completely positive maps are
\(2\)-positive and completely copositive maps are \(2\)-copositive. -/
theorem IsAtomicPositiveMap.isIndecomposablePositiveMap {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hE : IsAtomicPositiveMap E) :
    IsIndecomposablePositiveMap E := by
  refine ⟨hE.1, fun ⟨Ecp, Eccp, hcp, hccp, hsum⟩ ↦ ?_⟩
  exact hE.2 ⟨Ecp, Eccp, hcp.isNPositiveMap 2, hccp.isNCopositiveMap 2, hsum⟩

/-! ## Schmidt-number witness criterion and reindexing -/

/-- If \(E = E_1 + E_2\) with \(E_1\) \(k\)-positive and \(E_2\)
\(k\)-copositive, and if both \(\rho\) and \(\rho^{T_1}\) have Schmidt number
at most \(k\), then \((E \otimes \mathrm{id})(\rho)\) is positive
semidefinite. -/
theorem tensorMapId_posSemidef_of_isNPositiveMap_add_isNCopositiveMap
    {d d' D k : ℕ} [NeZero d]
    {E E₁ E₂ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ}
    (h₁ : IsNPositiveMap k E₁) (h₂ : IsNCopositiveMap k E₂) (hE : E = E₁ + E₂)
    {ρ : Matrix (Fin d × Fin D) (Fin d × Fin D) ℂ}
    (hρ : Matrix.HasSchmidtNumberLE k ρ)
    (hρT : Matrix.HasSchmidtNumberLE k (Matrix.partialTransposeLeft ρ)) :
    (Matrix.tensorMapId E ρ).PosSemidef := by
  subst hE
  have hsum : Matrix.tensorMapId (E₁ + E₂) ρ =
      Matrix.tensorMapId E₁ ρ + Matrix.tensorMapId E₂ ρ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [Matrix.tensorMapId_apply, LinearMap.add_apply, Matrix.add_apply]
  rw [hsum]
  have hpos₁ : (Matrix.tensorMapId E₁ ρ).PosSemidef :=
    hρ.tensorMapId_posSemidef h₁
  have heq :
      Matrix.tensorMapId (E₂.comp (Matrix.transposeLinearMapComplex (Fin d)))
        (Matrix.partialTransposeLeft ρ) = Matrix.tensorMapId E₂ ρ := by
    rw [Matrix.tensorMapId_comp_transposeLinearMapComplex E₂
        (Matrix.partialTransposeLeft ρ),
      Matrix.partialTransposeLeft_partialTransposeLeft]
  have hpos₂ : (Matrix.tensorMapId E₂ ρ).PosSemidef :=
    heq ▸ (hρT.tensorMapId_posSemidef h₂)
  exact hpos₁.add hpos₂

/-- A bipartite matrix \(\rho\) whose Schmidt number and first-factor partial
transpose Schmidt number are both at most \(k\), and on which
\((E \otimes \mathrm{id})(\rho)\) fails to be positive semidefinite, witnesses
that \(E\) cannot be written as the sum of a \(k\)-positive map and a
\(k\)-copositive map. -/
theorem not_add_isNPositiveMap_isNCopositiveMap_of_hasSchmidtNumberLE_not_tensorMapId_posSemidef
    {d d' D k : ℕ} [NeZero d]
    {E : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ}
    {ρ : Matrix (Fin d × Fin D) (Fin d × Fin D) ℂ}
    (hρ : Matrix.HasSchmidtNumberLE k ρ)
    (hρT : Matrix.HasSchmidtNumberLE k (Matrix.partialTransposeLeft ρ))
    (hneg : ¬ (Matrix.tensorMapId E ρ).PosSemidef) :
    ¬ ∃ E₁ E₂ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ,
      IsNPositiveMap k E₁ ∧ IsNCopositiveMap k E₂ ∧ E = E₁ + E₂ := by
  rintro ⟨E₁, E₂, h₁, h₂, hE⟩
  exact hneg
    (tensorMapId_posSemidef_of_isNPositiveMap_add_isNCopositiveMap
      h₁ h₂ hE hρ hρT)

/-- **Schmidt-number-two witness criterion for atomicity.** A positive map
detected by a bipartite matrix \(\rho\) such that both \(\rho\) and
\(\rho^{T_1}\) have Schmidt number at most two is atomic. -/
theorem IsPositiveMap.isAtomicPositiveMap_of_hasSchmidtNumberLE_two
    {d d' D : ℕ} [NeZero d]
    {E : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ}
    (hE : IsPositiveMap E)
    {ρ : Matrix (Fin d × Fin D) (Fin d × Fin D) ℂ}
    (hρ : Matrix.HasSchmidtNumberLE 2 ρ)
    (hρT : Matrix.HasSchmidtNumberLE 2 (Matrix.partialTransposeLeft ρ))
    (hneg : ¬ (Matrix.tensorMapId E ρ).PosSemidef) :
    IsAtomicPositiveMap E :=
  ⟨hE,
    not_add_isNPositiveMap_isNCopositiveMap_of_hasSchmidtNumberLE_not_tensorMapId_posSemidef
      hρ hρT hneg⟩

/-- Simultaneous coordinate reindexing preserves \(k\)-positivity. -/
theorem isNPositiveMap_reindex {I J : Type*}
    (e : I ≃ J) {k : ℕ} {E : Matrix J J ℂ →ₗ[ℂ] Matrix J J ℂ}
    (hE : IsNPositiveMap k E) :
    IsNPositiveMap k
      ((Matrix.reindexLinearEquiv ℂ ℂ e e).symm.toLinearMap ∘ₗ E ∘ₗ
        (Matrix.reindexLinearEquiv ℂ ℂ e e).toLinearMap) := by
  intro X hX
  let eProd : I × Fin k ≃ J × Fin k := Equiv.prodCongr e (Equiv.refl (Fin k))
  let X' : Matrix (J × Fin k) (J × Fin k) ℂ := Matrix.reindex eProd eProd X
  have hX' : X'.PosSemidef := by
    simpa [X', Matrix.reindex_apply] using hX.submatrix eProd.symm
  have hY' := hE X' hX'
  convert hY'.submatrix eProd using 1
  ext ⟨i, p⟩ ⟨j, q⟩
  change Matrix.reindex e.symm e.symm
      (E (Matrix.reindex e e (Matrix.of fun a b ↦ X (a, p) (b, q)))) i j =
    (E (Matrix.of fun a b ↦ X' (a, p) (b, q))) (e i) (e j)
  have hslice : Matrix.reindex e e (Matrix.of fun a b ↦ X (a, p) (b, q)) =
      Matrix.of fun a b ↦ X' (a, p) (b, q) := by
    ext a b
    rfl
  rw [hslice]
  rfl

/-- Simultaneous coordinate reindexing preserves \(k\)-copositivity, because
reindexing commutes with matrix transposition. -/
theorem isNCopositiveMap_reindex {I J : Type*}
    (e : I ≃ J) {k : ℕ} {E : Matrix J J ℂ →ₗ[ℂ] Matrix J J ℂ}
    (hE : IsNCopositiveMap k E) :
    IsNCopositiveMap k
      ((Matrix.reindexLinearEquiv ℂ ℂ e e).symm.toLinearMap ∘ₗ E ∘ₗ
        (Matrix.reindexLinearEquiv ℂ ℂ e e).toLinearMap) := by
  have hcomm :
      ((Matrix.reindexLinearEquiv ℂ ℂ e e).symm.toLinearMap ∘ₗ E ∘ₗ
          (Matrix.reindexLinearEquiv ℂ ℂ e e).toLinearMap).comp
        (Matrix.transposeLinearMapComplex I) =
      (Matrix.reindexLinearEquiv ℂ ℂ e e).symm.toLinearMap ∘ₗ
        (E.comp (Matrix.transposeLinearMapComplex J)) ∘ₗ
        (Matrix.reindexLinearEquiv ℂ ℂ e e).toLinearMap := by
    ext X i j
    rfl
  unfold IsNCopositiveMap
  rw [hcomm]
  exact isNPositiveMap_reindex e hE

/-! ## Ha's Theorem 2.1: atomicity of Choi-type maps -/

namespace Matrix

variable {d : ℕ} [NeZero d]

/-- **Ha, Theorem 2.1, pp. 593--595.** In the standard-coordinate realization,
the factor-swapped witness \(A_{1/2}^\sigma\) and its first-factor partial
transpose both have Schmidt number at most two, ruling out any decomposition
into a \(2\)-positive map and a \(2\)-copositive map. -/
theorem choiTypeMapFin_not_add_is2PositiveMap_is2CopositiveMap
    (hd : 3 ≤ d) {n : ℕ} (hn₁ : 1 ≤ n) (hn₂ : n ≤ d - 2) :
    ¬ ∃ E₁ E₂ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ,
      Is2PositiveMap E₁ ∧ Is2CopositiveMap E₂ ∧
        choiTypeMapFin d n = E₁ + E₂ := by
  have hγ₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  refine
    not_add_isNPositiveMap_isNCopositiveMap_of_hasSchmidtNumberLE_not_tensorMapId_posSemidef
      (tensorFactorSwap_haAGamma_hasSchmidtNumberLE_two (d := d) (1 / 2))
      (partialTransposeLeft_tensorFactorSwap_haAGamma_hasSchmidtNumberLE_two
        hd hγ₀) ?_
  intro hPSD
  have hq := hPSD.dotProduct_mulVec_nonneg (omegaVec d)
  have hscaled : 0 ≤ (d : ℂ) *
      (star (omegaVec d) ⬝ᵥ
        (tensorMapId (choiTypeMapFin d n)
            (tensorFactorSwap (haAGamma d (1 / 2))) *ᵥ
          omegaVec d)) := mul_nonneg (by positivity) hq
  exact (not_lt_of_ge (Complex.nonneg_iff.mp hscaled).1)
    (choiTypeMapFin_haAGamma_omegaVec_quadraticForm_re_neg hd hn₁ hn₂ hγ₀ hγ₁)

/-- **Ha, Theorem 2.1, pp. 593--595.** For \(d \ge 3\) and
\(1 \le n \le d - 2\), the standard-coordinate Choi-type map is an atomic
positive map. -/
theorem choiTypeMapFin_isAtomicPositiveMap
    (hd : 3 ≤ d) {n : ℕ} (hn₁ : 1 ≤ n) (hn₂ : n ≤ d - 2) :
    IsAtomicPositiveMap (choiTypeMapFin d n) := by
  refine ⟨?_,
    choiTypeMapFin_not_add_is2PositiveMap_is2CopositiveMap hd hn₁ hn₂⟩
  intro X hX
  exact ((choiTypeMap_isPositiveMap hd hn₁ hn₂) _
    (hX.submatrix (ZMod.finEquiv d).symm)).submatrix (ZMod.finEquiv d)

/-- **Ha, Theorem 2.1, pp. 593--595.** Throughout \(d \ge 3\) and
\(1 \le n \le d - 2\), the Choi-type map in Wolf's cyclic coordinates cannot
be written as the sum of a \(2\)-positive map and a \(2\)-copositive map. -/
theorem choiTypeMap_not_add_is2PositiveMap_is2CopositiveMap
    (hd : 3 ≤ d) {n : ℕ} (hn₁ : 1 ≤ n) (hn₂ : n ≤ d - 2) :
    ¬ ∃ E₁ E₂ : Matrix (ZMod d) (ZMod d) ℂ →ₗ[ℂ] Matrix (ZMod d) (ZMod d) ℂ,
      Is2PositiveMap E₁ ∧ Is2CopositiveMap E₂ ∧
        choiTypeMap d n = E₁ + E₂ := by
  rintro ⟨E₁, E₂, h₁, h₂, hsum⟩
  let e : Fin d ≃ ZMod d := ZMod.finEquiv d
  let R := reindexLinearEquiv ℂ ℂ e e
  apply choiTypeMapFin_not_add_is2PositiveMap_is2CopositiveMap hd hn₁ hn₂
  refine ⟨R.symm.toLinearMap ∘ₗ E₁ ∘ₗ R.toLinearMap,
    R.symm.toLinearMap ∘ₗ E₂ ∘ₗ R.toLinearMap,
    isNPositiveMap_reindex e h₁, isNCopositiveMap_reindex e h₂, ?_⟩
  ext X i j
  simp [choiTypeMapFin, hsum, R, e]

/-- **Ha, Theorem 2.1, pp. 593--595.** Throughout \(d \ge 3\) and
\(1 \le n \le d - 2\), the Choi-type map is an atomic positive map. -/
theorem choiTypeMap_isAtomicPositiveMap
    (hd : 3 ≤ d) {n : ℕ} (hn₁ : 1 ≤ n) (hn₂ : n ≤ d - 2) :
    IsAtomicPositiveMap (choiTypeMap d n) :=
  ⟨choiTypeMap_isPositiveMap hd hn₁ hn₂,
    choiTypeMap_not_add_is2PositiveMap_is2CopositiveMap hd hn₁ hn₂⟩

end Matrix
