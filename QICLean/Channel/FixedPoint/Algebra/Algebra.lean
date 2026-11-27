/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Channel.Schwarz.Basic
import QICLean.Channel.Schwarz.KadisonSchwarz
import QICLean.Channel.Schwarz.MultiplicativeDomainFull
import QICLean.Algebra.StarSubalgebra.BlockForm

/-!
# Fixed points of unital Schwarz maps form a `*`-algebra

This file gives the Kraus specialization of the full-support algebra step in
Wolf Theorem 6.12 and formalizes Wolf Theorem 6.13.  The abstract Schwarz-map
version after choosing a positive-definite invariant weight is in
`QICLean.Channel.FixedPoint.Algebra.AbstractAlgebra`.

## Main results

* `fixedPointsStarSubalgebra`:
  if `map K` is unital and `adjointMap K` admits a positive definite fixed
  point, then the fixed points of `map K` form a `StarSubalgebra`.
* `adjointFixedPointsStarSubalgebra`:
  the Heisenberg-picture form of Wolf Theorem 6.12. If `adjointMap K` is
  unital (equivalently, `IsTP K`) and `map K` has a positive definite fixed
  point, then the fixed points of `adjointMap K` form a `StarSubalgebra`.
* `commute_with_kraus_of_mem_adjointFixedPoints_of_mul_self_mem_adjointFixedPoints`:
  Wolf Theorem 6.13, first part. If `X` and `Xᴴ * X` are fixed by the adjoint
  map, then `X` commutes with every Kraus operator.
* `krausCommutantStarSubalgebra_isGreatest_adjointFixedPointStarSubalgebras`:
  the commutant with the Kraus operators and their adjoints is the largest
  `*`-subalgebra contained in the fixed-point set of the adjoint map.

The key step for Theorem 6.12 is the weighted Kadison--Schwarz equality from
`TNLean.Channel.Schwarz.Basic`, specialized to the eigenvalue `μ = 1`.
* `Kraus.adjointFixedPoints_blockDiagonal_iff`, `Kraus.fixedPoints_blockDiagonal_iff`: unitary block
  form of the fixed-point algebra of a Kraus map.
-/

section Algebra

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix Finset Complex

namespace Kraus

variable {d D : ℕ} {ι : Type*} [Fintype ι]

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

section AuxiliaryLemmas

@[simp] theorem map_add (K : ι → Mat) (X Y : Mat) :
    map K (X + Y) = map K X + map K Y := by
  simp [map, add_mul, mul_add, Finset.sum_add_distrib, Matrix.mul_assoc]

@[simp] theorem adjointMap_add (K : ι → Mat) (X Y : Mat) :
    adjointMap K (X + Y) = adjointMap K X + adjointMap K Y := by
  simp [adjointMap, add_mul, mul_add, Finset.sum_add_distrib, Matrix.mul_assoc]

@[simp] theorem adjointMap_zero (K : ι → Mat) :
    adjointMap K (0 : Mat) = 0 := by
  simp [adjointMap]

@[simp] theorem adjointMap_smul (K : ι → Mat) (μ : ℂ) (X : Mat) :
    adjointMap K (μ • X) = μ • adjointMap K X := by
  simp [adjointMap, Finset.smul_sum, Matrix.mul_assoc]

@[simp] theorem adjointMap_conjTranspose (K : ι → Mat) (X : Mat) :
    adjointMap K Xᴴ = (adjointMap K X)ᴴ := by
  simp [adjointMap, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Matrix.mul_assoc]

@[simp] theorem adjointMap_one_of_isTP (K : ι → Mat) (h_tp : IsTP K) :
    adjointMap K (1 : Mat) = 1 := by
  simpa [adjointMap, IsTP, Matrix.mul_one] using h_tp

end AuxiliaryLemmas

section FixedPoints

/-- The fixed points of `map K`. -/
def fixedPoints (K : ι → Mat) : Set Mat :=
  {X | map K X = X}

@[simp] theorem mem_fixedPoints (K : ι → Mat) (X : Mat) :
    X ∈ fixedPoints K ↔ map K X = X :=
  Iff.rfl

/-- Fixed points are closed under conjugate transpose. -/
theorem conjTranspose_mem_fixedPoints (K : ι → Mat) {X : Mat}
    (hX : X ∈ fixedPoints K) :
    Xᴴ ∈ fixedPoints K := by
  change map K Xᴴ = Xᴴ
  rw [← map_conjTranspose]
  exact congrArg Matrix.conjTranspose hX

/-- For a fixed point, the weighted Kadison--Schwarz equality collapses to
`E(Xᴴ X) = Xᴴ X`. This is the key step in Wolf Theorem 6.12. -/
theorem ks_equality_of_mem_fixedPoints
    (K : ι → Mat) (h_unital : IsUnital K)
    {ρ : Mat} (hρ : ρ.PosDef) (hρ_fix : adjointMap K ρ = ρ)
    {X : Mat} (hX : X ∈ fixedPoints K) :
    map K (Xᴴ * X) = Xᴴ * X := by
  have hXeq : map K X = X := hX
  have hX' : map K X = (1 : ℂ) • X := by
    simpa only [one_smul] using hXeq
  have hKS : map K (Xᴴ * X) = (map K X)ᴴ * map K X :=
    ks_equality_of_peripheral_eigenvector_of_fixedPoint K h_unital hρ hρ_fix X 1 hX'
      (by simpa only using (norm_one : ‖(1 : ℂ)‖ = 1))
  rw [hXeq] at hKS
  exact hKS

/-- Every fixed point lies in the multiplicative domain once the adjoint map has
    a positive definite fixed point. -/
theorem mem_multiplicativeDomain_of_mem_fixedPoints
    (K : Fin d → Mat) (h_unital : IsUnital K)
    {ρ : Mat} (hρ : ρ.PosDef) (hρ_fix : adjointMap K ρ = ρ)
    {X : Mat} (hX : X ∈ fixedPoints K) :
    X ∈ KadisonSchwarz.multiplicativeDomain K := by
  let h_unitalKS : KadisonSchwarz.IsUnitalKraus K :=
    by simpa [IsUnital, KadisonSchwarz.IsUnitalKraus] using h_unital
  have hXeq : map K X = X := hX
  have h_left_eq_map : map K (Xᴴ * X) = (map K X)ᴴ * map K X := by
    calc
      map K (Xᴴ * X) = Xᴴ * X :=
        ks_equality_of_mem_fixedPoints (K := K) h_unital hρ hρ_fix hX
      _ = (map K X)ᴴ * map K X := by rw [hXeq]
  have h_left_eq :
      KadisonSchwarz.krausMap K (Xᴴ * X) =
        (KadisonSchwarz.krausMap K X)ᴴ * KadisonSchwarz.krausMap K X := by
    simpa [map, KadisonSchwarz.krausMap] using h_left_eq_map
  have h_left : X ∈ KadisonSchwarz.leftMultiplicativeDomain K :=
    (KadisonSchwarz.mem_leftMultiplicativeDomain_iff (K := K) h_unitalKS X).2 h_left_eq
  have hXstar : Xᴴ ∈ fixedPoints K :=
    conjTranspose_mem_fixedPoints (K := K) hX
  have h_right_eq_map : map K (X * Xᴴ) = map K X * (map K X)ᴴ := by
    calc
      map K (X * Xᴴ) = X * Xᴴ := by
        simpa using
          ks_equality_of_mem_fixedPoints (K := K) h_unital hρ hρ_fix
            (X := Xᴴ) hXstar
      _ = map K X * (map K X)ᴴ := by rw [hXeq]
  have h_right_eq :
      KadisonSchwarz.krausMap K (X * Xᴴ) =
        KadisonSchwarz.krausMap K X * (KadisonSchwarz.krausMap K X)ᴴ := by
    simpa [map, KadisonSchwarz.krausMap] using h_right_eq_map
  have h_right : X ∈ KadisonSchwarz.rightMultiplicativeDomain K :=
    (KadisonSchwarz.mem_rightMultiplicativeDomain_iff (K := K) h_unitalKS X).2 h_right_eq
  exact ⟨h_right, h_left⟩

/-- Fixed points are closed under multiplication under the hypotheses of Wolf
Theorem 6.12: the Kadison--Schwarz equality at a fixed point `Y` gives
`Y Kᵢᴴ = Kᵢᴴ Y` for every Kraus operator, hence `map K (X * Y) = map K X * Y`. -/
theorem mul_mem_fixedPoints
    (K : ι → Mat) (h_unital : IsUnital K)
    {ρ : Mat} (hρ : ρ.PosDef) (hρ_fix : adjointMap K ρ = ρ)
    {X Y : Mat} (hX : X ∈ fixedPoints K) (hY : Y ∈ fixedPoints K) :
    X * Y ∈ fixedPoints K := by
  have hYeq : map K Y = Y := hY
  have h_comm := kraus_commute_of_ks_equality K h_unital Y (by
    rw [hYeq]; exact ks_equality_of_mem_fixedPoints K h_unital hρ hρ_fix hY)
  have key (i : ι) : K i * (X * Y) * (K i)ᴴ = K i * X * (K i)ᴴ * map K Y := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc X, h_comm i]
    simp only [Matrix.mul_assoc]
  change map K (X * Y) = X * Y
  rw [map_apply K (X * Y), Finset.sum_congr rfl fun i _ => key i, ← Finset.sum_mul,
    ← map_apply, hX, hY]

/-- **Kraus specialization of the algebra conclusion of Wolf Theorem 6.12** for `map K`.

If `map K` is unital and `adjointMap K` has a positive definite fixed point,
then the fixed points of `map K` form a `StarSubalgebra`. -/
noncomputable def fixedPointsStarSubalgebra
    (K : ι → Mat) (h_unital : IsUnital K)
    {ρ : Mat} (hρ : ρ.PosDef) (hρ_fix : adjointMap K ρ = ρ) :
    StarSubalgebra ℂ Mat where
  carrier := fixedPoints K
  zero_mem' := by
    change map K (0 : Mat) = 0
    simp [map]
  add_mem' := by
    intro X Y hX hY
    have hXeq : map K X = X := hX
    have hYeq : map K Y = Y := hY
    change map K (X + Y) = X + Y
    rw [map_add, hXeq, hYeq]
  one_mem' := by
    change map K (1 : Mat) = 1
    exact map_one_of_isUnital K h_unital
  mul_mem' := by
    intro X Y hX hY
    exact mul_mem_fixedPoints (K := K) h_unital hρ hρ_fix hX hY
  algebraMap_mem' := by
    intro μ
    have hμ : map K (μ • (1 : Mat)) = μ • (1 : Mat) := by
      rw [map_smul, map_one_of_isUnital K h_unital]
    simpa [fixedPoints, Algebra.algebraMap_eq_smul_one] using hμ
  star_mem' := by
    intro X hX
    change Xᴴ ∈ fixedPoints K
    exact conjTranspose_mem_fixedPoints (K := K) hX

@[simp] theorem mem_fixedPointsStarSubalgebra
    (K : ι → Mat) (h_unital : IsUnital K)
    {ρ : Mat} (hρ : ρ.PosDef) (hρ_fix : adjointMap K ρ = ρ)
    (X : Mat) :
    X ∈ fixedPointsStarSubalgebra (K := K) h_unital hρ hρ_fix ↔ X ∈ fixedPoints K :=
  Iff.rfl

end FixedPoints

section AdjointFixedPoints

/-- The fixed points of the adjoint Kraus map. -/
def adjointFixedPoints (K : ι → Mat) : Set Mat :=
  {X | adjointMap K X = X}

@[simp] theorem mem_adjointFixedPoints (K : ι → Mat) (X : Mat) :
    X ∈ adjointFixedPoints K ↔ adjointMap K X = X :=
  Iff.rfl

/-- Adjoint fixed points are closed under conjugate transpose. -/
theorem conjTranspose_mem_adjointFixedPoints (K : ι → Mat) {X : Mat}
    (hX : X ∈ adjointFixedPoints K) :
    Xᴴ ∈ adjointFixedPoints K := by
  change adjointMap K Xᴴ = Xᴴ
  rw [adjointMap_conjTranspose]
  exact congrArg Matrix.conjTranspose hX

/-- **Wolf Theorem 6.12** in the Heisenberg picture.

If `adjointMap K` is unital, equivalently `IsTP K`, and `map K` has a positive
    definite fixed point, then the fixed points of `adjointMap K` form a
    `StarSubalgebra`. -/
noncomputable def adjointFixedPointsStarSubalgebra
    (K : ι → Mat) (h_tp : IsTP K)
    {ρ : Mat} (hρ : ρ.PosDef) (hρ_fix : map K ρ = ρ) :
    StarSubalgebra ℂ Mat :=
  fixedPointsStarSubalgebra (K := fun i => (K i)ᴴ)
    (h_unital := by simpa [IsUnital, IsTP] using h_tp) hρ
    (by simpa [adjointMap, map] using hρ_fix)

@[simp] theorem mem_adjointFixedPointsStarSubalgebra
    (K : ι → Mat) (h_tp : IsTP K)
    {ρ : Mat} (hρ : ρ.PosDef) (hρ_fix : map K ρ = ρ)
    (X : Mat) :
    X ∈ adjointFixedPointsStarSubalgebra (K := K) h_tp hρ hρ_fix ↔
      X ∈ adjointFixedPoints K := by
  change X ∈ fixedPoints (fun i => (K i)ᴴ) ↔ X ∈ adjointFixedPoints K
  simp [fixedPoints, adjointFixedPoints, map, adjointMap]

end AdjointFixedPoints

section Wolf612613

/-- **Wolf Theorem 6.12** with the prompt's naming convention.

Here `adjointMap K` is the Heisenberg-picture map `T*`, while `map K` is its
Schrödinger adjoint `T`. Under a positive-definite fixed point of `T`, every
fixed point of `T*` lies in the multiplicative domain of the Kraus family
`fun i ↦ (K i)ᴴ` representing `T*`. -/
theorem fixedPoints_in_multiplicativeDomain
    (K : Fin d → Mat) (h_tp : IsTP K)
    {ρ : Mat} (hρ : ρ.PosDef) (hρ_fix : map K ρ = ρ)
    {X : Mat} (hX : X ∈ adjointFixedPoints K) :
    X ∈ KadisonSchwarz.multiplicativeDomain (fun i => (K i)ᴴ) := by
  have h_unital : IsUnital (fun i => (K i)ᴴ) :=
    by simpa [IsUnital, IsTP] using h_tp
  exact mem_multiplicativeDomain_of_mem_fixedPoints (K := fun i => (K i)ᴴ) h_unital hρ
    (by simpa [adjointMap, map] using hρ_fix)
    (by simpa [fixedPoints, adjointFixedPoints, map, adjointMap] using hX)

/-- **Wolf Theorem 6.12** stated as a `*`-subalgebra, with the prompt's naming
convention. -/
noncomputable def fixedPoints_starSubalgebra
    (K : ι → Mat) (h_tp : IsTP K)
    {ρ : Mat} (hρ : ρ.PosDef) (hρ_fix : map K ρ = ρ) :
    StarSubalgebra ℂ Mat :=
  adjointFixedPointsStarSubalgebra (K := K) h_tp hρ hρ_fix

@[simp] theorem mem_fixedPoints_starSubalgebra
    (K : ι → Mat) (h_tp : IsTP K)
    {ρ : Mat} (hρ : ρ.PosDef) (hρ_fix : map K ρ = ρ)
    (X : Mat) :
    X ∈ fixedPoints_starSubalgebra (K := K) h_tp hρ hρ_fix ↔
      X ∈ adjointFixedPoints K := by
  simp [fixedPoints_starSubalgebra]

/-- **Wolf Theorem 6.13** with the prompt's naming convention.

If `X` and `Xᴴ * X` are fixed by the Heisenberg-picture adjoint map `adjointMap K`,
then `X` commutes with every Kraus operator `K i`. -/
theorem fixedPoint_commutes_kraus
    (K : ι → Mat) (h_tp : IsTP K) {X : Mat}
    (hX : X ∈ adjointFixedPoints K)
    (hXX : Xᴴ * X ∈ adjointFixedPoints K) :
    ∀ i : ι, X * K i = K i * X := by
  have h_unital : IsUnital (fun i => (K i)ᴴ) :=
    by simpa [IsUnital, IsTP] using h_tp
  have hX' : map (fun i => (K i)ᴴ) X = X := by
    simpa [adjointFixedPoints, adjointMap, map] using hX
  have hXX' : map (fun i => (K i)ᴴ) (Xᴴ * X) = Xᴴ * X := by
    simpa [adjointFixedPoints, adjointMap, map] using hXX
  have h_eq :
      map (fun i => (K i)ᴴ) (Xᴴ * X) =
        (map (fun i => (K i)ᴴ) X)ᴴ * map (fun i => (K i)ᴴ) X := by
    calc
      map (fun i => (K i)ᴴ) (Xᴴ * X) = Xᴴ * X := hXX'
      _ = (map (fun i => (K i)ᴴ) X)ᴴ * map (fun i => (K i)ᴴ) X := by rw [hX']
  have h_comm := kraus_commute_of_ks_equality (K := fun i => (K i)ᴴ) h_unital X h_eq
  intro i
  calc
    X * K i = K i * map (fun j => (K j)ᴴ) X := by
      simpa [map] using h_comm i
    _ = K i * X := by rw [hX']

end Wolf612613

section Commutant

/-- The commutant of the Kraus operators and their adjoints. -/
def krausCommutant (K : ι → Mat) : Set Mat :=
  {X | ∀ i : ι, X * K i = K i * X ∧ X * (K i)ᴴ = (K i)ᴴ * X}

omit [Fintype ι] in
@[simp] theorem mem_krausCommutant (K : ι → Mat) (X : Mat) :
    X ∈ krausCommutant K ↔
      ∀ i : ι, X * K i = K i * X ∧ X * (K i)ᴴ = (K i)ᴴ * X :=
  Iff.rfl

/-- **Wolf Theorem 6.13**, first commutant inclusion.

If `adjointMap K` is unital and both `X` and `Xᴴ * X` are fixed by it, then
`X` commutes with every Kraus operator `K i`. -/
theorem commute_with_kraus_of_mem_adjointFixedPoints_of_mul_self_mem_adjointFixedPoints
    (K : ι → Mat) (h_tp : IsTP K) {X : Mat}
    (hX : X ∈ adjointFixedPoints K)
    (hXX : Xᴴ * X ∈ adjointFixedPoints K) :
    ∀ i : ι, X * K i = K i * X :=
  fixedPoint_commutes_kraus (K := K) h_tp hX hXX

/-- If `X` and `X * Xᴴ` are fixed by the adjoint map, then `X` commutes with the
adjoints of the Kraus operators. -/
theorem commute_with_krausAdjoint_of_mem_adjointFixedPoints_of_self_mul_mem_adjointFixedPoints
    (K : ι → Mat) (h_tp : IsTP K) {X : Mat}
    (hX : X ∈ adjointFixedPoints K)
    (hXX : X * Xᴴ ∈ adjointFixedPoints K) :
    ∀ i : ι, X * (K i)ᴴ = (K i)ᴴ * X := by
  have hXstar : Xᴴ ∈ adjointFixedPoints K :=
    conjTranspose_mem_adjointFixedPoints (K := K) hX
  have h_comm_star : ∀ i : ι, Xᴴ * K i = K i * Xᴴ :=
    commute_with_kraus_of_mem_adjointFixedPoints_of_mul_self_mem_adjointFixedPoints
      (K := K) h_tp (X := Xᴴ) hXstar (by simpa [adjointFixedPoints] using hXX)
  intro i
  have h := congrArg Matrix.conjTranspose (h_comm_star i)
  simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h.symm

/-- The commutant with the Kraus operators and their adjoints is a
`StarSubalgebra`. -/
noncomputable def krausCommutantStarSubalgebra (K : ι → Mat) :
    StarSubalgebra ℂ Mat where
  carrier := krausCommutant K
  zero_mem' := by
    intro i
    refine ⟨by simp, by simp⟩
  add_mem' := by
    intro X Y hX hY i
    rcases hX i with ⟨hXK, hXKstar⟩
    rcases hY i with ⟨hYK, hYKstar⟩
    refine ⟨?_, ?_⟩
    · calc
        (X + Y) * K i = X * K i + Y * K i := by simp [add_mul]
        _ = K i * X + K i * Y := by rw [hXK, hYK]
        _ = K i * (X + Y) := by simp [mul_add]
    · calc
        (X + Y) * (K i)ᴴ = X * (K i)ᴴ + Y * (K i)ᴴ := by simp [add_mul]
        _ = (K i)ᴴ * X + (K i)ᴴ * Y := by rw [hXKstar, hYKstar]
        _ = (K i)ᴴ * (X + Y) := by simp [mul_add]
  one_mem' := by
    intro i
    refine ⟨by simp, by simp⟩
  mul_mem' := by
    intro X Y hX hY i
    rcases hX i with ⟨hXK, hXKstar⟩
    rcases hY i with ⟨hYK, hYKstar⟩
    refine ⟨?_, ?_⟩
    · calc
        (X * Y) * K i = X * (Y * K i) := by simp [mul_assoc]
        _ = X * (K i * Y) := by rw [hYK]
        _ = (X * K i) * Y := by simp [mul_assoc]
        _ = (K i * X) * Y := by rw [hXK]
        _ = K i * (X * Y) := by simp [mul_assoc]
    · calc
        (X * Y) * (K i)ᴴ = X * (Y * (K i)ᴴ) := by simp [mul_assoc]
        _ = X * ((K i)ᴴ * Y) := by rw [hYKstar]
        _ = (X * (K i)ᴴ) * Y := by simp [mul_assoc]
        _ = ((K i)ᴴ * X) * Y := by rw [hXKstar]
        _ = (K i)ᴴ * (X * Y) := by simp [mul_assoc]
  algebraMap_mem' := by
    intro μ i
    exact ⟨Algebra.commutes μ (K i), Algebra.commutes μ ((K i)ᴴ)⟩
  star_mem' := by
    intro X hX
    change Xᴴ ∈ krausCommutant K
    intro i
    rcases hX i with ⟨hXK, hXKstar⟩
    refine ⟨?_, ?_⟩
    · have h := congrArg Matrix.conjTranspose hXKstar
      simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h.symm
    · have h := congrArg Matrix.conjTranspose hXK
      simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h.symm

omit [Fintype ι] in
@[simp] theorem mem_krausCommutantStarSubalgebra
    (K : ι → Mat) (X : Mat) :
    X ∈ krausCommutantStarSubalgebra (K := K) ↔ X ∈ krausCommutant K :=
  Iff.rfl

/-- Every element of the Kraus commutant is a fixed point of the adjoint map,
provided the adjoint map is unital. -/
theorem mem_adjointFixedPoints_of_mem_krausCommutant
    (K : ι → Mat) (h_tp : IsTP K) {X : Mat}
    (hX : X ∈ krausCommutant K) :
    X ∈ adjointFixedPoints K := by
  change adjointMap K X = X
  calc
    adjointMap K X = ∑ i : ι, (K i)ᴴ * X * K i := rfl
    _ = ∑ i : ι, X * ((K i)ᴴ * K i) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rcases hX i with ⟨_, hXKstar⟩
      calc
        (K i)ᴴ * X * K i = (X * (K i)ᴴ) * K i := by rw [← hXKstar]
        _ = X * ((K i)ᴴ * K i) := by simp [Matrix.mul_assoc]
    _ = X * ∑ i : ι, (K i)ᴴ * K i := by rw [Finset.mul_sum]
    _ = X := by rw [h_tp, Matrix.mul_one]

/-- Any `StarSubalgebra` contained in the adjoint fixed-point set lies in the
Kraus commutant. This is the universal property behind Wolf Theorem 6.13. -/
theorem le_krausCommutantStarSubalgebra_of_le_adjointFixedPoints
    (K : ι → Mat) (h_tp : IsTP K) {S : StarSubalgebra ℂ Mat}
    (hS : ∀ ⦃X : Mat⦄, X ∈ S → X ∈ adjointFixedPoints K) :
    S ≤ krausCommutantStarSubalgebra (K := K) := by
  intro X hX
  change X ∈ krausCommutant K
  intro i
  constructor
  · exact
      commute_with_kraus_of_mem_adjointFixedPoints_of_mul_self_mem_adjointFixedPoints
        (K := K) h_tp (hS hX) (hS (S.mul_mem (S.star_mem' hX) hX)) i
  · exact
      commute_with_krausAdjoint_of_mem_adjointFixedPoints_of_self_mul_mem_adjointFixedPoints
        (K := K) h_tp (hS hX) (hS (S.mul_mem hX (S.star_mem' hX))) i

/-- The set of `StarSubalgebra`s contained in the adjoint fixed-point set. -/
def adjointFixedPointStarSubalgebras (K : ι → Mat) :
    Set (StarSubalgebra ℂ Mat) :=
  {S | ∀ ⦃X : Mat⦄, X ∈ S → X ∈ adjointFixedPoints K}

/-- **Wolf Theorem 6.13**: the Kraus commutant is the largest `*`-subalgebra
contained in the fixed-point set of the adjoint map. -/
theorem krausCommutantStarSubalgebra_isGreatest_adjointFixedPointStarSubalgebras
    (K : ι → Mat) (h_tp : IsTP K) :
    IsGreatest (adjointFixedPointStarSubalgebras K)
      (krausCommutantStarSubalgebra (K := K)) := by
  refine ⟨?_, ?_⟩
  · intro X hX
    exact mem_adjointFixedPoints_of_mem_krausCommutant (K := K) h_tp hX
  · intro S hS
    exact le_krausCommutantStarSubalgebra_of_le_adjointFixedPoints (K := K) h_tp hS

/-- Under the hypotheses of Wolf Theorem 6.12, the whole adjoint fixed-point set
coincides with the Kraus commutant. -/
theorem adjointFixedPointsStarSubalgebra_eq_krausCommutantStarSubalgebra
    (K : ι → Mat) (h_tp : IsTP K)
    {ρ : Mat} (hρ : ρ.PosDef) (hρ_fix : map K ρ = ρ) :
    adjointFixedPointsStarSubalgebra (K := K) h_tp hρ hρ_fix =
      krausCommutantStarSubalgebra (K := K) := by
  apply le_antisymm
  · exact le_krausCommutantStarSubalgebra_of_le_adjointFixedPoints (K := K) h_tp
      (fun {X} hX => by simpa using hX)
  · intro X hX
    exact (mem_adjointFixedPointsStarSubalgebra (K := K) h_tp hρ hρ_fix X).2
      (mem_adjointFixedPoints_of_mem_krausCommutant (K := K) h_tp hX)

end Commutant

end Kraus

end Algebra

section BlockForm

/-!
## Unitary block form of the fixed-point algebra of a Kraus map

This file instantiates the full block form of a star-subalgebra of complex matrices
(`StarSubalgebra.exists_unitary_conj_blockDiagonal_iff`) with the fixed-point algebras of
*Quantum Channels & Operations* (Wolf 2012), Chapter 6. For a trace-preserving Kraus map
whose Schrödinger picture has a positive definite fixed point, the set of fixed points of
the Heisenberg-picture map is a unital star-subalgebra (Theorem 6.12 of *Quantum
Channels & Operations*, Wolf 2012), so there is a unitary $U$ with
$$\{X \mid T^{*}(X) = X\}
  \;=\; U \Bigl(\bigoplus_{k} \mathbf{1}_{m_k} \otimes M_{d_k}(\mathbb{C})\Bigr)
  U^{\dagger},$$
the block representation of Equation (1.39) of *Quantum Channels & Operations*
(Wolf 2012),
written with the Kronecker factors in the
order identity-times-matrix. The positive definite fixed point removes the zero block:
this is the unital case of the block form invoked by Theorem 6.14 of the same reference.
The general case of
Theorem 6.14, where the Schrödinger-picture fixed-point space carries a zero block and
each
summand is weighted by a density operator $\rho_k$, is not asserted here.

### Main results

* `Kraus.adjointFixedPoints_blockDiagonal_iff` -- for a trace-preserving Kraus map with a
  positive definite Schrödinger-picture fixed point, a matrix is a fixed point of the
  Heisenberg-picture map exactly when a fixed unitary conjugates it to block-diagonal
  form with blocks $\mathbf{1}_{m_k} \otimes B_k$.
* `Kraus.fixedPoints_blockDiagonal_iff` -- the same statement for the fixed points of a
  unital Kraus map whose adjoint has a positive definite fixed point.
-/

open scoped Matrix ComplexOrder Kronecker

namespace Kraus

variable {d D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- **Unitary block form of the Heisenberg-picture fixed points.** Let $T$ be a
trace-preserving Kraus map on $M_{D}(\mathbb{C})$ with a positive definite fixed point
$\rho$. Then there are $n \in \mathbb{N}$, positive dimensions $d_k$ and multiplicities
$m_k$ with $\sum_k d_k m_k = D$, and a unitary $U$ such that a matrix $X$ satisfies
$T^{*}(X) = X$ exactly when
$$U^{\dagger} X U \;=\; \bigoplus_{k} \mathbf{1}_{m_k} \otimes B_k$$
for some matrices $B_k \in M_{d_k}(\mathbb{C})$: up to reordering the two Kronecker
factors of each block,
$$\{X \mid T^{*}(X) = X\}
  \;=\; U \Bigl(\bigoplus_{k} \mathbf{1}_{m_k} \otimes M_{d_k}(\mathbb{C})\Bigr)
  U^{\dagger}.$$
The fixed points of the unital map $T^{*}$ form a star-subalgebra because $T$ has a
positive definite fixed point (Theorem 6.12 of *Quantum Channels & Operations*, Wolf 2012,
in the Kraus case of the Schwarz hypothesis), and every star-subalgebra takes the block
form of Equation (1.39) there; the
positive definiteness of $\rho$ removes the zero block, so this is the unital case of the
block representation invoked by Theorem 6.14 of *Quantum Channels & Operations*
(Wolf 2012).
The density-weighted form of Theorem 6.14 for the Schrödinger-picture fixed points is not
asserted here. -/
theorem adjointFixedPoints_blockDiagonal_iff
    (K : Fin d → Mat) (h_tp : IsTP K) {ρ : Mat}
    (hρ : ρ.PosDef) (hρ_fix : map K ρ = ρ) :
    ∃ (n : ℕ) (dims mult : Fin n → ℕ)
      (e : ((k : Fin n) × (Fin (mult k) × Fin (dims k))) ≃ Fin D) (U : Mat),
      U ∈ Matrix.unitaryGroup (Fin D) ℂ ∧ (∀ k, 0 < dims k) ∧ (∀ k, 0 < mult k) ∧
        ∀ X : Mat, adjointMap K X = X ↔
          ∃ B : ∀ k, Matrix (Fin (dims k)) (Fin (dims k)) ℂ,
            star U * X * U = Matrix.reindex e e
              (Matrix.blockDiagonal' fun k =>
                (1 : Matrix (Fin (mult k)) (Fin (mult k)) ℂ) ⊗ₖ B k) := by
  obtain ⟨n, dims, mult, e, U, hU, hdims, hmult, hiff⟩ :=
    (adjointFixedPointsStarSubalgebra (D := D) K h_tp hρ
      hρ_fix).exists_unitary_conj_blockDiagonal_iff
  refine ⟨n, dims, mult, e, U, hU, hdims, hmult, fun X => Iff.trans ?_ (hiff X)⟩
  exact ((mem_adjointFixedPointsStarSubalgebra K h_tp hρ hρ_fix X).trans
    (mem_adjointFixedPoints K X)).symm

/-- **Unitary block form of the fixed points of a unital Kraus map.** Let $E$ be a unital
Kraus map on $M_{D}(\mathbb{C})$ whose adjoint has a positive definite fixed point $\rho$.
Then there are $n \in \mathbb{N}$, positive dimensions $d_k$ and multiplicities $m_k$ with
$\sum_k d_k m_k = D$, and a unitary $U$ such that a matrix $X$ satisfies $E(X) = X$
exactly when
$$U^{\dagger} X U \;=\; \bigoplus_{k} \mathbf{1}_{m_k} \otimes B_k$$
for some matrices $B_k \in M_{d_k}(\mathbb{C})$. This is
`Kraus.adjointFixedPoints_blockDiagonal_iff` with the roles of the map and its adjoint
exchanged: the fixed points of the unital map $E$ form a star-subalgebra (Theorem 6.12
of *Quantum Channels & Operations*, Wolf 2012, in the Kraus case of the Schwarz
hypothesis), and the positive definite fixed point of the
adjoint removes the zero block from the block representation of Equation (1.39) there,
the
unital case invoked by Theorem 6.14 of *Quantum Channels & Operations* (Wolf 2012). -/
theorem fixedPoints_blockDiagonal_iff
    (K : Fin d → Mat) (h_unital : IsUnital K) {ρ : Mat}
    (hρ : ρ.PosDef) (hρ_fix : adjointMap K ρ = ρ) :
    ∃ (n : ℕ) (dims mult : Fin n → ℕ)
      (e : ((k : Fin n) × (Fin (mult k) × Fin (dims k))) ≃ Fin D) (U : Mat),
      U ∈ Matrix.unitaryGroup (Fin D) ℂ ∧ (∀ k, 0 < dims k) ∧ (∀ k, 0 < mult k) ∧
        ∀ X : Mat, map K X = X ↔
          ∃ B : ∀ k, Matrix (Fin (dims k)) (Fin (dims k)) ℂ,
            star U * X * U = Matrix.reindex e e
              (Matrix.blockDiagonal' fun k =>
                (1 : Matrix (Fin (mult k)) (Fin (mult k)) ℂ) ⊗ₖ B k) := by
  obtain ⟨n, dims, mult, e, U, hU, hdims, hmult, hiff⟩ :=
    (fixedPointsStarSubalgebra (D := D) K h_unital hρ
      hρ_fix).exists_unitary_conj_blockDiagonal_iff
  refine ⟨n, dims, mult, e, U, hU, hdims, hmult, fun X => Iff.trans ?_ (hiff X)⟩
  exact ((mem_fixedPointsStarSubalgebra K h_unital hρ hρ_fix X).trans
    (mem_fixedPoints K X)).symm

end Kraus

end BlockForm
