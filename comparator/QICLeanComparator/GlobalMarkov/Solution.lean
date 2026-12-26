/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.GlobalMarkov
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval

/-!
# The global Markov property of quantum Gibbs states: proof

The definitions repeat those of the challenge. They are identified with the definitions of the
library, and the three theorems become those of
`QICLean.ManyBody.Entropy.GibbsMarkov.GlobalMarkov`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace GlobalMarkov

/-! ### Boxes in the integer lattice -/

/-- The finite box `∏ₖ [aₖ, bₖ]` in `ℤ^D`. -/
def integerBox {D : ℕ} (a b : Fin D → ℤ) : Finset (Fin D → ℤ) :=
  Fintype.piFinset fun k ↦ Finset.Icc (a k) (b k)

/-- The `ℓ¹` distance on `ℤ^D`, which is the path distance of the nearest-neighbor graph. -/
def l1Dist {D : ℕ} (x y : Fin D → ℤ) : ℕ :=
  ∑ k, (x k - y k).natAbs

/-- The inner boundary `∂A`: the sites of `A` with a nearest neighbor in the box outside `A`. -/
def boundary {D : ℕ} {a b : Fin D → ℤ} (A : Finset (integerBox a b)) : Finset (integerBox a b) :=
  A.filter fun x ↦ ∃ y : integerBox a b, y ∉ A ∧ l1Dist x.val y.val = 1

/-- The distance `min_{x ∈ A, y ∈ C} ‖x - y‖₁` between two regions, `0` if one of them is empty. -/
def regionDist {D : ℕ} {a b : Fin D → ℤ} (A C : Finset (integerBox a b)) : ℕ :=
  if h : (A ×ˢ C).Nonempty then (A ×ˢ C).inf' h fun p ↦ l1Dist p.1.val p.2.val else 0

/-! ### Density matrices, entropy and Gibbs states -/

section States

variable {n : Type*} [Fintype n]

/-- A **density matrix**: positive semidefinite with trace one. -/
def IsDensityMatrix (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

variable [DecidableEq n]

/-- The **von Neumann entropy** `S(ρ) = -∑ᵢ λᵢ log λᵢ` of a Hermitian matrix with eigenvalues `λᵢ`
(natural logarithm, `0 log 0 = 0`). For a density matrix it is `-tr (ρ log ρ)`. -/
noncomputable def entropy {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) : ℝ :=
  ∑ i, Real.negMulLog (hρ.eigenvalues i)

/-- The **relative entropy** `D(ρ ‖ σ) = tr (ρ (log ρ - log σ))` of a density matrix `ρ` and a
positive definite matrix `σ`. It is used here only for a Gibbs state `σ`. -/
noncomputable def relativeEntropy (ρ σ : Matrix n n ℂ) : ℝ :=
  (ρ * (CFC.log ρ - CFC.log σ)).trace.re

/-- The **Gibbs state** `exp (-β H) / tr (exp (-β H))` at inverse temperature `β`. -/
noncomputable def gibbsState (β : ℝ) (H : Matrix n n ℂ) : Matrix n n ℂ :=
  (NormedSpace.exp (-β • H)).trace⁻¹ • NormedSpace.exp (-β • H)

/-- The Gibbs state of a Hermitian matrix is Hermitian. -/
theorem gibbsState_isHermitian (β : ℝ) {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (gibbsState β H).IsHermitian := by
  have hE : (NormedSpace.exp (-β • H)).IsHermitian :=
    IsHermitian.exp (by rw [IsHermitian, conjTranspose_smul, star_trivial, hH.eq])
  rw [gibbsState, IsHermitian, conjTranspose_smul, star_inv₀, ← trace_conjTranspose, hE.eq]

/-- The free energy `F(ρ) = β tr (ρ H) - S(ρ)`, in units of the temperature. -/
noncomputable def freeEnergy (β : ℝ) (H : Matrix n n ℂ) {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    ℝ :=
  β * (ρ * H).trace.re - entropy hρ

/-- The infimum of the free energy over all density matrices. -/
noncomputable def optimalFreeEnergy (β : ℝ) (H : Matrix n n ℂ) : ℝ :=
  sInf {F | ∃ (ρ : Matrix n n ℂ) (hρ : IsDensityMatrix ρ), F = freeEnergy β H hρ.1.isHermitian}

end States

/-! ### Systems of sites -/

section Sites

variable {V : Type*} {X : V → Type*}

/-- An operator is supported on the region `D` when it acts as the identity on the other sites: its
entry between two configurations vanishes if they differ outside `D`, and otherwise depends only
on their restrictions to `D`. -/
def IsSupportedOn (A : Matrix (∀ v, X v) (∀ v, X v) ℂ) (D : Finset V) : Prop :=
  (∀ σ τ, (∃ v ∉ D, σ v ≠ τ v) → A σ τ = 0) ∧
    ∀ σ τ σ' τ', (∀ v ∈ D, σ v = σ' v) → (∀ v ∈ D, τ v = τ' v) →
      (∀ v ∉ D, σ v = τ v) → (∀ v ∉ D, σ' v = τ' v) → A σ τ = A σ' τ'

variable (X) in
/-- The configurations of the region `R`. -/
abbrev RegionConfig (R : Finset V) := (v : {v // v ∈ R}) → X v

variable [DecidableEq V]

/-- The configuration equal to `x` on `R` and to `y` outside `R`. -/
def glue {R : Finset V} (x : RegionConfig X R) (y : (v : {v // v ∉ R}) → X v) (v : V) : X v :=
  if h : v ∈ R then x ⟨v, h⟩ else y ⟨v, h⟩

/-- For `R ⊆ T`, the configuration of `T` equal to `x` on `R` and to `y` on `T \ R`. -/
def glueIn {R T : Finset V} (x : RegionConfig X R) (y : RegionConfig X (T \ R)) :
    RegionConfig X T :=
  fun v ↦ if h : v.val ∈ R then x ⟨v, h⟩ else y ⟨v, Finset.mem_sdiff.mpr ⟨v.property, h⟩⟩

variable [∀ v, Fintype (X v)]

/-- The reduced matrix on `R` of a matrix on `T ⊇ R`: the partial trace over the sites of
`T \ R`. -/
def restrict {T : Finset V} (R : Finset V) (ω : Matrix (RegionConfig X T) (RegionConfig X T) ℂ) :
    Matrix (RegionConfig X R) (RegionConfig X R) ℂ :=
  Matrix.of fun x x' ↦ ∑ y : RegionConfig X (T \ R), ω (glueIn x y) (glueIn x' y)

omit [DecidableEq V] in
/-- A sum of Hermitian matrix entries over a common index is Hermitian. -/
theorem isHermitian_sum_entries {m n k : Type*} [Fintype k] {ρ : Matrix m m ℂ}
    (hρ : ρ.IsHermitian) (f : n → k → m) :
    (Matrix.of fun x x' ↦ ∑ y, ρ (f x y) (f x' y)).IsHermitian := by
  ext x x'
  simp only [conjTranspose_apply, of_apply, star_sum]
  exact Finset.sum_congr rfl fun y _ ↦ hρ.apply _ _

/-- The reduced matrix of a Hermitian matrix is Hermitian. -/
theorem restrict_isHermitian {T : Finset V} (R : Finset V)
    {ω : Matrix (RegionConfig X T) (RegionConfig X T) ℂ} (hω : ω.IsHermitian) :
    (restrict R ω).IsHermitian :=
  isHermitian_sum_entries hω glueIn

variable [Fintype V]

/-- The reduced matrix `ρ_R` of a matrix on the whole system: the partial trace over the sites
outside `R`. -/
def reduce (R : Finset V) (ρ : Matrix (∀ v, X v) (∀ v, X v) ℂ) :
    Matrix (RegionConfig X R) (RegionConfig X R) ℂ :=
  Matrix.of fun x x' ↦ ∑ y : (v : {v // v ∉ R}) → X v, ρ (glue x y) (glue x' y)

/-- The reduced matrix of a Hermitian matrix is Hermitian. -/
theorem reduce_isHermitian (R : Finset V) {ρ : Matrix (∀ v, X v) (∀ v, X v) ℂ}
    (hρ : ρ.IsHermitian) : (reduce R ρ).IsHermitian :=
  isHermitian_sum_entries hρ glue

/-- The expectation in the density matrix `ω` on `R` of an operator `O = O_R ⊗ 1` supported on `R`,
that is, `tr (ω O_R)`. The matrix `O_R` is the reduced matrix of `O` divided by the dimension of the
other sites. -/
noncomputable def expectation {R : Finset V} (ω : Matrix (RegionConfig X R) (RegionConfig X R) ℂ)
    (O : Matrix (∀ v, X v) (∀ v, X v) ℂ) : ℝ :=
  (ω * ((Fintype.card ((v : {v // v ∉ R}) → X v) : ℂ)⁻¹ • reduce R O)).trace.re

variable [∀ v, DecidableEq (X v)]

/-- The **conditional mutual information** `I(A : C | B) = S(ρ_AB) + S(ρ_BC) - S(ρ_B) - S(ρ)` of a
matrix `ρ` on a system partitioned into the regions `A`, `B` and `C`. -/
noncomputable def conditionalMutualInfo {ρ : Matrix (∀ v, X v) (∀ v, X v) ℂ} (hρ : ρ.IsHermitian)
    (A B C : Finset V) : ℝ :=
  entropy (reduce_isHermitian (A ∪ B) hρ) + entropy (reduce_isHermitian (B ∪ C) hρ) -
    entropy (reduce_isHermitian B hρ) - entropy hρ

/-- The regions `A`, `B` and `C` are pairwise disjoint and cover the system. -/
structure IsTripartition (A B C : Finset V) : Prop where
  /-- `A` and `B` are disjoint. -/
  disjoint_AB : Disjoint A B
  /-- `A` and `C` are disjoint. -/
  disjoint_AC : Disjoint A C
  /-- `B` and `C` are disjoint. -/
  disjoint_BC : Disjoint B C
  /-- Every site lies in one of the regions. -/
  union_eq_univ : A ∪ B ∪ C = Finset.univ

/-- The free energy of the **Markov entropy decomposition**, for matrices `ω` on `A ∪ B` and `ω'` on
`B ∪ C` and a Hamiltonian `H_L + H_R`:
`β (ω(H_L) + ω'(H_R)) - (S(ω) + S(ω') - S(ω_B))`. -/
noncomputable def markovFreeEnergy {A B C : Finset V} (β : ℝ)
    (HL HR : Matrix (∀ v, X v) (∀ v, X v) ℂ)
    {ω : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ}
    {ω' : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ}
    (hω : ω.IsHermitian) (hω' : ω'.IsHermitian) : ℝ :=
  β * (expectation ω HL + expectation ω' HR) -
    (entropy hω + entropy hω' - entropy (restrict_isHermitian B hω))

/-- The infimum of the free energy of the Markov entropy decomposition over the pairs of density
matrices on `A ∪ B` and `B ∪ C` with the same reduced matrix on `B`. -/
noncomputable def optimalMarkovFreeEnergy (A B C : Finset V) (β : ℝ)
    (HL HR : Matrix (∀ v, X v) (∀ v, X v) ℂ) : ℝ :=
  sInf {F | ∃ (ω : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ)
    (ω' : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ)
    (hω : IsDensityMatrix ω) (hω' : IsDensityMatrix ω'), restrict B ω = restrict B ω' ∧
      F = markovFreeEnergy β HL HR hω.1.isHermitian hω'.1.isHermitian}

end Sites

/-- The terms `h i` on the regions `S i` of a box form a **local Hamiltonian** of range `r` and
strength `J`: they are Hermitian, the regions have `ℓ¹`-diameter at most `r`, and at every site the
operator norms of the terms acting on it sum to at most `J`. -/
structure IsLocalHamiltonian {D : ℕ} {a b : Fin D → ℤ} {X : integerBox a b → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] (r : ℕ) (J : ℝ)
    (S : ι → Finset (integerBox a b)) (h : ι → Matrix (∀ v, X v) (∀ v, X v) ℂ) : Prop where
  /-- The term `h i` acts on the region `S i`. -/
  supported : ∀ i, IsSupportedOn (h i) (S i)
  /-- The terms are Hermitian. -/
  hermitian : ∀ i, (h i).IsHermitian
  /-- The regions have diameter at most `r`. -/
  diam_le : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r
  /-- The strength at every site is at most `J`. -/
  strength_le : ∀ x, ∑ i with x ∈ S i, ‖h i‖ ≤ J

/-- The Hamiltonian `∑ᵢ hᵢ` of a local Hamiltonian is Hermitian. -/
theorem IsLocalHamiltonian.isHermitian_sum {D : ℕ} {a b : Fin D → ℤ} {X : integerBox a b → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {r : ℕ} {J : ℝ}
    {S : ι → Finset (integerBox a b)} {h : ι → Matrix (∀ v, X v) (∀ v, X v) ℂ}
    (hh : IsLocalHamiltonian r J S h) : (∑ i, h i).IsHermitian := by
  rw [IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (hh.hermitian i).eq

/-! ### Comparison with the definitions of the library -/

section Comparison

private theorem gibbsState_eq {n : Type*} [Fintype n] [DecidableEq n] (β : ℝ) {H : Matrix n n ℂ}
    (hH : H.IsHermitian) : gibbsState β H = ManyBody.GlobalMarkov.gibbsState β H := by
  have hE : (NormedSpace.exp (-β • H)).IsHermitian :=
    IsHermitian.exp (by rw [IsHermitian, conjTranspose_smul, star_trivial, hH.eq])
  have ht : (NormedSpace.exp (-β • H)).trace = ((NormedSpace.exp (-β • H)).trace.re : ℂ) :=
    (Complex.conj_eq_iff_re.mp (by
      rw [← Complex.star_def, ← trace_conjTranspose, hE.eq])).symm
  rw [gibbsState, ManyBody.GlobalMarkov.gibbsState, ht, ← Complex.ofReal_inv, Complex.coe_smul]

private theorem entropy_congr {n : Type*} [Fintype n] [DecidableEq n] {ρ σ : Matrix n n ℂ}
    (h : ρ = σ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    entropy hρ = vonNeumannEntropy σ hσ := by
  subst h
  rfl

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]

private theorem reduce_eq (R : Finset V) (ρ : Matrix (∀ v, X v) (∀ v, X v) ℂ) :
    reduce R ρ = ManyBody.regionMatrix ρ R :=
  rfl

private theorem restrict_right_eq {A B : Finset V} (hAB : Disjoint A B)
    (ω : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ) :
    restrict B ω = ManyBody.GlobalMarkov.restrictRight hAB ω := by
  ext x x'
  have hA : (A ∪ B) \ B = A := Finset.union_sdiff_cancel_right hAB
  have hglue (x : RegionConfig X B) (y : RegionConfig X ((A ∪ B) \ B)) : glueIn x y =
      (ManyBody.regionUnionEquiv hAB).symm (ManyBody.configurationCongr X hA y, x) := by
    refine (Equiv.symm_apply_eq _).mpr (Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_)) |>.symm
    · simp [glueIn, Finset.disjoint_left.mp hAB v.property]
    · simp [glueIn, v.property]
  simp only [restrict, of_apply, hglue]
  exact (ManyBody.configurationCongr X hA).sum_comp fun y ↦
    ω ((ManyBody.regionUnionEquiv hAB).symm (y, x)) ((ManyBody.regionUnionEquiv hAB).symm (y, x'))

private theorem restrict_left_eq {B C : Finset V} (hBC : Disjoint B C)
    (ω : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ) :
    restrict B ω = ManyBody.GlobalMarkov.restrictLeft hBC ω := by
  ext x x'
  have hC : (B ∪ C) \ B = C := Finset.union_sdiff_cancel_left hBC
  have hglue (x : RegionConfig X B) (y : RegionConfig X ((B ∪ C) \ B)) : glueIn x y =
      (ManyBody.regionUnionEquiv hBC).symm (x, ManyBody.configurationCongr X hC y) := by
    refine (Equiv.symm_apply_eq _).mpr (Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_)) |>.symm
    · simp [glueIn, v.property]
    · simp [glueIn, Finset.disjoint_right.mp hBC v.property]
  simp only [restrict, of_apply, hglue]
  exact (ManyBody.configurationCongr X hC).sum_comp fun y ↦
    ω ((ManyBody.regionUnionEquiv hBC).symm (x, y)) ((ManyBody.regionUnionEquiv hBC).symm (x', y))

variable [∀ v, DecidableEq (X v)]

private theorem expectation_eq {R : Finset V} (ω : Matrix (RegionConfig X R) (RegionConfig X R) ℂ)
    (O : Matrix (∀ v, X v) (∀ v, X v) ℂ) :
    expectation ω O = ManyBody.GlobalMarkov.regionExpect R ω O := by
  rw [expectation, ManyBody.GlobalMarkov.regionExpect, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, reduce_eq, trace_mul_comm ω,
    trace_mul_comm (ManyBody.place R ω), ManyBody.GlobalMarkov.trace_mul_place]

private theorem optimalMarkovFreeEnergy_eq {A B C : Finset V} (hAB : Disjoint A B)
    (hBC : Disjoint B C) (β : ℝ) (HL HR : Matrix (∀ v, X v) (∀ v, X v) ℂ) :
    optimalMarkovFreeEnergy A B C β HL HR =
      ManyBody.GlobalMarkov.optimalMedFreeEnergy β HL HR hAB hBC := by
  have key {ω : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ}
      {ω' : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ} (hω : ω.IsHermitian)
      (hω' : ω'.IsHermitian) : markovFreeEnergy β HL HR hω hω' =
        ManyBody.GlobalMarkov.medFreeEnergy β HL HR hAB ω ω' hω hω' := by
    rw [markovFreeEnergy, ManyBody.GlobalMarkov.medFreeEnergy, expectation_eq, expectation_eq,
      entropy_congr (restrict_right_eq hAB ω) _
        (Matrix.partialTraceLeft_isHermitian (hω.submatrix _))]
    rfl
  refine congrArg sInf (Set.ext fun F ↦ ⟨?_, ?_⟩)
  · rintro ⟨ω, ω', hω, hω', hB, rfl⟩
    exact ⟨ω, ω', ⟨hω, hω', by rw [← restrict_right_eq, ← restrict_left_eq, hB]⟩,
      key hω.1.isHermitian hω'.1.isHermitian⟩
  · rintro ⟨ω, ω', ⟨hω, hω', hB⟩, rfl⟩
    exact ⟨ω, ω', hω, hω', by rw [restrict_right_eq hAB, restrict_left_eq hBC, hB],
      (key hω.1.isHermitian hω'.1.isHermitian).symm⟩

end Comparison

/-! ### The theorems -/

/-- **Decay of the conditional mutual information in Gibbs states** (Kim, Theorem 1). At every
temperature the conditional mutual information `I(A : C | B)` of the Gibbs state decays
exponentially in the distance of `A` and `C`, with a prefactor proportional to the boundary of `A`
and with constants that depend only on the dimension `D`, the local dimension `d` and the range
`r`. -/
theorem conditionalMutualInfo_gibbsState_le (D d r : ℕ) (hr : 1 ≤ r) :
    ∃ M > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (a b : Fin D → ℤ) (X : integerBox a b → Type)
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]
      (A B C : Finset (integerBox a b)) {ι : Type} [Fintype ι] (S : ι → Finset (integerBox a b))
      (h : ι → Matrix (∀ v, X v) (∀ v, X v) ℂ) (β J : ℝ), (∀ v, Fintype.card (X v) ≤ d) →
      IsTripartition A B C → (hh : IsLocalHamiltonian r J S h) → 0 ≤ β → 0 ≤ J →
      conditionalMutualInfo (gibbsState_isHermitian β hh.isHermitian_sum) A B C ≤
        M * (1 + β * J) * (boundary A).card *
          (β * J / (1 + β * J)) ^ (c * (regionDist A C : ℝ)) := by
  obtain ⟨M, hM, c, hc, H⟩ :=
    ManyBody.GlobalMarkov.gibbsState_conditionalMutualInformation_le D d r hr
  refine ⟨M, hM, c, hc, fun a b X iF iD iN A B C ι _ S h β J hd hP hh hβ hJ ↦ ?_⟩
  let _ : ∀ v : ManyBody.integerBox a b, Fintype (X v) := iF
  let _ : ∀ v : ManyBody.integerBox a b, DecidableEq (X v) := iD
  let Φ : ManyBody.Interaction X S := ⟨h, hh.supported⟩
  have key := @H a b X iF iD iN A B C ι _ S Φ β J hd
    ⟨hP.disjoint_AB, hP.disjoint_AC, hP.disjoint_BC, hP.union_eq_univ⟩
    ⟨hh.hermitian, hh.diam_le, hh.strength_le⟩ hβ hJ
  have hcmi {ρ σ : Matrix (∀ v, X v) (∀ v, X v) ℂ} (e : ρ = σ) (hρ : ρ.IsHermitian)
      (hσ : σ.IsHermitian) : conditionalMutualInfo hρ A B C =
        ManyBody.GlobalMarkov.mixedCMI σ hσ A B C := by
    subst e
    rfl
  exact (hcmi (gibbsState_eq β hh.isHermitian_sum) _ _).trans_le key

/-- **Conditional mutual information of arbitrary states** (Kim, Theorem 2). For every density
matrix `ρ`, the conditional mutual information exceeds the relative entropy of `ρ` to the Gibbs
state by at most the bound of Theorem 1. -/
theorem conditionalMutualInfo_le_relativeEntropy_add (D d r : ℕ) (hr : 1 ≤ r) :
    ∃ M > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (a b : Fin D → ℤ) (X : integerBox a b → Type)
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]
      (A B C : Finset (integerBox a b)) {ι : Type} [Fintype ι] (S : ι → Finset (integerBox a b))
      (h : ι → Matrix (∀ v, X v) (∀ v, X v) ℂ) (β J : ℝ), (∀ v, Fintype.card (X v) ≤ d) →
      IsTripartition A B C → IsLocalHamiltonian r J S h → 0 ≤ β → 0 ≤ J →
      ∀ (ρ : Matrix (∀ v, X v) (∀ v, X v) ℂ) (hρ : IsDensityMatrix ρ),
        conditionalMutualInfo hρ.1.isHermitian A B C ≤
          relativeEntropy ρ (gibbsState β (∑ i, h i)) +
            M * (1 + β * J) * (boundary A).card *
              (β * J / (1 + β * J)) ^ (c * (regionDist A C : ℝ)) := by
  obtain ⟨M, hM, c, hc, H⟩ :=
    ManyBody.GlobalMarkov.conditionalMutualInformation_le_relativeEntropy_add D d r hr
  refine ⟨M, hM, c, hc, fun a b X iF iD iN A B C ι _ S h β J hd hP hh hβ hJ ρ hρ ↦ ?_⟩
  rw [gibbsState_eq β hh.isHermitian_sum]
  let _ : ∀ v : ManyBody.integerBox a b, Fintype (X v) := iF
  let _ : ∀ v : ManyBody.integerBox a b, DecidableEq (X v) := iD
  let Φ : ManyBody.Interaction X S := ⟨h, hh.supported⟩
  exact @H a b X iF iD iN A B C ι _ S Φ β J hd
    ⟨hP.disjoint_AB, hP.disjoint_AC, hP.disjoint_BC, hP.union_eq_univ⟩
    ⟨hh.hermitian, hh.diam_le, hh.strength_le⟩ hβ hJ ρ hρ

/-- **Accuracy of the Markov entropy decomposition** (Kim, Theorem 3). If `A` and `C` are farther
apart than the range, `H_L` is the sum of the terms on regions inside `A ∪ B`, and `H_R` is the sum
of the other terms, then the free energy exceeds that of the Markov entropy decomposition by at most
the bound of Theorem 1. -/
theorem optimalFreeEnergy_sub_optimalMarkovFreeEnergy_le (D d r : ℕ) (hr : 1 ≤ r) :
    ∃ M > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (a b : Fin D → ℤ) (X : integerBox a b → Type)
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]
      (A B C : Finset (integerBox a b)) {ι : Type} [Fintype ι] (S : ι → Finset (integerBox a b))
      (h : ι → Matrix (∀ v, X v) (∀ v, X v) ℂ) (β J : ℝ), (∀ v, Fintype.card (X v) ≤ d) →
      IsTripartition A B C → r < regionDist A C → IsLocalHamiltonian r J S h → 0 ≤ β → 0 ≤ J →
      let HL := ∑ i with S i ⊆ A ∪ B, h i
      let HR := (∑ i, h i) - HL
      optimalFreeEnergy β (∑ i, h i) - optimalMarkovFreeEnergy A B C β HL HR ≤
        M * (1 + β * J) * (boundary A).card *
          (β * J / (1 + β * J)) ^ (c * (regionDist A C : ℝ)) := by
  obtain ⟨M, hM, c, hc, H⟩ := ManyBody.GlobalMarkov.med_freeEnergy_gap_le D d r hr
  refine ⟨M, hM, c, hc, fun a b X iF iD iN A B C ι _ S h β J hd hP hdist hh hβ hJ ↦ ?_⟩
  dsimp only
  rw [optimalMarkovFreeEnergy_eq hP.disjoint_AB hP.disjoint_BC]
  let _ : ∀ v : ManyBody.integerBox a b, Fintype (X v) := iF
  let _ : ∀ v : ManyBody.integerBox a b, DecidableEq (X v) := iD
  let Φ : ManyBody.Interaction X S := ⟨h, hh.supported⟩
  exact @H a b X iF iD iN A B C ι _ S Φ β J hd
    ⟨hP.disjoint_AB, hP.disjoint_AC, hP.disjoint_BC, hP.union_eq_univ⟩ hdist
    ⟨hh.hermitian, hh.diam_le, hh.strength_le⟩ hβ hJ

end GlobalMarkov
