/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import QICLean.Init.EmptyIndex
import QICLean.Algebra.Combinatorics.FinSum
import QICLean.Algebra.Unitary.MatrixGramUnitary
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Tactic.NormNum.BigOperators

/-!
# Wolf Chapter 2 representation corollaries (Propositions 2.2–2.4)

This file formalises the remaining Chapter 2 representation corollaries from
Wolf's *Quantum Channels & Operations: Guided Tour*:

* **Proposition 2.2, sandwich-sum specialization** — every sesquilinear sandwich
  `A * X * Bᴴ` decomposes as a signed complex combination of four single-Kraus
  terms, by the polarization identity of Wolf Chapter 1
  (`Notes/WolfNoteTexSource/ch01_deconstructing_quantum.tex`, lines 586–591).
  Any linear map expressible as `∑ᵢ Aᵢ * X * Bᵢᴴ` is therefore a complex linear
  combination of CP maps. Proposition 2.2 for an arbitrary linear map between
  matrix algebras of possibly different dimensions is proved in
  `QICLean/Channel/Choi/Jamiolkowski.lean`.
* **Proposition 2.3** — no information without disturbance: any linear map fixing
  every rank-one self-outer-product is the identity. In particular, a
  quantum channel that leaves every pure state invariant is the identity.
* **Proposition 2.4** — equivalence of ensembles (Hughston–Jozsa–Wootters, Wolf Eq. (2.10)): two
  pure-state ensembles are related by an isometric mixing matrix iff they
  induce the same density operator. Both directions are formalised.

## Main results

* `WolfProps.polarization_sandwich` — the Chapter 1 polarization identity in
  sandwich form.
* `WolfProps.cp_decomposition_of_sandwich_sum` — Proposition 2.2 for sandwich
  sums: every `∑ᵢ Aᵢ * X * Bᵢᴴ` is a signed ℂ-linear combination of CP maps.
* `WolfProps.vecMulVec_star_eq_polarization` — polarization of rank-one
  outer products into rank-one self-outer-products.
* `WolfProps.exists_eq_smul_id_of_maps_rankOne_to_span` — a linear map preserving
  every rank-one self-outer-product ray is a scalar multiple of the identity.
* `WolfProps.linearMap_eq_of_eq_on_rankOne` — two linear maps from a full matrix
  algebra into any complex module that agree on every `vecMulVec v (star v)`
  are equal.
* `WolfProps.linearMap_eq_id_of_fixes_rankOne` — Proposition 2.3: a linear map
  fixing every `vecMulVec v (star v)`, in particular a quantum channel fixing every
  pure-state projector, is the identity.
* `WolfProps.pureEnsembleDensity_eq_of_isometric_mixing` — Proposition 2.4
  (sufficient direction): isometric mixing preserves the density operator.
* `WolfProps.exists_isometric_mixing_of_pureEnsembleDensity_eq` — Proposition 2.4
  (necessary direction, HJW converse): equal densities force an isometric
  mixing matrix between the two ensembles.
* `WolfProps.pureEnsembleDensity_eq_iff_exists_isometric_mixing` — Proposition 2.4
  stated as an iff.

## Design notes

The sandwich polarization is proved at the entry level by reducing to a
scalar polarization identity in `ℂ` (which is closed by
`linear_combination`). The Proposition 2.3 reduction chain exploits the fact that
rank-one outer products span `M_D(ℂ)` over `ℂ`, obtained by specializing
the rank-one polarization to standard-basis vectors. The Proposition 2.4
sufficient direction is a direct algebraic computation matching the
abstract Kraus-freedom sufficient-direction lemma
`kraus_same_map_of_isometry_combination`; the HJW converse is the fact that
matrices with the same Gram matrix differ by an isometry.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Propositions 2.2–2.4][Wolf2012QChannels]
-/

@[expose] public section

open scoped Matrix
open Matrix Finset BigOperators

variable {D : ℕ}

namespace WolfProps

/-! ### Scalar polarization -/

/-- Scalar polarization identity used entry-wise to prove the sandwich
polarization. For any four complex numbers `α β γ δ`,

  `4 · α · (star δ) = (α+β)(star γ + star δ) - (α-β)(star γ - star δ)
     + I · (α + I·β)(star γ - I·star δ) - I · (α - I·β)(star γ + I·star δ).`

This is the sesquilinear polarization of `(α, γ) ↦ α · star δ` along
`(β, δ)`, after substituting `I * I = -1`. -/
private theorem scalar_polarization (α β γ δ : ℂ) :
    (4 : ℂ) * (α * star δ) =
      (α + β) * (star γ + star δ) - (α - β) * (star γ - star δ) +
        Complex.I * ((α + Complex.I * β) *
          (star γ + (-Complex.I) * star δ)) -
        Complex.I * ((α - Complex.I * β) *
          (star γ + Complex.I * star δ)) := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (2 * α * star δ - 2 * β * star γ) * hI

/-! ### Sandwich polarization -/

/-- **Polarization identity in sandwich form** (Wolf, Chapter 1,
`Notes/WolfNoteTexSource/ch01_deconstructing_quantum.tex`, lines 586–591). The
sesquilinear sandwich `A * X * Bᴴ` decomposes as a signed ℂ-linear combination
of four single-Kraus terms `K X Kᴴ`:

  `4 • (A X Bᴴ) = (A+B) X (A+B)ᴴ - (A-B) X (A-B)ᴴ
      + I • (A + I•B) X (A + I•B)ᴴ - I • (A - I•B) X (A - I•B)ᴴ`.

Each summand `K X Kᴴ` on the right is manifestly completely positive (it has
`K` as a one-element Kraus family), so this identity expresses every
sesquilinear sandwich as a complex linear combination of single-Kraus maps. -/
theorem polarization_sandwich (A B X : Matrix (Fin D) (Fin D) ℂ) :
    (4 : ℂ) • (A * X * Bᴴ) =
      ((A + B) * X * (A + B)ᴴ) - ((A - B) * X * (A - B)ᴴ) +
        Complex.I • ((A + Complex.I • B) * X * (A + Complex.I • B)ᴴ) -
        Complex.I • ((A - Complex.I • B) * X * (A - Complex.I • B)ᴴ) := by
  ext a b
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.conjTranspose_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  have pw : ∀ x i : Fin D,
      4 * (A a i * X i x * star (B b x)) =
        ((A a i + B a i) * X i x * star (A b x + B b x)) -
          ((A a i - B a i) * X i x * star (A b x - B b x)) +
          Complex.I * ((A a i + Complex.I * B a i) * X i x *
              star (A b x + Complex.I * B b x)) -
          Complex.I * ((A a i - Complex.I * B a i) * X i x *
              star (A b x - Complex.I * B b x)) := by
    intro x i
    have h := scalar_polarization (A a i) (B a i) (A b x) (B b x)
    simp only [star_add, star_sub, StarMul.star_mul,
      (show (star Complex.I : ℂ) = -Complex.I from Complex.conj_I)]
    linear_combination (X i x) * h
  calc ∑ x : Fin D, ∑ i : Fin D, 4 * (A a i * X i x * star (B b x))
      = ∑ x : Fin D, ∑ i : Fin D,
          (((A a i + B a i) * X i x * star (A b x + B b x)) -
            ((A a i - B a i) * X i x * star (A b x - B b x)) +
            Complex.I * ((A a i + Complex.I * B a i) * X i x *
                star (A b x + Complex.I * B b x)) -
            Complex.I * ((A a i - Complex.I * B a i) * X i x *
                star (A b x - Complex.I * B b x))) :=
        Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => pw _ _
    _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- **Proposition 2.2 (Wolf), sandwich-sum specialization**. Every map expressible as
`T(X) = ∑ᵢ Aᵢ * X * Bᵢᴴ` has the explicit ℂ-linear CP-decomposition

  `4 • T(X) = ∑ᵢ (Aᵢ+Bᵢ) X (Aᵢ+Bᵢ)ᴴ - ∑ᵢ (Aᵢ-Bᵢ) X (Aᵢ-Bᵢ)ᴴ
      + I • ∑ᵢ (Aᵢ + I•Bᵢ) X (Aᵢ + I•Bᵢ)ᴴ
      - I • ∑ᵢ (Aᵢ - I•Bᵢ) X (Aᵢ - I•Bᵢ)ᴴ`,

where each of the four sums is a completely positive map. -/
theorem cp_decomposition_of_sandwich_sum
    {ι : Type*} [Fintype ι] (A B : ι → Matrix (Fin D) (Fin D) ℂ)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    (4 : ℂ) • (∑ i, A i * X * (B i)ᴴ) =
      (∑ i, (A i + B i) * X * (A i + B i)ᴴ)
        - (∑ i, (A i - B i) * X * (A i - B i)ᴴ)
        + Complex.I •
            (∑ i, (A i + Complex.I • B i) * X * (A i + Complex.I • B i)ᴴ)
        - Complex.I •
            (∑ i, (A i - Complex.I • B i) * X * (A i - Complex.I • B i)ᴴ) := by
  simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => polarization_sandwich (A i) (B i) X

/-! ### Proposition 2.3: no information without disturbance -/

/-- **Rank-one polarization identity**: every outer product `u · star v`
is a signed ℂ-linear combination of four rank-one self-outer-products. -/
theorem vecMulVec_star_eq_polarization (u v : Fin D → ℂ) :
    (4 : ℂ) • (Matrix.vecMulVec u (star v)) =
      Matrix.vecMulVec (u + v) (star (u + v))
        - Matrix.vecMulVec (u - v) (star (u - v))
        + Complex.I •
            Matrix.vecMulVec (u + Complex.I • v) (star (u + Complex.I • v))
        - Complex.I •
            Matrix.vecMulVec (u - Complex.I • v) (star (u - Complex.I • v)) := by
  ext a b
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.sub_apply,
    Matrix.add_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.star_apply, smul_eq_mul]
  have h := scalar_polarization (u a) (v a) (u b) (v b)
  simp only [star_add, star_sub, StarMul.star_mul,
    (show (star Complex.I : ℂ) = -Complex.I from Complex.conj_I)]
  linear_combination h

/-- A complex-linear endomorphism of matrices which preserves every ray spanned
by a rank-one self-outer-product is a scalar multiple of the identity.

If $P_v=vv^*$ and $T(P_v)=c_vP_v$, then the parallelogram identity
$P_{e_i+e_j}+P_{e_i-e_j}=2P_{e_i}+2P_{e_j}$ forces
$c_{e_i}=c_{e_j}$ for all $i\ne j$.  The analogous identity for
$e_i\pm\mathrm{i}e_j$ controls the imaginary off-diagonal entries.  Rank-one
polarization then extends the common scalar coefficient to all matrix units. -/
theorem exists_eq_smul_id_of_maps_rankOne_to_span
    (T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (hT : ∀ v : Fin D → ℂ, ∃ c : ℂ,
      T (Matrix.vecMulVec v (star v)) = c • Matrix.vecMulVec v (star v)) :
    ∃ c : ℂ, T = c • LinearMap.id := by
  classical
  by_cases hD : D = 0
  · subst D
    exact ⟨0, Subsingleton.elim _ _⟩
  choose c hc using hT
  let e : Fin D → Fin D → ℂ := fun i ↦ Pi.single i 1
  let P : (Fin D → ℂ) → Matrix (Fin D) (Fin D) ℂ :=
    fun v ↦ Matrix.vecMulVec v (star v)
  have hphase (i j : Fin D) (hij : i ≠ j) (z : ℂ) (hz : z * star z = 1) :
      c (e i + z • e j) = c (e i) ∧ c (e i - z • e j) = c (e i) ∧ c (e j) = c (e i) := by
    have hpar : P (e i + z • e j) + P (e i - z • e j) =
        (2 : ℂ) • P (e i) + (2 : ℂ) • P (e j) := by
      ext a b
      simp only [P, Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, Pi.star_apply, star_add, star_sub, star_mul, smul_eq_mul]
      linear_combination 2 * e j a * star (e j b) * hz
    have hmap := congrArg T hpar
    simp only [map_add, map_smul, P, hc] at hmap
    have hii := congrFun (congrFun hmap i) i
    have hjj := congrFun (congrFun hmap j) j
    have hij' := congrFun (congrFun hmap i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_add, star_sub, star_mul,
      e, Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm, star_one,
      star_zero] at hii hjj hij'
    change _ = c (Pi.single i 1) ∧ _ = c (Pi.single i 1) ∧ c (Pi.single j 1) = c (Pi.single i 1)
    have heq : c (e i + z • e j) = c (e i - z • e j) := by
      linear_combination z * hij' - (c (e i + z • e j) - c (e i - z • e j)) * hz
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (1 / 2 : ℂ) * hii + (1 / 2 : ℂ) * heq
    · linear_combination (1 / 2 : ℂ) * hii - (1 / 2 : ℂ) * heq
    · linear_combination (1 / 2 : ℂ) * hii - (1 / 2 : ℂ) * hjj +
        (1 / 2 : ℂ) * (c (e i + z • e j) + c (e i - z • e j)) * hz
  have hI : Complex.I * star Complex.I = 1 := by simp
  let i₀ : Fin D := ⟨0, Nat.pos_of_ne_zero hD⟩
  have hbasis (i : Fin D) : c (e i) = c (e i₀) := by
    rcases eq_or_ne i₀ i with rfl | hi
    · rfl
    · exact (hphase i₀ i hi 1 (by simp)).2.2
  have hunit (i j : Fin D) :
      T (Matrix.vecMulVec (e i) (star (e j))) =
        c (e i₀) • Matrix.vecMulVec (e i) (star (e j)) := by
    rcases eq_or_ne i j with rfl | hij
    · rw [hc, hbasis]
    · refine smul_right_injective _ (show (4 : ℂ) ≠ 0 by norm_num) ?_
      have h₁ := hphase i j hij 1 (by simp)
      have h₂ := hphase i j hij Complex.I hI
      rw [one_smul] at h₁
      change (4 : ℂ) • T _ = (4 : ℂ) • c (e i₀) • _
      rw [smul_comm, ← map_smul, vecMulVec_star_eq_polarization]
      simp only [map_sub, map_add, map_smul, hc, h₁.1, h₁.2.1, h₂.1, h₂.2.1, hbasis i,
        smul_sub, smul_add, smul_comm Complex.I]
  refine ⟨c (e i₀), Matrix.ext_linearMap _ fun i j ↦ LinearMap.ext_ring ?_⟩
  have hsingle : Matrix.single i j (1 : ℂ) = Matrix.vecMulVec (e i) (star (e j)) := by
    rw [Matrix.single_eq_single_vecMulVec_single, show star (e j) = e j by simp [e]]
  change T (Matrix.single i j 1) = c (e i₀) • Matrix.single i j 1
  rw [hsingle, hunit]

section Prop23

variable (T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)

/-- Two complex-linear maps from a full matrix algebra into an arbitrary complex module
are equal if they agree on every rank-one self-outer-product `vecMulVec v (star v)`.

Polarization first extends the hypothesis to all outer products `vecMulVec u (star v)`;
the standard matrix units are scaled outer products, so linearity finishes the proof. -/
theorem linearMap_eq_of_eq_on_rankOne
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (T S : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] E)
    (h : ∀ v : Fin D → ℂ,
      T (Matrix.vecMulVec v (star v)) = S (Matrix.vecMulVec v (star v))) :
    T = S := by
  have houter (u v : Fin D → ℂ) :
      T (Matrix.vecMulVec u (star v)) = S (Matrix.vecMulVec u (star v)) := by
    have hpol := vecMulVec_star_eq_polarization u v
    have hT := congrArg T hpol
    have hS := congrArg S hpol
    simp only [map_smul, map_sub, map_add, h] at hT hS
    have h4 : (4 : ℂ) • T (Matrix.vecMulVec u (star v)) =
        (4 : ℂ) • S (Matrix.vecMulVec u (star v)) := hT.trans hS.symm
    exact smul_right_injective E (by norm_num : (4 : ℂ) ≠ 0) h4
  apply LinearMap.ext
  intro X
  refine Matrix.induction_on' X ?_ ?_ ?_
  · simp
  · intro p q hp hq
    simp only [map_add, hp, hq]
  · intro i j x
    have hstar : star (Pi.single j (1 : ℂ)) =
        (Pi.single j (1 : ℂ) : Fin D → ℂ) := by
      ext k
      simp [Pi.single_apply, Pi.star_apply]
    have hsingle : (Matrix.single i j x : Matrix (Fin D) (Fin D) ℂ) =
        x • Matrix.vecMulVec (Pi.single i 1) (star (Pi.single j 1)) := by
      rw [hstar]
      rw [← Matrix.single_eq_single_vecMulVec_single (i := i) (j := j)]
      ext p q
      simp [Matrix.single_apply]
    rw [hsingle, map_smul, map_smul, houter]

/-- **Proposition 2.3 (Wolf), linear-algebra form**: a linear map fixing every
rank-one self-outer-product `vecMulVec v (star v)` is the identity map.

This captures "no information without disturbance" at the algebra level:
the rank-one self-outer-products span `M_D(ℂ)` over `ℂ`, so a linear map
agreeing with the identity on this spanning set equals the identity. -/
theorem linearMap_eq_id_of_fixes_rankOne
    (hT : ∀ v : Fin D → ℂ, T (Matrix.vecMulVec v (star v)) =
                                    Matrix.vecMulVec v (star v)) :
    T = LinearMap.id :=
  linearMap_eq_of_eq_on_rankOne T LinearMap.id hT

end Prop23

/-! ### Proposition 2.4: equivalence of ensembles (sufficient direction) -/

/-- The density operator associated to a pure-state (unnormalized) ensemble
`{ψᵢ}`: the sum of rank-one projectors `∑ᵢ |ψᵢ⟩⟨ψᵢ|`. The weights `pᵢ`
can be absorbed into `ψᵢ` by replacing `ψᵢ` with `√pᵢ · ψᵢ`, so this
definition captures the general weighted pure-state ensemble.

The `noncomputable` marker is forced by `star` on `ℂ`, which reduces
through `instCommCStarAlgebraComplex` — itself noncomputable. -/
noncomputable def pureEnsembleDensity
    {ι : Type*} [Fintype ι] (ψ : ι → (Fin D → ℂ)) :
    Matrix (Fin D) (Fin D) ℂ :=
  ∑ i, Matrix.vecMulVec (ψ i) (star (ψ i))

/-- **Proposition 2.4 (Wolf), sufficient direction** (Hughston–Jozsa–Wootters).
If two pure-state ensembles `{ψᵢ}_{i ∈ ι₁}` and `{φⱼ}_{j ∈ ι₂}` are related
by an isometric mixing matrix `V : Matrix ι₁ ι₂ ℂ` (that is, `Vᴴ V = 1` and
`ψᵢ = ∑ⱼ Vᵢⱼ • φⱼ`), then they induce the same density operator.

The converse (necessity) is
`exists_isometric_mixing_of_pureEnsembleDensity_eq`, and both directions
are stated as `pureEnsembleDensity_eq_iff_exists_isometric_mixing`. -/
theorem pureEnsembleDensity_eq_of_isometric_mixing
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (ψ : ι₁ → (Fin D → ℂ)) (φ : ι₂ → (Fin D → ℂ))
    (V : Matrix ι₁ ι₂ ℂ) (hV : Vᴴ * V = 1)
    (hψ : ∀ i, ψ i = fun a => ∑ j, V i j * φ j a) :
    pureEnsembleDensity ψ = pureEnsembleDensity φ := by
  unfold pureEnsembleDensity
  -- Expand each `vecMulVec (ψ i) (star (ψ i))` using `hψ`, then use the
  -- orthogonality relation `∑ᵢ conj(Vᵢₗ') * Vᵢₗ = δₗₗ'` from `Vᴴ V = 1`.
  ext a b
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, hψ]
  -- LHS entry: ∑ i, (∑ j, V i j * φ j a) * star (∑ j', V i j' * φ j' b)
  -- RHS entry: ∑ j, φ j a * star (φ j b)
  have hV_entry : ∀ l l' : ι₂,
      ∑ i : ι₁, (starRingEnd ℂ) (V i l) * V i l' = if l = l' then 1 else 0 := by
    intro l l'
    have h := congrArg (fun M : Matrix ι₂ ι₂ ℂ => M l l') hV
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  calc
    ∑ i : ι₁, (∑ j, V i j * φ j a) * star (∑ j', V i j' * φ j' b)
        = ∑ i : ι₁, ∑ j : ι₂, ∑ j' : ι₂,
            (V i j * φ j a) * star (V i j' * φ j' b) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul, star_sum]
          simp_rw [Finset.mul_sum]
    _ = ∑ j : ι₂, ∑ j' : ι₂,
          (∑ i : ι₁, V i j * star (V i j')) * (φ j a * star (φ j' b)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j' _ => ?_
          simp_rw [Finset.sum_mul, StarMul.star_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ j : ι₂, ∑ j' : ι₂,
          (if j' = j then 1 else 0) * (φ j a * star (φ j' b)) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
          congr 1
          have h := hV_entry j' j
          -- `h : ∑ i, conj(V i j') * V i j = if j' = j then 1 else 0`
          -- Rewrite `star (V i j') = conj (V i j')` and commute the product.
          simpa [mul_comm] using h
    _ = ∑ j : ι₂, (φ j a * star (φ j b)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hj; simp [show j' ≠ j from hj]
          · simp

/-- **Proposition 2.4 (Wolf), necessary direction** (Hughston–Jozsa–Wootters
converse). If two pure-state ensembles `{ψᵢ}_{i ∈ ι₁}` and
`{φⱼ}_{j ∈ ι₂}` induce the same pure-ensemble density operator and
`card ι₂ ≤ card ι₁`, then there exists a tall isometric mixing matrix
`V : Matrix ι₁ ι₂ ℂ` with `Vᴴ V = 1` satisfying
`ψᵢ = ∑ⱼ Vᵢⱼ • φⱼ`.

The cardinality hypothesis is what makes `V` a tall isometry
(`Vᴴ V = 1`, i.e. orthonormal columns). The symmetric case
`card ι₁ ≤ card ι₂` is obtained by swapping the roles of `ψ` and `φ`.

The density operators are the transposed Gram matrices of the matrices with
rows `ψᵢ` and `φⱼ`, and matrices with the same Gram matrix differ by an
isometry. -/
theorem exists_isometric_mixing_of_pureEnsembleDensity_eq
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (ψ : ι₁ → (Fin D → ℂ)) (φ : ι₂ → (Fin D → ℂ))
    (hρ : pureEnsembleDensity ψ = pureEnsembleDensity φ)
    (hCard : Fintype.card ι₂ ≤ Fintype.card ι₁) :
    ∃ V : Matrix ι₁ ι₂ ℂ, Vᴴ * V = 1 ∧
      ∀ i, ψ i = fun a => ∑ j, V i j * φ j a := by
  obtain ⟨V, hV, hVφ⟩ := Matrix.exists_isIsometry_mul_eq_of_conjTranspose_mul_eq
    (Matrix.of ψ) (Matrix.of φ) (by
      ext a b
      simpa only [pureEnsembleDensity, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, mul_comm] using
        congrFun (congrFun hρ b) a) hCard
  exact ⟨V, hV, fun i ↦ funext fun a ↦ congrFun (congrFun hVφ i) a⟩

/-- **Proposition 2.4 (Wolf), Hughston–Jozsa–Wootters equivalence**. Two
pure-state ensembles `{ψᵢ}_{i ∈ ι₁}` and `{φⱼ}_{j ∈ ι₂}` with
`card ι₂ ≤ card ι₁` induce the same pure-ensemble density operator iff
they are related by a tall isometric mixing matrix
`V : Matrix ι₁ ι₂ ℂ` with `Vᴴ V = 1` and `ψᵢ = ∑ⱼ Vᵢⱼ • φⱼ`. -/
theorem pureEnsembleDensity_eq_iff_exists_isometric_mixing
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (ψ : ι₁ → (Fin D → ℂ)) (φ : ι₂ → (Fin D → ℂ))
    (hCard : Fintype.card ι₂ ≤ Fintype.card ι₁) :
    pureEnsembleDensity ψ = pureEnsembleDensity φ ↔
      ∃ V : Matrix ι₁ ι₂ ℂ, Vᴴ * V = 1 ∧
        ∀ i, ψ i = fun a => ∑ j, V i j * φ j a :=
  ⟨fun hρ =>
    exists_isometric_mixing_of_pureEnsembleDensity_eq ψ φ hρ hCard,
   fun ⟨V, hV, hψ⟩ =>
    pureEnsembleDensity_eq_of_isometric_mixing ψ φ V hV hψ⟩

end WolfProps
