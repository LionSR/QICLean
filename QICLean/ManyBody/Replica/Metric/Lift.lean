/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Representation.Coherent.Resolution
public import QICLean.ManyBody.Replica.Label.SubsystemTransport
public import QICLean.ManyBody.Replica.Metric.Metric
public import QICLean.ManyBody.Sites.Placement.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import QICLean.ManyBody.Replica.Metric.Integral
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# The integral representation in lifted form

On `V = ⨂_v ℂ^{n_v}` a one-copy operator `M` on a region `Q` acts on `V` as its local lift
`M ⊗ 1`, and on `V^{⊗k}` as `(M ⊗ 1)^{⊗k}`. This file rewrites the integral representation of
the replica metrics (`05-replicas.tex`, equation `replicas:W-integral`) in this form,
`W_{Q,k} = ∫ ((τ^t ⊗ 1)^{⊗k}) dζ_Q(τ)`, as used in the proof of Lemma 6.3 (lines 553–559), and
records the norm of a tensor-power vector, `‖v^{⊗k}‖ = ‖v‖^k`.

The proofs are written from the paper; no Lean source was adapted.

## Main declarations

* `TensorPower.reindex_tensorPow_localLift` — `(M ⊗ 1)^{⊗k} = M^{⊗k} ⊗ 1` after `splitEquiv`.
* `TensorPower.exists_replicaMetric_integral_localLift`.
* `TensorPower.norm_tensorVec` — `‖v^{⊗k}‖ = ‖v‖^k`.
-/

@[expose] public section

open MeasureTheory Matrix Finset PermutationRepresentation
open scoped MatrixOrder ComplexOrder Kronecker

namespace TensorPower

variable {V : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ}

theorem localLift_splitEquiv_apply (Q : Finset V)
    (M : Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) Q)
        (ManyBody.RegionConfig (fun v ↦ Fin (n v)) Q) ℂ)
    (a b : (ManyBody.RegionConfig (fun v ↦ Fin (n v)) Q)) (c c' : (v : {v // v ∉ Q}) → Fin (n v)) :
    ManyBody.place Q M ((ManyBody.cutEquiv (fun v ↦ Fin (n v)) Q).symm (a, c))
        ((ManyBody.cutEquiv (fun v ↦ Fin (n v)) Q).symm (b, c')) =
      M a b * if c = c' then 1 else 0 := by
  simp only [ManyBody.place, ManyBody.place, reindex_apply, submatrix_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply, kroneckerMap_apply, Matrix.one_apply]

omit [Fintype V] in
theorem splitEquiv_symm_apply_eq (k : ℕ) (Q : Finset V)
    (p : (Fin k → (ManyBody.RegionConfig (fun v ↦ Fin (n v)) Q)) ×
        (Fin k → (v : {v // v ∉ Q}) → Fin (n v))) (j : Fin k) :
    (splitEquiv (fun v => Fin (n v)) k Q).symm p j = (ManyBody.cutEquiv (fun v ↦ Fin (n v)) Q).symm
        (p.1 j, p.2 j) := by
  funext v
  by_cases h : v ∈ Q <;> simp [splitEquiv, Equiv.piEquivPiSubtypeProd, h]

/-- The tensor power of a local lift, in split coordinates. -/
theorem reindex_tensorPow_localLift (k : ℕ) (Q : Finset V)
    (M : Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) Q)
        (ManyBody.RegionConfig (fun v ↦ Fin (n v)) Q) ℂ) :
    reindex (splitEquiv (fun v => Fin (n v)) k Q) (splitEquiv (fun v => Fin (n v)) k Q)
        (tensorPow (k := k) (ManyBody.place Q M)) =
      tensorPow (k := k) M ⊗ₖ (1 : Matrix (Fin k → (v : {v // v ∉ Q}) → Fin (n v))
        (Fin k → (v : {v // v ∉ Q}) → Fin (n v)) ℂ) := by
  ext p p'
  simp only [reindex_apply, submatrix_apply, kroneckerMap_apply, tensorPow_apply,
    splitEquiv_symm_apply_eq, localLift_splitEquiv_apply, prod_mul_distrib, Matrix.one_apply]
  congr 1
  by_cases h : p.2 = p'.2
  · simp [h]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h, prod_eq_zero (mem_univ j) (ite_eq_right hj)]

theorem reindex_injective {α β : Type*} (e : α ≃ β) {A B : Matrix α α ℂ}
    (h : reindex e e A = reindex e e B) : A = B :=
  (reindex e e).injective h

/-- **The integral representation in lifted form** (`05-replicas.tex`, equation
`replicas:W-integral`): `W_{Q,k} = ∫ ((τ^t ⊗ 1)^{⊗k}) dζ_Q(τ)` on `V^{⊗k}`, for
`0 < t ≤ 1` and every region `Q`. -/
theorem exists_replicaMetric_integral_localLift [∀ v, NeZero (n v)] {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1) (Q : Finset V) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ τ : Ω → Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) Q)
          (ManyBody.RegionConfig (fun v ↦ Fin (n v)) Q) ℂ,
        (∀ᵐ ω ∂P, (τ ω).PosDef ∧ (τ ω).trace.re ≤ 1) ∧
        (∀ (k : ℕ) (x y : Config k fun v => Fin (n v)),
          Integrable (fun ω => tensorPow (k := k) (ManyBody.place Q (τ ω ^ t)) x y) P) ∧
        ∀ (k : ℕ) (x y : Config k fun v => Fin (n v)),
          replicaMetric (fun v => Fin (n v)) t k Q x y =
            ∫ ω, tensorPow (k := k) (ManyBody.place Q (τ ω ^ t)) x y ∂P := by
  have : ∀ v, Nonempty (Fin (n v)) := fun v => ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
  obtain ⟨Ω, _, P, hP, τ, hτ, hint, heq⟩ :=
    exists_replicaMetric_integral (fun v => Fin (n v)) ht0 ht1 Q
  have hentry : ∀ (k : ℕ) (x y : Config k fun v => Fin (n v)) (ω : Ω),
      tensorPow (k := k) (ManyBody.place Q (τ ω ^ t)) x y =
        tensorPow (k := k) (τ ω ^ t) (splitEquiv _ k Q x).1 (splitEquiv _ k Q y).1 *
          (1 : Matrix (Fin k → (v : {v // v ∉ Q}) → Fin (n v))
            (Fin k → (v : {v // v ∉ Q}) → Fin (n v)) ℂ) (splitEquiv _ k Q x).2
              (splitEquiv _ k Q y).2 := by
    intro k x y ω
    have h := congrFun (congrFun (reindex_tensorPow_localLift k Q (τ ω ^ t))
      (splitEquiv _ k Q x)) (splitEquiv _ k Q y)
    simpa [reindex_apply, kroneckerMap_apply] using h
  refine ⟨Ω, inferInstance, P, hP, τ, hτ, fun k x y => ?_, fun k x y => ?_⟩
  · simp only [hentry]
    exact (hint k _ _).mul_const _
  · have h := congrFun (congrFun (heq k) (splitEquiv _ k Q x)) (splitEquiv _ k Q y)
    simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, kroneckerMap_apply,
      of_apply] at h
    rw [h]
    simp only [hentry]
    rw [integral_mul_const]

/-! ### Tensor-power vectors -/

section Vectors

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

omit [DecidableEq Ω] in
theorem norm_tensorVec (k : ℕ) (v : Ω → ℂ) :
    ‖(EuclideanSpace.equiv (Fin k → Ω) ℂ).symm (tensorVec k v)‖ =
      ‖(EuclideanSpace.equiv Ω ℂ).symm v‖ ^ k := by
  have h2 : ‖(EuclideanSpace.equiv (Fin k → Ω) ℂ).symm (tensorVec k v)‖ ^ 2 =
      (‖(EuclideanSpace.equiv Ω ℂ).symm v‖ ^ k) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), ← pow_mul,
      mul_comm, pow_mul, EuclideanSpace.norm_eq,
      Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    change ∑ x, ‖tensorVec k v x‖ ^ 2 = (∑ i, ‖v i‖ ^ 2) ^ k
    simp only [tensorVec, norm_prod]
    rw [show (∑ i : Ω, ‖v i‖ ^ 2) ^ k = ∏ _j : Fin k, ∑ i : Ω, ‖v i‖ ^ 2 by simp,
      Fintype.prod_sum]
    simp only [← prod_pow]
  exact (pow_left_inj₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _) two_ne_zero).mp h2

omit [DecidableEq Ω] in
/-- Bounding an averaged operator on a vector by its pointwise bound. -/
theorem norm_of_integral_mulVec_le {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}
    [IsProbabilityMeasure P] (G : Ω' → Matrix Ω Ω ℂ) (hG : ∀ x y, Integrable (fun ω => G ω x y) P)
    (u : Ω → ℂ) {B : ℝ} (hB : ∀ᵐ ω ∂P, ‖(EuclideanSpace.equiv Ω ℂ).symm (G ω *ᵥ u)‖ ≤ B) :
    ‖(EuclideanSpace.equiv Ω ℂ).symm ((Matrix.of fun x y => ∫ ω, G ω x y ∂P) *ᵥ u)‖ ≤ B := by
  set F : Ω' → EuclideanSpace ℂ Ω := fun ω => (EuclideanSpace.equiv Ω ℂ).symm (G ω *ᵥ u)
  have hF : ∀ x, Integrable (fun ω => F ω x) P := fun x => by
    change Integrable (fun ω => (G ω *ᵥ u) x) P
    simp only [mulVec, dotProduct]
    exact integrable_finsetSum _ fun y _ => (hG x y).mul_const _
  have heq : (EuclideanSpace.equiv Ω ℂ).symm ((Matrix.of fun x y => ∫ ω, G ω x y ∂P) *ᵥ u) =
      ∫ ω, F ω ∂P := by
    ext x
    rw [eval_integral_piLp hF]
    change ((Matrix.of fun x y => ∫ ω, G ω x y ∂P) *ᵥ u) x = ∫ ω, (G ω *ᵥ u) x ∂P
    simp only [mulVec, dotProduct, of_apply]
    rw [integral_finsetSum _ fun y _ => (hG x y).mul_const _]
    exact sum_congr rfl fun y _ => (integral_mul_const _ _).symm
  rw [heq]
  have h := norm_integral_le_of_norm_le_const (μ := P) (f := F) hB
  rwa [probReal_univ, mul_one] at h

omit [DecidableEq Ω] in
theorem mul_of_integral {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} (A : Matrix Ω Ω ℂ)
    (H : Ω' → Matrix Ω Ω ℂ) (hH : ∀ x y, Integrable (fun ω => H ω x y) P) :
    A * Matrix.of (fun x y => ∫ ω, H ω x y ∂P) = Matrix.of fun x y => ∫ ω, (A * H ω) x y ∂P := by
  ext x y
  simp only [Matrix.mul_apply, of_apply]
  rw [integral_finsetSum _ fun z _ => (hH z y).const_mul _]
  exact sum_congr rfl fun z _ => (integral_const_mul _ _).symm

end Vectors

end TensorPower
