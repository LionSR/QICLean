/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ReflectionPositivity.OnSite
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import QICLean.Algebra.PartialTrace
import QICLean.Analysis.Exponential.ReflectionPositiveTrace
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Normed

/-!
# Reflection positivity of pair interactions

Let the sites `V` be two copies of a set `W`, exchanged by a reflection. For matrices `T k x`
and `U x` on one site, consider the operator
`∑ₖ ∑_{x,y} Kₖ(x,y) (T k x)_x (T k y)_y + ∑ₓ (U x)_x`.
If all these matrices have real entries, the couplings `Kₖ` are symmetric and invariant under
the reflection, and the coupling matrix `Kₖ(w, w')` between a site `w` of the first copy and the
reflection of `w'` is positive semidefinite, then the trace of the exponential satisfies
`|Tr e^{P(T, U)}|² ≤ Tr e^{P(Tₗ, Uₗ)} · Tr e^{P(Tᵣ, Uᵣ)}`,
where `Tₗ, Uₗ` are the fields equal to `T, U` on the first copy and reflected to the second one,
and `Tᵣ, Uᵣ` those of the second copy reflected to the first one.

## Main definitions

* `ManyBody.pairOperator`: the operator `P(T, U)`.
* `ManyBody.reflectLeft`, `ManyBody.reflectRight`: the two reflected fields.
* `ManyBody.IsReflectionPositive`: the hypotheses on a coupling.

## Main results

* `ManyBody.norm_trace_exp_pairOperator_sq_le`: the inequality above.

## References

* J. E. Björnberg and D. Ueltschi, *Reflection positivity and infrared bounds for quantum spin
  systems*, arXiv:2204.12896, Section `sec RP`, Lemmas `lem RP` and `lem RP fpart`.
-/

@[expose] public section

open Matrix
open scoped Kronecker

/-- The exponential commutes with a relabelling of the indices. -/
theorem Matrix.exp_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : m ≃ n) (A : Matrix n n ℂ) :
    NormedSpace.exp (A.submatrix e e) = (NormedSpace.exp A).submatrix e e := by
  open scoped Matrix.Norms.Operator in
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact (NormedSpace.map_exp (reindexAlgEquiv ℂ ℂ e.symm)
    (reindexAlgEquiv ℂ ℂ e.symm).toLinearMap.continuous_of_finiteDimensional A).symm

/-- The trace of an exponential does not change under a relabelling of the indices. -/
theorem Matrix.trace_exp_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : m ≃ n) (A : Matrix n n ℂ) :
    (NormedSpace.exp (A.submatrix e e)).trace = (NormedSpace.exp A).trace := by
  rw [exp_submatrix_equiv, trace_submatrix_equiv]

namespace ManyBody

variable {V W S κ : Type*}

section Fields

variable {α : Type*}

/-- The field equal to `f` on the first copy of `W` and to its reflection on the second one. -/
def reflectLeft (e : W ⊕ W ≃ V) (f : V → α) (v : V) : α :=
  Sum.elim (fun w ↦ f (e (.inl w))) (fun w ↦ f (e (.inl w))) (e.symm v)

/-- The field equal to `f` on the second copy of `W` and to its reflection on the first one. -/
def reflectRight (e : W ⊕ W ≃ V) (f : V → α) (v : V) : α :=
  Sum.elim (fun w ↦ f (e (.inr w))) (fun w ↦ f (e (.inr w))) (e.symm v)

@[simp]
theorem reflectLeft_inl (e : W ⊕ W ≃ V) (f : V → α) (w : W) :
    reflectLeft e f (e (.inl w)) = f (e (.inl w)) := by simp [reflectLeft]

@[simp]
theorem reflectLeft_inr (e : W ⊕ W ≃ V) (f : V → α) (w : W) :
    reflectLeft e f (e (.inr w)) = f (e (.inl w)) := by simp [reflectLeft]

@[simp]
theorem reflectRight_inl (e : W ⊕ W ≃ V) (f : V → α) (w : W) :
    reflectRight e f (e (.inl w)) = f (e (.inr w)) := by simp [reflectRight]

@[simp]
theorem reflectRight_inr (e : W ⊕ W ≃ V) (f : V → α) (w : W) :
    reflectRight e f (e (.inr w)) = f (e (.inr w)) := by simp [reflectRight]

theorem reflectLeft_comp {β : Type*} (e : W ⊕ W ≃ V) (g : α → β) (f : V → α) :
    reflectLeft e (g ∘ f) = g ∘ reflectLeft e f := by
  funext v
  obtain ⟨w | w, rfl⟩ := e.surjective v <;> simp

theorem reflectRight_comp {β : Type*} (e : W ⊕ W ≃ V) (g : α → β) (f : V → α) :
    reflectRight e (g ∘ f) = g ∘ reflectRight e f := by
  funext v
  obtain ⟨w | w, rfl⟩ := e.surjective v <;> simp

end Fields

/-- The coupling `K` between the sites of two copies of `W` is reflection positive: it is
symmetric and invariant under the reflection exchanging the copies, and the matrix of the
couplings between a site of the first copy and the reflection of another one is positive
semidefinite. For a nearest-neighbour coupling this matrix is diagonal. -/
structure IsReflectionPositive (e : W ⊕ W ≃ V) (K : V → V → ℝ) : Prop where
  /-- The coupling is symmetric. -/
  symm : ∀ x y, K x y = K y x
  /-- The coupling is the same in the two copies. -/
  inl_inl : ∀ w w', K (e (.inl w)) (e (.inl w')) = K (e (.inr w)) (e (.inr w'))
  /-- The coupling between the two copies is positive semidefinite. -/
  posSemidef : (Matrix.of fun w w' ↦ K (e (.inl w)) (e (.inr w'))).PosSemidef

/-- A nonnegative multiple of a reflection positive coupling is reflection positive. -/
theorem IsReflectionPositive.const_mul {e : W ⊕ W ≃ V} {K : V → V → ℝ}
    (h : IsReflectionPositive e K) {c : ℝ} (hc : 0 ≤ c) :
    IsReflectionPositive e fun x y ↦ c * K x y :=
  ⟨fun x y ↦ by rw [h.symm], fun w w' ↦ by rw [h.inl_inl], h.posSemidef.smul hc⟩

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype S] [DecidableEq S]
  [Fintype κ]

/-- The operator `∑ₖ ∑_{x,y} Kₖ(x,y) (T k x)_x (T k y)_y + ∑ₓ (U x)_x`. -/
noncomputable def pairOperator (K : κ → V → V → ℝ) (T : κ → V → Matrix S S ℂ)
    (U : V → Matrix S S ℂ) : Matrix (V → S) (V → S) ℂ :=
  ∑ k, ∑ x, ∑ y, (K k x y : ℂ) • (onSite (X := fun _ ↦ S) x (T k x) *
    onSite (X := fun _ ↦ S) y (T k y)) + ∑ x, onSite (X := fun _ ↦ S) x (U x)

theorem onSite_map_star {x : V} {A : Matrix S S ℂ} (hA : A.map star = A) :
    (onSite (X := fun _ ↦ S) x A).map star = onSite (X := fun _ ↦ S) x A := by
  ext σ τ
  have h : ∀ a b, star (A a b) = A a b := fun a b ↦ congrFun (congrFun hA a) b
  rw [map_apply, onSite_apply, apply_ite star, star_zero, h]

private theorem map_star_mul {m : Type*} [Fintype m] (A B : Matrix m m ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j; simp [Matrix.mul_apply]

private theorem map_star_sum {m ι : Type*} (s : Finset ι) (A : ι → Matrix m m ℂ) :
    (∑ i ∈ s, A i).map star = ∑ i ∈ s, (A i).map star := by
  ext i j; simp [Matrix.sum_apply]

private theorem map_star_smul {m : Type*} (r : ℝ) (A : Matrix m m ℂ) :
    ((r : ℂ) • A).map star = (r : ℂ) • A.map star := by
  ext i j; simp

/-- With real matrices on the sites, the pair operator has real entries. -/
theorem pairOperator_map_star {K : κ → V → V → ℝ} {T : κ → V → Matrix S S ℂ}
    {U : V → Matrix S S ℂ} (hT : ∀ k x, (T k x).map star = T k x)
    (hU : ∀ x, (U x).map star = U x) :
    (pairOperator K T U).map star = pairOperator K T U := by
  have hadd : ∀ A B : Matrix (V → S) (V → S) ℂ, (A + B).map star = A.map star + B.map star :=
    fun A B ↦ by ext i j; simp
  simp only [pairOperator, hadd, map_star_sum, map_star_smul, map_star_mul,
    onSite_map_star (hT _ _), onSite_map_star (hU _)]

private theorem finsetSum_kronecker {m n ι : Type*} (s : Finset ι) (f : ι → Matrix m m ℂ)
    (B : Matrix n n ℂ) : (∑ i ∈ s, f i) ⊗ₖ B = ∑ i ∈ s, f i ⊗ₖ B := by
  ext; simp [Matrix.sum_apply, Finset.sum_mul]

private theorem kronecker_finsetSum {m n ι : Type*} (s : Finset ι) (f : ι → Matrix m m ℂ)
    (B : Matrix n n ℂ) : B ⊗ₖ (∑ i ∈ s, f i) = ∑ i ∈ s, B ⊗ₖ f i := by
  ext; simp [Matrix.sum_apply, Finset.mul_sum]

/-- In the coordinates of the two copies, the pair operator is `a ⊗ 1 + 1 ⊗ b + ∑ᵢ cᵢ ⊗ dᵢ`,
where `a, cᵢ` depend only on the matrices on the first copy, and `b, dᵢ` are the same functions
of the matrices on the second one. -/
private theorem exists_pairOperator_submatrix {e : W ⊕ W ≃ V} {K : κ → V → V → ℝ}
    (hK : ∀ k, IsReflectionPositive e (K k)) :
    ∃ (m : κ → ℕ) (B : (Σ k, Fin (m k)) → W → ℝ), ∀ (T : κ → V → Matrix S S ℂ)
      (U : V → Matrix S S ℂ), (pairOperator K T U).submatrix (twoCopies e S) (twoCopies e S) =
        pairOperator (fun k w w' ↦ K k (e (.inl w)) (e (.inl w'))) (fun k w ↦ T k (e (.inl w)))
            (fun w ↦ U (e (.inl w))) ⊗ₖ (1 : Matrix (W → S) (W → S) ℂ) +
          (1 : Matrix (W → S) (W → S) ℂ) ⊗ₖ
            pairOperator (fun k w w' ↦ K k (e (.inl w)) (e (.inl w')))
              (fun k w ↦ T k (e (.inr w))) (fun w ↦ U (e (.inr w))) +
          ∑ i, (∑ w, (B i w : ℂ) • onSite (X := fun _ ↦ S) w (T i.1 (e (.inl w)))) ⊗ₖ
            (∑ w, (B i w : ℂ) • onSite (X := fun _ ↦ S) w (T i.1 (e (.inr w)))) := by
  choose m v hv using fun k ↦ posSemidef_iff_eq_sum_vecMulVec.mp (hK k).posSemidef
  have hv' : ∀ k w w', K k (e (.inl w)) (e (.inr w')) = ∑ j, v k j w * v k j w' := fun k w w' ↦ by
    simpa [Matrix.sum_apply, vecMulVec_apply] using congrFun (congrFun (hv k) w) w'
  refine ⟨m, fun i w ↦ √2 * v i.1 i.2 w, fun T U ↦ ?_⟩
  -- the relabelling is an isomorphism of algebras
  let Φ := reindexAlgEquiv ℂ ℂ (twoCopies e S).symm
  have hΦ : ∀ A, A.submatrix (twoCopies e S) (twoCopies e S) = Φ A := fun A ↦ rfl
  have hl : ∀ w A, Φ (onSite (X := fun _ ↦ S) (e (.inl w)) A) =
      onSite (X := fun _ ↦ S) w A ⊗ₖ (1 : Matrix (W → S) (W → S) ℂ) :=
    onSite_submatrix_twoCopies_inl e
  have hr : ∀ w A, Φ (onSite (X := fun _ ↦ S) (e (.inr w)) A) =
      (1 : Matrix (W → S) (W → S) ℂ) ⊗ₖ onSite (X := fun _ ↦ S) w A :=
    onSite_submatrix_twoCopies_inr e
  have hcross : ∀ k, ∑ w, ∑ w', (K k (e (.inl w)) (e (.inr w')) : ℂ) •
        (onSite (X := fun _ ↦ S) w (T k (e (.inl w))) ⊗ₖ
          onSite (X := fun _ ↦ S) w' (T k (e (.inr w')))) +
      ∑ w, ∑ w', (K k (e (.inr w)) (e (.inl w')) : ℂ) •
        (onSite (X := fun _ ↦ S) w' (T k (e (.inl w'))) ⊗ₖ
          onSite (X := fun _ ↦ S) w (T k (e (.inr w)))) =
      ∑ j, (∑ w, ((√2 * v k j w : ℝ) : ℂ) • onSite (X := fun _ ↦ S) w (T k (e (.inl w)))) ⊗ₖ
        (∑ w, ((√2 * v k j w : ℝ) : ℂ) • onSite (X := fun _ ↦ S) w (T k (e (.inr w)))) := by
    intro k
    rw [Finset.sum_comm (γ := W) (f := fun w w' ↦ (K k (e (.inr w)) (e (.inl w')) : ℂ) • _),
      ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib, finsetSum_kronecker, kronecker_finsetSum,
      smul_kronecker, kronecker_smul, Finset.smul_sum, smul_smul]
    conv_rhs =>
      rw [Finset.sum_comm]
      enter [2, w']
      rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun w' _ ↦ ?_
    rw [(hK k).symm (e (.inr w')), ← add_smul, ← Finset.sum_smul, hv']
    congr 1
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    linear_combination (-(v k j w : ℂ) * v k j w') * h2
  rw [hΦ, Fintype.sum_sigma]
  simp only [← hcross]
  simp only [pairOperator, ← e.sum_comp, Fintype.sum_sum_type, map_add, map_sum, map_smul,
    map_mul, hl, hr, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, add_kronecker,
    kronecker_add, finsetSum_kronecker, kronecker_finsetSum, smul_kronecker, kronecker_smul,
    Finset.sum_add_distrib, ← (hK _).inl_inl]
  abel

omit [Fintype W] [DecidableEq W] in
/-- **Reflection positivity.** Let the couplings `Kₖ` be reflection positive and let all the
matrices `T k x` and `U x` have real entries. Then
`|Tr e^{P(T, U)}|² ≤ Tr e^{P(Tₗ, Uₗ)} · Tr e^{P(Tᵣ, Uᵣ)}` for the two reflected fields. This is
the inequality of arXiv:2204.12896, Lemma `lem RP fpart`, before the choice of the matrices on
the sites. -/
theorem norm_trace_exp_pairOperator_sq_le [Finite W] {e : W ⊕ W ≃ V} {K : κ → V → V → ℝ}
    (hK : ∀ k, IsReflectionPositive e (K k)) {T : κ → V → Matrix S S ℂ} {U : V → Matrix S S ℂ}
    (hT : ∀ k x, (T k x).map star = T k x) (hU : ∀ x, (U x).map star = U x) :
    ‖(NormedSpace.exp (pairOperator K T U)).trace‖ ^ 2 ≤
      (NormedSpace.exp (pairOperator K (fun k ↦ reflectLeft e (T k))
        (reflectLeft e U))).trace.re *
      (NormedSpace.exp (pairOperator K (fun k ↦ reflectRight e (T k))
        (reflectRight e U))).trace.re := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨m, B, hB⟩ := exists_pairOperator_submatrix (S := S) hK
  have hreal : ∀ (i : Σ k, Fin (m k)) (f : W → V), (∑ w, (B i w : ℂ) •
      onSite (X := fun _ ↦ S) w (T i.1 (f w))).map star =
        ∑ w, (B i w : ℂ) • onSite (X := fun _ ↦ S) w (T i.1 (f w)) := fun i f ↦ by
    simp only [map_star_sum, map_star_smul, onSite_map_star (hT _ _)]
  rw [← trace_exp_submatrix_equiv (twoCopies e S), ← trace_exp_submatrix_equiv (twoCopies e S)
    (pairOperator K (fun k ↦ reflectLeft e (T k)) (reflectLeft e U)),
    ← trace_exp_submatrix_equiv (twoCopies e S)
    (pairOperator K (fun k ↦ reflectRight e (T k)) (reflectRight e U)), hB, hB, hB]
  simp only [reflectLeft_inl, reflectLeft_inr, reflectRight_inl, reflectRight_inr]
  have h := norm_trace_exp_kronecker_sq_le
    (pairOperator (fun k w w' ↦ K k (e (.inl w)) (e (.inl w'))) (fun k w ↦ T k (e (.inl w)))
      (fun w ↦ U (e (.inl w))))
    (pairOperator (fun k w w' ↦ K k (e (.inl w)) (e (.inl w'))) (fun k w ↦ T k (e (.inr w)))
      (fun w ↦ U (e (.inr w))))
    (fun i : Σ k, Fin (m k) ↦ ∑ w, (B i w : ℂ) • onSite (X := fun _ ↦ S) w (T i.1 (e (.inl w))))
    (fun i : Σ k, Fin (m k) ↦ ∑ w, (B i w : ℂ) • onSite (X := fun _ ↦ S) w (T i.1 (e (.inr w))))
  simpa only [hreal, pairOperator_map_star (fun _ _ ↦ hT _ _) (fun _ ↦ hU _)] using h

end ManyBody
