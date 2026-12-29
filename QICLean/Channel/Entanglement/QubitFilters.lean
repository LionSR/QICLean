/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Channel.Entanglement.IsotropicCost
public import QICLean.Channel.Entanglement.SchmidtNumberCompact

/-!
# Singlet fractions after local filtering

We allow a product filter with arbitrarily small nonzero probability.
A finite separable operation without a trace constraint transfers a
Schmidt number bound. Its closure on normalized outputs also suffices.
For two qubits the supremum filtered fraction is therefore accessible
as a lower bound, including at rank-deficient inputs.
-/

@[expose] public section

noncomputable section

namespace Matrix.FullDimension

open Finset QuantumInfo
open scoped Matrix Kronecker
open scoped ComplexOrder

variable {d : ℕ} {ρ σ τ : Pair d}

/-- Product filtering before renormalization. -/
def filtered (ρ : Pair d) (L R : Matrix (Fin d) (Fin d) ℂ) : Pair d :=
  (L ⊗ₖ R) * ρ * (L ⊗ₖ R)ᴴ

theorem filtered_filtered (ρ : Pair d) (A B L R : Matrix (Fin d) (Fin d) ℂ) :
    filtered (filtered ρ A B) L R = filtered ρ (L * A) (R * B) := by
  rw [filtered, filtered, filtered, mul_kronecker_mul, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem filtered_id (ρ : Pair d) : filtered ρ 1 1 = ρ := by
  simp only [filtered, one_kronecker_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- Exact image under a finite sum of product branches. No trace
constraint is imposed on the operation. -/
def Produces (ρ σ : Pair d) : Prop :=
  ∃ T : SeparableOperation (Fin d) (Fin d) (Fin d) (Fin d), T.map ρ = σ

theorem Produces.refl (ρ : Pair d) : Produces ρ ρ :=
  ⟨SeparableOperation.id _ _, SeparableOperation.map_id _⟩

theorem Produces.trans (h : Produces ρ σ) (g : Produces σ τ) : Produces ρ τ := by
  obtain ⟨S, rfl⟩ := h
  obtain ⟨T, rfl⟩ := g
  exact ⟨T.comp S, SeparableOperation.map_comp _ _ _⟩

theorem Produces.filter (h : Produces ρ σ) (L R : Matrix (Fin d) (Fin d) ℂ) :
    Produces ρ (filtered σ L R) :=
  h.trans ⟨SeparableOperation.single L R, SeparableOperation.map_single _ _ _⟩

theorem Produces.unfilter {L R : Matrix (Fin d) (Fin d) ℂ} (h : Produces ρ (filtered σ L R))
    (hl : IsUnit L) (hr : IsUnit R) : Produces ρ σ := by
  have g := h.filter L⁻¹ R⁻¹
  rwa [filtered_filtered, nonsing_inv_mul L ((isUnit_iff_isUnit_det L).mp hl),
    nonsing_inv_mul R ((isUnit_iff_isUnit_det R).mp hr), filtered_id] at g

theorem Produces.smul (h : Produces ρ σ) {c : ℝ} (hc : 0 ≤ c) :
    Produces ρ ((c : ℂ) • σ) := by
  have g := h.filter ((Real.sqrt c : ℂ) • 1) 1
  rwa [filtered, smul_kronecker, one_kronecker_one, conjTranspose_smul, conjTranspose_one,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
    Complex.star_def, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hc] at g

theorem Produces.add (h : Produces ρ σ) (g : Produces ρ τ) : Produces ρ (σ + τ) := by
  obtain ⟨S, rfl⟩ := h
  obtain ⟨T, rfl⟩ := g
  refine ⟨⟨S.Index ⊕ T.Index, Sum.elim S.left T.left, Sum.elim S.right T.right⟩, ?_⟩
  rw [SeparableOperation.map_apply, Fintype.sum_sum_type]
  rfl

theorem Produces.separable (ht : trace ρ = 1) (h : IsSeparable σ) : Produces ρ σ := by
  obtain ⟨S, hs⟩ := prepare_separable h
  exact ⟨S, by rw [hs, ht, one_smul]⟩

/-- Closure is taken separately at each letter and with unit output trace.
This condition makes no claim about success probabilities. -/
def Approaches (ρ σ : Pair d) : Prop :=
  σ ∈ closure {A | Produces ρ A ∧ trace A = 1}

theorem preprocess_closure {I : Type} [Fintype I] {D : I → ℕ} {m k : ℕ}
    (e : Fin m ≃ Word D) {A B : ∀ i, Pair (D i)} (h : ∀ i, Approaches (A i) (B i))
    (hs : HasSchmidtNumberLE k ((gather D A).submatrix (e.prodCongr e) (e.prodCongr e))) :
    HasSchmidtNumberLE k ((gather D B).submatrix (e.prodCongr e) (e.prodCongr e)) := by
  classical
  let F (C : ∀ i, Pair (D i)) := (gather D C).submatrix (e.prodCongr e) (e.prodCongr e)
  have hc : Continuous F := by
    apply continuous_matrix
    intro x y
    simp only [F, submatrix_apply, gather_apply]
    fun_prop
  let U (i : I) := {C | Produces (A i) C ∧ trace C = 1}
  have hb : B ∈ closure (Set.univ.pi U) := by
    rw [closure_pi_set]
    exact fun i _ ↦ h i
  have hh := (isCompact_setOf_hasSchmidtNumberLE_trace_one
    (d := m) (d' := m) k).isClosed.preimage hc
  refine (show HasSchmidtNumberLE k (F B) ∧ trace (F B) = 1 from
    closure_minimal ?_ hh hb).1
  intro C hC
  refine ⟨preprocess e (fun i ↦ (hC i (Set.mem_univ i)).1) hs, ?_⟩
  unfold F
  rw [trace_submatrix_equiv, gather_trace]
  exact prod_eq_one fun i _ ↦ (hC i (Set.mem_univ i)).2


namespace Qubit

variable {A : Pair 2} {f : ℝ}

/-- Upper bound on all filtered singlet fractions, with the separable floor. -/
def Bound (A : Pair 2) (f : ℝ) : Prop :=
  1 / 2 ≤ f ∧ ∀ L R, maxEntangledOverlap 2 (filtered A L R) ≤
    f * (filtered A L R).trace.re

theorem Bound.filter (h : Bound A f) (L R : Matrix (Fin 2) (Fin 2) ℂ) :
    Bound (filtered A L R) f := by
  refine ⟨h.1, fun X Y ↦ ?_⟩
  rw [filtered_filtered]
  apply h.2

theorem Bound.overlap (h : Bound A f) :
    maxEntangledOverlap 2 A ≤ f * A.trace.re := by
  simpa only [filtered_id] using h.2 1 1

/-- Single-outcome filtering. The inserted value is the separability threshold. -/
def fractions (A : Pair 2) : Set ℝ :=
  insert (1 / 2) {f | ∃ L R, 0 < (filtered A L R).trace.re ∧
    f = maxEntangledOverlap 2 (filtered A L R) / (filtered A L R).trace.re}

/-- Best filtered singlet fraction, including a supremum achievable
only in the limit of vanishing success probability. -/
def best (A : Pair 2) : ℝ := sSup (fractions A)

private theorem below_one (hA : A.PosSemidef) : 1 ∈ upperBounds (fractions A) := by
  rintro _ (rfl | ⟨L, R, ht, rfl⟩)
  · norm_num
  exact (div_le_one ht).mpr
    (maxEntangledOverlap_le_trace_re_of_posSemidef (hA.mul_mul_conjTranspose_same _))

theorem best_range (hA : A.PosSemidef) : best A ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  have h : 1 / 2 ∈ fractions A := Set.mem_insert _ _
  exact ⟨le_csSup ⟨1, below_one hA⟩ h, csSup_le ⟨_, h⟩ (below_one hA)⟩

theorem best_le_iff (hA : A.PosSemidef) : best A ≤ f ↔ Bound A f := by
  have H := below_one hA
  constructor
  · intro h
    refine ⟨(best_range hA).1.trans h, ?_⟩
    intro L R
    have hpos : (filtered A L R).PosSemidef := hA.mul_mul_conjTranspose_same _
    rcases (Complex.nonneg_iff.mp hpos.trace_nonneg).1.eq_or_lt with ht | ht
    · have hv := maxEntangledOverlap_le_trace_re_of_posSemidef hpos
      rw [← ht, mul_zero]
      exact hv.trans_eq ht.symm
    exact (div_le_iff₀ ht).mp ((le_csSup ⟨1, H⟩ (Set.mem_insert_of_mem _
      ⟨L, R, ht, rfl⟩ : maxEntangledOverlap 2 (filtered A L R) /
        (filtered A L R).trace.re ∈ fractions A)).trans h)
  · intro h
    refine csSup_le (show (fractions A).Nonempty from ⟨_, Set.mem_insert _ _⟩) ?_
    rintro _ (rfl | ⟨L, R, ht, rfl⟩)
    · exact h.1
    exact (div_le_iff₀ ht).mpr (h.2 L R)

theorem bound_best (hA : A.PosSemidef) : Bound A (best A) :=
  (best_le_iff hA).mp le_rfl

private theorem produces_isotropic (hA : A.PosSemidef) (ht : trace A = 1)
    (hf : f ∈ fractions A) : Produces A (isotropic 2 f) := by
  rcases hf with rfl | ⟨L, R, h, rfl⟩
  · obtain ⟨T, _, he⟩ := low_fraction (d := 2) (f := 1 / 2) (by decide) (by norm_num)
      (by norm_num)
    exact ⟨T, by rw [he, ht, one_smul]⟩
  let B := filtered A L R
  have hb : B.PosSemidef := hA.mul_mul_conjTranspose_same _
  have hg : Produces A (isotropicTwirl12.map B) :=
    ((Produces.refl A).filter L R).trans ⟨isotropicTwirl12, rfl⟩
  have hd : 0 < (12 : ℝ) * B.trace.re := mul_pos (by norm_num) h
  have hh := hg.smul (inv_pos.mpr hd).le
  rw [isotropicTwirl12_map_of_posSemidef hb h, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hd.ne', Complex.ofReal_one, one_smul, ← isotropic_two] at hh
  exact hh

/-- Isotropic output at the supremal fraction is available in closure.
The operation may require arbitrarily large rescaling. -/
theorem approaches_best (hA : A.PosSemidef) (ht : trace A = 1) :
    Approaches A (isotropic 2 (best A)) := by
  have hc : Continuous (isotropic 2) := by
    unfold isotropic
    fun_prop
  have hh := csSup_mem_closure (show (fractions A).Nonempty from
    ⟨_, Set.mem_insert _ _⟩) ⟨1, below_one hA⟩
  refine closure_minimal (t := (isotropic 2) ⁻¹'
    closure {B | Produces A B ∧ trace B = 1}) ?_ (isClosed_closure.preimage hc) hh
  exact fun _ hf ↦ subset_closure ⟨produces_isotropic hA ht hf, trace_isotropic (by decide) _⟩


/-- Keeping or forgetting the product-branch label cannot breach a
filtered-fraction bound. -/
theorem Bound.produces {B : Pair 2} (h : Bound A f) (hg : Produces A B) : Bound B f := by
  obtain ⟨T, rfl⟩ := hg
  refine ⟨h.1, fun L R ↦ ?_⟩
  rw [SeparableOperation.map_apply, filtered, Finset.mul_sum, Finset.sum_mul,
    maxEntangledOverlap_sum, trace_sum, Complex.re_sum, Finset.mul_sum]
  exact sum_le_sum fun i _ ↦ (h.filter (T.left i) (T.right i)).2 L R

/-- Invertible local changes leave the optimized fraction unchanged.
The filtered output can be unnormalized. -/
theorem best_invertible (hA : A.PosSemidef) {L R : Matrix (Fin 2) (Fin 2) ℂ}
    (hl : IsUnit L) (hr : IsUnit R) : best (filtered A L R) = best A := by
  have hb : (filtered A L R).PosSemidef := hA.mul_mul_conjTranspose_same _
  exact le_antisymm ((best_le_iff hb).mpr ((bound_best hA).filter L R))
    ((best_le_iff hA).mpr ((bound_best hb).produces
      ((Produces.refl (filtered A L R)).unfilter hl hr)))

/-- The separable representatives, including a singular marginal. -/
theorem best_of_separable (h : IsSeparable A) : best A = 1 / 2 := by
  have hp := h.hasSchmidtNumberLE_one.posSemidef
  refine le_antisymm ((best_le_iff hp).mpr ⟨le_rfl, fun L R ↦ ?_⟩) (best_range hp).1
  obtain ⟨T, he⟩ := (Produces.refl A).filter L R
  have hs : HasSchmidtNumberLE 1 (filtered A L R) := by
    rw [← he]
    exact T.schmidt_le (Equiv.refl _) h.hasSchmidtNumberLE_one
  have hh := test_bound (Equiv.refl (Fin 2)) (ρ := filtered A L R) hs
  rw [test_letter (by decide : 0 < 2), Matrix.smul_mul, trace_smul] at hh
  norm_num [maxEntangledOverlap] at hh ⊢
  linarith

end Qubit

end Matrix.FullDimension
