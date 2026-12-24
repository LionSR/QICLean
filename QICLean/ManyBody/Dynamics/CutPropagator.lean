/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.CutPropagatorBoundary
public import QICLean.ManyBody.Dynamics.CutPropagatorSupport
public import QICLean.ManyBody.Dynamics.DecayPropagationLocalization
public import QICLean.ManyBody.Dynamics.InteractionOperations
public import QICLean.ManyBody.Sites.Cut

/-!
# Cutting an evolution along a region

Let `Φ(t)`, `t ∈ [0, 1]`, be a Hermitian interaction on a finite graph, `U` its propagator, and `I`
a region. The terms supported in `I` and the terms supported in `Iᶜ` have propagators `U_I` and
`U_{Iᶜ}`, which commute. With `U₀ = U_I U_{Iᶜ}` and `H_∂` the sum of the terms that meet both `I`
and `Iᶜ`, the evolution is `U = U₀ K` with `K' = i (U₀ᴴ H_∂ U₀) K`.

When the terms decay stretched-exponentially and the boundary of `I` has two far parts, covered by
`D₁` and `D₂`, the factor `K` is close to a product `K₁ K₂` of two unitaries supported on disjoint
regions `Z₁ ⊇ N_l(D₁)` and `Z₂ ⊇ N_l(D₂)`. The factor `K_j` is the propagator of the region
expectation on `Z_j` of `U₀ᴴ H_j U₀`, where `H_j` is the sum of the crossing terms supported in
`N_{l/2}(D_j)`. It is exactly unitary, exactly supported on `Z_j`, and it commutes with every
product of on-site unitaries that commutes with all terms.

## Main definitions

* `ManyBody.insideTerms`, `ManyBody.outsideTerms`, `ManyBody.nearCrossingTerms`: the terms inside a
  region, outside it, and crossing it near a set of sites.
* `ManyBody.IsCutPropagator`: the four factors `U_I`, `U_{Iᶜ}`, `K₁`, `K₂`, given by their
  differential equations.

## Main results

* `ManyBody.exists_isCutPropagator`: existence of the factors.
* `ManyBody.IsCutPropagator.hasDerivWithinAt_interactionPicture`: the exact equation of
  `K = (U_I U_{Iᶜ})ᴴ U`.
* `ManyBody.IsCutPropagator.mem_unitaryGroup`, `ManyBody.IsCutPropagator.mem_supportedOperators`,
  `ManyBody.IsCutPropagator.commute_piKronecker`: unitarity, supports and symmetry of the factors.
* `ManyBody.exists_norm_propagator_sub_cut_le`: the error of the factorization, with a constant
  independent of the system.

## References

* Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, Theorems `thm:lrbtdints` and
  `thm:lrbpe`, for the locality of the evolution used here.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

section Terms

variable {V : Type*} [DecidableEq V] {κ : Type*} [Fintype κ]

/-- The indices of the terms supported in `I`. -/
def insideTerms (T : κ → Finset V) (I : Finset V) : Finset κ :=
  Finset.univ.filter fun k ↦ T k ⊆ I

/-- The indices of the terms supported in the complement of `I`. A term with empty support belongs
to `ManyBody.insideTerms` only. -/
def outsideTerms (T : κ → Finset V) (I : Finset V) : Finset κ :=
  Finset.univ.filter fun k ↦ ¬T k ⊆ I ∧ Disjoint (T k) I

/-- The indices of the terms that meet both `I` and its complement and are supported within
distance `m` of `D`. -/
noncomputable def nearCrossingTerms [Fintype V] (G : SimpleGraph V) (T : κ → Finset V)
    (I D : Finset V) (m : ℕ) : Finset κ :=
  (crossingTerms T I).filter fun k ↦ T k ⊆ graphNeighborhood G D m

variable {T : κ → Finset V} {I : Finset V} {k : κ}

theorem mem_insideTerms : k ∈ insideTerms T I ↔ T k ⊆ I := by simp [insideTerms]

theorem mem_outsideTerms : k ∈ outsideTerms T I ↔ ¬T k ⊆ I ∧ Disjoint (T k) I := by
  simp [outsideTerms]

omit [DecidableEq V] in
theorem mem_crossingTerms_iff_not : k ∈ crossingTerms T I ↔ ¬T k ⊆ I ∧ ¬Disjoint (T k) I := by
  classical
  rw [mem_crossingTerms, Finset.not_subset, Finset.not_disjoint_iff, and_comm]

end Terms

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {κ : Type*} [Fintype κ] {T : κ → Finset V}

/-- The Hamiltonian is the sum of the terms inside `I`, outside `I`, and crossing `I`. -/
theorem Interaction.partialHamiltonian_inside_add_outside_add_crossing (Ψ : Interaction X T)
    (I : Finset V) :
    Ψ.partialHamiltonian (insideTerms T I) + Ψ.partialHamiltonian (outsideTerms T I) +
      Ψ.partialHamiltonian (crossingTerms T I) = Ψ.hamiltonian := by
  classical
  have h1 : Disjoint (insideTerms T I) (outsideTerms T I) :=
    Finset.disjoint_left.mpr fun k h h' ↦ (mem_outsideTerms.mp h').1 (mem_insideTerms.mp h)
  have h2 : Disjoint (insideTerms T I ∪ outsideTerms T I) (crossingTerms T I) :=
    Finset.disjoint_left.mpr fun k h h' ↦ by
      rw [Finset.mem_union, mem_insideTerms, mem_outsideTerms] at h
      rw [mem_crossingTerms_iff_not] at h'
      tauto
  unfold partialHamiltonian hamiltonian
  rw [← Finset.sum_union h1, ← Finset.sum_union h2]
  refine Finset.sum_congr (Finset.eq_univ_of_forall fun k ↦ ?_) fun _ _ ↦ rfl
  rw [Finset.mem_union, Finset.mem_union, mem_insideTerms, mem_outsideTerms,
    mem_crossingTerms_iff_not]
  tauto

/-- **The factors of an evolution cut along `I`.** `U_I` and `U_{Iᶜ}` are the propagators of the
terms supported in `I` and in `Iᶜ`. With `U₀ = U_I U_{Iᶜ}`, the factor `K_j` is the propagator of
the region expectation on `Z_j` of `U₀ᴴ H_j U₀`, where `H_j` is the sum of the terms with index in
`P_j`. These equations determine the four factors on `[0, 1]`. -/
structure IsCutPropagator (Φ : ℝ → Interaction X T) (I : Finset V) (P₁ P₂ : Finset κ)
    (Z₁ Z₂ : Finset V) (UI UC K₁ K₂ : ℝ → Matrix (Config X) (Config X) ℂ) : Prop where
  /-- `U_I(0) = 1`. -/
  inside_zero : UI 0 = 1
  /-- `U_I` is generated by the terms supported in `I`. -/
  inside_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt UI
    (Complex.I • ((Φ t).partialHamiltonian (insideTerms T I) * UI t)) (Icc 0 1) t
  /-- `U_{Iᶜ}(0) = 1`. -/
  outside_zero : UC 0 = 1
  /-- `U_{Iᶜ}` is generated by the terms supported in `Iᶜ`. -/
  outside_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt UC
    (Complex.I • ((Φ t).partialHamiltonian (outsideTerms T I) * UC t)) (Icc 0 1) t
  /-- `K₁(0) = 1`. -/
  left_zero : K₁ 0 = 1
  /-- `K₁` is generated by the region expectation of the evolved terms of `P₁`. -/
  left_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt K₁
    (Complex.I • (regionExpectation Z₁
      ((UI t * UC t)ᴴ * (Φ t).partialHamiltonian P₁ * (UI t * UC t)) * K₁ t)) (Icc 0 1) t
  /-- `K₂(0) = 1`. -/
  right_zero : K₂ 0 = 1
  /-- `K₂` is generated by the region expectation of the evolved terms of `P₂`. -/
  right_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt K₂
    (Complex.I • (regionExpectation Z₂
      ((UI t * UC t)ᴴ * (Φ t).partialHamiltonian P₂ * (UI t * UC t)) * K₂ t)) (Icc 0 1) t

variable {Φ : ℝ → Interaction X T} {I : Finset V} {P₁ P₂ : Finset κ} {Z₁ Z₂ : Finset V}
  {UI UC K₁ K₂ : ℝ → Matrix (Config X) (Config X) ℂ}

omit [Fintype κ] in
/-- A partial Hamiltonian of a continuous family of interactions is continuous. -/
theorem Interaction.continuousOn_partialHamiltonian {J : Set ℝ}
    (hcont : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) J) (P : Finset κ) :
    ContinuousOn (fun t ↦ (Φ t).partialHamiltonian P) J :=
  continuousOn_finsetSum _ fun k _ ↦ hcont k

omit [Fintype κ] in
/-- The generator of a factor `K_j` is continuous. -/
theorem continuousOn_regionExpectation_conj {U : ℝ → Matrix (Config X) (Config X) ℂ} {J : Set ℝ}
    (hcont : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) J) (hU : ContinuousOn U J) (P : Finset κ)
    (Z : Finset V) :
    ContinuousOn (fun t ↦ regionExpectation Z ((U t)ᴴ * (Φ t).partialHamiltonian P * U t)) J := by
  simp only [← regionExpectationCLM_apply]
  exact (regionExpectationCLM Z).continuous.comp_continuousOn
    ((hU.star.mul (Interaction.continuousOn_partialHamiltonian hcont P)).mul hU)

omit [Fintype κ] in
/-- The generator of a factor `K_j` is Hermitian. -/
theorem isHermitian_regionExpectation_conj {Ψ : Interaction X T}
    (hΨ : ∀ k, (Ψ.term k).IsHermitian) (U : Matrix (Config X) (Config X) ℂ) (P : Finset κ)
    (Z : Finset V) : (regionExpectation Z (Uᴴ * Ψ.partialHamiltonian P * U)).IsHermitian :=
  isHermitian_regionExpectation (Matrix.isHermitian_conjTranspose_mul_mul _
    (Interaction.isHermitian_partialHamiltonian fun k _ ↦ hΨ k))

/-- **Existence of the factors** for a continuous Hermitian interaction. -/
theorem exists_isCutPropagator
    (hHerm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hcont : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1)) (I : Finset V)
    (P₁ P₂ : Finset κ) (Z₁ Z₂ : Finset V) :
    ∃ UI UC K₁ K₂, IsCutPropagator Φ I P₁ P₂ Z₁ Z₂ UI UC K₁ K₂ := by
  have hP (P : Finset κ) := MatrixEvolution.exists_unitary_solution_Icc zero_le_one
    (Interaction.continuousOn_partialHamiltonian hcont P)
    fun t ht ↦ Interaction.isHermitian_partialHamiltonian fun k _ ↦ hHerm t ht k
  obtain ⟨UI, hI0, hI, -⟩ := hP (insideTerms T I)
  obtain ⟨UC, hC0, hC, -⟩ := hP (outsideTerms T I)
  have hUc : ContinuousOn (fun t ↦ UI t * UC t) (Icc 0 1) := fun t ht ↦
    (hI t ht).continuousWithinAt.mul (hC t ht).continuousWithinAt
  have hK (P : Finset κ) (Z : Finset V) := MatrixEvolution.exists_unitary_solution_Icc zero_le_one
    (continuousOn_regionExpectation_conj hcont hUc P Z)
    fun t ht ↦ isHermitian_regionExpectation_conj (hHerm t ht) (UI t * UC t) P Z
  obtain ⟨K₁, h10, h1, -⟩ := hK P₁ Z₁
  obtain ⟨K₂, h20, h2, -⟩ := hK P₂ Z₂
  exact ⟨UI, UC, K₁, K₂, hI0, hI, hC0, hC, h10, h1, h20, h2⟩

namespace IsCutPropagator

/-- **The four factors are unitary.** -/
theorem mem_unitaryGroup (h : IsCutPropagator Φ I P₁ P₂ Z₁ Z₂ UI UC K₁ K₂)
    (hHerm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    UI t ∈ unitaryGroup (Config X) ℂ ∧ UC t ∈ unitaryGroup (Config X) ℂ ∧
      K₁ t ∈ unitaryGroup (Config X) ℂ ∧ K₂ t ∈ unitaryGroup (Config X) ℂ := by
  have hP (P : Finset κ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ((Φ s).partialHamiltonian P).IsHermitian :=
    Interaction.isHermitian_partialHamiltonian fun k _ ↦ hHerm s hs k
  exact ⟨MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc (hP _) h.inside_zero
      h.inside_deriv ht,
    MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc (hP _) h.outside_zero
      h.outside_deriv ht,
    MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc
      (fun s hs ↦ isHermitian_regionExpectation_conj (hHerm s hs) _ _ _) h.left_zero
      h.left_deriv ht,
    MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc
      (fun s hs ↦ isHermitian_regionExpectation_conj (hHerm s hs) _ _ _) h.right_zero
      h.right_deriv ht⟩

/-- The product `U_I U_{Iᶜ}` is continuous on `[0, 1]`. -/
theorem continuousOn_mul (h : IsCutPropagator Φ I P₁ P₂ Z₁ Z₂ UI UC K₁ K₂) :
    ContinuousOn (fun t ↦ UI t * UC t) (Icc 0 1) := fun t ht ↦
  (h.inside_deriv t ht).continuousWithinAt.mul (h.outside_deriv t ht).continuousWithinAt

/-- **Supports of the factors**: `U_I` is supported on `I`, `U_{Iᶜ}` on `Iᶜ`, and `K_j` on
`Z_j`. -/
theorem mem_supportedOperators (h : IsCutPropagator Φ I P₁ P₂ Z₁ Z₂ UI UC K₁ K₂)
    (hcont : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    UI t ∈ supportedOperators X I ∧ UC t ∈ supportedOperators X Iᶜ ∧
      K₁ t ∈ supportedOperators X Z₁ ∧ K₂ t ∈ supportedOperators X Z₂ :=
  ⟨mem_supportedOperators_of_hasDerivWithinAt_Icc
      (Interaction.continuousOn_partialHamiltonian hcont _)
      (fun s _ ↦ (Φ s).partialHamiltonian_mem_supportedOperators fun _ hk ↦ mem_insideTerms.mp hk)
      h.inside_zero h.inside_deriv ht,
    mem_supportedOperators_of_hasDerivWithinAt_Icc
      (Interaction.continuousOn_partialHamiltonian hcont _)
      (fun s _ ↦ (Φ s).partialHamiltonian_mem_supportedOperators fun _ hk ↦
        Finset.subset_compl_iff_disjoint_right.mpr (mem_outsideTerms.mp hk).2)
      h.outside_zero h.outside_deriv ht,
    mem_supportedOperators_of_hasDerivWithinAt_Icc
      (continuousOn_regionExpectation_conj hcont h.continuousOn_mul _ _)
      (fun _ _ ↦ regionExpectation_mem_supportedOperators _ _) h.left_zero h.left_deriv ht,
    mem_supportedOperators_of_hasDerivWithinAt_Icc
      (continuousOn_regionExpectation_conj hcont h.continuousOn_mul _ _)
      (fun _ _ ↦ regionExpectation_mem_supportedOperators _ _) h.right_zero h.right_deriv ht⟩

/-- The factors `U_I` and `U_{Iᶜ}` commute. -/
theorem commute_inside_outside (h : IsCutPropagator Φ I P₁ P₂ Z₁ Z₂ UI UC K₁ K₂)
    (hcont : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : Commute (UI t) (UC t) :=
  commute_of_mem_supportedOperators_of_disjoint (h.mem_supportedOperators hcont ht).1
    (h.mem_supportedOperators hcont ht).2.1 disjoint_compl_right

/-- **Symmetry of the factors.** A product of on-site unitaries that commutes with every term at
every time commutes with the four factors. -/
theorem commute_piKronecker (h : IsCutPropagator Φ I P₁ P₂ Z₁ Z₂ UI UC K₁ K₂)
    (hcont : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    {w : (v : V) → Matrix (X v) (X v) ℂ} (hw : ∀ v, w v ∈ unitaryGroup (X v) ℂ)
    (hΦ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, Commute (piKronecker w) ((Φ t).term k)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Commute (piKronecker w) (UI t) ∧ Commute (piKronecker w) (UC t) ∧
      Commute (piKronecker w) (K₁ t) ∧ Commute (piKronecker w) (K₂ t) := by
  have hP (P : Finset κ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      Commute (piKronecker w) ((Φ s).partialHamiltonian P) :=
    Commute.sum_right _ _ _ fun k _ ↦ hΦ s hs k
  have hI (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) := MatrixEvolution.commute_of_hasDerivWithinAt_Icc
    (Interaction.continuousOn_partialHamiltonian hcont _) h.inside_zero h.inside_deriv (hP _) hs
  have hC (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) := MatrixEvolution.commute_of_hasDerivWithinAt_Icc
    (Interaction.continuousOn_partialHamiltonian hcont _) h.outside_zero h.outside_deriv (hP _) hs
  have hWu := piKronecker_mem_unitaryGroup hw
  -- the generators of `K₁` and `K₂` commute with the product unitary
  have hG (P : Finset κ) (Z : Finset V) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      Commute (piKronecker w) (regionExpectation Z
        ((UI s * UC s)ᴴ * (Φ s).partialHamiltonian P * (UI s * UC s))) := by
    have hU := (hI s hs).mul_right (hC s hs)
    exact commute_regionExpectation_of_commute_piKronecker hw
      (((commute_conjTranspose_of_mem_unitaryGroup hWu hU).mul_right (hP P s hs)).mul_right hU)
  exact ⟨hI t ht, hC t ht,
    MatrixEvolution.commute_of_hasDerivWithinAt_Icc
      (continuousOn_regionExpectation_conj hcont h.continuousOn_mul _ _) h.left_zero h.left_deriv
      (hG _ _) ht,
    MatrixEvolution.commute_of_hasDerivWithinAt_Icc
      (continuousOn_regionExpectation_conj hcont h.continuousOn_mul _ _) h.right_zero h.right_deriv
      (hG _ _) ht⟩

/-- The product `U₀ = U_I U_{Iᶜ}` is the propagator of the terms that do not cross `I`. -/
theorem hasDerivWithinAt_mul (h : IsCutPropagator Φ I P₁ P₂ Z₁ Z₂ UI UC K₁ K₂)
    (hcont : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t ↦ UI t * UC t)
      (Complex.I • (((Φ t).partialHamiltonian (insideTerms T I) +
        (Φ t).partialHamiltonian (outsideTerms T I)) * (UI t * UC t))) (Icc 0 1) t :=
  MatrixEvolution.hasDerivWithinAt_mul_of_commute (n := Config X) (U := UI) (V := UC)
    (G := fun t ↦ (Φ t).partialHamiltonian (insideTerms T I))
    (H := fun t ↦ (Φ t).partialHamiltonian (outsideTerms T I)) (h.inside_deriv t ht)
    (h.outside_deriv t ht)
    (commute_of_mem_supportedOperators_of_disjoint (h.mem_supportedOperators hcont ht).1
      ((Φ t).partialHamiltonian_mem_supportedOperators fun _ hk ↦
        Finset.subset_compl_iff_disjoint_right.mpr (mem_outsideTerms.mp hk).2) disjoint_compl_right)

open Classical in
/-- The product `U₀ = U_I U_{Iᶜ}` is the propagator of the restriction of the interaction to the
terms that do not cross `I`. -/
theorem hasDerivWithinAt_mul_restrict (h : IsCutPropagator Φ I P₁ P₂ Z₁ Z₂ UI UC K₁ K₂)
    (hcont : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t ↦ UI t * UC t)
      (Complex.I • (((Φ t).restrict (· ∉ crossingTerms T I)).hamiltonian * (UI t * UC t)))
      (Icc 0 1) t := by
  have h0 := h.hasDerivWithinAt_mul hcont ht
  have h1 := (Φ t).partialHamiltonian_inside_add_outside_add_crossing I
  have h2 := (Φ t).partialHamiltonian_filter_add_filter_not (· ∉ crossingTerms T I)
  simp only [not_not, Finset.filter_univ_mem] at h2
  rwa [add_right_cancel (h1.trans h2.symm), ← Interaction.hamiltonian_restrict] at h0

/-- **The exact factor of the crossing terms.** With `U₀ = U_I U_{Iᶜ}`, the evolution is
`U = U₀ K` where `K = U₀ᴴ U` solves `K' = i (U₀ᴴ H_∂ U₀) K` and `H_∂` is the sum of the terms that
meet both `I` and its complement. -/
theorem hasDerivWithinAt_interactionPicture (h : IsCutPropagator Φ I P₁ P₂ Z₁ Z₂ UI UC K₁ K₂)
    (hHerm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hcont : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    {U : ℝ → Matrix (Config X) (Config X) ℂ}
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    U t = UI t * UC t * ((UI t * UC t)ᴴ * U t) ∧
      HasDerivWithinAt (fun t ↦ (UI t * UC t)ᴴ * U t)
        (Complex.I • ((UI t * UC t)ᴴ * (Φ t).partialHamiltonian (crossingTerms T I) *
          (UI t * UC t) * ((UI t * UC t)ᴴ * U t))) (Icc 0 1) t := by
  have hu := h.mem_unitaryGroup hHerm ht
  have hUu : UI t * UC t ∈ unitaryGroup (Config X) ℂ := mul_mem hu.1 hu.2.1
  have hH (P : Finset κ) : ((Φ t).partialHamiltonian P).IsHermitian :=
    Interaction.isHermitian_partialHamiltonian fun k _ ↦ hHerm t ht k
  refine ⟨?_, MatrixEvolution.hasDerivWithinAt_conjTranspose_mul (n := Config X)
    (U := fun t ↦ UI t * UC t) (V := U)
    (G := fun t ↦ (Φ t).partialHamiltonian (insideTerms T I) +
      (Φ t).partialHamiltonian (outsideTerms T I))
    (H := fun t ↦ (Φ t).partialHamiltonian (crossingTerms T I)) ((hH _).add (hH _)) hUu
    (h.hasDerivWithinAt_mul hcont ht) ?_⟩
  · rw [← mul_assoc, ← star_eq_conjTranspose, Unitary.mul_star_self_of_mem hUu, one_mul]
  · rw [Interaction.partialHamiltonian_inside_add_outside_add_crossing]
    exact hU t ht

/-- **The error of the factorization is the error of the generators.** If `U₀ᴴ H_∂ U₀` is within
`ε` of the sum of the generators of `K₁` and `K₂`, then `U` is within `ε t` of
`U_I U_{Iᶜ} K₁ K₂`. -/
theorem norm_sub_le (h : IsCutPropagator Φ I P₁ P₂ Z₁ Z₂ UI UC K₁ K₂) (hZ : Disjoint Z₁ Z₂)
    (hHerm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hcont : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    {U : ℝ → Matrix (Config X) (Config X) ℂ} (hU0 : U 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t) {ε : ℝ}
    (hε : ∀ t ∈ Icc (0 : ℝ) 1, ‖(UI t * UC t)ᴴ * (Φ t).partialHamiltonian (crossingTerms T I) *
      (UI t * UC t) - (regionExpectation Z₁
        ((UI t * UC t)ᴴ * (Φ t).partialHamiltonian P₁ * (UI t * UC t)) + regionExpectation Z₂
        ((UI t * UC t)ᴴ * (Φ t).partialHamiltonian P₂ * (UI t * UC t)))‖ ≤ ε) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ‖U t - UI t * UC t * (K₁ t * K₂ t)‖ ≤ ε * t := by
  have hH (P : Finset κ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ((Φ s).partialHamiltonian P).IsHermitian :=
    Interaction.isHermitian_partialHamiltonian fun k _ ↦ hHerm s hs k
  exact MatrixEvolution.norm_sub_mul_mul_le (n := Config X) (U₀ := fun t ↦ UI t * UC t)
    (G := fun t ↦ (Φ t).partialHamiltonian (insideTerms T I) +
      (Φ t).partialHamiltonian (outsideTerms T I))
    (H := fun t ↦ (Φ t).partialHamiltonian (crossingTerms T I))
    (fun s hs ↦ (hH _ s hs).add (hH _ s hs)) (hH _)
    (fun s hs ↦ isHermitian_regionExpectation_conj (hHerm s hs) _ _ _)
    (fun s hs ↦ isHermitian_regionExpectation_conj (hHerm s hs) _ _ _)
    (by simp [h.inside_zero, h.outside_zero]) hU0 h.left_zero h.right_zero
    (fun s hs ↦ h.hasDerivWithinAt_mul hcont hs)
    (fun s hs ↦ by
      rw [Interaction.partialHamiltonian_inside_add_outside_add_crossing]
      exact hU s hs)
    h.left_deriv h.right_deriv
    (fun s hs ↦ commute_of_mem_supportedOperators_of_disjoint
      (h.mem_supportedOperators hcont hs).2.2.1 (regionExpectation_mem_supportedOperators _ _) hZ)
    hε ht

end IsCutPropagator

end ManyBody
