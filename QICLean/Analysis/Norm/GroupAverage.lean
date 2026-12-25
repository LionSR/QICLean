/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.SchwingerDysonGibbs
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Averaging polynomial functions over a compact group of substitutions

Let a compact group `H` with a left-invariant probability measure `ν` act on the right on `G`,
`act (act x h') h = act x (h' h)`, by substitutions of the form
`ρ (act x h) = M₁(h) ρ(x) M₂(h)`. For a lattice gauge field, `H` is the group of gauge
transformations, `U_e ↦ h_{s(e)}⁻¹ U_e h_{t(e)}`. The average
`average f x = ∫ f (act x h) dν(h)` maps polynomial functions of degree at most `d` to polynomial
functions of degree at most `d` that are invariant, fixes invariant functions, and satisfies
`average (a b) = average(a) b` for invariant `b`: it is a conditional expectation onto the
invariant polynomial functions (`GroupAverage.conditionalExpectation`).

This is the gauge average used to pass from the Schwinger–Dyson equations of all polynomial
functions of the links to those of the gauge-invariant ones
(`docs/conjectures/lattice_bootstrap.md`, the gauge-averaged hierarchy).
-/

@[expose] public section

open MeasureTheory MatrixCoefficient

namespace GroupAverage

variable {G : Type*} [Group G] [TopologicalSpace G] {n : Type*} [Fintype n] [DecidableEq n]
  {ρ : G →* Matrix n n ℂ} {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [IsProbabilityMeasure ν]
  [ν.IsMulLeftInvariant] (act : G → H → G)

/-- The average of `f` over the substitutions `x ↦ act x h`. -/
noncomputable def average (f : G → ℂ) : G → ℂ := fun x ↦ ∫ h, f (act x h) ∂ν

variable {act}

omit [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [BorelSpace H] [ν.IsMulLeftInvariant] in
/-- The average of an invariant function is itself. -/
theorem average_eq_self {b : G → ℂ} (hb : ∀ x h, b (act x h) = b x) : average ν act b = b := by
  funext x; simp [average, hb]

omit [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [BorelSpace H] [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] in
/-- The average is linear over invariant functions. -/
theorem average_mul {b : G → ℂ} (hb : ∀ x h, b (act x h) = b x) (a : G → ℂ) :
    average ν act (a * b) = average ν act a * b := by
  funext x; simp only [average, Pi.mul_apply, hb, integral_mul_const]

omit [Group G] [TopologicalSpace G] [CompactSpace H] [IsProbabilityMeasure ν] in
/-- The average is invariant. -/
theorem average_invariant (hact : ∀ x h h', act (act x h') h = act x (h' * h)) (f : G → ℂ)
    (x : G) (h' : H) : average ν act f (act x h') = average ν act f x := by
  simp only [average, hact]
  exact integral_mul_left_eq_self (fun h ↦ f (act x h)) h'

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [ν.IsMulLeftInvariant] [Group H] [IsTopologicalGroup H] in
/-- **The average keeps the degree of a polynomial function.** -/
theorem average_mem_degreeLE (hρ : Continuous ρ) (hcont : ∀ x, Continuous (act x))
    (M₁ M₂ : H → Matrix n n ℂ) (hM : ∀ x h, ρ (act x h) = M₁ h * ρ x * M₂ h) {d : ℕ}
    {f : G → ℂ} (hf : f ∈ degreeLE ρ d) : average ν act f ∈ degreeLE ρ d := by
  set V := degreeLE ρ d
  let b := Module.finBasis ℂ V
  -- the substituted function, as an element of `V`
  let fh (h : H) : V := ⟨fun x ↦ f (act x h), comp_mem_degreeLE ρ (M₁ h) (M₂ h) (hM · h) hf⟩
  have hcoord (j : Fin (Module.finrank ℂ V)) : Continuous fun h ↦ b.repr (fh h) j := by
    obtain ⟨c, hc⟩ := HaarInvariant.exists_finsupp_eval (b.coord j)
    simp only [← b.coord_apply, hc, Finsupp.sum]
    exact continuous_finsetSum _ fun y _ ↦ continuous_const.mul
      ((SchwingerDyson.continuous_of_mem_degreeLE hρ hf).comp (hcont y))
  have hpt (h : H) (x : G) :
      f (act x h) = ∑ j, b.repr (fh h) j * ((b j : V) : G → ℂ) x := by
    have h2 := congrArg (fun v : V ↦ (v : G → ℂ) x) (b.sum_repr (fh h))
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h2
    exact h2.symm
  have heq : average ν act f = ∑ j, (∫ h, b.repr (fh h) j ∂ν) • ((b j : V) : G → ℂ) := by
    funext x
    simp only [average, hpt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hint (j : Fin (Module.finrank ℂ V)) :
        Integrable (fun h ↦ b.repr (fh h) j * ((b j : V) : G → ℂ) x) ν :=
      ((hcoord j).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ fun j _ ↦ hint j]
    simp only [integral_mul_const]
  rw [heq]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (b j).property

variable (ρ act) in
/-- The polynomial functions invariant under the substitutions `x ↦ act x h`. -/
def invariants : Subalgebra ℂ (polynomialFunctions ρ) where
  carrier := {f | ∀ x h, (f : G → ℂ) (act x h) = (f : G → ℂ) x}
  mul_mem' hf hg x h := by simp [hf x h, hg x h]
  add_mem' hf hg x h := by simp [hf x h, hg x h]
  algebraMap_mem' c x h := by simp

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [Group H]
  [IsTopologicalGroup H] [ν.IsMulLeftInvariant] in
theorem integrable_comp_act (hρ : Continuous ρ) (hcont : ∀ x, Continuous (act x))
    (f : polynomialFunctions ρ) (x : G) : Integrable (fun h ↦ (f : G → ℂ) (act x h)) ν := by
  obtain ⟨d, hd⟩ := f.property
  exact ((SchwingerDyson.continuous_of_mem_degreeLE hρ hd).comp (hcont x))
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- **The average is a conditional expectation onto the invariant polynomial functions.** -/
noncomputable def conditionalExpectation (hρ : Continuous ρ) (hcont : ∀ x, Continuous (act x))
    (hact : ∀ x h h', act (act x h') h = act x (h' * h)) (M₁ M₂ : H → Matrix n n ℂ)
    (hM : ∀ x h, ρ (act x h) = M₁ h * ρ x * M₂ h) :
    polynomialFunctions ρ →ₗ[ℂ] invariants ρ act where
  toFun f := ⟨⟨average ν act f, by
      obtain ⟨d, hd⟩ := f.property
      exact ⟨d, average_mem_degreeLE ν hρ hcont M₁ M₂ hM hd⟩⟩,
    fun x h ↦ average_invariant ν hact f x h⟩
  map_add' f g := by
    apply Subtype.ext; apply Subtype.ext; funext x
    simp only [average, Subalgebra.coe_add, Pi.add_apply]
    exact integral_add (integrable_comp_act ν hρ hcont f x) (integrable_comp_act ν hρ hcont g x)
  map_smul' c f := by
    apply Subtype.ext; apply Subtype.ext; funext x
    simp only [average, Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact integral_const_mul c _

section ConditionalExpectation

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable (hρ : Continuous ρ) (hcont : ∀ x, Continuous (act x))
  (hact : ∀ x h h', act (act x h') h = act x (h' * h)) (M₁ M₂ : H → Matrix n n ℂ)
  (hM : ∀ x h, ρ (act x h) = M₁ h * ρ x * M₂ h)

theorem conditionalExpectation_apply (f : polynomialFunctions ρ) :
    (((conditionalExpectation ν hρ hcont hact M₁ M₂ hM f : invariants ρ act) :
      polynomialFunctions ρ) : G → ℂ) = average ν act f := rfl

/-- The conditional expectation fixes the invariant polynomial functions. -/
theorem conditionalExpectation_of_mem (b : invariants ρ act) :
    conditionalExpectation ν hρ hcont hact M₁ M₂ hM b = b := by
  apply Subtype.ext; apply Subtype.ext
  rw [conditionalExpectation_apply]
  exact average_eq_self ν b.property

/-- The conditional expectation is linear over the invariant polynomial functions. -/
theorem conditionalExpectation_mul (a : polynomialFunctions ρ) (b : invariants ρ act) :
    conditionalExpectation ν hρ hcont hact M₁ M₂ hM (a * b) =
      conditionalExpectation ν hρ hcont hact M₁ M₂ hM a * b := by
  apply Subtype.ext; apply Subtype.ext
  rw [conditionalExpectation_apply]
  exact average_mul ν b.property a

end ConditionalExpectation

end GroupAverage
