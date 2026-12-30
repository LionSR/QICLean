/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.BlockBounds
public import QICLean.Analysis.Real.IsingInformation
import QICLean.ManyBody.Thermal.ClassicalMarkovField
import QICLean.ManyBody.Entropy.GibbsMarkov.RegionEntropy
import QICLean.Entropy.VonNeumann.EntropyDecomposition

/-!
# Exact mutual information of an Ising bond

A flip of one unobserved spin preserves the marginal coordinates and
interchanges the two energies. This proves uniformity of both marginal
states across a cut without counting their configurations. The same
involution evaluates the full entropy.
-/

@[expose] public section

open Matrix Finset ManyBody.GlobalMarkov
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace ManyBody.Ising

variable {V : Type*} [Fintype V] [DecidableEq V] {x y : V} {A : Finset V}
local notation "Spins" => (fun _ : V ↦ Bool)
local notation "Ω" => Config Spins

/-- Product of the two classical Ising spins. -/
def sign (x y : V) (σ : Ω) : ℝ := if σ x = σ y then 1 else -1

/-- Ising energy `-J Zₓ Zᵧ` on binary spins, with arbitrary spectator sites. -/
noncomputable def bond (x y : V) (J : ℝ) : Matrix Ω Ω ℂ :=
  diagonal fun σ ↦ ((-J * sign x y σ : ℝ) : ℂ)

/-- A bond acts only at its ends. -/
theorem bond_mem (x y : V) (J : ℝ) : bond x y J ∈ supportedOperators Spins {x, y} := by
  apply diagonal_mem_supportedOperators
  intro σ τ h
  simp only [sign, h x (by simp), h y (by simp)]

omit [DecidableEq V] in
/-- Real energies give a Hermitian Hamiltonian for either sign of the coupling. -/
theorem bond_isHermitian (x y : V) (J : ℝ) : (bond x y J).IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ Complex.conj_ofReal _)

/-- Operator norm of the bond. -/
@[simp]
theorem norm_bond (x y : V) (J : ℝ) : ‖bond x y J‖ = |J| := by
  rw [bond, l2_opNorm_diagonal]
  let f : Ω → ℂ := fun σ ↦ ((-J * sign x y σ : ℝ) : ℂ)
  have he (σ : Ω) : ‖f σ‖ = |J| := by
    by_cases h : σ x = σ y <;> simp [f, sign, h]
  exact le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg J)).mpr fun σ ↦ (he σ).le)
    ((he (fun _ ↦ false)).symm.le.trans (norm_le_pi_norm f _))

private def flipAt (x : V) : Ω ≃ Ω where
  toFun σ v := if v = x then !(σ v) else σ v
  invFun σ v := if v = x then !(σ v) else σ v
  left_inv σ := by ext v; by_cases h : v = x <;> simp [h]
  right_inv σ := by ext v; by_cases h : v = x <;> simp [h]

omit [Fintype V] in
private theorem flip_sign (h : x ≠ y) (σ : Ω) :
    sign x y (flipAt x σ) = -sign x y σ := by
  simp only [sign, flipAt, Equiv.coe_fn_mk, ite_eq_right h.symm]
  cases σ x <;> cases σ y <;> norm_num

private theorem sum_pair (h : x ≠ y) (F : ℝ → ℝ) :
    ∑ σ : Ω, F (sign x y σ) = Fintype.card Ω * ((F 1 + F (-1)) / 2) := by
  have he : (∑ σ : Ω, F (sign x y σ)) + ∑ σ : Ω, F (sign x y σ) =
      ∑ _ : Ω, (F 1 + F (-1)) := by
    conv_lhs => rhs; rw [← (flipAt x).sum_comp]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [flip_sign h]
    by_cases hs : σ x = σ y <;> simp [sign, hs, add_comm]
  rw [sum_const, card_univ, nsmul_eq_mul] at he
  linarith

private noncomputable def law (x y : V) (t : ℝ) (σ : Ω) : ℝ :=
  Real.exp (t * sign x y σ) / (Fintype.card Ω * Real.cosh t)

private theorem density (h : x ≠ y) (J β : ℝ) :
    gibbsState β (bond x y J) = diagonal fun σ ↦ (law x y (β * J) σ : ℂ) := by
  have hg := gibbsState_diagonal (X := Spins) β (fun _ : Unit ↦ fun σ ↦ -J * sign x y σ)
  simp only [Fintype.sum_unique, classicalGibbs, neg_mul_neg, ← mul_assoc] at hg
  rw [bond, hg, sum_pair h (fun u ↦ Real.exp (β * J * u))]
  simp only [law, Real.cosh_eq, mul_one, mul_neg_one, inv_mul_eq_div]

private theorem sum_law_mul_of_invariant (h : x ≠ y) (t : ℝ) (F : Ω → ℝ)
    (hf : ∀ σ, F (flipAt x σ) = F σ) :
    ∑ σ, law x y t σ * F σ = ∑ σ, law x y 0 σ * F σ := by
  have he : (∑ σ, law x y t σ * F σ) + ∑ σ, law x y t σ * F σ =
      (∑ σ, law x y 0 σ * F σ) + ∑ σ, law x y 0 σ * F σ := by
    conv_lhs => rhs; rw [← (flipAt x).sum_comp]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [hf, ← add_mul, ← add_mul]
    congr 1
    simp only [law, flip_sign h, zero_mul, Real.exp_zero, Real.cosh_zero, mul_one, ← add_div]
    have he : Real.exp (t * sign x y σ) + Real.exp (t * -sign x y σ) = 2 * Real.cosh t := by
      by_cases hs : σ x = σ y <;> simp [sign, hs, Real.cosh_eq] <;> ring
    rw [he]
    have := Real.cosh_pos t
    field_simp
    ring
  linarith

omit [Fintype V] in
private theorem flip_agrees (hx : x ∉ A) (σ : Ω) (v : V) (hv : v ∈ A) :
    flipAt x σ v = σ v := ite_eq_right (ne_of_mem_of_not_mem hv hx)

private theorem marginal_eq (h : x ≠ y) (hx : x ∉ A) (t : ℝ) (σ : Ω) :
    classicalMarginal (X := Spins) (law x y t) A σ =
      classicalMarginal (X := Spins) (law x y 0) A σ := by
  simp only [classicalMarginal, sum_filter]
  simpa only [mul_ite, mul_one, mul_zero] using sum_law_mul_of_invariant h t
    (fun τ ↦ if ∀ v ∈ A, τ v = σ v then 1 else 0) (by
      intro τ
      have he : (∀ v ∈ A, flipAt x τ v = σ v) ↔ ∀ v ∈ A, τ v = σ v :=
        forall_congr' fun v ↦ forall_congr' fun hv ↦ by rw [flip_agrees hx τ v hv]
      simp only [he])

private theorem entropy_law (h : x ≠ y) (t : ℝ) :
    ∑ σ, Real.negMulLog (law x y t σ) = Real.log (Fintype.card Ω) - Real.isingInformation t := by
  let D : ℝ := Fintype.card Ω
  have hd : 0 < D := by unfold D; positivity
  let c := Real.cosh t
  have hc : 0 < c := Real.cosh_pos _
  have hsum : ∑ σ, Real.negMulLog (law x y t σ) =
      D * ((Real.negMulLog (Real.exp t / (D * c)) +
        Real.negMulLog (Real.exp (-t) / (D * c))) / 2) := by
    simpa only [law, mul_one, mul_neg_one, D, c] using sum_pair h
      (fun u ↦ Real.negMulLog (Real.exp (t * u) / (D * c)))
  rw [hsum, Real.negMulLog, Real.negMulLog, Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_exp, Real.log_exp,
    Real.log_mul hd.ne' hc.ne', Real.isingInformation, Real.tanh_eq_sinh_div_cosh]
  change _ = Real.log D - (t * (Real.sinh t / c) - Real.log c)
  field_simp
  unfold c
  rw [Real.sinh_eq, Real.cosh_eq]
  ring

private theorem entropy_off (h : x ≠ y) (hx : x ∉ A) (t : ℝ)
    (ht : (diagonal fun σ ↦ (law x y t σ : ℂ)).IsHermitian)
    (h0 : (diagonal fun σ ↦ (law x y 0 σ : ℂ)).IsHermitian) :
    regionEntropyOf (X := Spins) _ ht A = regionEntropyOf (X := Spins) _ h0 A := by
  rw [regionEntropyOf_diagonal, regionEntropyOf_diagonal]
  simp only [marginal_eq h hx]
  congr 1
  apply sum_law_mul_of_invariant h
  intro σ
  congr 1
  unfold classicalMarginal
  refine sum_congr (filter_congr fun τ _ ↦ ?_) fun _ _ ↦ rfl
  exact forall_congr' fun v ↦ forall_congr' fun hv ↦ by rw [flip_agrees hx σ v hv]

private theorem entropy_across (h : x ≠ y) (hx : x ∈ A) (hy : y ∉ A) (t : ℝ)
    (ht : (diagonal fun σ ↦ (law x y t σ : ℂ)).IsHermitian)
    (h0 : (diagonal fun σ ↦ (law x y 0 σ : ℂ)).IsHermitian) :
    stateMutualInformation (X := Spins) _ ht A Aᶜ =
      stateMutualInformation (X := Spins) _ h0 A Aᶜ + Real.isingInformation t := by
  have he : regionEntropyOf (X := Spins) _ ht A = regionEntropyOf (X := Spins) _ h0 A := by
    have heq (t : ℝ) : law x y t = law y x t := by
      ext σ
      simp only [law, sign, eq_comm (a := σ x)]
    simp only [heq] at ht h0 ⊢
    exact entropy_off h.symm hy t ht h0
  rw [stateMutualInformation, stateMutualInformation, he,
    entropy_off h (show x ∉ Aᶜ by simpa) t ht h0, union_compl, regionEntropyOf_univ,
    regionEntropyOf_univ, vonNeumannEntropy_diagonal, vonNeumannEntropy_diagonal,
    entropy_law h, entropy_law h, Real.isingInformation_zero]
  ring

/-- The exact contribution of one crossing bond to the Gibbs mutual information.
The formula holds for either sign of the temperature and coupling, with any
number of additional sites. -/
theorem stateMutualInformation_bond (hx : x ∈ A) (hy : y ∉ A) (J β : ℝ) :
    stateMutualInformation (X := Spins) (gibbsState β (bond x y J))
      (gibbsState_isHermitian β (bond_isHermitian x y J)) A Aᶜ =
      Real.isingInformation (β * J) := by
  have h := ne_of_mem_of_not_mem hx hy
  have h0 : bond x y 0 = 0 := by simp [bond]
  have he := stateMutualInformation_gibbsState_eq_zero_of_one_side
    (X := Spins) (A := A) (bond_isHermitian x y 0) (Or.inl (by rw [h0]; exact zero_mem _)) β
  have hh := gibbsState_isHermitian β (bond_isHermitian x y 0)
  simp only [density h, mul_zero] at hh he ⊢
  rw [entropy_across h hx hy _ _ hh, he, zero_add]

end ManyBody.Ising
