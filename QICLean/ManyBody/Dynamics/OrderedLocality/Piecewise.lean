/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.IntegerBox
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import QICLean.Analysis.Exponential.HermitianUnitaryPath
public import QICLean.ManyBody.Dynamics.Interaction
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Aesop.Main
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import QICLean.ManyBody.Sites.Placement.Basic

/-!
# Piecewise-constant local Hamiltonians and piecewise calculus

This module defines finite piecewise-constant local Hamiltonians on a finite integer box
`Λ = ManyBody.integerBox a b ⊆ ℤ^D`, their regional unitary evolutions
`ManyBody.pieceEvolution`, closure under time truncation and post-time conjugation by products of
on-site unitaries, piecewise Fundamental Theorem of Calculus, and Picard–Gronwall iteration.

## Main definitions

* `ManyBody.LocalTermFamily` — local Hermitian Hamiltonian terms indexed by subsets `Z ⊆ Λ`.
* `ManyBody.LocalStep`, `ManyBody.pieceEvolution`, `ManyBody.activeHam`, `ManyBody.truncateSteps`,
  `ManyBody.conjAfterSteps`.

## Main results

* `ManyBody.pieceEvolution_truncateSteps` — freezing evolution after time `t₁`.
* `ManyBody.pieceEvolution_conjAfterSteps_le`, `ManyBody.pieceEvolution_conjAfterSteps_ge` —
  post-time conjugation identity for propagators.
* `ManyBody.intervalIntegral_eq_sub_of_piecewise_hasDerivAt` — piecewise FTC.
* `ManyBody.picard_gronwall_le_exp` — Picard–Gronwall exponential bound.
-/

@[expose] public section

open Matrix MeasureTheory NormedSpace Filter
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace ManyBody

section LocalTermFamily

variable {D : ℕ} {a b : Fin D → ℤ}
variable {X : integerBox a b → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

/-- A local Hermitian Hamiltonian on a finite integer box `Λ = integerBox a b`, represented by
terms indexed by subsets `Z ⊆ Λ` of `ℓ¹`-diameter at most `r_H` with site norm budget `≤ J`. -/
structure LocalTermFamily (X : integerBox a b → Type*) [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] (r_H : ℕ) (J : ℝ) where
  /-- The term supported on subset `Z`. -/
  term : Finset (integerBox a b) → Matrix (Config X) (Config X) ℂ
  /-- Each term `term Z` is supported on `Z`. -/
  mem : ∀ Z, term Z ∈ supportedOperators X Z
  /-- Each term is Hermitian. -/
  isHermitian : ∀ Z, (term Z).IsHermitian
  /-- Terms on subsets of diameter exceeding `r_H` vanish. -/
  zero_of_not_diam : ∀ Z, ¬ (∀ x ∈ Z, ∀ y ∈ Z, l1Dist x.val y.val ≤ r_H) → term Z = 0
  /-- At every site `x`, the norms of terms touching `x` sum to at most `J`. -/
  site_bound : ∀ x : integerBox a b,
    ∑ Z ∈ Finset.univ.filter (fun Z : Finset (integerBox a b) ↦ x ∈ Z), ‖term Z‖ ≤ J

namespace LocalTermFamily

variable {r_H : ℕ} {J : ℝ}

/-- The zero local Hamiltonian family (for `0 ≤ J`). -/
def zero (hJ : 0 ≤ J) : LocalTermFamily X r_H J where
  term _ := 0
  mem _ := zero_mem _
  isHermitian _ := Matrix.isHermitian_zero
  zero_of_not_diam _ _ := rfl
  site_bound _ := by simp [hJ]

/-- Negation of a local Hamiltonian family. -/
def neg (K : LocalTermFamily X r_H J) : LocalTermFamily X r_H J where
  term Z := -K.term Z
  mem Z := neg_mem (K.mem Z)
  isHermitian Z := (K.isHermitian Z).neg
  zero_of_not_diam Z h := by simp [K.zero_of_not_diam Z h]
  site_bound x := by simpa using K.site_bound x

/-- Build a `LocalTermFamily` from any finitely-indexed local Hermitian `Interaction`. -/
noncomputable def ofInteraction {ι : Type*} [Fintype ι] {S : ι → Finset (integerBox a b)}
    (Φ : Interaction X S) (hHerm : ∀ i, (Φ.term i).IsHermitian)
    (hdiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r_H)
    (hlocal : ∀ x : integerBox a b,
      ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ S i), ‖Φ.term i‖ ≤ J) :
    LocalTermFamily X r_H J where
  term Z := ∑ i ∈ Finset.univ.filter (fun i ↦ S i = Z), Φ.term i
  mem Z := sum_mem fun i hi ↦ by
    have hEq : S i = Z := (Finset.mem_filter.mp hi).2
    simpa [hEq] using Φ.mem i
  isHermitian Z := (isSelfAdjoint_sum _ fun i _ ↦ (hHerm i).isSelfAdjoint).isHermitian
  zero_of_not_diam Z hZ := Finset.sum_eq_zero fun i hi ↦ by
    have hEq : S i = Z := (Finset.mem_filter.mp hi).2
    exact absurd (hEq ▸ hdiam i) hZ
  site_bound x := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun i : ι ↦ x ∈ S i))
      (t := Finset.univ.filter (fun Z : Finset (integerBox a b) ↦ x ∈ Z))
      (g := S)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun i ↦ ‖Φ.term i‖)
    have hfilt (Z : Finset (integerBox a b)) (hZ : x ∈ Z) :
        (Finset.univ.filter (fun i : ι ↦ x ∈ S i)).filter (fun i ↦ S i = Z) =
          Finset.univ.filter (fun i : ι ↦ S i = Z) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rwa [h], h⟩⟩
    calc ∑ Z ∈ Finset.univ.filter (fun Z : Finset (integerBox a b) ↦ x ∈ Z),
            ‖∑ i ∈ Finset.univ.filter (fun i ↦ S i = Z), Φ.term i‖
        ≤ ∑ Z ∈ Finset.univ.filter (fun Z : Finset (integerBox a b) ↦ x ∈ Z),
            ∑ i ∈ Finset.univ.filter (fun i ↦ S i = Z), ‖Φ.term i‖ :=
          Finset.sum_le_sum fun Z _ ↦ norm_sum_le _ _
      _ = ∑ Z ∈ Finset.univ.filter (fun Z : Finset (integerBox a b) ↦ x ∈ Z),
            ∑ i ∈ (Finset.univ.filter (fun i : ι ↦ x ∈ S i)).filter (fun i ↦ S i = Z),
              ‖Φ.term i‖ :=
          Finset.sum_congr rfl fun Z hZ ↦ by rw [hfilt Z (Finset.mem_filter.mp hZ).2]
      _ = ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ S i), ‖Φ.term i‖ := hfib
      _ ≤ J := hlocal x

/-- Conjugation of a local Hamiltonian family by a support-preserving unitary `W`. -/
def conj (K : LocalTermFamily X r_H J) (W : Matrix (Config X) (Config X) ℂ)
    (hW_unit : W ∈ Matrix.unitaryGroup (Config X) ℂ)
    (hW_supp : ∀ Z M, M ∈ supportedOperators X Z → Wᴴ * M * W ∈ supportedOperators X Z) :
    LocalTermFamily X r_H J where
  term Z := Wᴴ * K.term Z * W
  mem Z := hW_supp Z (K.term Z) (K.mem Z)
  isHermitian Z := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, (K.isHermitian Z).eq, Matrix.mul_assoc]
  zero_of_not_diam Z h := by simp [K.zero_of_not_diam Z h]
  site_bound x := by
    have hnorm (Z : Finset (integerBox a b)) : ‖Wᴴ * K.term Z * W‖ = ‖K.term Z‖ := by
      rw [← star_eq_conjTranspose, CStarRing.norm_mul_mem_unitary _ hW_unit,
        CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hW_unit)]
    simpa [hnorm] using K.site_bound x

/-- The Hamiltonian obtained by summing terms satisfying a decidable predicate `p`. -/
def hamOf (K : LocalTermFamily X r_H J) (p : Finset (integerBox a b) → Prop)
    [DecidablePred p] : Matrix (Config X) (Config X) ℂ :=
  ∑ Z ∈ Finset.univ.filter p, K.term Z

/-- The partial Hamiltonian of `K` on a region `Y`. -/
def partialHam (K : LocalTermFamily X r_H J) (Y : Finset (integerBox a b)) :
    Matrix (Config X) (Config X) ℂ :=
  K.hamOf (fun Z ↦ Z ⊆ Y)

/-- The total Hamiltonian of `K`. -/
def totalHam (K : LocalTermFamily X r_H J) : Matrix (Config X) (Config X) ℂ :=
  K.hamOf (fun _ ↦ True)

@[simp]
theorem hamOf_zero (hJ : 0 ≤ J) (p : Finset (integerBox a b) → Prop) [DecidablePred p] :
    (zero (X := X) (r_H := r_H) hJ).hamOf p = 0 := by
  simp [hamOf, zero]

theorem hamOf_neg (K : LocalTermFamily X r_H J) (p : Finset (integerBox a b) → Prop)
    [DecidablePred p] : K.neg.hamOf p = -K.hamOf p := by
  simp [hamOf, neg]

theorem totalHam_ofInteraction {ι : Type*} [Fintype ι] {S : ι → Finset (integerBox a b)}
    (Φ : Interaction X S) (hHerm : ∀ i, (Φ.term i).IsHermitian)
    (hdiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r_H)
    (hlocal : ∀ x : integerBox a b,
      ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ S i), ‖Φ.term i‖ ≤ J) :
    (ofInteraction Φ hHerm hdiam hlocal).totalHam = Φ.hamiltonian := by
  simp only [totalHam, hamOf, ofInteraction, LocalInteraction.hamiltonian, Finset.filter_true]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

theorem hamOf_conj (K : LocalTermFamily X r_H J) (W : Matrix (Config X) (Config X) ℂ)
    (hW_unit : W ∈ Matrix.unitaryGroup (Config X) ℂ)
    (hW_supp : ∀ Z M, M ∈ supportedOperators X Z → Wᴴ * M * W ∈ supportedOperators X Z)
    (p : Finset (integerBox a b) → Prop) [DecidablePred p] :
    (K.conj W hW_unit hW_supp).hamOf p = Wᴴ * K.hamOf p * W := by
  simp only [hamOf, conj, Finset.mul_sum, Finset.sum_mul]

theorem isHermitian_hamOf (K : LocalTermFamily X r_H J)
    (p : Finset (integerBox a b) → Prop) [DecidablePred p] :
    (K.hamOf p).IsHermitian :=
  (isSelfAdjoint_sum _ fun Z _ ↦ (K.isHermitian Z).isSelfAdjoint).isHermitian

theorem hamOf_mem_supportedOperators (K : LocalTermFamily X r_H J)
    {p : Finset (integerBox a b) → Prop} [DecidablePred p]
    {Y : Finset (integerBox a b)} (hp : ∀ Z, p Z → Z ⊆ Y) :
    K.hamOf p ∈ supportedOperators X Y :=
  sum_mem fun Z hZ ↦ supportedOperators_mono (hp Z (Finset.mem_filter.mp hZ).2) (K.mem Z)

theorem partialHam_mem_supportedOperators (K : LocalTermFamily X r_H J)
    (Y : Finset (integerBox a b)) :
    K.partialHam Y ∈ supportedOperators X Y :=
  K.hamOf_mem_supportedOperators fun _ h ↦ h

end LocalTermFamily

/-- Conjugation by a product of on-site unitaries preserves `supportedOperators X Z`. -/
theorem onsiteProd_conj_mem_supportedOperators {V : Type*} [Fintype V] [DecidableEq V]
    {Y : V → Type*} [∀ v, Fintype (Y v)] [∀ v, DecidableEq (Y v)]
    (l : List V) (u : V → Matrix (Config Y) (Config Y) ℂ)
    (hsupp : ∀ v ∈ l, u v ∈ supportedOperators Y {v})
    (hunit : ∀ v ∈ l, u v ∈ Matrix.unitaryGroup (Config Y) ℂ)
    (Z : Finset V) (M : Matrix (Config Y) (Config Y) ℂ)
    (hM : M ∈ supportedOperators Y Z) :
    ((l.map u).prod)ᴴ * M * (l.map u).prod ∈ supportedOperators Y Z := by
  induction l generalizing M with
  | nil => simpa using hM
  | cons v l ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hv_s : u v ∈ supportedOperators Y {v} := hsupp v List.mem_cons_self
    have hv_u : u v ∈ Matrix.unitaryGroup (Config Y) ℂ := hunit v List.mem_cons_self
    have hinner : (u v)ᴴ * M * u v ∈ supportedOperators Y Z := by
      by_cases hv : v ∈ Z
      · have hvZ : u v ∈ supportedOperators Y Z :=
          supportedOperators_mono (Finset.singleton_subset_iff.mpr hv) hv_s
        exact mul_mem (mul_mem (star_mem hvZ) hM) hvZ
      · have hcomm : Commute (u v) M :=
          commute_of_mem_supportedOperators_of_disjoint hv_s hM
            (Finset.disjoint_singleton_left.mpr hv)
        have hstep : (u v)ᴴ * M * u v = M := by
          rw [Matrix.mul_assoc, ← hcomm.eq, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
            Matrix.mem_unitaryGroup_iff'.mp hv_u, Matrix.one_mul]
        simpa [hstep] using hM
    simpa only [Matrix.mul_assoc] using ih
      (fun w hw ↦ hsupp w (List.mem_cons_of_mem v hw))
      (fun w hw ↦ hunit w (List.mem_cons_of_mem v hw))
      ((u v)ᴴ * M * u v) hinner

/-- A product of on-site unitaries is unitary. -/
theorem onsiteProd_mem_unitaryGroup {V : Type*} [Fintype V] [DecidableEq V]
    {Y : V → Type*} [∀ v, Fintype (Y v)] [∀ v, DecidableEq (Y v)]
    (l : List V) (u : V → Matrix (Config Y) (Config Y) ℂ)
    (hunit : ∀ v ∈ l, u v ∈ Matrix.unitaryGroup (Config Y) ℂ) :
    (l.map u).prod ∈ Matrix.unitaryGroup (Config Y) ℂ := by
  induction l with
  | nil => simp [one_mem]
  | cons v l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_mem (hunit v List.mem_cons_self)
      (ih fun w hw ↦ hunit w (List.mem_cons_of_mem v hw))

end LocalTermFamily

/-! ### Piecewise-constant schedules and regional evolutions -/

section PiecewiseSchedule

variable {D : ℕ} {a b : Fin D → ℤ}
variable {X : integerBox a b → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
variable {r_H : ℕ} {J : ℝ}

/-- One constant-Hamiltonian time slice of duration `duration ≥ 0`. -/
structure LocalStep (X : integerBox a b → Type*) [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] (r_H : ℕ) (J : ℝ) where
  /-- Length of this time slice. -/
  duration : ℝ
  /-- The slice length is nonnegative. -/
  duration_nonneg : 0 ≤ duration
  /-- The local Hamiltonian active on this slice. -/
  ham : LocalTermFamily X r_H J

/-- Unitary evolution generated by a single local Hamiltonian `K` restricted to predicate `p`
over time `s`: `exp (-i β s K_p)`. -/
noncomputable def stepEvolution (p : Finset (integerBox a b) → Prop) [DecidablePred p]
    (K : LocalTermFamily X r_H J) (β s : ℝ) : Matrix (Config X) (Config X) ℂ :=
  Matrix.hermitianUnitaryPath (K.hamOf p) (-(β * s))

/-- Evolution of a piecewise-constant schedule `P : List (LocalStep X r_H J)` under terms
satisfying predicate `p`. After the total duration of `P`, the evolution stays constant. -/
noncomputable def pieceEvolution (p : Finset (integerBox a b) → Prop) [DecidablePred p]
    (β : ℝ) : List (LocalStep X r_H J) → ℝ → Matrix (Config X) (Config X) ℂ
  | [], _ => 1
  | step :: rest, t =>
      if t ≤ step.duration then
        stepEvolution p step.ham β t
      else
        pieceEvolution p β rest (t - step.duration) *
          stepEvolution p step.ham β step.duration

/-- The active local Hamiltonian at time `s` in a piecewise-constant schedule `P`. -/
noncomputable def activeHam (hJ : 0 ≤ J) :
    List (LocalStep X r_H J) → ℝ → LocalTermFamily X r_H J
  | [], _ => LocalTermFamily.zero hJ
  | step :: rest, s =>
      if s ≤ step.duration then step.ham else activeHam hJ rest (s - step.duration)

/-- The finite set of breakpoint times of a schedule `P` shifted by `t₀`. -/
noncomputable def stepBreakpoints : List (LocalStep X r_H J) → ℝ → Finset ℝ
  | [], _ => ∅
  | step :: rest, t₀ =>
      insert (t₀ + step.duration) (stepBreakpoints rest (t₀ + step.duration))

/-- Truncate a schedule `P` at time `t` so that evolution freezes after `t`. -/
noncomputable def truncateSteps :
    List (LocalStep X r_H J) → ℝ → List (LocalStep X r_H J)
  | [], _ => []
  | step :: rest, t =>
      if ht : t ≤ 0 then []
      else if t ≤ step.duration then
        [⟨t, le_of_not_ge ht, step.ham⟩]
      else
        step :: truncateSteps rest (t - step.duration)

/-- Conjugate all pieces strictly after time `r` by a support-preserving unitary `W`. -/
noncomputable def conjAfterSteps (W : Matrix (Config X) (Config X) ℂ)
    (hW_unit : W ∈ Matrix.unitaryGroup (Config X) ℂ)
    (hW_supp : ∀ Z M, M ∈ supportedOperators X Z → Wᴴ * M * W ∈ supportedOperators X Z) :
    List (LocalStep X r_H J) → ℝ → List (LocalStep X r_H J)
  | [], _ => []
  | step :: rest, r =>
      if hr : r ≤ 0 then
        ⟨step.duration, step.duration_nonneg, step.ham.conj W hW_unit hW_supp⟩ ::
          rest.map fun s ↦ ⟨s.duration, s.duration_nonneg, s.ham.conj W hW_unit hW_supp⟩
      else if hle : r ≤ step.duration then
        ⟨r, le_of_not_ge hr, step.ham⟩ ::
        ⟨step.duration - r, sub_nonneg.mpr hle, step.ham.conj W hW_unit hW_supp⟩ ::
        rest.map fun s ↦ ⟨s.duration, s.duration_nonneg, s.ham.conj W hW_unit hW_supp⟩
      else
        step :: conjAfterSteps W hW_unit hW_supp rest (r - step.duration)

/-! ### Elementary properties of `stepEvolution` and `pieceEvolution` -/

theorem stepEvolution_zero (p : Finset (integerBox a b) → Prop) [DecidablePred p]
    (K : LocalTermFamily X r_H J) (β : ℝ) : stepEvolution p K β 0 = 1 := by
  simp [stepEvolution]

theorem stepEvolution_add (p : Finset (integerBox a b) → Prop) [DecidablePred p]
    (K : LocalTermFamily X r_H J) (β s t : ℝ) :
    stepEvolution p K β (s + t) = stepEvolution p K β s * stepEvolution p K β t := by
  simp only [stepEvolution]
  rw [show -(β * (s + t)) = -(β * s) + -(β * t) by ring, Matrix.hermitianUnitaryPath_add]

theorem stepEvolution_mem_unitaryGroup (p : Finset (integerBox a b) → Prop) [DecidablePred p]
    (K : LocalTermFamily X r_H J) (β s : ℝ) :
    stepEvolution p K β s ∈ Matrix.unitaryGroup (Config X) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr
    (Matrix.hermitianUnitaryPath_mul_conjTranspose _ (K.isHermitian_hamOf p) _)

theorem stepEvolution_conjTranspose (p : Finset (integerBox a b) → Prop) [DecidablePred p]
    (K : LocalTermFamily X r_H J) (β s : ℝ) :
    (stepEvolution p K β s)ᴴ = stepEvolution p K β (-s) := by
  have h1 : stepEvolution p K β (-s) * stepEvolution p K β s = 1 := by
    rw [← stepEvolution_add, neg_add_cancel, stepEvolution_zero]
  have h2 : stepEvolution p K β s * (stepEvolution p K β s)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (stepEvolution_mem_unitaryGroup p K β s)
  calc (stepEvolution p K β s)ᴴ
      = (stepEvolution p K β (-s) * stepEvolution p K β s) * (stepEvolution p K β s)ᴴ := by
        rw [h1, Matrix.one_mul]
    _ = stepEvolution p K β (-s) := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]

theorem stepEvolution_mem_supportedOperators {p : Finset (integerBox a b) → Prop}
    [DecidablePred p] {Y : Finset (integerBox a b)} (hp : ∀ Z, p Z → Z ⊆ Y)
    (K : LocalTermFamily X r_H J) (β s : ℝ) :
    stepEvolution p K β s ∈ supportedOperators X Y :=
  hermitianUnitaryPath_mem_supportedOperators (K.hamOf_mem_supportedOperators hp) _

theorem stepEvolution_conj (p : Finset (integerBox a b) → Prop) [DecidablePred p]
    (K : LocalTermFamily X r_H J) (W : Matrix (Config X) (Config X) ℂ)
    (hW_unit : W ∈ Matrix.unitaryGroup (Config X) ℂ)
    (hW_supp : ∀ Z M, M ∈ supportedOperators X Z → Wᴴ * M * W ∈ supportedOperators X Z)
    (β s : ℝ) :
    stepEvolution p (K.conj W hW_unit hW_supp) β s = Wᴴ * stepEvolution p K β s * W := by
  have hWW : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW_unit
  have hWW' : Wᴴ * W = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW_unit
  have hunit : IsUnit Wᴴ := ⟨⟨Wᴴ, W, hWW', hWW⟩, rfl⟩
  have hinv : Wᴴ⁻¹ = W := Matrix.inv_eq_right_inv hWW'
  have harg : (-(β * s)) • (Complex.I • (Wᴴ * K.hamOf p * W)) =
      Wᴴ * ((-(β * s)) • (Complex.I • K.hamOf p)) * Wᴴ⁻¹ := by
    rw [hinv]; simp only [Matrix.mul_smul, Matrix.smul_mul]
  unfold stepEvolution Matrix.hermitianUnitaryPath
  rw [LocalTermFamily.hamOf_conj, harg, Matrix.exp_conj Wᴴ _ hunit, hinv]

@[simp]
theorem pieceEvolution_zero (p : Finset (integerBox a b) → Prop) [DecidablePred p]
    (β : ℝ) (P : List (LocalStep X r_H J)) : pieceEvolution p β P 0 = 1 := by
  cases P with
  | nil => rfl
  | cons step rest =>
    simp [pieceEvolution, step.duration_nonneg, stepEvolution_zero]

theorem pieceEvolution_mem_unitaryGroup (p : Finset (integerBox a b) → Prop) [DecidablePred p]
    (β : ℝ) (P : List (LocalStep X r_H J)) (t : ℝ) :
    pieceEvolution p β P t ∈ Matrix.unitaryGroup (Config X) ℂ := by
  induction P generalizing t with
  | nil => simp [pieceEvolution, one_mem]
  | cons step rest ih =>
    simp only [pieceEvolution]
    split_ifs
    · exact stepEvolution_mem_unitaryGroup p step.ham β t
    · exact mul_mem (ih (t - step.duration))
        (stepEvolution_mem_unitaryGroup p step.ham β step.duration)

theorem pieceEvolution_mem_supportedOperators {p : Finset (integerBox a b) → Prop}
    [DecidablePred p] {Y : Finset (integerBox a b)} (hp : ∀ Z, p Z → Z ⊆ Y)
    (β : ℝ) (P : List (LocalStep X r_H J)) (t : ℝ) :
    pieceEvolution p β P t ∈ supportedOperators X Y := by
  induction P generalizing t with
  | nil => simp [pieceEvolution, one_mem]
  | cons step rest ih =>
    simp only [pieceEvolution]
    split_ifs
    · exact stepEvolution_mem_supportedOperators hp step.ham β t
    · exact mul_mem (ih (t - step.duration))
        (stepEvolution_mem_supportedOperators hp step.ham β step.duration)

theorem continuous_pieceEvolution (p : Finset (integerBox a b) → Prop) [DecidablePred p]
    (β : ℝ) (P : List (LocalStep X r_H J)) :
    Continuous (pieceEvolution p β P) := by
  induction P with
  | nil => simpa [pieceEvolution] using continuous_const
  | cons step rest ih =>
    have h1 : Continuous (fun t : ℝ ↦ stepEvolution p step.ham β t) := by
      unfold stepEvolution
      exact (Matrix.continuous_hermitianUnitaryPath _).comp (by fun_prop)
    have h2 : Continuous (fun t : ℝ ↦
        pieceEvolution p β rest (t - step.duration) *
          stepEvolution p step.ham β step.duration) :=
      (ih.comp (continuous_id.sub continuous_const)).mul continuous_const
    exact Continuous.if_le h1 h2 continuous_id continuous_const fun t ht ↦ by
      simp [ht]

theorem pieceEvolution_single (p : Finset (integerBox a b) → Prop) [DecidablePred p]
    (β : ℝ) (step : LocalStep X r_H J) {t : ℝ} (ht : t ≤ step.duration) :
    pieceEvolution p β [step] t = stepEvolution p step.ham β t := by
  simp [pieceEvolution, ht]

theorem pieceEvolution_truncateSteps (p : Finset (integerBox a b) → Prop) [DecidablePred p]
    (β : ℝ) (P : List (LocalStep X r_H J)) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    pieceEvolution p β (truncateSteps P t₁) t₂ = pieceEvolution p β P t₁ := by
  induction P generalizing t₁ t₂ with
  | nil => simp [truncateSteps, pieceEvolution]
  | cons step rest ih =>
    unfold truncateSteps
    split_ifs with h0 hd
    · have ht0 : t₁ = 0 := le_antisymm h0 ht₁
      simp [ht0, pieceEvolution, step.duration_nonneg, stepEvolution_zero]
    · simp only [pieceEvolution]
      split_ifs with h2
      · have hEq : t₂ = t₁ := le_antisymm h2 hle
        simp [hEq]
      · simp
    · have ht₁_gt : step.duration < t₁ := not_le.mp hd
      have ht₂_gt : step.duration < t₂ := lt_of_lt_of_le ht₁_gt hle
      simp only [pieceEvolution, not_le.mpr ht₁_gt, not_le.mpr ht₂_gt, ↓reduceIte]
      rw [ih (sub_nonneg.mpr ht₁_gt.le) (sub_le_sub_right hle step.duration)]

theorem pieceEvolution_map_conj (p : Finset (integerBox a b) → Prop) [DecidablePred p]
    (W : Matrix (Config X) (Config X) ℂ)
    (hW_unit : W ∈ Matrix.unitaryGroup (Config X) ℂ)
    (hW_supp : ∀ Z M, M ∈ supportedOperators X Z → Wᴴ * M * W ∈ supportedOperators X Z)
    (β : ℝ) (P : List (LocalStep X r_H J)) (t : ℝ) :
    pieceEvolution p β
        (P.map fun s ↦ ⟨s.duration, s.duration_nonneg, s.ham.conj W hW_unit hW_supp⟩) t =
      Wᴴ * pieceEvolution p β P t * W := by
  have hWW : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW_unit
  have hWW' : Wᴴ * W = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW_unit
  induction P generalizing t with
  | nil => simp [pieceEvolution, hWW']
  | cons step rest ih =>
    simp only [List.map_cons, pieceEvolution]
    split_ifs
    · exact stepEvolution_conj p step.ham W hW_unit hW_supp β t
    · rw [ih (t - step.duration), stepEvolution_conj p step.ham W hW_unit hW_supp β step.duration]
      calc (Wᴴ * pieceEvolution p β rest (t - step.duration) * W) *
              (Wᴴ * stepEvolution p step.ham β step.duration * W)
          = Wᴴ * pieceEvolution p β rest (t - step.duration) * (W * Wᴴ) *
              stepEvolution p step.ham β step.duration * W := by
            simp only [Matrix.mul_assoc]
        _ = Wᴴ * (pieceEvolution p β rest (t - step.duration) *
              stepEvolution p step.ham β step.duration) * W := by
            rw [hWW, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem pieceEvolution_conjAfterSteps_le (p : Finset (integerBox a b) → Prop) [DecidablePred p]
    (W : Matrix (Config X) (Config X) ℂ)
    (hW_unit : W ∈ Matrix.unitaryGroup (Config X) ℂ)
    (hW_supp : ∀ Z M, M ∈ supportedOperators X Z → Wᴴ * M * W ∈ supportedOperators X Z)
    (β : ℝ) (P : List (LocalStep X r_H J)) {r t : ℝ} (ht : 0 ≤ t) (htr : t ≤ r) :
    pieceEvolution p β (conjAfterSteps W hW_unit hW_supp P r) t = pieceEvolution p β P t := by
  induction P generalizing r t with
  | nil => simp [conjAfterSteps, pieceEvolution]
  | cons step rest ih =>
    unfold conjAfterSteps
    split_ifs with hr hle
    · have ht0 : t = 0 := le_antisymm (htr.trans hr) ht
      simp [ht0]
    · simp only [pieceEvolution, htr, htr.trans hle, ↓reduceIte]
    · simp only [pieceEvolution]
      split_ifs with htd
      · rfl
      · have hd_lt : step.duration < t := not_le.mp htd
        rw [ih (sub_nonneg.mpr hd_lt.le) (sub_le_sub_right htr step.duration)]

theorem pieceEvolution_conjAfterSteps_ge (p : Finset (integerBox a b) → Prop) [DecidablePred p]
    (W : Matrix (Config X) (Config X) ℂ)
    (hW_unit : W ∈ Matrix.unitaryGroup (Config X) ℂ)
    (hW_supp : ∀ Z M, M ∈ supportedOperators X Z → Wᴴ * M * W ∈ supportedOperators X Z)
    (β : ℝ) (P : List (LocalStep X r_H J)) {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    pieceEvolution p β (conjAfterSteps W hW_unit hW_supp P r) t =
      Wᴴ * (pieceEvolution p β P t * (pieceEvolution p β P r)ᴴ) * W *
        pieceEvolution p β P r := by
  have hWW : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW_unit
  have hWW' : Wᴴ * W = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW_unit
  induction P generalizing r t with
  | nil => simp [conjAfterSteps, pieceEvolution, hWW']
  | cons step rest ih =>
    unfold conjAfterSteps
    split_ifs with hr0 hle
    · have hrEq : r = 0 := le_antisymm hr0 hr
      subst hrEq
      have hmap := pieceEvolution_map_conj p W hW_unit hW_supp β (step :: rest) t
      simp only [List.map_cons] at hmap
      simpa [pieceEvolution_zero] using hmap
    · have hsub_ev (s : ℝ) : stepEvolution p step.ham β (s - r) =
          stepEvolution p step.ham β s * (stepEvolution p step.ham β r)ᴴ := by
        rw [stepEvolution_conjTranspose, ← stepEvolution_add, sub_eq_add_neg]
      have hU_unit (s : ℝ) :
          stepEvolution p step.ham β s * (stepEvolution p step.ham β s)ᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp (stepEvolution_mem_unitaryGroup p step.ham β s)
      by_cases htr : t ≤ r
      · have hEq : t = r := le_antisymm htr hrt
        subst hEq
        simp only [pieceEvolution, le_rfl, hle, ↓reduceIte, hU_unit, Matrix.mul_one, hWW',
          Matrix.one_mul]
      · by_cases htd : t ≤ step.duration
        · have hsub_le : t - r ≤ step.duration - r := sub_le_sub_right htd r
          simp only [pieceEvolution, htr, hsub_le, htd, hle, ↓reduceIte,
            stepEvolution_conj, hsub_ev]
        · have hd_lt : step.duration < t := not_le.mp htd
          have hsub_gt : ¬ (t - r ≤ step.duration - r) := by linarith
          simp only [pieceEvolution, htr, hsub_gt, htd, hle, ↓reduceIte]
          rw [show t - r - (step.duration - r) = t - step.duration by ring,
            pieceEvolution_map_conj, stepEvolution_conj, hsub_ev]
          calc (Wᴴ * pieceEvolution p β rest (t - step.duration) * W) *
                  (Wᴴ * (stepEvolution p step.ham β step.duration *
                    (stepEvolution p step.ham β r)ᴴ) * W) *
                  stepEvolution p step.ham β r
              = Wᴴ * pieceEvolution p β rest (t - step.duration) * (W * Wᴴ) *
                  (stepEvolution p step.ham β step.duration *
                    (stepEvolution p step.ham β r)ᴴ) * W *
                  stepEvolution p step.ham β r := by
                simp only [Matrix.mul_assoc]
            _ = Wᴴ * (pieceEvolution p β rest (t - step.duration) *
                  stepEvolution p step.ham β step.duration *
                  (stepEvolution p step.ham β r)ᴴ) * W *
                  stepEvolution p step.ham β r := by
                rw [hWW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    · have hr_gt : step.duration < r := not_le.mp hle
      have ht_gt : step.duration < t := lt_of_lt_of_le hr_gt hrt
      simp only [pieceEvolution, not_le.mpr hr_gt, not_le.mpr ht_gt, ↓reduceIte]
      rw [ih (sub_nonneg.mpr hr_gt.le) (sub_le_sub_right hrt step.duration)]
      have hU0 : stepEvolution p step.ham β step.duration *
          (stepEvolution p step.ham β step.duration)ᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp (stepEvolution_mem_unitaryGroup p step.ham β step.duration)
      rw [Matrix.conjTranspose_mul]
      calc Wᴴ * (pieceEvolution p β rest (t - step.duration) *
              (pieceEvolution p β rest (r - step.duration))ᴴ) * W *
              pieceEvolution p β rest (r - step.duration) *
              stepEvolution p step.ham β step.duration
          = Wᴴ * (pieceEvolution p β rest (t - step.duration) *
              (stepEvolution p step.ham β step.duration *
                (stepEvolution p step.ham β step.duration)ᴴ) *
              (pieceEvolution p β rest (r - step.duration))ᴴ) * W *
              (pieceEvolution p β rest (r - step.duration) *
                stepEvolution p step.ham β step.duration) := by
            rw [hU0, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Wᴴ * (pieceEvolution p β rest (t - step.duration) *
              stepEvolution p step.ham β step.duration *
              ((stepEvolution p step.ham β step.duration)ᴴ *
                (pieceEvolution p β rest (r - step.duration))ᴴ)) * W *
              (pieceEvolution p β rest (r - step.duration) *
                stepEvolution p step.ham β step.duration) := by
            simp only [Matrix.mul_assoc]

/-! ### Piecewise differentiation, FTC, and Picard–Gronwall -/

theorem mem_stepBreakpoints_shift (P : List (LocalStep X r_H J)) (t₀ s : ℝ) :
    s ∈ stepBreakpoints P t₀ ↔ s - t₀ ∈ stepBreakpoints P 0 := by
  induction P generalizing t₀ s with
  | nil => simp [stepBreakpoints]
  | cons step rest ih =>
    simp only [stepBreakpoints, Finset.mem_insert, zero_add]
    rw [ih (t₀ + step.duration) s, ih step.duration (s - t₀)]
    have h1 : s = t₀ + step.duration ↔ s - t₀ = step.duration := by
      constructor <;> intro h <;> linarith
    have h2 : s - (t₀ + step.duration) = s - t₀ - step.duration := by ring
    rw [h1, h2]

theorem le_of_mem_stepBreakpoints (P : List (LocalStep X r_H J)) {t₀ s : ℝ}
    (hs : s ∈ stepBreakpoints P t₀) : t₀ ≤ s := by
  induction P generalizing t₀ with
  | nil => simp [stepBreakpoints] at hs
  | cons step rest ih =>
    simp only [stepBreakpoints, Finset.mem_insert] at hs
    rcases hs with rfl | hmem
    · linarith [step.duration_nonneg]
    · exact (le_add_of_nonneg_right step.duration_nonneg).trans (ih hmem)

theorem hasDerivAt_stepEvolution (p : Finset (integerBox a b) → Prop) [DecidablePred p]
    (K : LocalTermFamily X r_H J) (β s : ℝ) :
    HasDerivAt (stepEvolution p K β)
      ((-(Complex.I * (β : ℂ))) • (K.hamOf p * stepEvolution p K β s)) s := by
  have hfun : stepEvolution p K β =
      (fun u : ℝ ↦ exp (u • (Complex.I • K.hamOf p))) ∘ (fun r : ℝ ↦ (-β) * r) := by
    funext r
    simp [stepEvolution, Matrix.hermitianUnitaryPath]
  rw [hfun]
  have h1 : HasDerivAt (fun r : ℝ ↦ (-β) * r) (-β) s := by
    simpa using (hasDerivAt_id s).const_mul (-β)
  have h2 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • K.hamOf p) ((-β) * s)).scomp s h1
  refine h2.congr_deriv ?_
  rw [← Complex.coe_smul, Matrix.smul_mul, smul_smul]
  simp only [Function.comp_apply, Complex.ofReal_neg, neg_mul]
  rw [mul_comm (β : ℂ) Complex.I]

theorem hasDerivAt_stepEvolution_conjTranspose (p : Finset (integerBox a b) → Prop)
    [DecidablePred p] (K : LocalTermFamily X r_H J) (β s : ℝ) :
    HasDerivAt (fun r ↦ (stepEvolution p K β r)ᴴ)
      ((Complex.I * (β : ℂ)) • ((stepEvolution p K β s)ᴴ * K.hamOf p)) s := by
  have hfun : (fun r ↦ (stepEvolution p K β r)ᴴ) =
      (fun u : ℝ ↦ exp (u • (Complex.I • K.hamOf p))) ∘ (fun r : ℝ ↦ β * r) := by
    funext r
    rw [stepEvolution_conjTranspose, stepEvolution, Matrix.hermitianUnitaryPath, mul_neg, neg_neg]
    rfl
  rw [hfun]
  have h1 : HasDerivAt (fun r : ℝ ↦ β * r) β s := by
    simpa using (hasDerivAt_id s).const_mul β
  have h2 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • K.hamOf p) (β * s)).scomp s h1
  refine h2.congr_deriv ?_
  rw [stepEvolution_conjTranspose, stepEvolution, Matrix.hermitianUnitaryPath, mul_neg, neg_neg,
    ← Complex.coe_smul, Matrix.mul_smul, smul_smul, mul_comm (β : ℂ) Complex.I]

theorem hasDerivAt_pieceEvolution (p : Finset (integerBox a b) → Prop) [DecidablePred p]
    (hJ : 0 ≤ J) (β : ℝ) (P : List (LocalStep X r_H J)) {s : ℝ}
    (hs : s ∉ stepBreakpoints P 0) :
    HasDerivAt (pieceEvolution p β P)
      ((-(Complex.I * (β : ℂ))) • ((activeHam hJ P s).hamOf p * pieceEvolution p β P s)) s := by
  induction P generalizing s with
  | nil =>
    simpa [pieceEvolution, activeHam] using hasDerivAt_const s (1 : Matrix (Config X) (Config X) ℂ)
  | cons step rest ih =>
    simp only [stepBreakpoints, Finset.mem_insert, zero_add, not_or] at hs
    rcases lt_or_gt_of_ne hs.1 with hlt | hgt
    · have hev : pieceEvolution p β (step :: rest) =ᶠ[𝓝 s] stepEvolution p step.ham β := by
        filter_upwards [Iio_mem_nhds hlt] with r hr
        simp [pieceEvolution, le_of_lt (Set.mem_Iio.mp hr)]
      have hd := (hasDerivAt_stepEvolution p step.ham β s).congr_of_eventuallyEq hev
      simpa [pieceEvolution, activeHam, le_of_lt hlt] using hd
    · have hs' : s - step.duration ∉ stepBreakpoints rest 0 := by
        rw [← mem_stepBreakpoints_shift]; exact hs.2
      have hev : pieceEvolution p β (step :: rest) =ᶠ[𝓝 s]
          fun r ↦ pieceEvolution p β rest (r - step.duration) *
            stepEvolution p step.ham β step.duration := by
        filter_upwards [Ioi_mem_nhds hgt] with r hr
        simp [pieceEvolution, not_le.mpr (Set.mem_Ioi.mp hr)]
      have hcomp := (ih hs').scomp s ((hasDerivAt_id s).sub_const step.duration)
      have hmul := hcomp.mul_const (stepEvolution p step.ham β step.duration)
      have hd := hmul.congr_of_eventuallyEq hev
      refine hd.congr_deriv ?_
      simp only [pieceEvolution, activeHam, not_le.mpr hgt, ↓reduceIte, one_smul,
        Matrix.smul_mul, Matrix.mul_assoc]

theorem hasDerivAt_pieceEvolution_conjTranspose (p : Finset (integerBox a b) → Prop)
    [DecidablePred p] (hJ : 0 ≤ J) (β : ℝ) (P : List (LocalStep X r_H J)) {s : ℝ}
    (hs : s ∉ stepBreakpoints P 0) :
    HasDerivAt (fun r ↦ (pieceEvolution p β P r)ᴴ)
      ((Complex.I * (β : ℂ)) • ((pieceEvolution p β P s)ᴴ * (activeHam hJ P s).hamOf p)) s := by
  induction P generalizing s with
  | nil =>
    simpa [pieceEvolution, activeHam] using hasDerivAt_const s (1 : Matrix (Config X) (Config X) ℂ)
  | cons step rest ih =>
    simp only [stepBreakpoints, Finset.mem_insert, zero_add, not_or] at hs
    rcases lt_or_gt_of_ne hs.1 with hlt | hgt
    · have hev : (fun r ↦ (pieceEvolution p β (step :: rest) r)ᴴ) =ᶠ[𝓝 s]
          fun r ↦ (stepEvolution p step.ham β r)ᴴ := by
        filter_upwards [Iio_mem_nhds hlt] with r hr
        simp [pieceEvolution, le_of_lt (Set.mem_Iio.mp hr)]
      have hd := (hasDerivAt_stepEvolution_conjTranspose p step.ham β s).congr_of_eventuallyEq hev
      simpa [pieceEvolution, activeHam, le_of_lt hlt] using hd
    · have hs' : s - step.duration ∉ stepBreakpoints rest 0 := by
        rw [← mem_stepBreakpoints_shift]; exact hs.2
      have hev : (fun r ↦ (pieceEvolution p β (step :: rest) r)ᴴ) =ᶠ[𝓝 s]
          fun r ↦ (stepEvolution p step.ham β step.duration)ᴴ *
            (pieceEvolution p β rest (r - step.duration))ᴴ := by
        filter_upwards [Ioi_mem_nhds hgt] with r hr
        simp [pieceEvolution, not_le.mpr (Set.mem_Ioi.mp hr), Matrix.conjTranspose_mul]
      have hcomp := (ih hs').scomp s ((hasDerivAt_id s).sub_const step.duration)
      have hmul := hcomp.const_mul (stepEvolution p step.ham β step.duration)ᴴ
      have hd := hmul.congr_of_eventuallyEq hev
      refine hd.congr_deriv ?_
      simp only [pieceEvolution, activeHam, not_le.mpr hgt, ↓reduceIte, one_smul,
        Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.mul_assoc]

/-- Any function built continuously from `activeHam hJ P s` and `s` is interval-integrable
on `[0, t]`. -/
theorem intervalIntegrable_activeHam_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hJ : 0 ≤ J) (P : List (LocalStep X r_H J)) {t : ℝ} (ht : 0 ≤ t)
    (f : LocalTermFamily X r_H J → ℝ → E)
    (hf : ∀ K, ContinuousOn (f K) (Set.Icc 0 t)) :
    IntervalIntegrable (fun s ↦ f (activeHam hJ P s) s) volume 0 t := by
  induction P generalizing t f with
  | nil =>
    exact (hf (LocalTermFamily.zero hJ)).intervalIntegrable_of_Icc ht
  | cons step rest ih =>
    by_cases hle : t ≤ step.duration
    · have hcongr : Set.EqOn (fun s ↦ f (activeHam hJ (step :: rest) s) s) (f step.ham)
          (Set.Icc 0 t) := fun s hs ↦ by
        simp [activeHam, hs.2.trans hle]
      exact ((hf step.ham).congr hcongr).intervalIntegrable_of_Icc ht
    · have hd_lt : step.duration < t := not_le.mp hle
      have hleft : IntervalIntegrable (fun s ↦ f (activeHam hJ (step :: rest) s) s)
          volume 0 step.duration := by
        have hcongr : Set.EqOn (fun s ↦ f (activeHam hJ (step :: rest) s) s) (f step.ham)
            (Set.Icc 0 step.duration) := fun s hs ↦ by
          simp [activeHam, hs.2]
        exact (((hf step.ham).mono (Set.Icc_subset_Icc_right hd_lt.le)).congr
          hcongr).intervalIntegrable_of_Icc step.duration_nonneg
      have hright_shift : IntervalIntegrable
          (fun u ↦ f (activeHam hJ rest u) (u + step.duration))
          volume 0 (t - step.duration) := by
        refine ih (sub_nonneg.mpr hd_lt.le) (fun K u ↦ f K (u + step.duration)) fun K ↦ ?_
        exact (hf K).comp (continuous_id.add continuous_const).continuousOn fun u hu ↦
          ⟨by linarith [hu.1, step.duration_nonneg], by linarith [hu.2]⟩
      have hright_shifted : IntervalIntegrable
          (fun s ↦ f (activeHam hJ rest (s - step.duration)) s) volume step.duration t := by
        have h := hright_shift.comp_sub_right step.duration
        simpa [sub_self, sub_add_cancel] using h
      have hright : IntervalIntegrable (fun s ↦ f (activeHam hJ (step :: rest) s) s)
          volume step.duration t := by
        refine hright_shifted.congr_ae ?_
        refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ ?_
        rw [Set.uIoc_of_le hd_lt.le] at hs
        simp [activeHam, not_le.mpr hs.1]
      exact hleft.trans hright

/-- Piecewise Fundamental Theorem of Calculus along the breakpoints of `P`. -/
theorem intervalIntegral_eq_sub_of_piecewise_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : List (LocalStep X r_H J)) {t : ℝ} (ht : 0 ≤ t)
    {F F' : ℝ → E}
    (hF_cont : ContinuousOn F (Set.Icc 0 t))
    (hF_deriv : ∀ s ∈ Set.Ioo 0 t, s ∉ stepBreakpoints P 0 → HasDerivAt F (F' s) s)
    (hF'_int : IntervalIntegrable F' volume 0 t) :
    ∫ s in (0 : ℝ)..t, F' s = F t - F 0 := by
  induction P generalizing t F F' with
  | nil =>
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF_cont
      (fun s hs ↦ hF_deriv s hs (by simp [stepBreakpoints])) hF'_int
  | cons step rest ih =>
    by_cases hle : t ≤ step.duration
    · refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF_cont (fun s hs ↦ ?_) hF'_int
      refine hF_deriv s hs fun hmem ↦ ?_
      have hge : step.duration ≤ s := by
        simp only [stepBreakpoints, Finset.mem_insert, zero_add] at hmem
        rcases hmem with rfl | hmem'
        · exact le_rfl
        · exact le_of_mem_stepBreakpoints rest hmem'
      linarith [hs.2]
    · have hd_lt : step.duration < t := not_le.mp hle
      have hI1 : ∫ s in (0 : ℝ)..step.duration, F' s = F step.duration - F 0 := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le step.duration_nonneg
          (hF_cont.mono (Set.Icc_subset_Icc_right hd_lt.le)) (fun s hs ↦ ?_)
          (hF'_int.mono_set (Set.uIcc_subset_uIcc_left
            (Set.mem_uIcc.mpr (Or.inl ⟨step.duration_nonneg, hd_lt.le⟩))))
        refine hF_deriv s ⟨hs.1, hs.2.trans hd_lt⟩ fun hmem ↦ ?_
        have hge : step.duration ≤ s := by
          simp only [stepBreakpoints, Finset.mem_insert, zero_add] at hmem
          rcases hmem with rfl | hmem'
          · exact le_rfl
          · exact le_of_mem_stepBreakpoints rest hmem'
        linarith [hs.2]
      have hint_r : IntervalIntegrable F' volume step.duration t :=
        hF'_int.mono_set (Set.uIcc_subset_uIcc_right
          (Set.mem_uIcc.mpr (Or.inl ⟨step.duration_nonneg, hd_lt.le⟩)))
      have hI2 : ∫ s in step.duration..t, F' s = F t - F step.duration := by
        have hshift := intervalIntegral.integral_comp_add_right F' step.duration
          (a := 0) (b := t - step.duration)
        simp only [zero_add, sub_add_cancel] at hshift
        rw [← hshift]
        have hih := ih (sub_nonneg.mpr hd_lt.le) (F := fun u ↦ F (u + step.duration))
          (F' := fun u ↦ F' (u + step.duration))
          (hF_cont.comp (continuous_id.add continuous_const).continuousOn fun u hu ↦
            ⟨by linarith [hu.1, step.duration_nonneg], by linarith [hu.2]⟩)
          (fun u hu hu_bp ↦ by
            have hnot : u + step.duration ∉ stepBreakpoints (step :: rest) 0 := by
              simp only [stepBreakpoints, Finset.mem_insert, zero_add, not_or]
              refine ⟨by linarith [hu.1], fun hmem ↦ hu_bp ?_⟩
              simpa [add_sub_cancel_right] using
                (mem_stepBreakpoints_shift rest step.duration _).mp hmem
            have hd := (hF_deriv (u + step.duration)
              ⟨by linarith [hu.1, step.duration_nonneg], by linarith [hu.2]⟩ hnot).scomp u
                ((hasDerivAt_id u).add_const step.duration)
            simpa [Function.comp_def] using hd)
          (by simpa [zero_add, sub_add_cancel] using hint_r.comp_add_right step.duration)
        simpa [zero_add, sub_add_cancel] using hih
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hF'_int.mono_set (Set.uIcc_subset_uIcc_left
          (Set.mem_uIcc.mpr (Or.inl ⟨step.duration_nonneg, hd_lt.le⟩)))) hint_r
      rw [← hadd, hI1, hI2]
      abel

end PiecewiseSchedule

end ManyBody
