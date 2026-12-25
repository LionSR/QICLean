/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.OrderedLocality.Identities
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import QICLean.ManyBody.Sites.OrderedNorm
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Locality constants, ordered-norm supremum, and factorization bound

This module defines the explicit `(D, d, r_H)`-dependent constants for Section 4 of Isaac H. Kim
(*Global Markov property of quantum Gibbs states*, `hexagon:2612.03328v1`), the supremum
`ManyBody.orderedLocalitySup` (`G_{A:C|B}(t)`, Eq. 254), its monotonicity and boundedness, and
the approximate factorization integral bound `ManyBody.orderedNorm_pieceEvolution_sub_one_le`
(Eq. 278).
-/

@[expose] public section

open Matrix MeasureTheory NormedSpace Filter
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace ManyBody

/-! ### Explicit numerical constants depending only on `(D, d, r_H)` -/

/-- Upper bound `(2 r_H + 1)^D` on the size of a subset of `ℓ¹`-diameter at most `r_H` in `ℤ^D`. -/
def localBallCard (D r_H : ℕ) : ℕ :=
  (2 * r_H + 1) ^ D

/-- On-site unitary expansion overhead `(max d 1)^(2 (2 r_H + 1)^D)` for a diameter-`r_H` set. -/
def localExpansionFactor (D d r_H : ℕ) : ℝ :=
  ((max d 1 : ℕ) : ℝ) ^ (2 * localBallCard D r_H)

/-- Per-step commutator expansion factor `a₀ = 2 · (2 r_H + 1)^D · (max d 1)^(2 (2 r_H + 1)^D)`. -/
def localityStepFactor (D d r_H : ℕ) : ℝ :=
  2 * (localBallCard D r_H : ℝ) * localExpansionFactor D d r_H

/-- Explicit velocity prefactor `v₀(D, d, r_H) = a₀(D, d, r_H) · e² ≥ 1` in Proposition 2. -/
noncomputable def localityVelocityFactor (D d r_H : ℕ) : ℝ :=
  localityStepFactor D d r_H * Real.exp 2

/-- Explicit geometric prefactor `C₀(D, d, r_H) ≥ 1` in Proposition 2. -/
noncomputable def localityPrefactor (D _d r_H : ℕ) : ℝ :=
  max 1 (((1 + Real.exp (-(1 / (max r_H 1 : ℝ)))) /
    (1 - Real.exp (-(1 / (max r_H 1 : ℝ))))) ^ D)

theorem one_le_localBallCard (D r_H : ℕ) : 1 ≤ localBallCard D r_H :=
  Nat.one_le_pow D (2 * r_H + 1) (Nat.succ_pos _)

theorem one_le_localExpansionFactor (D d r_H : ℕ) : 1 ≤ localExpansionFactor D d r_H := by
  unfold localExpansionFactor
  have h1 : (1 : ℝ) ≤ ((max d 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right d 1
  exact one_le_pow₀ h1

theorem two_le_localityStepFactor (D d r_H : ℕ) : 2 ≤ localityStepFactor D d r_H := by
  unfold localityStepFactor
  have h1 : (1 : ℝ) ≤ (localBallCard D r_H : ℝ) := by exact_mod_cast one_le_localBallCard D r_H
  have h2 : (1 : ℝ) ≤ localExpansionFactor D d r_H := one_le_localExpansionFactor D d r_H
  nlinarith

theorem one_le_localityVelocityFactor (D d r_H : ℕ) : 1 ≤ localityVelocityFactor D d r_H := by
  unfold localityVelocityFactor
  have h1 := two_le_localityStepFactor D d r_H
  have h2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  nlinarith

theorem one_le_localityPrefactor (D d r_H : ℕ) : 1 ≤ localityPrefactor D d r_H :=
  le_max_left _ _

theorem localityPrefactor_pos (D d r_H : ℕ) : 0 < localityPrefactor D d r_H :=
  lt_of_lt_of_le zero_lt_one (one_le_localityPrefactor D d r_H)

/-- Velocity-matching identity: `a₀ · β J · exp (μ r_H) = v₀ · (1 + β J)` for
`μ = (2 + log (1 + 1 / (β J))) / r_H`. -/
theorem localityStepFactor_mul_exp_mu_eq (D d : ℕ) {r_H : ℕ} (hr : 1 ≤ r_H)
    {β J : ℝ} (hβJ : 0 < β * J) :
    localityStepFactor D d r_H * β * J *
        Real.exp (((2 + Real.log (1 + 1 / (β * J))) / (r_H : ℝ)) * (r_H : ℝ)) =
      localityVelocityFactor D d r_H * (1 + β * J) := by
  have hr_pos : (0 : ℝ) < (r_H : ℝ) := by exact_mod_cast hr
  have hpos : 0 < 1 + 1 / (β * J) := by linarith [div_pos one_pos hβJ]
  rw [div_mul_cancel₀ _ hr_pos.ne', Real.exp_add, Real.exp_log hpos]
  have h1 : β * J * (1 + 1 / (β * J)) = 1 + β * J := by
    rw [mul_add, mul_one, mul_one_div_cancel hβJ.ne', add_comm]
  unfold localityVelocityFactor
  calc localityStepFactor D d r_H * β * J * (Real.exp 2 * (1 + 1 / (β * J)))
      = localityStepFactor D d r_H * Real.exp 2 * (β * J * (1 + 1 / (β * J))) := by ring
    _ = localityStepFactor D d r_H * Real.exp 2 * (1 + β * J) := by rw [h1]

/-- Covering identity `(A ∪ B) ∪ (B ∪ C) = Finset.univ` from `A ∪ B ∪ C = Finset.univ`. -/
theorem union_AB_BC_eq_univ {V : Type*} [Fintype V] [DecidableEq V] {A B C : Finset V}
    (hcover : A ∪ B ∪ C = Finset.univ) : (A ∪ B) ∪ (B ∪ C) = Finset.univ := by
  ext x
  have hx : x ∈ A ∪ B ∪ C := by rw [hcover]; exact Finset.mem_univ x
  simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hx ⊢
  tauto

/-- On-site expansion product bound on any subset of diameter at most `r_H`. -/
theorem prod_card_sq_le_localExpansionFactor {D d : ℕ} {a b : Fin D → ℤ}
    {X : integerBox a b → Type*} [∀ v, Fintype (X v)]
    (hd : ∀ v, Fintype.card (X v) ≤ d) {r_H : ℕ} {Z : Finset (integerBox a b)}
    (hdiam : ∀ x ∈ Z, ∀ y ∈ Z, l1Dist x.val y.val ≤ r_H) :
    ∏ v ∈ Z, (Fintype.card (X v) : ℝ) ^ 2 ≤ localExpansionFactor D d r_H := by
  have hbase : (1 : ℝ) ≤ ((max d 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right d 1
  have hprod_le : ∀ S : Finset (integerBox a b),
      ∏ v ∈ S, (Fintype.card (X v) : ℝ) ^ 2 ≤ (((max d 1 : ℕ) : ℝ) ^ 2) ^ S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert v S hv ih =>
      rw [Finset.prod_insert hv, Finset.card_insert_of_notMem hv,
        pow_succ' (((max d 1 : ℕ) : ℝ) ^ 2)]
      have hv_le : (Fintype.card (X v) : ℝ) ^ 2 ≤ ((max d 1 : ℕ) : ℝ) ^ 2 := by
        have h1 : (Fintype.card (X v) : ℝ) ≤ ((max d 1 : ℕ) : ℝ) := by
          exact_mod_cast (hd v).trans (le_max_left d 1)
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      exact mul_le_mul hv_le ih (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  calc ∏ v ∈ Z, (Fintype.card (X v) : ℝ) ^ 2
      ≤ (((max d 1 : ℕ) : ℝ) ^ 2) ^ Z.card := hprod_le Z
    _ = ((max d 1 : ℕ) : ℝ) ^ (2 * Z.card) := by rw [← pow_mul]
    _ ≤ ((max d 1 : ℕ) : ℝ) ^ (2 * localBallCard D r_H) :=
        pow_le_pow_right₀ hbase (Nat.mul_le_mul_left 2 (card_subset_le_of_diam_le hdiam))

/-- A product of on-site operators whose sites all lie in `R` is supported on `R`. -/
theorem onsiteProd_mem_supportedOperators_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    {Y : V → Type*} [∀ v, Fintype (Y v)] [∀ v, DecidableEq (Y v)]
    {R : Finset V} (l : List V) (u : V → Matrix (Config Y) (Config Y) ℂ)
    (hl : ∀ v ∈ l, v ∈ R) (hsupp : ∀ v ∈ l, u v ∈ supportedOperators Y {v}) :
    (l.map u).prod ∈ supportedOperators Y R := by
  induction l with
  | nil => simp [one_mem]
  | cons v rest ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_mem
      (supportedOperators_mono (Finset.singleton_subset_iff.mpr (hl v List.mem_cons_self))
        (hsupp v List.mem_cons_self))
      (ih (fun w hw ↦ hl w (List.mem_cons_of_mem v hw))
        (fun w hw ↦ hsupp w (List.mem_cons_of_mem v hw)))

/-! ### Supremum `G_{A:C|B}(t)` and basic properties -/

section LocalitySup

variable {D : ℕ} {a b : Fin D → ℤ}
variable {X : integerBox a b → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

/-- The supremum `G_{A:C|B}(t)` of `orderedNorm A B C (U(t))` over all piecewise-constant local
Hamiltonians of range `r_H` and local strength `J` (Kim, Eq. 254). -/
noncomputable def orderedLocalitySup (X : integerBox a b → Type*) [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] (A B C : Finset (integerBox a b)) (r_H : ℕ) (J β t : ℝ) : ℝ :=
  sSup { x : ℝ | ∃ P : List (LocalStep X r_H J),
    x = orderedNorm A B C (pieceEvolution (fun _ ↦ True) β P t) }

theorem orderedLocalitySup_bddAbove {A B C : Finset (integerBox a b)}
    (hcover : A ∪ B ∪ C = Finset.univ) (r_H : ℕ) (J β t : ℝ) :
    BddAbove { x : ℝ | ∃ P : List (LocalStep X r_H J),
      x = orderedNorm A B C (pieceEvolution (fun _ ↦ True) β P t) } := by
  refine ⟨(Fintype.card (Config X) : ℝ) ^ 2, ?_⟩
  rintro x ⟨P, rfl⟩
  have h1 := orderedProductNorm_le_card_sq_mul_norm (union_AB_BC_eq_univ hcover)
    (pieceEvolution (fun _ ↦ True) β P t)
  have h2 : ‖pieceEvolution (fun _ ↦ True) β P t‖ ≤ 1 :=
    CStarRing.norm_le_one_of_mem_unitary (pieceEvolution_mem_unitaryGroup _ β P t)
  exact h1.trans (by nlinarith [sq_nonneg (Fintype.card (Config X) : ℝ)])

theorem orderedNorm_pieceEvolution_le_orderedLocalitySup {A B C : Finset (integerBox a b)}
    (hcover : A ∪ B ∪ C = Finset.univ) {r_H : ℕ} {J : ℝ} (β : ℝ)
    (P : List (LocalStep X r_H J)) (t : ℝ) :
    orderedNorm A B C (pieceEvolution (fun _ ↦ True) β P t) ≤
      orderedLocalitySup X A B C r_H J β t :=
  le_csSup (orderedLocalitySup_bddAbove hcover r_H J β t) ⟨P, rfl⟩

theorem orderedLocalitySup_le_card_sq {A B C : Finset (integerBox a b)}
    (hcover : A ∪ B ∪ C = Finset.univ) (r_H : ℕ) (J β t : ℝ) :
    orderedLocalitySup X A B C r_H J β t ≤ (Fintype.card (Config X) : ℝ) ^ 2 := by
  refine csSup_le ⟨orderedNorm A B C 1, [], rfl⟩ ?_
  rintro x ⟨P, rfl⟩
  have h1 := orderedProductNorm_le_card_sq_mul_norm (union_AB_BC_eq_univ hcover)
    (pieceEvolution (fun _ ↦ True) β P t)
  have h2 : ‖pieceEvolution (fun _ ↦ True) β P t‖ ≤ 1 :=
    CStarRing.norm_le_one_of_mem_unitary (pieceEvolution_mem_unitaryGroup _ β P t)
  exact h1.trans (by nlinarith [sq_nonneg (Fintype.card (Config X) : ℝ)])

theorem one_le_orderedLocalitySup [∀ v, Nonempty (X v)] {A B C : Finset (integerBox a b)}
    (hcover : A ∪ B ∪ C = Finset.univ) (r_H : ℕ) (J β t : ℝ) :
    1 ≤ orderedLocalitySup X A B C r_H J β t := by
  have h := orderedNorm_pieceEvolution_le_orderedLocalitySup hcover β
    ([] : List (LocalStep X r_H J)) t
  simpa [pieceEvolution, orderedNorm] using h

theorem orderedLocalitySup_nonneg {A B C : Finset (integerBox a b)}
    (hcover : A ∪ B ∪ C = Finset.univ) (r_H : ℕ) (J β t : ℝ) :
    0 ≤ orderedLocalitySup X A B C r_H J β t :=
  (orderedProductNorm_nonneg _ _ _).trans
    (orderedNorm_pieceEvolution_le_orderedLocalitySup hcover β ([] : List (LocalStep X r_H J)) t)

theorem monotoneOn_orderedLocalitySup {A B C : Finset (integerBox a b)}
    (hcover : A ∪ B ∪ C = Finset.univ) (r_H : ℕ) (J β : ℝ) :
    MonotoneOn (orderedLocalitySup X A B C r_H J β) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ _ hle
  refine csSup_le ⟨orderedNorm A B C 1, [], rfl⟩ ?_
  rintro x ⟨P, rfl⟩
  rw [← pieceEvolution_truncateSteps (fun _ ↦ True) β P ht₁ hle]
  exact orderedNorm_pieceEvolution_le_orderedLocalitySup hcover β (truncateSteps P t₁) t₂

/-- The ordered product norm of a Duhamel integral over a schedule is at most `β` times the integral
of a bound for its integrand. -/
theorem orderedProductNorm_integral_activeHam_le {R₁ R₂ : Finset (integerBox a b)}
    (hcover : R₁ ∪ R₂ = Finset.univ) {r_H : ℕ} {J β : ℝ} (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (P : List (LocalStep X r_H J)) {t : ℝ} (ht : 0 ≤ t)
    {F : LocalTermFamily X r_H J → ℝ → Matrix (Config X) (Config X) ℂ}
    (hF : ∀ K, Continuous (F K)) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 t)
    (h : ∀ s ∈ Set.Icc 0 t, orderedProductNorm R₁ R₂ (F (activeHam hJ P s) s) ≤ g s) :
    orderedProductNorm R₁ R₂
        ((-(Complex.I * (β : ℂ))) • ∫ s in (0 : ℝ)..t, F (activeHam hJ P s) s) ≤
      β * ∫ s in (0 : ℝ)..t, g s := by
  rw [orderedProductNorm_smul]
  have hc : ‖(-(Complex.I * (β : ℂ)))‖ = β := by simp [abs_of_nonneg hβ]
  rw [hc]
  gcongr
  exact (orderedProductNorm_intervalIntegral_le hcover ht (intervalIntegrable_activeHam_comp hJ P ht
    F fun K ↦ (hF K).continuousOn)).trans (intervalIntegral.integral_mono_on ht
      (intervalIntegrable_activeHam_comp hJ P ht (fun K s ↦ orderedProductNorm R₁ R₂ (F K s))
        fun K ↦ ((continuous_orderedProductNorm hcover).comp (hF K)).continuousOn) hg h)

/-! ### Approximate factorization bound (Kim, Eq. 278) -/

/-- **Approximate factorization bound** (Kim, Eq. 278):
`‖U(t)‖_{A:C|B} ≤ 1 + β ∫_0^t ‖D_{K_R(s)}(s)‖_{A:C|B} ds`. -/
theorem orderedNorm_pieceEvolution_sub_one_le {A B C : Finset (integerBox a b)}
    (hcover : A ∪ B ∪ C = Finset.univ) {r_H : ℕ} (hdist : r_H < regionDist A C)
    {J : ℝ} (hJ : 0 ≤ J) {β : ℝ} (hβ : 0 ≤ β)
    (P : List (LocalStep X r_H J)) {t : ℝ} (ht : 0 ≤ t) :
    orderedNorm A B C (pieceEvolution (fun _ ↦ True) β P t) ≤
      1 + β * ∫ s in (0 : ℝ)..t,
        orderedNorm A B C (differenceOp B C β P s
          ((activeHam hJ P s).hamOf (fun Z ↦ Z ⊆ B ∪ C ∧ ¬ (Z ⊆ B)))) := by
  let U := pieceEvolution (fun _ ↦ True) β P
  let UAB := pieceEvolution (fun Z ↦ Z ⊆ A ∪ B) β P
  let UB := pieceEvolution (fun Z ↦ Z ⊆ B) β P
  let UBC := pieceEvolution (fun Z ↦ Z ⊆ B ∪ C) β P
  let Q : ℝ → Matrix (Config X) (Config X) ℂ := fun s ↦ (UB s)ᴴ * UBC s
  let KR (K : LocalTermFamily X r_H J) := K.hamOf (fun Z ↦ Z ⊆ B ∪ C ∧ ¬ (Z ⊆ B))
  have hcov := union_AB_BC_eq_univ hcover
  have hUAB_s (s : ℝ) : (UAB s)ᴴ ∈ supportedOperators X (A ∪ B) :=
    star_mem (pieceEvolution_mem_supportedOperators (fun _ h ↦ h) β P s)
  have hUAB_u (s : ℝ) : (UAB s)ᴴ ∈ Matrix.unitaryGroup (Config X) ℂ :=
    Unitary.star_mem (pieceEvolution_mem_unitaryGroup _ β P s)
  have hQ_s (s : ℝ) : (Q s)ᴴ ∈ supportedOperators X (B ∪ C) :=
    star_mem (mul_mem (star_mem (pieceEvolution_mem_supportedOperators
      (fun _ h ↦ h.trans Finset.subset_union_left) β P s))
      (pieceEvolution_mem_supportedOperators (fun _ h ↦ h) β P s))
  have hQ_u (s : ℝ) : (Q s)ᴴ ∈ Matrix.unitaryGroup (Config X) ℂ :=
    Unitary.star_mem (mul_mem (Unitary.star_mem (pieceEvolution_mem_unitaryGroup _ β P s))
      (pieceEvolution_mem_unitaryGroup _ β P s))
  have hinv_t : orderedNorm A B C (U t) = orderedNorm A B C ((UAB t)ᴴ * U t * (Q t)ᴴ) := by
    simp only [orderedNorm]
    rw [orderedProductNorm_mul_unitary_right (hQ_s t) (hQ_u t),
      orderedProductNorm_mul_unitary_left (hUAB_s t) (hUAB_u t)]
  have h1 : Continuous UAB := continuous_pieceEvolution _ β P
  have h2 : Continuous U := continuous_pieceEvolution _ β P
  have h3 : Continuous UB := continuous_pieceEvolution _ β P
  have h4 : Continuous UBC := continuous_pieceEvolution _ β P
  have hD (K : LocalTermFamily X r_H J) : Continuous (fun s ↦ differenceOp B C β P s (KR K)) :=
    (continuous_const.mul h2).sub
      (h2.mul (((continuous_star.comp h4).mul continuous_const).mul h4))
  have hF (K : LocalTermFamily X r_H J) :
      Continuous (fun s ↦ (UAB s)ᴴ * differenceOp B C β P s (KR K) * (Q s)ᴴ) :=
    ((continuous_star.comp h1).mul (hD K)).mul
      (continuous_star.comp ((continuous_star.comp h3).mul h4))
  calc orderedNorm A B C (U t)
      = orderedNorm A B C (1 + ((UAB t)ᴴ * U t * (Q t)ᴴ - 1)) := by rw [hinv_t, add_sub_cancel]
    _ ≤ 1 + orderedNorm A B C ((UAB t)ᴴ * U t * (Q t)ᴴ - 1) :=
        (orderedProductNorm_add_le hcov _ _).trans
          (add_le_add (orderedProductNorm_one_le _ _) le_rfl)
    _ ≤ 1 + β * ∫ s in (0 : ℝ)..t,
          orderedNorm A B C (differenceOp B C β P s (KR (activeHam hJ P s))) := by
        rw [orderedNorm, factorization_integral_eq hcover hdist hJ β P ht]
        refine add_le_add le_rfl (orderedProductNorm_integral_activeHam_le hcov hJ hβ P ht hF
          (intervalIntegrable_activeHam_comp hJ P ht (fun K s ↦ orderedNorm A B C
            (differenceOp B C β P s (KR K))) fun K ↦
              ((continuous_orderedProductNorm hcov).comp (hD K)).continuousOn) fun s _ ↦ ?_)
        rw [orderedProductNorm_mul_unitary_right (hQ_s s) (hQ_u s),
          orderedProductNorm_mul_unitary_left (hUAB_s s) (hUAB_u s), orderedNorm]

end LocalitySup

/-! ### Partial-sum polynomials for the `N`-step Duhamel induction -/

section PartialPoly

/-- Partial-sum upper bound polynomial appearing in the `N`-step Duhamel iteration of Lemma 1. -/
noncomputable def localityPartialPoly (r_H distA : ℕ) (α : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ distA ≤ n * r_H), (α * s) ^ n / (n.factorial : ℝ)) +
    2 * ((α * s) ^ N / (N.factorial : ℝ))

theorem localityPartialPoly_nonneg (r_H distA : ℕ) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (N : ℕ) : 0 ≤ localityPartialPoly r_H distA α N s := by
  unfold localityPartialPoly
  exact add_nonneg
    (Finset.sum_nonneg fun n _ ↦ div_nonneg (pow_nonneg (mul_nonneg hα hs) n) (Nat.cast_nonneg _))
    (mul_nonneg zero_le_two (div_nonneg (pow_nonneg (mul_nonneg hα hs) N) (Nat.cast_nonneg _)))

theorem localityPartialPoly_anti_dist (r_H : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) (N : ℕ) :
    localityPartialPoly r_H d₂ α N s ≤ localityPartialPoly r_H d₁ α N s := by
  unfold localityPartialPoly
  refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ ↦
    div_nonneg (pow_nonneg (mul_nonneg hα hs) n) (Nat.cast_nonneg _)) le_rfl
  intro n hn
  simp only [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, hd.trans hn.2⟩

theorem intervalIntegrable_localityPartialPoly (r_H distA : ℕ) (α : ℝ) (N : ℕ) (s : ℝ) :
    IntervalIntegrable (localityPartialPoly r_H distA α N) volume 0 s := by
  unfold localityPartialPoly
  have hsum : ∀ T : Finset ℕ, IntervalIntegrable
      (fun r ↦ ∑ n ∈ T, (α * r) ^ n / (n.factorial : ℝ)) volume 0 s := by
    intro T; classical
    induction T using Finset.induction_on with
    | empty => simp
    | insert m T hm ih =>
      simp_rw [Finset.sum_insert hm]
      exact ((by fun_prop : Continuous fun r ↦ (α * r) ^ m / (m.factorial : ℝ)).intervalIntegrable
        0 s).add ih
  exact (hsum _).add
    ((by fun_prop : Continuous fun r ↦ 2 * ((α * r) ^ N / (N.factorial : ℝ))).intervalIntegrable
      0 s)

theorem integral_alpha_pow_div_factorial (α : ℝ) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ r in (0 : ℝ)..s, α * ((α * r) ^ n / (n.factorial : ℝ)) =
      (α * s) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hderiv : ∀ r ∈ Set.Ioo 0 s,
      HasDerivAt (fun x ↦ (α * x) ^ (n + 1) / ((n + 1).factorial : ℝ))
        (α * ((α * r) ^ n / (n.factorial : ℝ))) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ α * x) α r := by simpa using (hasDerivAt_id r).const_mul α
    have h2 := (h1.pow (n + 1)).div_const ((n + 1).factorial : ℝ)
    refine h2.congr_deriv ?_
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [mul_assoc ((n + 1 : ℕ) : ℝ), mul_div_mul_left _ _ hn1, mul_comm ((α * r) ^ n),
      mul_div_assoc]
  have hcont : ContinuousOn (fun x ↦ (α * x) ^ (n + 1) / ((n + 1).factorial : ℝ)) (Set.Icc 0 s) :=
    by fun_prop
  have hint : IntervalIntegrable (fun r ↦ α * ((α * r) ^ n / (n.factorial : ℝ))) volume 0 s :=
    (by fun_prop : Continuous fun r ↦ α * ((α * r) ^ n / (n.factorial : ℝ))).intervalIntegrable 0 s
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hcont hderiv hint
  simpa using hftc

theorem integral_localityPartialPoly_step (r_H distA : ℕ) (α : ℝ) (N : ℕ) {s : ℝ}
    (hs : 0 ≤ s) :
    ∫ r in (0 : ℝ)..s,
        α * ((if distA ≤ r_H then (1 : ℝ) else 0) +
          localityPartialPoly r_H (distA - r_H) α N r) =
      localityPartialPoly r_H distA α (N + 1) s := by
  let S := (Finset.Icc 1 N).filter (fun n ↦ distA - r_H ≤ n * r_H)
  have hrew : (fun r ↦ α * ((if distA ≤ r_H then (1 : ℝ) else 0) +
        localityPartialPoly r_H (distA - r_H) α N r)) =
      fun r ↦ (α * (if distA ≤ r_H then (1 : ℝ) else 0)) +
        ((∑ n ∈ S, α * ((α * r) ^ n / (n.factorial : ℝ))) +
          2 * (α * ((α * r) ^ N / (N.factorial : ℝ)))) := by
    funext r
    simp only [localityPartialPoly, S, mul_add, Finset.mul_sum]
    ring
  have hsum_int : ∀ T : Finset ℕ,
      IntervalIntegrable (fun r ↦ ∑ n ∈ T, α * ((α * r) ^ n / (n.factorial : ℝ))) volume 0 s ∧
      ∫ r in (0 : ℝ)..s, (∑ n ∈ T, α * ((α * r) ^ n / (n.factorial : ℝ))) =
        ∑ n ∈ T, (α * s) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    intro T
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      have ha_int : IntervalIntegrable
          (fun r ↦ α * ((α * r) ^ a / (a.factorial : ℝ))) volume 0 s :=
        (by fun_prop : Continuous fun r ↦ α * ((α * r) ^ a / (a.factorial : ℝ))).intervalIntegrable
          0 s
      simp_rw [Finset.sum_insert ha]
      refine ⟨ha_int.add ih.1, ?_⟩
      rw [intervalIntegral.integral_add ha_int ih.1, integral_alpha_pow_div_factorial α a hs, ih.2]
  have h1_int : IntervalIntegrable (fun _ : ℝ ↦ α * (if distA ≤ r_H then (1 : ℝ) else 0))
      volume 0 s := continuous_const.intervalIntegrable 0 s
  have h3_int : IntervalIntegrable (fun r ↦ 2 * (α * ((α * r) ^ N / (N.factorial : ℝ))))
      volume 0 s := by
    have hcont : Continuous (fun r : ℝ ↦ 2 * (α * ((α * r) ^ N / (N.factorial : ℝ)))) := by
      fun_prop
    exact hcont.intervalIntegrable 0 s
  rw [hrew, intervalIntegral.integral_add h1_int ((hsum_int S).1.add h3_int),
    intervalIntegral.integral_add (hsum_int S).1 h3_int, (hsum_int S).2,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_const_mul, integral_alpha_pow_div_factorial α N hs]
  have hset : (Finset.Icc 1 (N + 1)).filter (fun m ↦ distA ≤ m * r_H) =
      (if distA ≤ r_H then {1} else ∅) ∪ S.image (· + 1) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image, S]
    split_ifs with h1
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hm1, hmN⟩, hdist⟩
        rcases eq_or_lt_of_le hm1 with rfl | hgt
        · exact Or.inl rfl
        · refine Or.inr ⟨m - 1, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
          have : (m - 1) * r_H + r_H = m * r_H := by rw [← Nat.succ_mul]; congr 1; omega
          omega
      · rintro (rfl | ⟨n, ⟨⟨hn1, hnN⟩, hdist⟩, rfl⟩)
        · exact ⟨⟨le_rfl, Nat.succ_le_succ (Nat.zero_le N)⟩, by simpa using h1⟩
        · refine ⟨⟨by omega, by omega⟩, ?_⟩
          rw [Nat.add_mul, one_mul]; omega
    · simp only [Finset.notMem_empty, false_or]
      constructor
      · rintro ⟨⟨hm1, hmN⟩, hdist⟩
        have hne1 : m ≠ 1 := fun h ↦ h1 (by simpa [h] using hdist)
        refine ⟨m - 1, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        have : (m - 1) * r_H + r_H = m * r_H := by rw [← Nat.succ_mul]; congr 1; omega
        omega
      · rintro ⟨n, ⟨⟨hn1, hnN⟩, hdist⟩, rfl⟩
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [Nat.add_mul, one_mul]; omega
  have hdisj : Disjoint (if distA ≤ r_H then ({1} : Finset ℕ) else ∅) (S.image (· + 1)) := by
    split_ifs
    · rw [Finset.disjoint_singleton_left]; simp [S]
    · exact Finset.disjoint_empty_left _
  unfold localityPartialPoly
  rw [hset, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
  have hterm1 : s * (α * (if distA ≤ r_H then (1 : ℝ) else 0)) =
      ∑ m ∈ (if distA ≤ r_H then ({1} : Finset ℕ) else ∅), (α * s) ^ m / (m.factorial : ℝ) := by
    split_ifs <;> simp [mul_comm]
  rw [hterm1, ← add_assoc]

end PartialPoly

end ManyBody
