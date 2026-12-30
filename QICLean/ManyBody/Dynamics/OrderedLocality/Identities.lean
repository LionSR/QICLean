/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.OrderedLocality.Piecewise
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact integral identities for ordered-norm locality

This module defines Kim's difference operator `ManyBody.differenceOp` (`D_X(s)`) and proves the
three exact integral identities for piecewise-constant local Hamiltonians used in Section 4 of
Isaac H. Kim (*Global Markov property of quantum Gibbs states*, `hexagon:2612.03328v1`):

* `ManyBody.differenceOp_mul`, `ManyBody.differenceOp_list_prod` — Leibniz rule (Eq. 308),
* `ManyBody.factorization_integral_eq` — approximate factorization integral (Eq. 278),
* `ManyBody.duhamel_difference_eq` — Duhamel equation for `U(t, s) D_X(s)` (Eq. 302),
* `ManyBody.interactionPicture_integral_eq` — interaction-picture identity across `A : Aᶜ`
  (Section 4, lines 374–381).
-/

@[expose] public section

open Matrix MeasureTheory NormedSpace Filter
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace ManyBody

section ExactIdentities

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [SupportRange Ω]
variable {X : Ω → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
variable {r_H : ℕ} {J : ℝ}

/-- The propagator `U(t, s) := U(t) U(s)ᴴ` of a piecewise-constant schedule `P`. -/
noncomputable def piecePropagator (β : ℝ) (P : List (LocalStep X r_H J)) (t s : ℝ) :
    Matrix (Config X) (Config X) ℂ :=
  pieceEvolution (fun _ ↦ True) β P t * (pieceEvolution (fun _ ↦ True) β P s)ᴴ

/-- The Heisenberg evolution `τ_s^Y(M) := U_Y(s)ᴴ M U_Y(s)` of a schedule `P` on region `Y`. -/
noncomputable def pieceHeisenberg (Y : Finset Ω) (β : ℝ)
    (P : List (LocalStep X r_H J)) (s : ℝ) (M : Matrix (Config X) (Config X) ℂ) :
    Matrix (Config X) (Config X) ℂ :=
  (pieceEvolution (fun Z ↦ Z ⊆ Y) β P s)ᴴ * M * pieceEvolution (fun Z ↦ Z ⊆ Y) β P s

/-- Kim's difference operator `D_M(s) := M U(s) - U(s) τ_s^{BC}(M)` (Eq. 266). -/
noncomputable def differenceOp (B C : Finset Ω) (β : ℝ)
    (P : List (LocalStep X r_H J)) (s : ℝ) (M : Matrix (Config X) (Config X) ℂ) :
    Matrix (Config X) (Config X) ℂ :=
  M * pieceEvolution (fun _ ↦ True) β P s -
    pieceEvolution (fun _ ↦ True) β P s * pieceHeisenberg (B ∪ C) β P s M

/-- Commutator `[M, N] := M * N - N * M`. -/
def matComm (M N : Matrix (Config X) (Config X) ℂ) : Matrix (Config X) (Config X) ℂ :=
  M * N - N * M

theorem differenceOp_add (B C : Finset Ω) (β : ℝ)
    (P : List (LocalStep X r_H J)) (s : ℝ) (M N : Matrix (Config X) (Config X) ℂ) :
    differenceOp B C β P s (M + N) =
      differenceOp B C β P s M + differenceOp B C β P s N := by
  simp only [differenceOp, pieceHeisenberg, Matrix.add_mul, Matrix.mul_add]
  abel

theorem differenceOp_smul (B C : Finset Ω) (β : ℝ)
    (P : List (LocalStep X r_H J)) (s : ℝ) (c : ℂ) (M : Matrix (Config X) (Config X) ℂ) :
    differenceOp B C β P s (c • M) = c • differenceOp B C β P s M := by
  simp only [differenceOp, pieceHeisenberg, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

theorem differenceOp_sum {α : Type*} (B C : Finset Ω) (β : ℝ)
    (P : List (LocalStep X r_H J)) (s : ℝ) (S : Finset α)
    (f : α → Matrix (Config X) (Config X) ℂ) :
    differenceOp B C β P s (∑ i ∈ S, f i) = ∑ i ∈ S, differenceOp B C β P s (f i) := by
  simp only [differenceOp, pieceHeisenberg, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

theorem pieceHeisenberg_mul (Y : Finset Ω) (β : ℝ)
    (P : List (LocalStep X r_H J)) (s : ℝ) (M N : Matrix (Config X) (Config X) ℂ) :
    pieceHeisenberg Y β P s (M * N) =
      pieceHeisenberg Y β P s M * pieceHeisenberg Y β P s N := by
  have hU : pieceEvolution (fun Z ↦ Z ⊆ Y) β P s *
      (pieceEvolution (fun Z ↦ Z ⊆ Y) β P s)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (pieceEvolution_mem_unitaryGroup _ β P s)
  simp only [pieceHeisenberg]
  calc (pieceEvolution (fun Z ↦ Z ⊆ Y) β P s)ᴴ * (M * N) *
          pieceEvolution (fun Z ↦ Z ⊆ Y) β P s
      = (pieceEvolution (fun Z ↦ Z ⊆ Y) β P s)ᴴ * M *
          (pieceEvolution (fun Z ↦ Z ⊆ Y) β P s * (pieceEvolution (fun Z ↦ Z ⊆ Y) β P s)ᴴ) *
          N * pieceEvolution (fun Z ↦ Z ⊆ Y) β P s := by
        rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = ((pieceEvolution (fun Z ↦ Z ⊆ Y) β P s)ᴴ * M * pieceEvolution (fun Z ↦ Z ⊆ Y) β P s) *
          ((pieceEvolution (fun Z ↦ Z ⊆ Y) β P s)ᴴ * N * pieceEvolution (fun Z ↦ Z ⊆ Y) β P s) := by
        simp only [Matrix.mul_assoc]

/-- Product (Leibniz) rule for `differenceOp` (Kim, Eq. 308). -/
theorem differenceOp_mul (B C : Finset Ω) (β : ℝ)
    (P : List (LocalStep X r_H J)) (s : ℝ) (M N : Matrix (Config X) (Config X) ℂ) :
    differenceOp B C β P s (M * N) =
      M * differenceOp B C β P s N +
        differenceOp B C β P s M * pieceHeisenberg (B ∪ C) β P s N := by
  simp only [differenceOp, pieceHeisenberg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-- List Leibniz rule for a product of operators under `differenceOp`. -/
theorem differenceOp_list_prod (B C : Finset Ω) (β : ℝ)
    (P : List (LocalStep X r_H J)) (s : ℝ) (l : List (Matrix (Config X) (Config X) ℂ)) :
    differenceOp B C β P s l.prod =
      ∑ j : Fin l.length,
        (l.take j.val).prod * differenceOp B C β P s (l.get j) *
          pieceHeisenberg (B ∪ C) β P s (l.drop (j.val + 1)).prod := by
  induction l with
  | nil =>
    have hU : pieceEvolution (fun Z ↦ Z ⊆ B ∪ C) β P s ∈ Matrix.unitaryGroup (Config X) ℂ :=
      pieceEvolution_mem_unitaryGroup _ β P s
    have hUU' : (pieceEvolution (fun Z ↦ Z ⊆ B ∪ C) β P s)ᴴ *
        pieceEvolution (fun Z ↦ Z ⊆ B ∪ C) β P s = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    simp [differenceOp, pieceHeisenberg, hUU']
  | cons M l ih =>
    rw [List.prod_cons, differenceOp_mul, ih]
    change _ = ∑ j : Fin (l.length + 1),
      ((M :: l).take j.val).prod * differenceOp B C β P s ((M :: l).get j) *
        pieceHeisenberg (B ∪ C) β P s ((M :: l).drop (j.val + 1)).prod
    rw [Fin.sum_univ_succ]
    simp only [List.get_eq_getElem, Fin.val_zero, List.take_zero, List.prod_nil, Matrix.one_mul,
      List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero, Fin.val_succ,
      List.take_succ_cons, List.prod_cons, List.getElem_cons_succ, Finset.mul_sum,
      Matrix.mul_assoc]
    rw [add_comm]

/-- The active terms of a selection, as a sum over all supports. -/
private theorem hamOf_eq_sum_ite (K : LocalTermFamily X r_H J)
    (p : Finset Ω → Prop) [DecidablePred p] :
    K.hamOf p = ∑ Z, if p Z then K.term Z else 0 :=
  Finset.sum_filter _ _

/-- The derivative of `U_p(s)ᴴ U_q(s)` away from the breakpoints. -/
private theorem hasDerivAt_conjTranspose_mul (p q : Finset Ω → Prop)
    [DecidablePred p] [DecidablePred q] (hJ : 0 ≤ J) (β : ℝ) (P : List (LocalStep X r_H J))
    {s : ℝ} (hs : s ∉ stepBreakpoints P 0) :
    HasDerivAt (fun r ↦ (pieceEvolution p β P r)ᴴ * pieceEvolution q β P r)
      ((-(Complex.I * (β : ℂ))) • ((pieceEvolution p β P s)ᴴ *
        ((activeHam hJ P s).hamOf q - (activeHam hJ P s).hamOf p) * pieceEvolution q β P s)) s := by
  have h1 := hasDerivAt_pieceEvolution_conjTranspose p hJ β P hs
  have h2 := hasDerivAt_pieceEvolution q hJ β P hs
  refine (h1.mul h2).congr_deriv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul]
  simp only [neg_smul, Matrix.mul_sub, Matrix.sub_mul, smul_sub, Matrix.mul_assoc]
  abel

/-- The fundamental theorem of calculus for a derivative `c • G` off the breakpoints. -/
private theorem sub_eq_smul_integral (P : List (LocalStep X r_H J)) {t : ℝ} (ht : 0 ≤ t) {c : ℂ}
    {F G : ℝ → Matrix (Config X) (Config X) ℂ} (hF : Continuous F)
    (hG : IntervalIntegrable G volume 0 t)
    (h : ∀ s, s ∉ stepBreakpoints P 0 → HasDerivAt F (c • G s) s) :
    F t - F 0 = c • ∫ s in (0 : ℝ)..t, G s := by
  rw [← intervalIntegral.integral_smul]
  exact (intervalIntegral_eq_sub_of_piecewise_hasDerivAt P ht hF.continuousOn
    (fun s _ hs ↦ h s hs) (hG.smul c)).symm

/-- **Exact factorization integral identity** (Kim, Eq. 278):
with `Q(s) = U_B(s)ᴴ U_{BC}(s)` and `K_R(s) = K(s) - K_{AB}(s) = K_{BC}(s) - K_B(s)`,
`U_{AB}(t)ᴴ U(t) Q(t)ᴴ - 1 = -i β ∫_0^t U_{AB}(s)ᴴ D_{K_R(s)}(s) Q(s)ᴴ ds`. -/
theorem factorization_integral_eq_of_split
    {A B C : Finset Ω}
    (hAC : Disjoint A C)
    (hsep : ∀ Z : Finset Ω, SupportRange.allowed r_H Z → Z ⊆ A ∪ B ∨ Z ⊆ B ∪ C)
    (hJ : 0 ≤ J) (β : ℝ) (P : List (LocalStep X r_H J)) {t : ℝ} (ht : 0 ≤ t) :
    (pieceEvolution (fun Z ↦ Z ⊆ A ∪ B) β P t)ᴴ *
        pieceEvolution (fun _ ↦ True) β P t *
        ((pieceEvolution (fun Z ↦ Z ⊆ B) β P t)ᴴ *
          pieceEvolution (fun Z ↦ Z ⊆ B ∪ C) β P t)ᴴ - 1 =
      (-(Complex.I * (β : ℂ))) •
        ∫ s in (0 : ℝ)..t,
          (pieceEvolution (fun Z ↦ Z ⊆ A ∪ B) β P s)ᴴ *
            differenceOp B C β P s
              ((activeHam hJ P s).hamOf (fun Z ↦ Z ⊆ B ∪ C ∧ ¬ (Z ⊆ B))) *
            ((pieceEvolution (fun Z ↦ Z ⊆ B) β P s)ᴴ *
              pieceEvolution (fun Z ↦ Z ⊆ B ∪ C) β P s)ᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hU (p : Finset Ω → Prop) [DecidablePred p] := continuous_pieceEvolution
    p β P
  let KR (K : LocalTermFamily X r_H J) : Matrix (Config X) (Config X) ℂ :=
    K.hamOf (fun Z ↦ Z ⊆ B ∪ C ∧ ¬ (Z ⊆ B))
  -- no term meets both `A` and `C`
  have hKR1 (K : LocalTermFamily X r_H J) :
      K.hamOf (fun _ ↦ True) - K.hamOf (fun Z ↦ Z ⊆ A ∪ B) = KR K := by
    simp only [KR, hamOf_eq_sum_ite, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun Z _ ↦ ?_
    by_cases hdiam : SupportRange.allowed r_H Z
    · have hB : Z ⊆ A ∪ B → Z ⊆ B ∪ C → Z ⊆ B := fun h1 h2 z hz ↦ by
        rcases Finset.mem_union.mp (h1 hz) with hA | hB
        · exact (Finset.mem_union.mp (h2 hz)).resolve_right (Finset.disjoint_left.mp hAC hA)
        · exact hB
      have hAB : Z ⊆ B → Z ⊆ A ∪ B := fun h ↦ h.trans Finset.subset_union_right
      rcases hsep Z hdiam with h | h <;>
        by_cases h' : Z ⊆ B <;> by_cases h'' : Z ⊆ A ∪ B <;> simp_all
    · simp [K.zero_of_not_diam Z hdiam]
  have hKR2 (K : LocalTermFamily X r_H J) :
      K.hamOf (fun Z ↦ Z ⊆ B) - K.hamOf (fun Z ↦ Z ⊆ B ∪ C) = -KR K := by
    simp only [KR, hamOf_eq_sum_ite, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun Z _ ↦ ?_
    have h : Z ⊆ B → Z ⊆ B ∪ C := fun h ↦ h.trans Finset.subset_union_left
    by_cases h' : Z ⊆ B <;> by_cases h'' : Z ⊆ B ∪ C <;> simp_all
  have hint := intervalIntegrable_activeHam_comp hJ P ht
    (fun K s ↦ (pieceEvolution (fun Z ↦ Z ⊆ A ∪ B) β P s)ᴴ * differenceOp B C β P s (KR K) *
      ((pieceEvolution (fun Z ↦ Z ⊆ B ∪ C) β P s)ᴴ * pieceEvolution (fun Z ↦ Z ⊆ B) β P s))
    fun K ↦ Continuous.continuousOn <| by
      have h2 := hU (fun _ ↦ True)
      have h3 := hU (fun Z ↦ Z ⊆ B ∪ C); have h4 := hU (fun Z ↦ Z ⊆ B)
      unfold differenceOp pieceHeisenberg
      fun_prop
  refine Eq.trans ?_ (sub_eq_smul_integral P ht (F := fun s ↦
    (pieceEvolution (fun Z ↦ Z ⊆ A ∪ B) β P s)ᴴ * pieceEvolution (fun _ ↦ True) β P s *
      ((pieceEvolution (fun Z ↦ Z ⊆ B ∪ C) β P s)ᴴ * pieceEvolution (fun Z ↦ Z ⊆ B) β P s))
    (by
      have h2 := hU (fun _ ↦ True)
      have h3 := hU (fun Z ↦ Z ⊆ B ∪ C); have h4 := hU (fun Z ↦ Z ⊆ B)
      fun_prop) hint fun s hs ↦ ?_)
  · simp
  refine ((hasDerivAt_conjTranspose_mul _ _ hJ β P hs).mul
    (hasDerivAt_conjTranspose_mul _ _ hJ β P hs)).congr_deriv ?_
  have hUU (M : Matrix (Config X) (Config X) ℂ) : pieceEvolution (fun Z ↦ Z ⊆ B ∪ C) β P s *
      ((pieceEvolution (fun Z ↦ Z ⊆ B ∪ C) β P s)ᴴ * M) = M := by
    rw [← Matrix.mul_assoc, ← star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp (pieceEvolution_mem_unitaryGroup _ β P s), Matrix.one_mul]
  rw [hKR1, hKR2]
  simp only [differenceOp, pieceHeisenberg, KR, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, smul_sub, smul_neg, hUU]
  abel

/-- **Duhamel integral identity for `U(t, s) D_M(s)`** (Kim, Eq. 302):
for `0 ≤ s`,
`U(t, s) D_M(s) = -i β ∫_0^s U(t, r) (D_{[M, K_{BC}(r)]}(r) + [M, K(r) - K_{BC}(r)] U(r)) dr`. -/
theorem duhamel_difference_eq
    (B C : Finset Ω) (hJ : 0 ≤ J) (β : ℝ)
    (P : List (LocalStep X r_H J)) (t : ℝ) {s : ℝ} (hs0 : 0 ≤ s)
    (M : Matrix (Config X) (Config X) ℂ) :
    piecePropagator β P t s * differenceOp B C β P s M =
      (-(Complex.I * (β : ℂ))) •
        ∫ r in (0 : ℝ)..s,
          piecePropagator β P t r *
            (differenceOp B C β P r
                (matComm M ((activeHam hJ P r).hamOf (fun Z ↦ Z ⊆ B ∪ C))) +
              matComm M ((activeHam hJ P r).hamOf (fun Z ↦ ¬ (Z ⊆ B ∪ C))) *
                pieceEvolution (fun _ ↦ True) β P r) := by
  let U := pieceEvolution (fun _ ↦ True) β P
  let UBC := pieceEvolution (fun Z ↦ Z ⊆ B ∪ C) β P
  have h1 : Continuous U := continuous_pieceEvolution _ β P
  have h2 : Continuous UBC := continuous_pieceEvolution _ β P
  have hUU (r : ℝ) (N : Matrix (Config X) (Config X) ℂ) : (U r)ᴴ * (U r * N) = N := by
    rw [← Matrix.mul_assoc, ← star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff'.mp (pieceEvolution_mem_unitaryGroup _ β P r), Matrix.one_mul]
  have hF (r : ℝ) : piecePropagator β P t r * differenceOp B C β P r M =
      U t * ((U r)ᴴ * M * U r - (UBC r)ᴴ * M * UBC r) := by
    simp only [piecePropagator, differenceOp, pieceHeisenberg, Matrix.mul_sub, Matrix.mul_assoc]
    rw [hUU]
  have hK_split (K : LocalTermFamily X r_H J) :
      K.hamOf (fun _ ↦ True) =
        K.hamOf (fun Z ↦ Z ⊆ B ∪ C) + K.hamOf (fun Z ↦ ¬ (Z ⊆ B ∪ C)) := by
    simp only [LocalTermFamily.hamOf, Finset.filter_true]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun Z ↦ Z ⊆ B ∪ C) K.term).symm
  have hconj_deriv (p : Finset Ω → Prop) [DecidablePred p]
      {r : ℝ} (hr : r ∉ stepBreakpoints P 0) :
      HasDerivAt (fun x ↦ (pieceEvolution p β P x)ᴴ * M * pieceEvolution p β P x)
        ((-(Complex.I * (β : ℂ))) •
          ((pieceEvolution p β P r)ᴴ * matComm M ((activeHam hJ P r).hamOf p) *
            pieceEvolution p β P r)) r := by
    have h1 := hasDerivAt_pieceEvolution_conjTranspose p hJ β P hr
    have h2 := hasDerivAt_pieceEvolution p hJ β P hr
    refine ((h1.mul_const M).mul h2).congr_deriv ?_
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
    simp only [matComm, neg_smul, Matrix.mul_sub, Matrix.sub_mul, smul_sub, Matrix.mul_assoc]
    abel
  have hint := intervalIntegrable_activeHam_comp hJ P hs0
    (fun K r ↦ piecePropagator β P t r *
      (differenceOp B C β P r (matComm M (K.hamOf (fun Z ↦ Z ⊆ B ∪ C))) +
        matComm M (K.hamOf (fun Z ↦ ¬ (Z ⊆ B ∪ C))) * U r)) fun K ↦ Continuous.continuousOn <| by
      have h1 : Continuous (pieceEvolution (fun _ ↦ True) β P) := h1
      have h2 : Continuous (pieceEvolution (fun Z ↦ Z ⊆ B ∪ C) β P) := h2
      unfold piecePropagator differenceOp pieceHeisenberg
      fun_prop
  refine Eq.trans ?_ (sub_eq_smul_integral P hs0
    (F := fun r ↦ U t * ((U r)ᴴ * M * U r - (UBC r)ᴴ * M * UBC r)) (by fun_prop) hint
    fun r hr ↦ ?_)
  · rw [hF]
    simp [U, UBC]
  refine (((hconj_deriv (fun _ ↦ True) hr).sub
    (hconj_deriv (fun Z ↦ Z ⊆ B ∪ C) hr)).const_mul (U t)).congr_deriv ?_
  simp only [piecePropagator, differenceOp, pieceHeisenberg, hK_split (activeHam hJ P r), matComm,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    smul_sub, smul_add, Matrix.mul_assoc]
  rw [hUU, hUU]
  abel

/-- **Interaction-picture integral identity across `A : Aᶜ`** (Kim, Section 4, lines 374–381):
with `U₀(s) = U_A(s) * U_{Aᶜ \ {∅}}(s)` and `W(s) = U₀(s)ᴴ U(s)`,
`W(t) - 1 = -i β ∫_0^t (U₀(s)ᴴ K_cross(s) U₀(s)) * W(s) ds`, where `K_cross` sums all terms
meeting both `A` and `Aᶜ`. -/
theorem interactionPicture_integral_eq
    (A : Finset Ω) (hJ : 0 ≤ J) (β : ℝ)
    (P : List (LocalStep X r_H J)) {t : ℝ} (ht : 0 ≤ t) :
    let UA := pieceEvolution (fun Z ↦ Z ⊆ A) β P
    let UAc := pieceEvolution (fun Z ↦ Z ⊆ Aᶜ ∧ Z.Nonempty) β P
    let U0 : ℝ → Matrix (Config X) (Config X) ℂ := fun s ↦ UA s * UAc s
    let W : ℝ → Matrix (Config X) (Config X) ℂ := fun s ↦
      (U0 s)ᴴ * pieceEvolution (fun _ ↦ True) β P s
    let Kcross (K : LocalTermFamily X r_H J) : Matrix (Config X) (Config X) ℂ :=
      K.hamOf (fun Z ↦ (∃ x ∈ Z, x ∈ A) ∧ (∃ y ∈ Z, y ∉ A))
    W t - 1 = (-(Complex.I * (β : ℂ))) •
      ∫ s in (0 : ℝ)..t, ((U0 s)ᴴ * Kcross (activeHam hJ P s) * U0 s) * W s := by
  intro UA UAc U0 W Kcross
  let U := pieceEvolution (fun _ ↦ True) β P
  have h1 : Continuous UA := continuous_pieceEvolution _ β P
  have h2 : Continuous UAc := continuous_pieceEvolution _ β P
  have h3 : Continuous U := continuous_pieceEvolution _ β P
  have h0 : Continuous U0 := h1.matrix_mul h2
  have hW : Continuous W := h0.matrix_conjTranspose.matrix_mul h3
  have hsplit (K : LocalTermFamily X r_H J) :
      Kcross K = K.hamOf (fun _ ↦ True) - K.hamOf (fun Z ↦ Z ⊆ A) -
        K.hamOf (fun Z ↦ Z ⊆ Aᶜ ∧ Z.Nonempty) := by
    simp only [Kcross, hamOf_eq_sum_ite, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun Z _ ↦ ?_
    have hA : Z ⊆ A ↔ ¬∃ y ∈ Z, y ∉ A := by simp [Finset.subset_iff]
    have hAc : Z ⊆ Aᶜ ↔ ¬∃ x ∈ Z, x ∈ A := by simp [Finset.subset_iff]
    have hne : (∃ x ∈ Z, x ∈ A) ∨ (∃ y ∈ Z, y ∉ A) ↔ Z.Nonempty :=
      ⟨fun h ↦ h.elim (fun ⟨x, h, _⟩ ↦ ⟨x, h⟩) fun ⟨x, h, _⟩ ↦ ⟨x, h⟩,
        fun ⟨x, h⟩ ↦ (em (x ∈ A)).imp (⟨x, h, ·⟩) (⟨x, h, ·⟩)⟩
    simp only [hA, hAc, ← hne]
    by_cases h : ∃ x ∈ Z, x ∈ A <;> by_cases h' : ∃ y ∈ Z, y ∉ A <;> simp only [h, h'] <;> simp
  have hint : IntervalIntegrable (fun s ↦ ((U0 s)ᴴ * Kcross (activeHam hJ P s) * U0 s) * W s)
      volume 0 t :=
    intervalIntegrable_activeHam_comp hJ P ht (fun K s ↦ ((U0 s)ᴴ * Kcross K * U0 s) * W s)
      fun K ↦ (((h0.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul h0).matrix_mul
        hW).continuousOn
  refine Eq.trans ?_ (sub_eq_smul_integral P ht (F := W) hW hint fun s hs ↦ ?_)
  · simp [W, U0, UA, UAc]
  have hcomm : Commute ((activeHam hJ P s).hamOf (fun Z ↦ Z ⊆ Aᶜ ∧ Z.Nonempty)) (UA s)ᴴ :=
    commute_of_mem_supportedOperators_of_disjoint
      ((activeHam hJ P s).hamOf_mem_supportedOperators fun _ h ↦ h.1)
      (star_mem (pieceEvolution_mem_supportedOperators (fun _ h ↦ h) β P s)) disjoint_compl_left
  have hU0 : U0 s * (U0 s)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp
    (mul_mem (pieceEvolution_mem_unitaryGroup _ β P s) (pieceEvolution_mem_unitaryGroup _ β P s))
  have hWeq : W = fun r ↦ (UAc r)ᴴ * ((UA r)ᴴ * U r) := by
    funext r; simp only [W, U0, Matrix.conjTranspose_mul, Matrix.mul_assoc, U]
  have hK : (U0 s)ᴴ * Kcross (activeHam hJ P s) * U0 s * W s =
      (UAc s)ᴴ * ((UA s)ᴴ * (Kcross (activeHam hJ P s) * U s)) := by
    calc _ = (U0 s)ᴴ * Kcross (activeHam hJ P s) * ((U0 s * (U0 s)ᴴ) * U s) := by
          simp only [W, U, Matrix.mul_assoc]
      _ = _ := by
        rw [hU0, Matrix.one_mul]
        simp only [U0, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hK, hsplit, hWeq]
  refine ((hasDerivAt_pieceEvolution_conjTranspose _ hJ β P hs).mul
    (hasDerivAt_conjTranspose_mul _ _ hJ β P hs)).congr_deriv ?_
  have hc : (activeHam hJ P s).hamOf (fun Z ↦ Z ⊆ Aᶜ ∧ Z.Nonempty) * ((UA s)ᴴ * U s) =
      (UA s)ᴴ * ((activeHam hJ P s).hamOf (fun Z ↦ Z ⊆ Aᶜ ∧ Z.Nonempty) * U s) := by
    rw [← Matrix.mul_assoc, hcomm.eq, Matrix.mul_assoc]
  change (Complex.I * (β : ℂ)) • ((UAc s)ᴴ * _) * ((UA s)ᴴ * U s) + (UAc s)ᴴ *
    -(Complex.I * (β : ℂ)) • ((UA s)ᴴ * _ * U s) = _
  rw [Matrix.smul_mul, Matrix.mul_smul]
  simp only [Matrix.mul_sub, Matrix.sub_mul, smul_sub, neg_smul, Matrix.mul_assoc, hc]
  abel

end ExactIdentities

section IntegerBox

variable {D r_H : ℕ} {a b : Fin D → ℤ} {J : ℝ}
variable {X : integerBox a b → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

/-- **Exact factorization integral identity** (Kim, Eq. 278):
with `Q(s) = U_B(s)ᴴ U_{BC}(s)` and `K_R(s) = K(s) - K_{AB}(s) = K_{BC}(s) - K_B(s)`,
`U_{AB}(t)ᴴ U(t) Q(t)ᴴ - 1 = -i β ∫_0^t U_{AB}(s)ᴴ D_{K_R(s)}(s) Q(s)ᴴ ds`. -/
theorem factorization_integral_eq
    {A B C : Finset (integerBox a b)}
    (hcover : A ∪ B ∪ C = Finset.univ) (hdist : r_H < regionDist A C)
    (hJ : 0 ≤ J) (β : ℝ) (P : List (LocalStep X r_H J)) {t : ℝ} (ht : 0 ≤ t) :
    (pieceEvolution (fun Z ↦ Z ⊆ A ∪ B) β P t)ᴴ *
        pieceEvolution (fun _ ↦ True) β P t *
        ((pieceEvolution (fun Z ↦ Z ⊆ B) β P t)ᴴ *
          pieceEvolution (fun Z ↦ Z ⊆ B ∪ C) β P t)ᴴ - 1 =
      (-(Complex.I * (β : ℂ))) •
        ∫ s in (0 : ℝ)..t,
          (pieceEvolution (fun Z ↦ Z ⊆ A ∪ B) β P s)ᴴ *
            differenceOp B C β P s
              ((activeHam hJ P s).hamOf (fun Z ↦ Z ⊆ B ∪ C ∧ ¬ (Z ⊆ B))) *
            ((pieceEvolution (fun Z ↦ Z ⊆ B) β P s)ᴴ *
              pieceEvolution (fun Z ↦ Z ⊆ B ∪ C) β P s)ᴴ := by
  have hAC : Disjoint A C := Finset.disjoint_left.mpr fun x hxA hxC ↦ by
    have h1 : regionDist A C ≤ l1Dist x.val x.val := regionDist_le hxA hxC
    simp at h1
    omega
  exact factorization_integral_eq_of_split hAC
    (fun _ he ↦ subset_union_of_diam_lt_regionDist hcover he hdist) hJ β P ht

end IntegerBox

end ManyBody
