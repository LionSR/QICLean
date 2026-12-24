/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.OrderedLocality.Piecewise
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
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

variable {D : ℕ} {a b : Fin D → ℤ}
variable {X : integerBox a b → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
variable {r_H : ℕ} {J : ℝ}

/-- The propagator `U(t, s) := U(t) U(s)ᴴ` of a piecewise-constant schedule `P`. -/
noncomputable def piecePropagator (β : ℝ) (P : List (LocalStep X r_H J)) (t s : ℝ) :
    Matrix (Config X) (Config X) ℂ :=
  pieceEvolution (fun _ ↦ True) β P t * (pieceEvolution (fun _ ↦ True) β P s)ᴴ

/-- The Heisenberg evolution `τ_s^Y(M) := U_Y(s)ᴴ M U_Y(s)` of a schedule `P` on region `Y`. -/
noncomputable def pieceHeisenberg (Y : Finset (integerBox a b)) (β : ℝ)
    (P : List (LocalStep X r_H J)) (s : ℝ) (M : Matrix (Config X) (Config X) ℂ) :
    Matrix (Config X) (Config X) ℂ :=
  (pieceEvolution (fun Z ↦ Z ⊆ Y) β P s)ᴴ * M * pieceEvolution (fun Z ↦ Z ⊆ Y) β P s

/-- Kim's difference operator `D_M(s) := M U(s) - U(s) τ_s^{BC}(M)` (Eq. 266). -/
noncomputable def differenceOp (B C : Finset (integerBox a b)) (β : ℝ)
    (P : List (LocalStep X r_H J)) (s : ℝ) (M : Matrix (Config X) (Config X) ℂ) :
    Matrix (Config X) (Config X) ℂ :=
  M * pieceEvolution (fun _ ↦ True) β P s -
    pieceEvolution (fun _ ↦ True) β P s * pieceHeisenberg (B ∪ C) β P s M

/-- Commutator `[M, N] := M * N - N * M`. -/
def matComm (M N : Matrix (Config X) (Config X) ℂ) : Matrix (Config X) (Config X) ℂ :=
  M * N - N * M

theorem differenceOp_add (B C : Finset (integerBox a b)) (β : ℝ)
    (P : List (LocalStep X r_H J)) (s : ℝ) (M N : Matrix (Config X) (Config X) ℂ) :
    differenceOp B C β P s (M + N) =
      differenceOp B C β P s M + differenceOp B C β P s N := by
  simp only [differenceOp, pieceHeisenberg, Matrix.add_mul, Matrix.mul_add]
  abel

theorem differenceOp_smul (B C : Finset (integerBox a b)) (β : ℝ)
    (P : List (LocalStep X r_H J)) (s : ℝ) (c : ℂ) (M : Matrix (Config X) (Config X) ℂ) :
    differenceOp B C β P s (c • M) = c • differenceOp B C β P s M := by
  simp only [differenceOp, pieceHeisenberg, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

theorem differenceOp_sum {α : Type*} (B C : Finset (integerBox a b)) (β : ℝ)
    (P : List (LocalStep X r_H J)) (s : ℝ) (S : Finset α)
    (f : α → Matrix (Config X) (Config X) ℂ) :
    differenceOp B C β P s (∑ i ∈ S, f i) = ∑ i ∈ S, differenceOp B C β P s (f i) := by
  simp only [differenceOp, pieceHeisenberg, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

theorem pieceHeisenberg_mul (Y : Finset (integerBox a b)) (β : ℝ)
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
theorem differenceOp_mul (B C : Finset (integerBox a b)) (β : ℝ)
    (P : List (LocalStep X r_H J)) (s : ℝ) (M N : Matrix (Config X) (Config X) ℂ) :
    differenceOp B C β P s (M * N) =
      M * differenceOp B C β P s N +
        differenceOp B C β P s M * pieceHeisenberg (B ∪ C) β P s N := by
  simp only [differenceOp, pieceHeisenberg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-- List Leibniz rule for a product of operators under `differenceOp`. -/
theorem differenceOp_list_prod (B C : Finset (integerBox a b)) (β : ℝ)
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
  let U := pieceEvolution (fun _ ↦ True) β P
  let UAB := pieceEvolution (fun Z ↦ Z ⊆ A ∪ B) β P
  let UB := pieceEvolution (fun Z ↦ Z ⊆ B) β P
  let UBC := pieceEvolution (fun Z ↦ Z ⊆ B ∪ C) β P
  let Q : ℝ → Matrix (Config X) (Config X) ℂ := fun s ↦ (UB s)ᴴ * UBC s
  let F : ℝ → Matrix (Config X) (Config X) ℂ := fun s ↦ (UAB s)ᴴ * U s * (Q s)ᴴ
  let KR (K : LocalTermFamily X r_H J) : Matrix (Config X) (Config X) ℂ :=
    K.hamOf (fun Z ↦ Z ⊆ B ∪ C ∧ ¬ (Z ⊆ B))
  let G : ℝ → Matrix (Config X) (Config X) ℂ := fun s ↦
    (UAB s)ᴴ * differenceOp B C β P s (KR (activeHam hJ P s)) * (Q s)ᴴ
  let F' : ℝ → Matrix (Config X) (Config X) ℂ := fun s ↦ (-(Complex.I * (β : ℂ))) • G s
  have hAC_disj : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro x hxA hxC
    have h1 : regionDist A C ≤ l1Dist x.val x.val := regionDist_le hxA hxC
    simp at h1; omega
  have hKR_split (K : LocalTermFamily X r_H J) :
      K.hamOf (fun _ ↦ True) - K.hamOf (fun Z ↦ Z ⊆ A ∪ B) = KR K ∧
        K.hamOf (fun Z ↦ Z ⊆ B ∪ C) - K.hamOf (fun Z ↦ Z ⊆ B) = KR K := by
    have hsub1 : Finset.univ.filter (fun Z : Finset (integerBox a b) ↦ Z ⊆ A ∪ B) ⊆
        Finset.univ.filter (fun _ ↦ True) := fun _ _ ↦ by simp
    have hsub2 : Finset.univ.filter (fun Z : Finset (integerBox a b) ↦ Z ⊆ B) ⊆
        Finset.univ.filter (fun Z ↦ Z ⊆ B ∪ C) := fun Z hZ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hZ ⊢
      exact hZ.trans Finset.subset_union_left
    constructor
    · simp only [LocalTermFamily.hamOf, KR, ← Finset.sum_sdiff hsub1]
      rw [add_sub_cancel_right]
      refine (Finset.sum_subset_zero_on_sdiff ?_ ?_ fun _ _ ↦ rfl).symm
      · intro Z hZ
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hZ ⊢
        exact fun hAB ↦ hZ.2 fun z hz ↦ by
          have hzBC := hZ.1 hz
          have hzAB := hAB hz
          simp only [Finset.mem_union] at hzBC hzAB
          rcases hzBC with hB | hC
          · exact hB
          · rcases hzAB with hA | hB
            · exact absurd hC (Finset.disjoint_left.mp hAC_disj hA)
            · exact hB
      · intro Z hZ
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hZ
        by_cases hdiam : ∀ x ∈ Z, ∀ y ∈ Z, l1Dist x.val y.val ≤ r_H
        · rcases subset_union_of_diam_lt_regionDist hcover hdiam hdist with hAB | hBC
          · exact absurd hAB hZ.1
          · have hB : Z ⊆ B := by
              by_contra hnotB
              exact hZ.2 ⟨hBC, hnotB⟩
            exact absurd (hB.trans Finset.subset_union_right) hZ.1
        · exact K.zero_of_not_diam Z hdiam
    · simp only [LocalTermFamily.hamOf, KR, ← Finset.sum_sdiff hsub2]
      rw [add_sub_cancel_right]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext Z; simp [Finset.mem_sdiff, Finset.mem_filter]
  have hQ_deriv : ∀ s, s ∉ stepBreakpoints P 0 →
      HasDerivAt (fun r ↦ (Q r)ᴴ)
        ((Complex.I * (β : ℂ)) •
          (pieceHeisenberg (B ∪ C) β P s (KR (activeHam hJ P s)) * (Q s)ᴴ)) s := by
    intro s hs
    have hQeq : (fun r ↦ (Q r)ᴴ) = fun r ↦ (UBC r)ᴴ * UB r := by
      funext r; simp [Q, Matrix.conjTranspose_mul]
    rw [hQeq]
    have h1 := hasDerivAt_pieceEvolution_conjTranspose (fun Z ↦ Z ⊆ B ∪ C) hJ β P hs
    have h2 := hasDerivAt_pieceEvolution (fun Z ↦ Z ⊆ B) hJ β P hs
    have hUBC_unit : UBC s * (UBC s)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (pieceEvolution_mem_unitaryGroup _ β P s)
    refine (h1.mul h2).congr_deriv ?_
    have hKR2 := (hKR_split (activeHam hJ P s)).2
    have hsub : (UBC s)ᴴ * (activeHam hJ P s).hamOf (fun Z ↦ Z ⊆ B ∪ C) * UB s -
        (UBC s)ᴴ * (activeHam hJ P s).hamOf (fun Z ↦ Z ⊆ B) * UB s =
        pieceHeisenberg (B ∪ C) β P s (KR (activeHam hJ P s)) * (Q s)ᴴ := by
      rw [← hKR2]
      simp only [pieceHeisenberg, Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      have hmid (M : Matrix (Config X) (Config X) ℂ) :
          (UBC s)ᴴ * (M * (UBC s * ((UBC s)ᴴ * UB s))) = (UBC s)ᴴ * (M * UB s) := by
        rw [← Matrix.mul_assoc (UBC s), hUBC_unit, Matrix.one_mul]
      rw [hmid, hmid]
    rw [← hsub]
    change (Complex.I * (β : ℂ)) • ((UBC s)ᴴ * (activeHam hJ P s).hamOf (fun Z ↦ Z ⊆ B ∪ C)) *
        UB s + (UBC s)ᴴ * ((-(Complex.I * (β : ℂ))) •
          ((activeHam hJ P s).hamOf (fun Z ↦ Z ⊆ B) * UB s)) = _
    rw [Matrix.smul_mul, Matrix.mul_smul, neg_smul, smul_sub, sub_eq_add_neg]
    simp only [Matrix.mul_assoc]
  have hF_deriv : ∀ s ∈ Set.Ioo 0 t, s ∉ stepBreakpoints P 0 → HasDerivAt F (F' s) s := by
    intro s _ hs
    have hUAB_d := hasDerivAt_pieceEvolution_conjTranspose (fun Z ↦ Z ⊆ A ∪ B) hJ β P hs
    have hU_d := hasDerivAt_pieceEvolution (fun _ ↦ True) hJ β P hs
    have hleft_d : HasDerivAt (fun r ↦ (UAB r)ᴴ * U r)
        ((-(Complex.I * (β : ℂ))) • ((UAB s)ᴴ * KR (activeHam hJ P s) * U s)) s := by
      refine (hUAB_d.mul hU_d).congr_deriv ?_
      have hKR1 := (hKR_split (activeHam hJ P s)).1
      rw [← hKR1]
      change (Complex.I * (β : ℂ)) • ((UAB s)ᴴ * (activeHam hJ P s).hamOf (fun Z ↦ Z ⊆ A ∪ B)) *
          U s + (UAB s)ᴴ * ((-(Complex.I * (β : ℂ))) •
            ((activeHam hJ P s).hamOf (fun _ ↦ True) * U s)) = _
      rw [Matrix.smul_mul, Matrix.mul_smul]
      simp only [neg_smul, Matrix.mul_sub, Matrix.sub_mul, smul_sub, Matrix.mul_assoc]
      abel
    refine (hleft_d.mul (hQ_deriv s hs)).congr_deriv ?_
    change (-(Complex.I * (β : ℂ))) • ((UAB s)ᴴ * KR (activeHam hJ P s) * U s) * (Q s)ᴴ +
        ((UAB s)ᴴ * U s) * ((Complex.I * (β : ℂ)) •
          (pieceHeisenberg (B ∪ C) β P s (KR (activeHam hJ P s)) * (Q s)ᴴ)) = _
    rw [Matrix.smul_mul, Matrix.mul_smul]
    simp only [F', G, differenceOp, neg_smul, Matrix.mul_sub, Matrix.sub_mul, smul_sub,
      Matrix.mul_assoc]
    abel
  have hF_cont : ContinuousOn F (Set.Icc 0 t) := by
    have h1 : Continuous UAB := continuous_pieceEvolution _ β P
    have h2 : Continuous U := continuous_pieceEvolution _ β P
    have h3 : Continuous UB := continuous_pieceEvolution _ β P
    have h4 : Continuous UBC := continuous_pieceEvolution _ β P
    have hQ_cont : Continuous (fun s ↦ (Q s)ᴴ) := by
      have : (fun s ↦ (Q s)ᴴ) = fun s ↦ (UBC s)ᴴ * UB s := by
        funext s; simp [Q, Matrix.conjTranspose_mul]
      rw [this]
      exact (continuous_star.comp h4).mul h3
    exact (((continuous_star.comp h1).mul h2).mul hQ_cont).continuousOn
  have hG_int : IntervalIntegrable G volume 0 t := by
    refine intervalIntegrable_activeHam_comp hJ P ht
      (fun K s ↦ (UAB s)ᴴ * differenceOp B C β P s (KR K) * (Q s)ᴴ) fun K ↦ ?_
    have h1 : Continuous UAB := continuous_pieceEvolution _ β P
    have h2 : Continuous U := continuous_pieceEvolution _ β P
    have h3 : Continuous UB := continuous_pieceEvolution _ β P
    have h4 : Continuous UBC := continuous_pieceEvolution _ β P
    have hD : Continuous (fun s ↦ differenceOp B C β P s (KR K)) :=
      (continuous_const.mul h2).sub
        (h2.mul (((continuous_star.comp h4).mul continuous_const).mul h4))
    have hQ_cont : Continuous (fun s ↦ (Q s)ᴴ) := by
      have : (fun s ↦ (Q s)ᴴ) = fun s ↦ (UBC s)ᴴ * UB s := by
        funext s; simp [Q, Matrix.conjTranspose_mul]
      rw [this]
      exact (continuous_star.comp h4).mul h3
    exact (((continuous_star.comp h1).mul hD).mul hQ_cont).continuousOn
  have hF'_int : IntervalIntegrable F' volume 0 t := hG_int.smul (-(Complex.I * (β : ℂ)))
  have hftc := intervalIntegral_eq_sub_of_piecewise_hasDerivAt P ht hF_cont hF_deriv hF'_int
  have hF0 : F 0 = 1 := by simp [F, Q, UAB, U, UB, UBC]
  rw [hF0] at hftc
  change F t - 1 = _
  rw [← hftc]
  exact intervalIntegral.integral_smul (-(Complex.I * (β : ℂ))) G

/-- **Duhamel integral identity for `U(t, s) D_M(s)`** (Kim, Eq. 302):
for `0 ≤ s`,
`U(t, s) D_M(s) = -i β ∫_0^s U(t, r) (D_{[M, K_{BC}(r)]}(r) + [M, K(r) - K_{BC}(r)] U(r)) dr`. -/
theorem duhamel_difference_eq
    (B C : Finset (integerBox a b)) (hJ : 0 ≤ J) (β : ℝ)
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
  let F : ℝ → Matrix (Config X) (Config X) ℂ := fun r ↦
    piecePropagator β P t r * differenceOp B C β P r M
  let G : ℝ → Matrix (Config X) (Config X) ℂ := fun r ↦
    piecePropagator β P t r *
      (differenceOp B C β P r (matComm M ((activeHam hJ P r).hamOf (fun Z ↦ Z ⊆ B ∪ C))) +
        matComm M ((activeHam hJ P r).hamOf (fun Z ↦ ¬ (Z ⊆ B ∪ C))) * U r)
  let F' : ℝ → Matrix (Config X) (Config X) ℂ := fun r ↦ (-(Complex.I * (β : ℂ))) • G r
  have hF_eq : F = fun r ↦ U t * ((U r)ᴴ * M * U r - (UBC r)ᴴ * M * UBC r) := by
    funext r
    have hU' : (U r)ᴴ * U r = 1 := by
      simpa [star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (pieceEvolution_mem_unitaryGroup _ β P r)
    simp only [F, piecePropagator, differenceOp, pieceHeisenberg, Matrix.mul_sub, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U r)ᴴ (U r), hU', Matrix.one_mul]
  have hK_split (K : LocalTermFamily X r_H J) :
      K.hamOf (fun _ ↦ True) =
        K.hamOf (fun Z ↦ Z ⊆ B ∪ C) + K.hamOf (fun Z ↦ ¬ (Z ⊆ B ∪ C)) := by
    simp only [LocalTermFamily.hamOf, Finset.filter_true]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun Z ↦ Z ⊆ B ∪ C) K.term).symm
  have hconj_deriv (p : Finset (integerBox a b) → Prop) [DecidablePred p]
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
  have hF_deriv : ∀ r ∈ Set.Ioo 0 s, r ∉ stepBreakpoints P 0 → HasDerivAt F (F' r) r := by
    intro r _ hr
    rw [hF_eq]
    have h1 := hconj_deriv (fun _ ↦ True) hr
    have h2 := hconj_deriv (fun Z ↦ Z ⊆ B ∪ C) hr
    refine ((h1.sub h2).const_mul (U t)).congr_deriv ?_
    have hU' : (U r)ᴴ * U r = 1 := by
      simpa [star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (pieceEvolution_mem_unitaryGroup _ β P r)
    have hKeq := hK_split (activeHam hJ P r)
    simp only [F', G, piecePropagator, differenceOp, pieceHeisenberg, hKeq, matComm,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      smul_sub, smul_add, Matrix.mul_assoc]
    have hcancel (N : Matrix (Config X) (Config X) ℂ) :
        U t * ((U r)ᴴ * (U r * N)) = U t * N := by
      rw [← Matrix.mul_assoc (U r)ᴴ (U r), hU', Matrix.one_mul]
    rw [hcancel, hcancel]
    abel
  have hF_cont : ContinuousOn F (Set.Icc 0 s) := by
    have h1 : Continuous U := continuous_pieceEvolution _ β P
    have h2 : Continuous UBC := continuous_pieceEvolution _ β P
    rw [hF_eq]
    exact (continuous_const.mul ((((continuous_star.comp h1).mul continuous_const).mul h1).sub
      (((continuous_star.comp h2).mul continuous_const).mul h2))).continuousOn
  have hG_int : IntervalIntegrable G volume 0 s := by
    refine intervalIntegrable_activeHam_comp hJ P hs0
      (fun K r ↦ piecePropagator β P t r *
        (differenceOp B C β P r (matComm M (K.hamOf (fun Z ↦ Z ⊆ B ∪ C))) +
          matComm M (K.hamOf (fun Z ↦ ¬ (Z ⊆ B ∪ C))) * U r)) fun K ↦ ?_
    have h1 : Continuous U := continuous_pieceEvolution _ β P
    have h2 : Continuous UBC := continuous_pieceEvolution _ β P
    have hP : Continuous (fun r ↦ piecePropagator β P t r) :=
      continuous_const.mul (continuous_star.comp h1)
    have hD : Continuous (fun r ↦
        differenceOp B C β P r (matComm M (K.hamOf (fun Z ↦ Z ⊆ B ∪ C)))) :=
      (continuous_const.mul h1).sub
        (h1.mul (((continuous_star.comp h2).mul continuous_const).mul h2))
    exact (hP.mul (hD.add (continuous_const.mul h1))).continuousOn
  have hF'_int : IntervalIntegrable F' volume 0 s := hG_int.smul (-(Complex.I * (β : ℂ)))
  have hftc := intervalIntegral_eq_sub_of_piecewise_hasDerivAt P hs0 hF_cont hF_deriv hF'_int
  have hF0 : F 0 = 0 := by simp [hF_eq, U, UBC]
  rw [hF0, sub_zero] at hftc
  change F s = _
  rw [← hftc]
  exact intervalIntegral.integral_smul (-(Complex.I * (β : ℂ))) G

/-- **Interaction-picture integral identity across `A : Aᶜ`** (Kim, Section 4, lines 374–381):
with `U₀(s) = U_A(s) * U_{Aᶜ \ {∅}}(s)` and `W(s) = U₀(s)ᴴ U(s)`,
`W(t) - 1 = -i β ∫_0^t (U₀(s)ᴴ K_cross(s) U₀(s)) * W(s) ds`, where `K_cross` sums all terms
meeting both `A` and `Aᶜ`. -/
theorem interactionPicture_integral_eq
    (A : Finset (integerBox a b)) (hJ : 0 ≤ J) (β : ℝ)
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
  let G : ℝ → Matrix (Config X) (Config X) ℂ := fun s ↦
    ((U0 s)ᴴ * Kcross (activeHam hJ P s) * U0 s) * W s
  have hU0_unit (s : ℝ) : U0 s ∈ Matrix.unitaryGroup (Config X) ℂ :=
    mul_mem (pieceEvolution_mem_unitaryGroup _ β P s) (pieceEvolution_mem_unitaryGroup _ β P s)
  have hsplit (K : LocalTermFamily X r_H J) :
      K.hamOf (fun _ ↦ True) - K.hamOf (fun Z ↦ Z ⊆ A) -
        K.hamOf (fun Z ↦ Z ⊆ Aᶜ ∧ Z.Nonempty) = Kcross K := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun Z : Finset (integerBox a b) ↦ Z ⊆ A))
        (Finset.univ.filter (fun Z : Finset (integerBox a b) ↦ Z ⊆ Aᶜ ∧ Z.Nonempty)) := by
      rw [Finset.disjoint_left]
      intro Z h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨x, hx⟩ := h2.2
      exact (Finset.mem_compl.mp (h2.1 hx)) (h1 hx)
    have hunion :
        (Finset.univ.filter (fun Z : Finset (integerBox a b) ↦ Z ⊆ A) ∪
          Finset.univ.filter (fun Z : Finset (integerBox a b) ↦ Z ⊆ Aᶜ ∧ Z.Nonempty)) ⊆
        Finset.univ.filter (fun _ ↦ True) := fun _ _ ↦ by simp
    simp only [LocalTermFamily.hamOf, Kcross, sub_sub, ← Finset.sum_union hdisj,
      ← Finset.sum_sdiff hunion, add_sub_cancel_right]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext Z
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      not_or, not_and]
    constructor
    · rintro ⟨hnotA, hnotAc⟩
      have hne : Z.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        exact hnotA (by simp [h])
      have h1 : ∃ y ∈ Z, y ∉ A := by
        by_contra h; push Not at h; exact hnotA fun y hy ↦ h y hy
      have h2 : ∃ x ∈ Z, x ∈ A := by
        by_contra h; push Not at h
        exact hnotAc (fun x hx ↦ Finset.mem_compl.mpr (h x hx)) hne
      exact ⟨h2, h1⟩
    · rintro ⟨⟨x, hxZ, hxA⟩, ⟨y, hyZ, hyA⟩⟩
      refine ⟨fun hA ↦ hyA (hA hyZ), fun hAc _ ↦ Finset.mem_compl.mp (hAc hxZ) hxA⟩
  have hU0_star_deriv : ∀ s, s ∉ stepBreakpoints P 0 →
      HasDerivAt (fun r ↦ (U0 r)ᴴ)
        ((Complex.I * (β : ℂ)) •
          ((U0 s)ᴴ * ((activeHam hJ P s).hamOf (fun Z ↦ Z ⊆ A) +
            (activeHam hJ P s).hamOf (fun Z ↦ Z ⊆ Aᶜ ∧ Z.Nonempty)))) s := by
    intro s hs
    have hU0_eq : (fun r ↦ (U0 r)ᴴ) = fun r ↦ (UAc r)ᴴ * (UA r)ᴴ := by
      funext r; simp [U0, Matrix.conjTranspose_mul]
    rw [hU0_eq]
    have h1 := hasDerivAt_pieceEvolution_conjTranspose (fun Z ↦ Z ⊆ Aᶜ ∧ Z.Nonempty) hJ β P hs
    have h2 := hasDerivAt_pieceEvolution_conjTranspose (fun Z ↦ Z ⊆ A) hJ β P hs
    have hcomm : Commute ((activeHam hJ P s).hamOf (fun Z ↦ Z ⊆ Aᶜ ∧ Z.Nonempty)) (UA s)ᴴ :=
      commute_of_mem_supportedOperators_of_disjoint
        ((activeHam hJ P s).hamOf_mem_supportedOperators fun _ h ↦ h.1)
        (star_mem (pieceEvolution_mem_supportedOperators (fun _ h ↦ h) β P s))
        disjoint_compl_left
    refine (h1.mul h2).congr_deriv ?_
    change (Complex.I * (β : ℂ)) •
        ((UAc s)ᴴ * (activeHam hJ P s).hamOf (fun Z ↦ Z ⊆ Aᶜ ∧ Z.Nonempty)) * (UA s)ᴴ +
        (UAc s)ᴴ * ((Complex.I * (β : ℂ)) •
          ((UA s)ᴴ * (activeHam hJ P s).hamOf (fun Z ↦ Z ⊆ A))) = _
    rw [Matrix.smul_mul, Matrix.mul_smul]
    simp only [U0, Matrix.conjTranspose_mul, Matrix.mul_add, smul_add, Matrix.mul_assoc]
    rw [hcomm.eq, add_comm]
  have hW_deriv : ∀ s ∈ Set.Ioo 0 t, s ∉ stepBreakpoints P 0 →
      HasDerivAt W ((-(Complex.I * (β : ℂ))) • G s) s := by
    intro s _ hs
    have h1 := hU0_star_deriv s hs
    have h2 := hasDerivAt_pieceEvolution (fun _ ↦ True) hJ β P hs
    have hU0_id : U0 s * (U0 s)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hU0_unit s)
    refine (h1.mul h2).congr_deriv ?_
    have hsp := hsplit (activeHam hJ P s)
    have hK_eq : Kcross (activeHam hJ P s) =
        (activeHam hJ P s).hamOf (fun _ ↦ True) -
          ((activeHam hJ P s).hamOf (fun Z ↦ Z ⊆ A) +
            (activeHam hJ P s).hamOf (fun Z ↦ Z ⊆ Aᶜ ∧ Z.Nonempty)) := by
      rw [← hsp, sub_sub]
    change (Complex.I * (β : ℂ)) •
        ((U0 s)ᴴ * ((activeHam hJ P s).hamOf (fun Z ↦ Z ⊆ A) +
          (activeHam hJ P s).hamOf (fun Z ↦ Z ⊆ Aᶜ ∧ Z.Nonempty))) * U s +
        (U0 s)ᴴ * ((-(Complex.I * (β : ℂ))) • ((activeHam hJ P s).hamOf (fun _ ↦ True) * U s)) = _
    rw [Matrix.smul_mul, Matrix.mul_smul]
    simp only [G, W, hK_eq, neg_smul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U0 s), hU0_id, Matrix.one_mul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, smul_sub, smul_add]
    abel
  have hW_cont : ContinuousOn W (Set.Icc 0 t) := by
    have h1 : Continuous UA := continuous_pieceEvolution _ β P
    have h2 : Continuous UAc := continuous_pieceEvolution _ β P
    have h3 : Continuous U := continuous_pieceEvolution _ β P
    exact ((continuous_star.comp (h1.mul h2)).mul h3).continuousOn
  have hG_int : IntervalIntegrable G volume 0 t := by
    refine intervalIntegrable_activeHam_comp hJ P ht
      (fun K s ↦ ((U0 s)ᴴ * Kcross K * U0 s) * W s) fun K ↦ ?_
    have h1 : Continuous UA := continuous_pieceEvolution _ β P
    have h2 : Continuous UAc := continuous_pieceEvolution _ β P
    have h3 : Continuous U := continuous_pieceEvolution _ β P
    have hU0c : Continuous U0 := h1.mul h2
    have hWc : Continuous W := (continuous_star.comp hU0c).mul h3
    exact ((((continuous_star.comp hU0c).mul continuous_const).mul hU0c).mul hWc).continuousOn
  have hftc := intervalIntegral_eq_sub_of_piecewise_hasDerivAt P ht hW_cont hW_deriv
    (hG_int.smul (-(Complex.I * (β : ℂ))))
  have hW0 : W 0 = 1 := by simp [W, U0, UA, UAc]
  rw [hW0] at hftc
  change W t - 1 = _
  rw [← hftc]
  exact intervalIntegral.integral_smul (-(Complex.I * (β : ℂ))) G

/-- Picard–Gronwall inequality on `[0, T]`: if `g` is bounded, integrable, and satisfies
`g s ≤ 1 + ∫ u in 0..s, φ u * g u` for a continuous nonnegative `φ`, then
`g T ≤ Real.exp (∫ u in 0..T, φ u)`. -/
theorem picard_gronwall_le_exp {T M : ℝ} (hT : 0 ≤ T)
    {g φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Icc 0 T))
    (hφ_nonneg : ∀ s ∈ Set.Icc 0 T, 0 ≤ φ s)
    (hg_int : IntervalIntegrable g volume 0 T)
    (hg_bdd : ∀ s ∈ Set.Icc 0 T, g s ≤ M)
    (hg_ineq : ∀ s ∈ Set.Icc 0 T, g s ≤ 1 + ∫ u in (0 : ℝ)..s, φ u * g u) :
    g T ≤ Real.exp (∫ u in (0 : ℝ)..T, φ u) := by
  let Φ : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, φ u
  have hΦ_nonneg : ∀ s ∈ Set.Icc 0 T, 0 ≤ Φ s := fun s hs ↦
    intervalIntegral.integral_nonneg hs.1 fun u hu ↦ hφ_nonneg u ⟨hu.1, hu.2.trans hs.2⟩
  have hφ_int_all : IntervalIntegrable φ volume 0 T := hφ_cont.intervalIntegrable_of_Icc hT
  have hΦ_cont_all : ContinuousOn Φ (Set.Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hφ_int_all Set.left_mem_uIcc
    simpa [Set.uIcc_of_le hT] using h
  have hΦ_pow_int : ∀ (k : ℕ) {s : ℝ}, s ∈ Set.Icc 0 T →
      ∫ u in (0 : ℝ)..s, φ u * (Φ u ^ k / (k.factorial : ℝ)) =
        Φ s ^ (k + 1) / ((k + 1).factorial : ℝ) := fun k {s} hs ↦ by
    have hΦ_cont : ContinuousOn Φ (Set.Icc 0 s) :=
      hΦ_cont_all.mono (Set.Icc_subset_Icc_right hs.2)
    have hΦ_deriv : ∀ u ∈ Set.Ioo 0 s, HasDerivAt Φ (φ u) u := fun u hu ↦ by
      have hcont_at : ContinuousAt φ u :=
        hφ_cont.continuousAt (Icc_mem_nhds hu.1 (hu.2.trans_le hs.2))
      have hsm : StronglyMeasurableAtFilter φ (𝓝 u) volume :=
        (hφ_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter
          isOpen_Ioo u ⟨hu.1, hu.2.trans_le hs.2⟩
      exact intervalIntegral.integral_hasDerivAt_right
        (hφ_int_all.mono_set (Set.uIcc_subset_uIcc_left
          (Set.mem_uIcc.mpr (Or.inl ⟨hu.1.le, hu.2.le.trans hs.2⟩))))
        hsm hcont_at
    have hpow_deriv : ∀ u ∈ Set.Ioo 0 s,
        HasDerivAt (fun r ↦ Φ r ^ (k + 1) / ((k + 1).factorial : ℝ))
          (φ u * (Φ u ^ k / (k.factorial : ℝ))) u := fun u hu ↦ by
      have hd := ((hΦ_deriv u hu).pow (k + 1)).div_const ((k + 1).factorial : ℝ)
      refine hd.congr_deriv ?_
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      rw [mul_assoc ((k + 1 : ℕ) : ℝ), mul_div_mul_left _ _ hk1, mul_comm (Φ u ^ k),
        mul_div_assoc]
    have hF_cont : ContinuousOn (fun r ↦ Φ r ^ (k + 1) / ((k + 1).factorial : ℝ)) (Set.Icc 0 s) :=
      (hΦ_cont.pow (k + 1)).div_const _
    have hF'_int : IntervalIntegrable (fun u ↦ φ u * (Φ u ^ k / (k.factorial : ℝ))) volume 0 s :=
      ((hφ_cont.mono (Set.Icc_subset_Icc_right hs.2)).mul
        ((hΦ_cont.pow k).div_const _)).intervalIntegrable_of_Icc hs.1
    have hftc :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hF_cont hpow_deriv hF'_int
    simpa [Φ] using hftc
  have hind : ∀ n : ℕ, ∀ s ∈ Set.Icc 0 T,
      g s ≤ (∑ k ∈ Finset.range n, Φ s ^ k / (k.factorial : ℝ)) +
        M * (Φ s ^ n / (n.factorial : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro s hs
      simpa using hg_bdd s hs
    | succ n ih =>
      intro s hs
      have hφ_sub : ContinuousOn φ (Set.Icc 0 s) := hφ_cont.mono (Set.Icc_subset_Icc_right hs.2)
      have hΦ_cont : ContinuousOn Φ (Set.Icc 0 s) :=
        hΦ_cont_all.mono (Set.Icc_subset_Icc_right hs.2)
      have hmul_int : IntervalIntegrable (fun u ↦ φ u * g u) volume 0 s :=
        (hg_int.mono_set (Set.uIcc_subset_uIcc_left
          (Set.mem_uIcc.mpr (Or.inl ⟨hs.1, hs.2⟩)))).continuousOn_mul
          (by simpa [Set.uIcc_of_le hs.1] using hφ_sub)
      have hsum_int_range : ∀ m : ℕ, IntervalIntegrable
          (fun u ↦ ∑ k ∈ Finset.range m, φ u * (Φ u ^ k / (k.factorial : ℝ))) volume 0 s := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          simp_rw [Finset.sum_range_succ]
          exact ihm.add ((hφ_sub.mul ((hΦ_cont.pow m).div_const _)).intervalIntegrable_of_Icc hs.1)
      have hsum_all := hsum_int_range n
      have hrem_int : IntervalIntegrable
          (fun u ↦ M * (φ u * (Φ u ^ n / (n.factorial : ℝ)))) volume 0 s :=
        (continuousOn_const.mul
          (hφ_sub.mul ((hΦ_cont.pow n).div_const _))).intervalIntegrable_of_Icc hs.1
      let rhs : ℝ → ℝ := fun u ↦
        (∑ k ∈ Finset.range n, φ u * (Φ u ^ k / (k.factorial : ℝ))) +
          M * (φ u * (Φ u ^ n / (n.factorial : ℝ)))
      have hrhs_int : IntervalIntegrable rhs volume 0 s := hsum_all.add hrem_int
      have hle_int : ∫ u in (0 : ℝ)..s, φ u * g u ≤ ∫ u in (0 : ℝ)..s, rhs u :=
        intervalIntegral.integral_mono_on hs.1 hmul_int hrhs_int fun u hu ↦ by
          have h1 := mul_le_mul_of_nonneg_left (ih u ⟨hu.1, hu.2.trans hs.2⟩)
            (hφ_nonneg u ⟨hu.1, hu.2.trans hs.2⟩)
          refine h1.trans_eq ?_
          simp only [rhs, mul_add, Finset.mul_sum]; ring
      have hsum_eval : ∀ m : ℕ,
          ∫ u in (0 : ℝ)..s, (∑ k ∈ Finset.range m, φ u * (Φ u ^ k / (k.factorial : ℝ))) =
            ∑ k ∈ Finset.range m, Φ s ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          have h2 : IntervalIntegrable
              (fun u ↦ φ u * (Φ u ^ m / (m.factorial : ℝ))) volume 0 s :=
            (hφ_sub.mul ((hΦ_cont.pow m).div_const _)).intervalIntegrable_of_Icc hs.1
          simp_rw [Finset.sum_range_succ]
          rw [intervalIntegral.integral_add (hsum_int_range m) h2, ihm, hΦ_pow_int m hs]
      have hrhs_eval : ∫ u in (0 : ℝ)..s, rhs u =
          (∑ k ∈ Finset.range n, Φ s ^ (k + 1) / ((k + 1).factorial : ℝ)) +
            M * (Φ s ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
        rw [intervalIntegral.integral_add hsum_all hrem_int, hsum_eval n,
          intervalIntegral.integral_const_mul, hΦ_pow_int n hs]
      have hrange : 1 + ∑ k ∈ Finset.range n, Φ s ^ (k + 1) / ((k + 1).factorial : ℝ) =
          ∑ k ∈ Finset.range (n + 1), Φ s ^ k / (k.factorial : ℝ) := by
        rw [Finset.sum_range_succ']; simp [add_comm]
      calc g s ≤ 1 + ∫ u in (0 : ℝ)..s, φ u * g u := hg_ineq s hs
        _ ≤ 1 + ∫ u in (0 : ℝ)..s, rhs u := add_le_add le_rfl hle_int
        _ = (∑ k ∈ Finset.range (n + 1), Φ s ^ k / (k.factorial : ℝ)) +
              M * (Φ s ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
            rw [hrhs_eval, ← add_assoc, hrange]
  have hbound : ∀ n : ℕ, g T ≤ Real.exp (Φ T) + M * (Φ T ^ n / (n.factorial : ℝ)) := fun n ↦
    (hind n T ⟨hT, le_rfl⟩).trans <| add_le_add
      (Real.sum_le_exp_of_nonneg (hΦ_nonneg T ⟨hT, le_rfl⟩) n) le_rfl
  have htend : Tendsto (fun n : ℕ ↦ Real.exp (Φ T) + M * (Φ T ^ n / (n.factorial : ℝ)))
      atTop (𝓝 (Real.exp (Φ T))) := by
    have h0 := (Real.summable_pow_div_factorial (Φ T)).tendsto_atTop_zero.const_mul M
    simpa using tendsto_const_nhds.add h0
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hbound)

end ExactIdentities

end ManyBody
